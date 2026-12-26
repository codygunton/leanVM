module

public import ProverAsm.Runtime.StdStatics
public import ProverAsm.Witness.EntryImg.Layout
public import ProverAsm.Witness.EntryImg.Rodata
public import ProverAsm.Runtime.LibcWitness.Heap

/-!
# The joint witness: the memory and the image's bytes

`mem r` is the entry's memory on the path `r`: `fresh`, every static as the image holds it, so the pool is not
initialized; `one` and `two`, `TOPOLOGY` and `POOL` as a first dispatch leaves them, with a pool of one or two workers.
Under any
labels, it holds every table's bytes, every relocated word (a label's address, or its distance to its table, whatever
the labels make it) and every static's, at the addresses of `Layout.lean`. So under a `LabelPlan` the loaded binary's
bytes are there (`imageData`), with no hypothesis on them.
-/

@[expose] public section

namespace ProverAsm.Witness.EntryImg

open NativeRustcX64 NativeRustcX64.BinaryBridge XmssAsm.Witness ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.X64 ProverAsm.Witness.Commit
open LeanVM.Protocol.KeccakHash (wordBytes)

/-! ## Reading runs of bytes -/

theorem holdsAt_append_left {d : DataMem} {a : BitVec 64} {bs bs' : List UInt8} (h : HoldsAt d a (bs ++ bs')) :
    HoldsAt d a bs := fun i hi ↦ by
  rw [h i (by rw [List.length_append]; omega), List.getElem_append_left hi]

theorem holdsAt_append_right {d : DataMem} {a : BitVec 64} {bs bs' : List UInt8} (h : HoldsAt d a (bs ++ bs')) :
    HoldsAt d (a + BitVec.ofNat 64 bs.length) bs' := fun i hi ↦ by
  have e : (bs ++ bs')[bs.length + i]'(by rw [List.length_append]; omega) = bs'[i] := by
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp
  rw [add_ofNat_add, h (bs.length + i) (by rw [List.length_append]; omega), e]

/-- Runs of 8 bytes, one per label of `ls`: `l`'s is at its index. -/
theorem holdsAt_flatMap8 {d : DataMem} {f : Label → List UInt8} (hf : ∀ l, (f l).length = 8) :
    ∀ (ls : List Label) (a : BitVec 64), HoldsAt d a (ls.flatMap f) → ∀ l ∈ ls,
      HoldsAt d (a + BitVec.ofNat 64 (8 * ls.idxOf l)) (f l)
  | [], _, _, _, hl => absurd hl List.not_mem_nil
  | x :: ls, a, h, l, hl => by
    rw [List.flatMap_cons] at h
    by_cases hx : x = l
    · subst hx
      have e : (x :: ls).idxOf x = 0 := by rw [List.idxOf_cons, ite_eq_left (beq_self_eq_true _)]
      rw [e]
      show HoldsAt d (a + 0#64) (f x)
      rw [BitVec.add_zero]
      exact holdsAt_append_left h
    · have hl' : l ∈ ls := (List.mem_cons.1 hl).resolve_left fun e ↦ hx e.symm
      have ih := holdsAt_flatMap8 hf ls _ (holdsAt_append_right h) l hl'
      have e : (x :: ls).idxOf l = ls.idxOf l + 1 := by
        rw [List.idxOf_cons, ite_eq_right (by simpa using hx)]
      rw [hf x, add_ofNat_add] at ih
      rw [e, show 8 * (ls.idxOf l + 1) = 8 + 8 * ls.idxOf l by omega]
      exact ih

/-- A region inside a held one is mapped. -/
theorem mapped_window {d : DataMem} {a r : BitVec 64} {bs : List UInt8} {n : Nat} (h : HoldsAt d a bs)
    (h1 : a.toNat ≤ r.toNat) (h2 : r.toNat + n ≤ a.toNat + bs.length) : Mapped d r n := by
  have hr : r = a + BitVec.ofNat 64 (r.toNat - a.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [Sym.toNat_add_ofNat _ _ (by have := r.isLt; omega)]
    omega
  rw [hr]
  exact mapped_at h _ n (by omega)

/-! ## The regions' bytes that no label changes -/

/-- `TOPOLOGY` detected: `workers r` performance workers, no efficiency worker, its `Once` word `0`. -/
def topoReady (r : Path) : List UInt8 := w (workers r) ++ w 0 ++ List.replicate 8 0

/-- `POOL` initialized: the `Pool`'s address `poolJ`, its `Once` word `0`. -/
def poolSet : List UInt8 := w 0x10000080 ++ List.replicate 8 0

/-- A region: its address, its size, its bytes. -/
abbrev Seg := Nat × Nat × List UInt8

/-- The output's struct: the buffer `bufJ`, its capacity `1`, the two words the entries write. -/
def outBytes : List UInt8 := w 0x5200000 ++ w 1 ++ List.replicate 16 0

/-- The input's 24 words (`InputAt`): the instructions' area at `insJ` with one record, the seven other areas empty,
`main`'s frame `0`, the public input's six words `0`, the rate's word `1`. -/
def inWords : List Nat := [0x5100100, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

def inBytes : List UInt8 := inWords.flatMap (leBytes 8)

/-- The `Pool` (`poolBytes`): its locks free, no payload, its workers' array `wpJ` of `workers r` workers. -/
def poolBlock (r : Path) : List UInt8 := List.replicate 576 0 ++ w 0x10000320 ++ w (workers r) ++ List.replicate 48 0

/-- The workers' array. Worker `0`, the dispatcher: no thread handle, its `Once` word `3` (not started). With two
workers, worker `1`: its thread's block `thJ`, its `Once` word `0`, its parked flag set. -/
def workersBytes : Path → List UInt8
  | .two => w 0 ++ [3, 0, 0, 0] ++ List.replicate 12 0 ++ (w 0x10000360 ++ w 0 ++ w 1)
  | _ => w 0 ++ [3, 0, 0, 0] ++ List.replicate 36 0

/-- The started worker's thread's block (`threadBytes`): its counts, `Inner`'s fields the premises do not read, and the
parker word at `threadParker`, of a parked thread. -/
def threadBlock : List UInt8 := w 2 ++ w 1 ++ List.replicate 24 0 ++ [0xFF, 0xFF, 0xFF, 0xFF, 0, 0, 0, 0]

/-- The started worker's thread-locals, in the dispatcher's order (`tlsBlock`): `SCRATCH` with the line buffer `lnJ` of
two lines, one in use, its state byte `0` (its destructor registered); `IN_TASK` set and `WORKER_ID` `1`, as
`worker_main` sets them. -/
def workerTls : List UInt8 :=
  (w 0 ++ w 2 ++ w 0x100003C0 ++ w 1 ++ w 0) ++ (w 0 ++ w 1) ++ List.replicate 32 0 ++ w 1 ++ w 1 ++
    List.replicate 56 0

/-- The program's thread-locals at their start values, 160 bytes, in an order and at places this witness chooses (no
linked file is read): `SCRATCH` empty (borrow flag,
capacity, the dangling buffer `0x40`, length, state byte `1`), `SPAWN_HOOKS` at `0x28` (no hook, state byte `1`),
`std`'s `DTORS` at `0x38`, then zeros (`IN_TASK` at `0x58`, `WORKER_ID` at `0x60`, `KEYS` at `0x78`). -/
def tlsBlock : List UInt8 :=
  (w 0 ++ w 0 ++ w 0x40 ++ w 0 ++ w 1) ++ (w 0 ++ w 1) ++ (w 0 ++ w 0 ++ w 8 ++ w 0) ++ List.replicate 72 0

/-- The heap's bump value: nothing allocated on the fresh path, past the live blocks on the others. -/
def bump : Path → Nat
  | .fresh => 0x10000010
  | .one => 0x10000340
  | .two => 0x10000440

/-- `roLay`'s regions. -/
def roSegs : List Seg := roSecs.zipIdx.map fun x ↦ (roAddr x.2, x.1.2.length, x.1.2)

/-- `hiLay`'s regions. The blocks and headers that are not live on a path are bytes of the runtime's free memory there;
the started worker's stack and thread-locals are memory of no one on the paths that start none. -/
def hiSegs (r : Path) : List Seg :=
  [(0x2200000, 144, List.replicate 144 0), (0x5000000, 32, outBytes), (0x5100000, 192, inBytes),
    (0x5100100, 96, List.replicate 96 0), (0x5200000, 8, List.replicate 8 0), (0x10000000, 8, w (bump r)),
    (0x10000078, 8, w 640), (0x10000080, 640, poolBlock r), (0x10000318, 8, w (24 * workers r)),
    (0x10000320, 48, workersBytes r), (0x10000358, 8, w 48), (0x10000360, 48, threadBlock), (0x100003B8, 8, w 128),
    (0x100003C0, 128, List.replicate 128 0), (0x2FFFFF60, 160, tlsBlock), (0x30000000, 160, tlsBlock),
    (0x30100000, 0xFFF60, List.replicate 0xFFF60 0), (0x301FFF60, 160, workerTls), (0x30200000, 160, workerTls),
    (0x40000000, 0x40000010, List.replicate 0x40000010 0)]

/-- A region as `storeAll` writes it. -/
def segEnt (s : Seg) : Ent := (BitVec.ofNat 64 s.1, s.2.1, s.2.2)

/-- The heap `[0x10000000, 0x20000000)`, zeros. -/
def heap0 : DataMem := writeBytes ∅ (BitVec.ofNat 64 0x10000000) (fun _ ↦ 0) 0x10000000

theorem mem_zipIdx_getElem {α : Type} {l : List α} {j : Nat} (hj : j < l.length) : (l[j], j) ∈ l.zipIdx := by
  have h : l.zipIdx[j]'(by rw [List.length_zipIdx]; exact hj) = (l[j], j) := by
    rw [List.getElem_zipIdx, Nat.zero_add]
  rw [← h]
  exact List.getElem_mem _

/-- Writing bytes keeps mapped memory mapped. -/
theorem isSome_storeAll {p : BitVec 64} : ∀ (l : List Ent) (d : DataMem), (d.get? p).isSome →
    ((storeAll d l).get? p).isSome
  | [], _, h => h
  | e :: l, d, h => by
    refine isSome_storeAll l _ ?_
    unfold storeBytes
    generalize e.2.2.zipIdx = xs
    induction xs generalizing d with
    | nil => exact h
    | cons x xs ih =>
      obtain ⟨b, i⟩ := x
      rw [List.foldl_cons]
      refine ih _ ?_
      show ((d.insert (e.1 + BitVec.ofNat 64 i) b).get? p).isSome
      rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
      split
      · rfl
      · rw [← Std.ExtHashMap.get?_eq_getElem?]
        exact h

theorem tableAlign_dvd (l : Label) : tableAlign l ∣ 64 := by
  unfold tableAlign
  repeat' split
  all_goals decide

/-! ## Relocated tables and statics -/

section
variable [Kraken.Labels]

/-- An item's bytes in the relocated table at `tbl`: its bytes, a label's address, or a label's address minus `tbl`,
32 bits. -/
def itemBytes (tbl : BitVec 64) : RelroItem → List UInt8
  | .bytes bs => bs
  | .sym l => wordBytes (Kraken.label! l).toUInt64
  | .rel32 l => (List.range 4).map fun i ↦
      UInt8.ofNat ((((Kraken.label! l).toBitVec - tbl).setWidth 32).toNat / 256 ^ i)

theorem length_itemBytes (tbl : BitVec 64) (it : RelroItem) : (itemBytes tbl it).length = it.size := by
  cases it with
  | bytes bs => rfl
  | sym l => exact NativeRustc.length_wordBytes _
  | rel32 l => exact (List.length_map _).trans List.length_range

/-- The bytes of the relocated table at `tbl` with the items `items`. -/
def relBytes (tbl : BitVec 64) (items : List RelroItem) : List UInt8 := items.flatMap (itemBytes tbl)

theorem length_relBytes (tbl : BitVec 64) : ∀ items : List RelroItem,
    (relBytes tbl items).length = (items.map RelroItem.size).sum
  | [] => rfl
  | it :: items => by
    have ih := length_relBytes tbl items
    unfold relBytes at ih ⊢
    rw [List.flatMap_cons, List.length_append, length_itemBytes, ih, List.map_cons, List.sum_cons]

theorem relBytes_split (tbl : BitVec 64) (items : List RelroItem) {k : Nat} (hk : k < items.length) :
    relBytes tbl items =
      relBytes tbl (items.take k) ++ (itemBytes tbl items[k] ++ relBytes tbl (items.drop (k + 1))) := by
  have e : items = items.take k ++ (items[k] :: items.drop (k + 1)) := by
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  calc relBytes tbl items = relBytes tbl (items.take k ++ (items[k] :: items.drop (k + 1))) :=
        congrArg (relBytes tbl) e
    _ = _ := by
        unfold relBytes
        rw [List.flatMap_append, List.flatMap_cons]

/-- **A table's bytes are its items.** -/
theorem relroAt_of_holds {d : DataMem} {t : Label × List RelroItem}
    (h : HoldsAt d (addrOf t.1) (relBytes (addrOf t.1) t.2)) : RelroAt d t := by
  show ∀ k (hk : k < t.2.length), RelroItemAt d (addrOf t.1)
    (addrOf t.1 + BitVec.ofNat 64 ((t.2.take k).map RelroItem.size).sum) t.2[k]
  intro k hk
  rw [relBytes_split _ _ hk] at h
  have hs := holdsAt_append_left (holdsAt_append_right h)
  rw [length_relBytes] at hs
  revert hs
  generalize t.2[k] = it
  intro hs
  cases it with
  | bytes bs => exact hs
  | sym l => exact ProverAsm.Witness.TranscriptTier.wordAt8 hs
  | rel32 l =>
    refine ProverAsm.Runtime.wordAt_of_digits (lt_of_lt_of_eq (BitVec.isLt _) (by decide)) fun i hi ↦ ?_
    have hl : i < ((List.range 4).map fun i ↦
        UInt8.ofNat ((((Kraken.label! l).toBitVec - addrOf t.1).setWidth 32).toNat / 256 ^ i)).length := by
      rw [List.length_map, List.length_range]
      exact hi
    refine (hs i hl).trans (congrArg some ?_)
    show ((List.range 4).map fun i ↦
      UInt8.ofNat ((((Kraken.label! l).toBitVec - addrOf t.1).setWidth 32).toNat / 256 ^ i))[i] = _
    rw [List.getElem_map, List.getElem_range]

/-! ## The two states of the statics -/

/-- A static's bytes: on the ready paths `TOPOLOGY` and `POOL` as a first dispatch leaves them; every other static, and
on the fresh path every static, as the image holds it. -/
def staticBytes (r : Path) (t : Label × List RelroItem) : List UInt8 :=
  if r ≠ .fresh ∧ t.1 = topologyLabel then topoReady r
  else if r ≠ .fresh ∧ t.1 = poolLabel then poolSet else relBytes (addrOf t.1) t.2

theorem staticBytes_init {r : Path} {t : Label × List RelroItem}
    (h : r = .fresh ∨ (t.1 ≠ topologyLabel ∧ t.1 ≠ poolLabel)) : staticBytes r t = relBytes (addrOf t.1) t.2 := by
  have h1 : ¬ (r ≠ .fresh ∧ t.1 = topologyLabel) := by
    rintro ⟨e, e'⟩
    rcases h with h | h
    · exact e h
    · exact h.1 e'
  have h2 : ¬ (r ≠ .fresh ∧ t.1 = poolLabel) := by
    rintro ⟨e, e'⟩
    rcases h with h | h
    · exact e h
    · exact h.2 e'
  rw [staticBytes, ite_eq_right h1, ite_eq_right h2]

end

theorem pool_ne_topo : poolLabel ≠ topologyLabel := by decide +kernel

theorem dat_size_topo : ∀ i < 17, (dat i).1 = topologyLabel → datSize i = 24 := by decide +kernel

theorem dat_size_pool : ∀ i < 17, (dat i).1 = poolLabel → datSize i = 16 := by decide +kernel

section
variable [Kraken.Labels]

theorem staticBytes_topo {r : Path} (hr : r ≠ .fresh) : staticBytes r (dat 1) = topoReady r :=
  ite_eq_left ⟨hr, dat1_eq⟩

theorem staticBytes_pool {r : Path} (hr : r ≠ .fresh) : staticBytes r (dat 5) = poolSet := by
  have h1 : ¬ (r ≠ .fresh ∧ (dat 5).1 = topologyLabel) := fun h ↦
    pool_ne_topo ((congrArg Prod.fst dat5_eq).symm.trans h.2)
  have h2 : r ≠ .fresh ∧ (dat 5).1 = poolLabel := ⟨hr, congrArg Prod.fst dat5_eq⟩
  rw [staticBytes, ite_eq_right h1, ite_eq_left h2]

theorem length_staticBytes {r : Path} {i : Nat} (hi : i < 17) : (staticBytes r (dat i)).length = datSize i := by
  unfold staticBytes
  split
  · rename_i h
    rw [dat_size_topo i hi h.2]
    cases r <;> decide +kernel
  · split
    · rename_i h
      rw [dat_size_pool i hi h.2]
      decide +kernel
    · exact length_relBytes _ _

/-! ## The regions' bytes -/

/-- The runtime's GOT slots: each its function's address. -/
def gotBytes : List UInt8 := runtimeSyms.flatMap fun l ↦ wordBytes (Kraken.label! l).toUInt64

/-- Static `i`'s region. -/
def datSeg (r : Path) (i : Nat) : Seg := (datAddr i, datSize i, staticBytes r (dat i))

/-- `lowLay`'s regions. -/
def lowSegs (r : Path) : List Seg :=
  [datSeg r 1, datSeg r 5, datSeg r 2, (0xA000, 104, gotBytes), datSeg r 0, datSeg r 4, datSeg r 6, datSeg r 7,
    datSeg r 9, datSeg r 11, datSeg r 12, datSeg r 13, datSeg r 14, datSeg r 15, datSeg r 3, datSeg r 10,
    datSeg r 16, datSeg r 8]

/-- `relLay`'s regions. -/
def relSegs : List Seg :=
  proverRelro.zipIdx.map fun x ↦ (relAddr x.2, (x.1.2.map RelroItem.size).sum, relBytes (addrOf x.1.1) x.1.2)

/-- The memory's regions. -/
def segs (r : Path) : List Seg := lowSegs r ++ (roSegs ++ (relSegs ++ hiSegs r))

theorem segs_lay (r : Path) : (segs r).map (fun s ↦ (s.1, s.2.1)) = lays := by
  rw [segs, lays, List.map_append, List.map_append, List.map_append, roSegs, relSegs, List.map_map, List.map_map]
  rfl

theorem length_gotBytes : gotBytes.length = 104 := by
  have key : ∀ ls : List Label,
      (ls.flatMap fun l ↦ wordBytes (Kraken.label! l).toUInt64).length = 8 * ls.length := by
    intro ls
    induction ls with
    | nil => rfl
    | cons x ls ih =>
      rw [List.flatMap_cons, List.length_append, NativeRustc.length_wordBytes, ih, List.length_cons]
      omega
  exact (key runtimeSyms).trans (by decide)

theorem segs_len {r : Path} : ∀ s ∈ segs r, s.2.2.length = s.2.1 := by
  intro s hs
  rcases List.mem_append.1 hs with hs | hs
  · simp only [lowSegs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl
    · exact length_staticBytes (by decide)
    · exact length_staticBytes (by decide)
    · exact length_staticBytes (by decide)
    · exact length_gotBytes
    all_goals exact length_staticBytes (by decide)
  rcases List.mem_append.1 hs with hs | hs
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hs
    rfl
  rcases List.mem_append.1 hs with hs | hs
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hs
    exact length_relBytes _ _
  · simp only [hiSegs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact List.length_replicate
    · show outBytes.length = 32
      decide +kernel
    · show inBytes.length = 192
      decide +kernel
    · exact List.length_replicate
    · exact List.length_replicate
    · exact NativeRustc.length_wordBytes _
    · exact NativeRustc.length_wordBytes _
    · show (poolBlock r).length = 640
      cases r <;> decide +kernel
    · exact NativeRustc.length_wordBytes _
    · show (workersBytes r).length = 48
      cases r <;> decide +kernel
    · exact NativeRustc.length_wordBytes _
    · show threadBlock.length = 48
      decide +kernel
    · exact NativeRustc.length_wordBytes _
    · exact List.length_replicate
    · show tlsBlock.length = 160
      decide +kernel
    · show tlsBlock.length = 160
      decide +kernel
    · exact List.length_replicate
    · show workerTls.length = 160
      decide +kernel
    · show workerTls.length = 160
      decide +kernel
    · exact List.length_replicate

/-! ## The memory -/

/-- **The entry's memory**: the heap, then `segs r`'s regions. -/
def mem (r : Path) : DataMem := storeAll heap0 ((segs r).map segEnt)

/-- Every region holds its bytes. -/
theorem hold {r : Path} {s : Seg} (hs : s ∈ segs r) : HoldsAt (mem r) (BitVec.ofNat 64 s.1) s.2.2 := by
  have hlen : ∀ e ∈ (segs r).map segEnt, e.2.2.length = e.2.1 := fun e he ↦ by
    obtain ⟨s', hs', rfl⟩ := List.mem_map.1 he
    exact segs_len s' hs'
  have hlay : LayOk (((segs r).map segEnt).map fun e ↦ (e.1, e.2.1)) := by
    have h := layOk_of_chain lays_chain
    rw [← segs_lay r, List.map_map] at h
    rw [List.map_map]
    exact h
  exact holdsAt_storeAll _ heap0 hlen hlay (segEnt s) (List.mem_map_of_mem hs)

theorem hold_low {r : Path} {k : Nat} (s : Seg) (h : (lowSegs r)[k]? = some s) :
    HoldsAt (mem r) (BitVec.ofNat 64 s.1) s.2.2 :=
  hold (List.mem_append_left _ (List.mem_of_getElem? h))

theorem hold_hi {r : Path} {k : Nat} (s : Seg) (h : (hiSegs r)[k]? = some s) :
    HoldsAt (mem r) (BitVec.ofNat 64 s.1) s.2.2 :=
  hold (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_of_getElem? h))))

theorem hold_ro {r : Path} {j : Nat} (hj : j < roSecs.length) :
    HoldsAt (mem r) (BitVec.ofNat 64 (roAddr j)) roSecs[j].2 := by
  have h : ((roAddr j, roSecs[j].2.length, roSecs[j].2) : Seg) ∈ segs r :=
    List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨_, mem_zipIdx_getElem hj, rfl⟩))
  exact hold h

theorem hold_rel {r : Path} {j : Nat} (hj : j < proverRelro.length) :
    HoldsAt (mem r) (BitVec.ofNat 64 (relAddr j)) (relBytes (addrOf proverRelro[j].1) proverRelro[j].2) := by
  have h : ((relAddr j, (proverRelro[j].2.map RelroItem.size).sum,
      relBytes (addrOf proverRelro[j].1) proverRelro[j].2) : Seg) ∈ segs r :=
    List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_map.2 ⟨_, mem_zipIdx_getElem hj, rfl⟩)))
  exact hold h

theorem hold_dat {r : Path} {i : Nat} (hi : i < 17) :
    HoldsAt (mem r) (BitVec.ofNat 64 (datAddr i)) (staticBytes r (dat i)) := by
  interval_cases i
  · exact hold_low (k := 4) (datSeg r 0) rfl
  · exact hold_low (k := 0) (datSeg r 1) rfl
  · exact hold_low (k := 2) (datSeg r 2) rfl
  · exact hold_low (k := 14) (datSeg r 3) rfl
  · exact hold_low (k := 5) (datSeg r 4) rfl
  · exact hold_low (k := 1) (datSeg r 5) rfl
  · exact hold_low (k := 6) (datSeg r 6) rfl
  · exact hold_low (k := 7) (datSeg r 7) rfl
  · exact hold_low (k := 17) (datSeg r 8) rfl
  · exact hold_low (k := 8) (datSeg r 9) rfl
  · exact hold_low (k := 15) (datSeg r 10) rfl
  · exact hold_low (k := 9) (datSeg r 11) rfl
  · exact hold_low (k := 10) (datSeg r 12) rfl
  · exact hold_low (k := 11) (datSeg r 13) rfl
  · exact hold_low (k := 12) (datSeg r 14) rfl
  · exact hold_low (k := 13) (datSeg r 15) rfl
  · exact hold_low (k := 16) (datSeg r 16) rfl

theorem hold_got {r : Path} : HoldsAt (mem r) (BitVec.ofNat 64 0xA000) gotBytes :=
  hold_low (k := 3) (0xA000, 104, gotBytes) rfl
theorem hold_tls {r : Path} : HoldsAt (mem r) (BitVec.ofNat 64 0x2200000) (List.replicate 144 0) :=
  hold_hi (k := 0) (0x2200000, 144, List.replicate 144 0) rfl
theorem hold_out {r : Path} : HoldsAt (mem r) outJ outBytes := hold_hi (k := 1) (0x5000000, 32, outBytes) rfl
theorem hold_inp {r : Path} : HoldsAt (mem r) inpJ inBytes := hold_hi (k := 2) (0x5100000, 192, inBytes) rfl
theorem hold_ins {r : Path} : HoldsAt (mem r) insJ (List.replicate 96 0) :=
  hold_hi (k := 3) (0x5100100, 96, List.replicate 96 0) rfl
theorem hold_buf {r : Path} : HoldsAt (mem r) bufJ (List.replicate 8 0) :=
  hold_hi (k := 4) (0x5200000, 8, List.replicate 8 0) rfl
theorem hold_bump {r : Path} : HoldsAt (mem r) (BitVec.ofNat 64 0x10000000) (w (bump r)) :=
  hold_hi (k := 5) (0x10000000, 8, w (bump r)) rfl
theorem hold_poolHdr {r : Path} : HoldsAt (mem r) (BitVec.ofNat 64 0x10000078) (w 640) :=
  hold_hi (k := 6) (0x10000078, 8, w 640) rfl
theorem hold_pool {r : Path} : HoldsAt (mem r) poolJ (poolBlock r) :=
  hold_hi (k := 7) (0x10000080, 640, poolBlock r) rfl
theorem hold_wpHdr {r : Path} : HoldsAt (mem r) (BitVec.ofNat 64 0x10000318) (w (24 * workers r)) :=
  hold_hi (k := 8) (0x10000318, 8, w (24 * workers r)) rfl
theorem hold_wp {r : Path} : HoldsAt (mem r) wpJ (workersBytes r) :=
  hold_hi (k := 9) (0x10000320, 48, workersBytes r) rfl
theorem hold_thHdr {r : Path} : HoldsAt (mem r) (BitVec.ofNat 64 0x10000358) (w 48) :=
  hold_hi (k := 10) (0x10000358, 8, w 48) rfl
theorem hold_th {r : Path} : HoldsAt (mem r) thJ threadBlock := hold_hi (k := 11) (0x10000360, 48, threadBlock) rfl
theorem hold_lnHdr {r : Path} : HoldsAt (mem r) (BitVec.ofNat 64 0x100003B8) (w 128) :=
  hold_hi (k := 12) (0x100003B8, 8, w 128) rfl
theorem hold_ln {r : Path} : HoldsAt (mem r) lnJ (List.replicate 128 0) :=
  hold_hi (k := 13) (0x100003C0, 128, List.replicate 128 0) rfl
theorem hold_tbNeg {r : Path} : HoldsAt (mem r) (BitVec.ofNat 64 0x2FFFFF60) tlsBlock :=
  hold_hi (k := 14) (0x2FFFFF60, 160, tlsBlock) rfl
theorem hold_tb {r : Path} : HoldsAt (mem r) tb0 tlsBlock := hold_hi (k := 15) (0x30000000, 160, tlsBlock) rfl
theorem hold_stk1 {r : Path} : HoldsAt (mem r) stk1 (List.replicate 0xFFF60 0) :=
  hold_hi (k := 16) (0x30100000, 0xFFF60, List.replicate 0xFFF60 0) rfl
theorem hold_tb1Neg {r : Path} : HoldsAt (mem r) (BitVec.ofNat 64 0x301FFF60) workerTls :=
  hold_hi (k := 17) (0x301FFF60, 160, workerTls) rfl
theorem hold_tb1 {r : Path} : HoldsAt (mem r) tb1 workerTls := hold_hi (k := 18) (0x30200000, 160, workerTls) rfl
theorem hold_stk {r : Path} : HoldsAt (mem r) (BitVec.ofNat 64 0x40000000) (List.replicate 0x40000010 0) :=
  hold_hi (k := 19) (0x40000000, 0x40000010, List.replicate 0x40000010 0) rfl

/-- The heap is mapped. -/
theorem heap_mapped {r : Path} {p : BitVec 64} (h1 : 0x10000000 ≤ p.toNat) (h2 : p.toNat < 0x20000000) :
    ((mem r).get? p).isSome := by
  refine isSome_storeAll _ _ ?_
  have h : (p - BitVec.ofNat 64 0x10000000).toNat < 0x10000000 :=
    (inRange_lit_iff (a := 0x10000000) (n := 0x10000000) (by decide)).2 ⟨h1, h2⟩
  rw [heap0, get?_writeBytes _ _ _ _ _ (by decide), ite_eq_left h]
  rfl

/-- **The hole is unmapped**: every region ends by `2 ^ 62`. -/
theorem holeUnmapped {r : Path} : HoleUnmapped (mem r) := fun q hq ↦ by
  have hq1 : 2 ^ 62 ≤ q.toNat := hq.1
  have hout : ∀ e ∈ (segs r).map segEnt, ∀ i < e.2.2.length, e.1 + BitVec.ofNat 64 i ≠ q := by
    intro e he i hi heq
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 he
    have hi' : i < s.2.2.length := hi
    rw [segs_len s hs] at hi'
    have hb := ((chain_spec lays 0 lays_chain).1 (s.1, s.2.1) (by
      rw [← segs_lay r]
      exact List.mem_map.2 ⟨s, hs, rfl⟩)).2
    have hb' : s.1 + s.2.1 ≤ 2 ^ 62 := hb
    have heq' : BitVec.ofNat 64 (s.1 + i) = q := (BitVec.ofNat_add _ _).trans heq
    have e1 : q.toNat = s.1 + i := by
      rw [← heq']
      exact toNat_lit (by omega)
    omega
  have h : ¬ (q - BitVec.ofNat 64 0x10000000).toNat < 0x10000000 := fun h ↦ by
    have := (inRange_lit_iff (a := 0x10000000) (n := 0x10000000) (p := q) (by decide)).1 h
    omega
  rw [mem, get?_storeAll_out q _ _ hout, heap0, get?_writeBytes _ _ _ _ _ (by decide), ite_eq_right h,
    Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty]
  rfl

/-! ## The loaded binary's bytes -/

/-- **The loaded binary's bytes** are in the memory: every read-only table's bytes at its label, aligned, and every
relocated table's words. -/
theorem imageData (P : LabelPlan) {r : Path} {m : MachineData} (hm : m.dmem = mem r) : ImageData m := by
  unfold ImageData
  rw [hm]
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (rodata_mem t ht)
    have hj' := roSecs_length
    -- `'hj`: the search for the bound would unify it with `hj'` and unfold the tables.
    show HoldsAt (mem r) (addrOf (roSecs[j]'hj).1) (roSecs[j]'hj).2 ∧
      (addrOf (roSecs[j]'hj).1).toNat % tableAlign (roSecs[j]'hj).1 = 0
    rw [P.ro j hj, toNat_lit (n := roAddr j) (by unfold roAddr; omega)]
    refine ⟨hold_ro hj, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (tableAlign_dvd _) ⟨0x40000 + 0x100 * j, ?_⟩)⟩
    unfold roAddr
    omega
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    refine relroAt_of_holds ?_
    have h := hold_rel (r := r) hj
    rw [← P.rel j hj] at h
    exact h

/-- A static that no path changes is as the image holds it; on the fresh path every static is. -/
theorem fresh_of (P : LabelPlan) {r : Path} {l : Label}
    (hr : r = .fresh ∨ (l ≠ topologyLabel ∧ l ≠ poolLabel)) : ProverAsm.Statement.X64.Fresh (mem r) l := by
  intro t ht hl
  subst hl
  obtain ⟨i, hi, rfl⟩ := mem_dat ht
  have h := hold_dat (r := r) hi
  rw [staticBytes_init hr, ← P.dat i hi] at h
  exact relroAt_of_holds h

/-- A static of one run of bytes that no path changes holds them. -/
theorem hold_static (P : LabelPlan) {r : Path} {i : Nat} {l : Label} {bs : List UInt8} (hi : i < 17)
    (he : dat i = (l, [.bytes bs])) (hr : r = .fresh ∨ (l ≠ topologyLabel ∧ l ≠ poolLabel)) :
    HoldsAt (mem r) (addrOf l) bs := by
  have h := hold_dat (r := r) hi
  rw [← P.dat i hi, he, staticBytes_init (t := (l, [.bytes bs])) hr] at h
  simp only [relBytes, List.flatMap_cons, List.flatMap_nil, itemBytes, List.append_nil] at h
  exact h

/-- `TOPOLOGY` and `POOL` on the ready paths. -/
theorem hold_topoR (P : LabelPlan) {r : Path} (hr : r ≠ .fresh) :
    HoldsAt (mem r) (addrOf topologyLabel) (topoReady r) := by
  have h := hold_dat (r := r) (i := 1) (by decide)
  rw [← P.dat 1 (by decide), staticBytes_topo hr, dat1_eq] at h
  exact h

theorem hold_poolR (P : LabelPlan) {r : Path} (hr : r ≠ .fresh) : HoldsAt (mem r) (addrOf poolLabel) poolSet := by
  have h := hold_dat (r := r) (i := 5) (by decide)
  rw [← P.dat 5 (by decide), staticBytes_pool hr, dat5_eq] at h
  exact h

/-- Each runtime function's GOT slot holds its address. -/
theorem got_word (P : LabelPlan) {r : Path} {l : Label} (hl : l ∈ runtimeSyms) :
    ProverAsm.Runtime.WordAt (mem r) (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat := by
  have h := holdsAt_flatMap8 (f := fun l ↦ wordBytes (Kraken.label! l).toUInt64)
    (fun _ ↦ NativeRustc.length_wordBytes _) runtimeSyms _ (hold_got (r := r)) l hl
  rw [← BitVec.ofNat_add, ← P.got l hl] at h
  exact ProverAsm.Witness.TranscriptTier.wordAt8 h

end

end ProverAsm.Witness.EntryImg

end
