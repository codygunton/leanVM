module

public import ProverX64V3Clmul.Hints.Words
public import ProverAsm.Model.Hints.Sizes
public import ProverAsm.Witness.TranscriptTier
public import ProverAsm.Heavy

/-!
# The `cpu::hints` contracts' preconditions can hold

Checks of `formal-statements`' section 3 on `Hints/Contract.lean`, on one concrete memory `dm b`
(`segs`: a stack, the GOT, the lookups' 16 bytes, `FROBENIUS`, the vtable's word, `TABLE`, a
`GPow::new(0)` in its blocks, the closure's data and slot, and the baby table's blocks) under the
labels `labels`, with the runtime whose invariant always holds (`trivialRuntime`), which owns
nothing and has the two tables' blocks live (`σ1`). `TABLE` holds the `Once` word `3` (`dm false`)
or the baby table, the giant step and the word `0` (`dm true`). For every stack `S` up to `0x8000`:

- `table_pre_none`, `table_pre_some`: `GPow::find`'s and `GPow::log_miss`'s precondition
  (`TablePre`), the table not built and built;
- `dlog_pre`, `insert_pre`, `gpow_new_pre`, `table_closure_pre`, `table_init_pre`: those of
  `bounded_dlog`, `Index::insert`, `GPow::new`, the `OnceLock` closure and `OnceLock::initialize`.

`LibcWitness.rtPre_inhabited`'s state does not serve: under the witness host's labels every label
of this module is at one address, so the lookups are not apart from `TABLE` (`ConstsOffTable`), and
its runtime would need the blocks allocated in its heap. The contracts themselves (`Spec`) need a
host whose code meets them: the pinned build's machine proofs.
-/

@[expose] public section

namespace ProverX64V3Clmul.Hints.Witness

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Model.Hints
open LeanVM.Parameters LeanVM.Protocol.KeccakHash ProverX64V3Clmul.Hints
open ProverAsm.Witness.TranscriptTier (segsOk storeAll holdsAt_storeAll wordAt8 wordAt_of_holdsAt
  mapped_of gotSlotLabels gotSegs)
open XmssAsm.Witness (HoldsAt)
open ProverAsm.Runtime.Witness (trivialRuntime)
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt toNat_sub_of_le)

/-! ## Byte lists -/

/-- `n` bytes: the list's, then zeros. -/
def padTo (n : Nat) (bs : List UInt8) : List UInt8 := (List.range n).map fun j ↦ bs.getD j 0

theorem length_padTo (n : Nat) (bs : List UInt8) : (padTo n bs).length = n := by simp [padTo]

theorem addr_add (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

namespace Held

variable {d : DataMem} {a : BitVec 64}

theorem of_padTo {n : Nat} {bs : List UInt8} (h : HoldsAt d a (padTo n bs)) (hn : bs.length ≤ n) :
    HoldsAt d a bs := fun i hi ↦ by
  rw [h i (by rw [length_padTo]; omega)]
  simp [padTo, hi]

theorem left {xs ys : List UInt8} (h : HoldsAt d a (xs ++ ys)) : HoldsAt d a xs := fun i hi ↦ by
  rw [h i (by simp only [List.length_append]; omega), List.getElem_append_left hi]

theorem right {xs ys : List UInt8} (h : HoldsAt d a (xs ++ ys)) :
    HoldsAt d (a + BitVec.ofNat 64 xs.length) ys := fun i hi ↦ by
  rw [addr_add, h (xs.length + i) (by simp only [List.length_append]; omega)]
  simp

/-- The bytes after the first `n`, which are `xs`. -/
theorem drop {xs ys : List UInt8} {n : Nat} (h : HoldsAt d a (xs ++ ys)) (hn : xs.length = n) :
    HoldsAt d (a + BitVec.ofNat 64 n) ys := hn ▸ right h

theorem length_flatMap {α : Type} {f : α → List UInt8} {k : Nat} (hf : ∀ x, (f x).length = k) :
    ∀ xs : List α, (xs.flatMap f).length = k * xs.length
  | [] => by simp
  | x :: xs => by
    rw [List.flatMap_cons, List.length_append, hf x, length_flatMap hf xs, List.length_cons,
      Nat.mul_succ, Nat.add_comm]

/-- **The `i`-th chunk** of a list of chunks of `k` bytes. -/
theorem chunk {α : Type} {f : α → List UInt8} {k : Nat} (hf : ∀ x, (f x).length = k) :
    ∀ {xs : List α} {a : BitVec 64}, HoldsAt d a (xs.flatMap f) → ∀ i (hi : i < xs.length),
      HoldsAt d (a + BitVec.ofNat 64 (k * i)) (f xs[i])
  | [], _, _, i, hi => absurd hi (by simp)
  | x :: xs, a, h, i, hi => by
    rw [List.flatMap_cons] at h
    cases i with
    | zero => simpa using left h
    | succ i =>
      have := chunk hf (right h) i (by simp only [List.length_cons] at hi; omega)
      rw [hf x, addr_add, show k + k * i = k * (i + 1) by rw [Nat.mul_succ, Nat.add_comm]] at this
      simpa using this

end Held

/-! ## Words -/

/-- A value's 8 bytes. -/
def w8 (v : Nat) : List UInt8 := wordBytes (UInt64.ofNat v)

theorem length_w8 (v : Nat) : (w8 v).length = 8 := NativeRustc.length_wordBytes _

theorem wordAt_w8 {d : DataMem} {a : BitVec 64} {v : Nat} (hv : v < 2 ^ 64)
    (h : HoldsAt d a (w8 v)) : WordAt d a 8 v := by
  have e : (UInt64.ofNat v).toNat = v := by simp; omega
  have := wordAt8 h
  rwa [e] at this

theorem wordAt_w8_4 {d : DataMem} {a : BitVec 64} {v : Nat} (hv : v < 2 ^ 32)
    (h : HoldsAt d a (w8 v)) : WordAt d a 4 v := by
  have e : (UInt64.ofNat v).toNat % 256 ^ 4 = v := by
    have : (UInt64.ofNat v).toNat = v := by simp; omega
    rw [this]; exact Nat.mod_eq_of_lt (by simpa using hv)
  have := wordAt_of_holdsAt h (n := 4) (by decide)
  rwa [e] at this

/-- A `Vec`'s header: capacity, pointer, length. -/
def vecBytes (cap ptr : BitVec 64) (len : Nat) : List UInt8 :=
  w8 cap.toNat ++ (w8 ptr.toNat ++ w8 len)

theorem length_vecBytes (cap ptr : BitVec 64) (len : Nat) : (vecBytes cap ptr len).length = 24 := by
  simp [vecBytes, length_w8]

theorem vecHdrAt_of {d : DataMem} {a cap ptr : BitVec 64} {len : Nat} (hl : len ≤ cap.toNat)
    (h : HoldsAt d a (vecBytes cap ptr len)) : VecHdrAt d a ⟨cap, ptr⟩ len := by
  have h1 := Held.drop h (length_w8 _)
  have h2 := Held.drop h1 (length_w8 _)
  rw [addr_add] at h2
  exact ⟨wordAt_w8 cap.isLt (Held.left h), wordAt_w8 ptr.isLt (Held.left h1),
    wordAt_w8 (by have := cap.isLt; omega) h2, hl⟩

/-- An `Index`'s header in the blocks `h`. -/
def indexBytes' (h : IndexHdr) (t : Index) : List UInt8 :=
  vecBytes (BitVec.ofNat 64 t.slots.size) h.slots t.slots.size ++
    (vecBytes (BitVec.ofNat 64 t.slots.size) h.tags t.slots.size ++ w8 t.len)

theorem length_indexBytes' (h : IndexHdr) (t : Index) : (indexBytes' h t).length = 56 := by
  simp [indexBytes', length_vecBytes, length_w8]

/-- A slot: the key's word, the exponent's. -/
def slotBytes (e : K × Nat) : List UInt8 := wordBytes e.1.lane ++ w8 e.2

theorem length_slotBytes (e : K × Nat) : (slotBytes e).length = 16 := by
  simp [slotBytes, NativeRustc.length_wordBytes, length_w8]

/-- An `Index`'s slots. -/
def slotsBytes (t : Index) : List UInt8 := t.slots.toList.flatMap slotBytes

/-- An element's word. -/
def kBytes (x : K) : List UInt8 := wordBytes x.lane

theorem length_kBytes (x : K) : (kBytes x).length = 8 := NativeRustc.length_wordBytes _

/-- A `GPow`'s strides. -/
def stridesBytes (t : GPow) : List UInt8 := t.strides.toList.flatMap kBytes

/-- **A `GPow`'s 648 bytes** in the blocks `h`. -/
def gpowObj (h : GPowHdr) (t : GPow) : List UInt8 :=
  vecBytes h.cap h.strides t.strides.size ++ (indexBytes' h.index t.index ++
    (indexBytes' h.coarse t.coarse ++ t.first.toList.flatMap kBytes))

/-- An `Index` in its blocks: the slots and the tags. -/
def IndexHeld (d : DataMem) (h : IndexHdr) (t : Index) : Prop :=
  HoldsAt d h.slots (slotsBytes t) ∧ HoldsAt d h.tags t.tags.toList

/-- **An `Index` from its bytes.** -/
theorem indexAt_of {d : DataMem} {a : BitVec 64} {h : IndexHdr} {t : Index} (hwf : t.WF)
    (hn : t.slots.size < 2 ^ 64) (hlen : t.len < 2 ^ 64)
    (hexp : ∀ e ∈ t.slots.toList, e.2 < maxIndex)
    (ho : HoldsAt d a (indexBytes' h t)) (hb : IndexHeld d h t) : IndexAt d a h t := by
  have hcap : (BitVec.ofNat 64 t.slots.size).toNat = t.slots.size := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have h2 := Held.drop ho (length_vecBytes _ _ _)
  have h3 := Held.drop h2 (length_vecBytes _ _ _)
  rw [addr_add] at h3
  refine ⟨vecHdrAt_of hcap.ge (Held.left ho), vecHdrAt_of hcap.ge (Held.left h2),
    wordAt_w8 hlen h3, fun i hi ↦ ?_, hwf.tags, hb.2⟩
  have hs := Held.chunk length_slotBytes hb.1 i (by simpa using hi)
  simp only [Array.getElem_toList] at hs
  have he : t.slots[i].2 < 2 ^ 32 := by
    have := hexp t.slots[i] (by simp)
    rw [maxIndex] at this; omega
  exact ⟨wordAt8 (Held.left hs), wordAt_w8_4 he (Held.drop hs (NativeRustc.length_wordBytes _))⟩

/-- **A `GPow` from its bytes**, its strides' capacity their count. -/
theorem gpowAt_of {d : DataMem} {a : BitVec 64} {h : GPowHdr} {t : GPow} (hinv : t.Inv)
    (hcap : h.cap.toNat = t.strides.size) (hsz : t.index.slots.size < 2 ^ 32)
    (hcsz : t.coarse.slots.size < 2 ^ 32)
    (hexp : ∀ e ∈ t.index.slots.toList, e.2 < maxIndex)
    (hcexp : ∀ e ∈ t.coarse.slots.toList, e.2 < maxIndex)
    (ho : HoldsAt d a (gpowObj h t)) (hs : HoldsAt d h.strides (stridesBytes t))
    (hi : IndexHeld d h.index t.index) (hc : IndexHeld d h.coarse t.coarse) : GPowAt d a h t := by
  have hlen : ∀ u : Index, u.WF → u.slots.size < 2 ^ 32 → u.len < 2 ^ 64 := fun u hu hs ↦ by
    have := hu.load; omega
  have o2 := Held.drop ho (length_vecBytes _ _ _)
  have o3 := Held.drop o2 (length_indexBytes' _ _)
  have o4 := Held.drop o3 (length_indexBytes' _ _)
  rw [addr_add] at o3 o4
  rw [addr_add] at o4
  refine ⟨vecHdrAt_of hcap.ge (Held.left ho), fun h0 ↦ ?_, fun j hj ↦ ?_,
    indexAt_of hinv.index_wf (by omega) (hlen _ hinv.index_wf hsz) hexp (Held.left o2) hi,
    indexAt_of hinv.coarse_wf (by omega) (hlen _ hinv.coarse_wf hcsz) hcexp (Held.left o3) hc,
    hinv.first_size, fun i hi ↦ ?_⟩
  · have := hinv.strides_pos
    rw [h0] at hcap; simp at hcap; omega
  · have := Held.chunk length_kBytes hs j (by simpa using hj)
    simp only [Array.getElem_toList] at this
    exact wordAt8 this
  · have := Held.chunk length_kBytes o4 i (by simpa using hi)
    simp only [Array.getElem_toList, addr_add] at this
    exact wordAt8 this

theorem length_gpowObj (h : GPowHdr) (t : GPow) (hf : t.first.size = 64) :
    (gpowObj h t).length = 648 := by
  simp [gpowObj, length_vecBytes, length_indexBytes', Held.length_flatMap length_kBytes, hf]

theorem length_slotsBytes (t : Index) : (slotsBytes t).length = 16 * t.slots.size := by
  simp [slotsBytes, Held.length_flatMap length_slotBytes]

theorem length_stridesBytes (t : GPow) : (stridesBytes t).length = 8 * t.strides.size := by
  simp [stridesBytes, Held.length_flatMap length_kBytes]

/-! ## `FROBENIUS` -/

/-- A word's bytes, as `KeccakF.WordAt` reads them. -/
def fWord (w : UInt64) : List UInt8 := (List.range 8).map (Sym.byteOf w.toBitVec)

/-- `FROBENIUS`' three tables. -/
def frobBytes : List UInt8 :=
  (List.range 3).flatMap fun j ↦
    (ProverX64V3Clmul.Field.Frobenius.tableVec
      (ProverAsm.FieldE.frobeniusTable (Field.Inv.sqCount j))).toList.flatMap fWord

theorem length_frob : frobBytes.length = 6144 := by
  have hw : ∀ w, (fWord w).length = 8 := fun w ↦ by simp [fWord]
  have ht : ∀ j, ((ProverX64V3Clmul.Field.Frobenius.tableVec
      (ProverAsm.FieldE.frobeniusTable (Field.Inv.sqCount j))).toList.flatMap fWord).length = 2048 := fun j ↦ by
    rw [Held.length_flatMap hw]; simp
  rw [frobBytes, Held.length_flatMap ht]; simp

theorem frobeniusAt_of {d : DataMem} {a : BitVec 64} (h : HoldsAt d a frobBytes) :
    Field.Inv.FrobeniusAt d a := by
  have hw : ∀ w, (fWord w).length = 8 := fun w ↦ by simp [fWord]
  have ht : ∀ j, ((ProverX64V3Clmul.Field.Frobenius.tableVec
      (ProverAsm.FieldE.frobeniusTable (Field.Inv.sqCount j))).toList.flatMap fWord).length = 2048 := fun j ↦ by
    rw [Held.length_flatMap hw]; simp
  intro j hj i hi
  have h1 := Held.chunk ht h j (by simpa using hj)
  simp only [List.getElem_range] at h1
  have h2 := Held.chunk hw h1 i (by simpa using hi)
  simp only [Vector.getElem_toList] at h2
  exact h2

/-! ## The labels and the memory -/

/-- The labels: the runtime's GOT slots the 12 words from `0x1800` (`gotSegs`, each holding
`0x1800`), the lookups at `0x1000`, `FROBENIUS` at `0x2000`, the vtable at `0x4000`, `TABLE` at
`0x5000`, and every other label at `0x1800`: the runtime's functions and the closure among them. -/
def labelAddr (l : Label) : Int64 :=
  if l ∈ gotSlotLabels then Int64.ofNat (0x1800 + 8 * gotSlotLabels.idxOf l)
  else if l ∈ lookupLabels then 0x1000 else if l = Field.Inv.frobLabel then 0x2000
  else if l = vtableLabel then 0x4000 else if l = tableLabel then 0x5000 else 0x1800

@[reducible] def labels : Kraken.Labels := ⟨fun l ↦ some (labelAddr l)⟩

attribute [local instance] labels

theorem label_eq (l : Label) : Kraken.label! l = labelAddr l :=
  Kraken.Labels.label!_of_label? (a := labelAddr l) rfl

set_option maxRecDepth 100000 in
theorem addrs : (∀ l ∈ lookupLabels, labelAddr l = 0x1000) ∧
    labelAddr Field.Inv.frobLabel = 0x2000 ∧ labelAddr vtableLabel = 0x4000 ∧
    labelAddr tableLabel = 0x5000 ∧ labelAddr tableClosureLabel = 0x1800 := by
  decide

theorem lookup_addr {l : Label} (hl : l ∈ lookupLabels) : addrOf l = 0x1000#64 := by
  rw [addrOf, label_eq, addrs.1 l hl]; rfl
theorem frob_addr : addrOf Field.Inv.frobLabel = 0x2000#64 := by
  rw [addrOf, label_eq, addrs.2.1]; rfl
theorem vtable_addr : addrOf vtableLabel = 0x4000#64 := by
  rw [addrOf, label_eq, addrs.2.2.1]; rfl
theorem table_addr : addrOf tableLabel = 0x5000#64 := by
  rw [addrOf, label_eq, addrs.2.2.2.1]; rfl
theorem closure_label : (Kraken.label! tableClosureLabel).toBitVec.toNat = 0x1800 := by
  rw [label_eq, addrs.2.2.2.2]; rfl

set_option maxRecDepth 100000 in
/-- Every runtime function is at `0x1800`, its GOT slot the word of `gotSegs` at its index. -/
theorem got_labels : ∀ l ∈ runtimeSyms,
    (labelAddr (gotLabel l)).toBitVec = BitVec.ofNat 64 (0x1800 + 8 * runtimeSyms.idxOf l) ∧
      runtimeSyms.idxOf l < 12 ∧ labelAddr l = 0x1800 ∧
      (BitVec.ofNat 64 (0x1800 + 8 * runtimeSyms.idxOf l), wordBytes 0x1800) ∈ gotSegs := by
  decide

theorem gotAddr_eq {l : Label} (hl : l ∈ runtimeSyms) :
    gotAddr l = BitVec.ofNat 64 (0x1800 + 8 * runtimeSyms.idxOf l) := by
  rw [gotAddr, label_eq]
  exact (got_labels l hl).1

/-- RSP at entry, and the stack below it. -/
abbrev rsp0 : Nat := 0x70000008
abbrev stackBytes : Nat := 0x10000

/-- The table `GPow::new(0)` and its blocks. -/
def small : GPow := GPow.new 0
def smallHdr : GPowHdr :=
  ⟨BitVec.ofNat 64 small.strides.size, 0x7000#64, ⟨0x7100#64, 0x7200#64⟩, ⟨0x7300#64, 0x7500#64⟩⟩

/-- The baby table's blocks. -/
def babyHdr : GPowHdr :=
  ⟨BitVec.ofNat 64 babyTable.strides.size, 0x100000#64, ⟨0x200000#64, 0xC00000#64⟩,
    ⟨0xD00000#64, 0xD30000#64⟩⟩

/-- `TABLE` not built: the `Once` word `3`. -/
def tableNone : List UInt8 := List.replicate 656 0 ++ w8 3

/-- `TABLE` built: the baby table, the giant step, the `Once` word `0`. -/
def tableSome : List UInt8 := gpowObj babyHdr babyTable ++ (kBytes giantStep ++ w8 0)

/-- `TABLE`'s 664 bytes. -/
def tableBytes' (built : Bool) : List UInt8 := padTo 664 (if built then tableSome else tableNone)

/-- The memory's segments. -/
def segs (built : Bool) : List (BitVec 64 × List UInt8) :=
  [ (BitVec.ofNat 64 (rsp0 - stackBytes), List.replicate stackBytes 0),
    (BitVec.ofNat 64 rsp0, wordBytes 0x12345678),
    (0x1000#64, Field.Inv.spillBytes),
    (0x2000#64, padTo 6144 frobBytes),
    (0x4020#64, wordBytes 0x1800),
    (0x5000#64, tableBytes' built),
    (0x6000#64, padTo 648 (gpowObj smallHdr small)),
    (0x7000#64, padTo 0x100 (stridesBytes small)),
    (0x7100#64, padTo 0x100 (slotsBytes small.index)),
    (0x7200#64, padTo 0x10 small.index.tags.toList),
    (0x7300#64, padTo 0x200 (slotsBytes small.coarse)),
    (0x7500#64, padTo 0x20 small.coarse.tags.toList),
    (0x8000#64, wordBytes 0x8008),
    (0x8008#64, wordBytes 0x5000),
    (0x100000#64, padTo 0x4000 (stridesBytes babyTable)),
    (0x200000#64, padTo 0x800100 (slotsBytes babyTable.index)),
    (0xC00000#64, padTo 0x80010 babyTable.index.tags.toList),
    (0xD00000#64, padTo 0x20100 (slotsBytes babyTable.coarse)),
    (0xD30000#64, padTo 0x2010 babyTable.coarse.tags.toList) ] ++ gotSegs

/-- The memory. Irreducible: no check unfolds its megabytes. -/
@[irreducible] def dm (built : Bool) : DataMem := storeAll ∅ (segs built)

/-- The segments' places: the stack with the return address, then each segment's. -/
def places : List (Nat × Nat) :=
  [ (rsp0 - stackBytes, stackBytes + 8), (0x1000, 16), (0x2000, 6144), (0x4020, 8),
    (0x5000, 664), (0x6000, 648), (0x7000, 0x100), (0x7100, 0x100), (0x7200, 0x10),
    (0x7300, 0x200), (0x7500, 0x20), (0x8000, 8), (0x8008, 8), (0x100000, 0x4000),
    (0x200000, 0x800100), (0xC00000, 0x80010), (0xD00000, 0x20100), (0xD30000, 0x2010),
    (0x1800, 96) ]

set_option maxRecDepth 100000 in
theorem segs_lengths (b : Bool) : (segs b).map (fun s ↦ (s.1.toNat, s.2.length)) =
    [ (rsp0 - stackBytes, stackBytes), (rsp0, 8), (0x1000, 16), (0x2000, 6144), (0x4020, 8),
      (0x5000, 664), (0x6000, 648), (0x7000, 0x100), (0x7100, 0x100), (0x7200, 0x10),
      (0x7300, 0x200), (0x7500, 0x20), (0x8000, 8), (0x8008, 8), (0x100000, 0x4000),
      (0x200000, 0x800100), (0xC00000, 0x80010), (0xD00000, 0x20100), (0xD30000, 0x2010),
      (0x1800, 8), (0x1808, 8), (0x1810, 8), (0x1818, 8), (0x1820, 8), (0x1828, 8),
      (0x1830, 8), (0x1838, 8), (0x1840, 8), (0x1848, 8), (0x1850, 8), (0x1858, 8) ] := by
  simp only [segs, gotSegs, tableBytes', List.cons_append, List.nil_append, List.map_cons,
    List.map_nil, NativeRustc.length_wordBytes, length_padTo, List.length_replicate,
    BitVec.toNat_ofNat]
  simp only [Field.Inv.spillBytes, List.length_cons, List.length_nil]
  decide

set_option maxRecDepth 100000 in
theorem segs_ok (b : Bool) : segsOk ((segs b).map fun s ↦ (s.1.toNat, s.2.length)) = true := by
  rw [segs_lengths]; decide

/-- Segment `k` of `segs b` is in `dm b`. -/
theorem seg {b : Bool} (k : Nat) {a : BitVec 64} {bs : List UInt8}
    (h : (segs b)[k]? = some (a, bs)) : HoldsAt (dm b) a bs := by
  unfold dm
  exact holdsAt_storeAll ∅ (segs b) (segs_ok b) _ (List.mem_of_getElem? h)

/-- Every segment is in `dm b`. -/
theorem holds_mem {b : Bool} {a : BitVec 64} {bs : List UInt8} (h : (a, bs) ∈ segs b) :
    HoldsAt (dm b) a bs := by
  unfold dm
  exact holdsAt_storeAll ∅ (segs b) (segs_ok b) _ h

/-- A segment's first `n` bytes are mapped, `n` at most its padded length. -/
theorem mapped_pad {d : DataMem} {a : BitVec 64} {k n : Nat} {bs : List UInt8}
    (h : HoldsAt d a (padTo k bs)) (hn : n ≤ k) : Mapped d a n :=
  mapped_of h (by rw [length_padTo]; exact hn)

/-- `n` bytes from offset `o` of a segment are mapped. -/
theorem mapped_sub {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : HoldsAt d a bs) {o n : Nat}
    (hn : o + n ≤ bs.length) : Mapped d (a + BitVec.ofNat 64 o) n := fun i hi ↦ by
  rw [addr_add, h (o + i) (by omega)]; rfl

/-! ## Places -/

theorem segsOk_apart : ∀ (l : List (Nat × Nat)), segsOk l = true → ∀ s ∈ l, ∀ t ∈ l, s ≠ t →
    s.1 + s.2 ≤ t.1 ∨ t.1 + t.2 ≤ s.1
  | [], _, s, hs, _, _, _ => nomatch hs
  | r :: rest, h, s, hs, t, ht, hst => by
    simp only [segsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨-, hall⟩, hrest⟩ := h
    rcases List.mem_cons.mp hs with h1 | h1 <;> rcases List.mem_cons.mp ht with h2 | h2
    · exact absurd (h1.trans h2.symm) hst
    · subst h1; exact hall t h2
    · subst h2; exact (hall s h1).symm
    · exact segsOk_apart rest hrest s h1 t h2 hst

theorem places_ok : segsOk places = true := by decide

/-- The stack's place. -/
abbrev stackPl : Nat × Nat := (rsp0 - stackBytes, stackBytes + 8)

/-- The region `r` lies in the place `s`. -/
abbrev Rel (r : Region) (s : Nat × Nat) : Prop := s.1 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ s.1 + s.2

/-- `r` lies in one of the places `ps`. -/
def InPlace (ps : List (Nat × Nat)) (r : Region) : Prop := ∃ s ∈ ps, Rel r s

/-- **Two regions in two places** are apart. -/
theorem apart_in {r r' : Region} {s t : Nat × Nat} (hs : s ∈ places) (ht : t ∈ places)
    (hst : s ≠ t) (h : Rel r s) (h' : Rel r' t) : Apart r.1 r.2 r'.1 r'.2 := by
  have := segsOk_apart _ places_ok s hs t ht hst
  unfold Apart; omega

theorem apart_of_in {ps qs : List (Nat × Nat)} (hps : ∀ s ∈ ps, s ∈ places)
    (hqs : ∀ s ∈ qs, s ∈ places) (hd : ∀ s ∈ ps, ∀ t ∈ qs, s ≠ t) {r r' : Region}
    (h : InPlace ps r) (h' : InPlace qs r') : Apart r.1 r.2 r'.1 r'.2 := by
  obtain ⟨s, hs, h1⟩ := h
  obtain ⟨t, ht, h2⟩ := h'
  exact apart_in (hps s hs) (hqs t ht) (hd s hs t ht) h1 h2

theorem places_bound : ∀ s ∈ places, s.1 + s.2 ≤ 0x80000000 := by decide

/-- A region in a place does not wrap. -/
theorem noWrap_in {r : Region} {s : Nat × Nat} (hs : s ∈ places) (h : Rel r s) : NoWrap r.1 r.2 := by
  have := places_bound s hs
  unfold NoWrap; omega

theorem f2_mem {rs : List Region} {ps : List (Nat × Nat)} (h : List.Forall₂ Rel rs ps) {r : Region}
    (hr : r ∈ rs) : InPlace ps r := by
  induction h with
  | nil => exact absurd hr (by simp)
  | cons h0 _ ih =>
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨_, List.mem_cons_self, h0⟩
    · obtain ⟨s, hs, h1⟩ := ih hr
      exact ⟨s, List.mem_cons_of_mem _ hs, h1⟩

theorem f2_append {rs rs' : List Region} {ps ps' : List (Nat × Nat)} (h : List.Forall₂ Rel rs ps)
    (h' : List.Forall₂ Rel rs' ps') : List.Forall₂ Rel (rs ++ rs') (ps ++ ps') := by
  induction h with
  | nil => exact h'
  | cons h0 _ ih => exact .cons h0 ih

/-- **Regions in distinct places** are disjoint. -/
theorem disjoint_in {rs : List Region} {ps : List (Nat × Nat)} (h : List.Forall₂ Rel rs ps)
    (hp : ∀ s ∈ ps, s ∈ places) (hnd : ps.Nodup) : ProverAsm.Statement.TranscriptTier.Disjoint rs := by
  induction h with
  | nil => exact And.intro (fun _ h ↦ nomatch h) List.Pairwise.nil
  | @cons r s rs ps h0 hrest ih =>
    obtain ⟨hs, hps⟩ := List.nodup_cons.mp hnd
    obtain ⟨hw, hpw⟩ := ih (fun t ht ↦ hp t (List.mem_cons_of_mem _ ht)) hps
    refine And.intro (fun x hx ↦ ?_) (List.Pairwise.cons (fun x hx ↦ ?_) hpw)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact noWrap_in (hp s List.mem_cons_self) h0
      · exact hw x hx
    · obtain ⟨t, ht, h1⟩ := f2_mem hrest hx
      exact apart_in (hp s List.mem_cons_self) (hp t (List.mem_cons_of_mem _ ht))
        (fun e ↦ hs (e ▸ ht)) h0 h1

/-- A region in a place other than the GOT's holds no GOT slot's byte. -/
theorem got_place {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    0x1800 ≤ (gotAddr l + BitVec.ofNat 64 i).toNat ∧
      (gotAddr l + BitVec.ofNat 64 i).toNat < 0x1860 := by
  have := (got_labels l hl).2.1
  rw [gotAddr_eq hl, toNat_add_of_lt (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem gotApart_of_in {ps : List (Nat × Nat)} (hps : ∀ s ∈ ps, s ∈ places)
    (hd : ∀ s ∈ ps, s ≠ (0x1800, 96)) {r : Region} (h : InPlace ps r) : GotApart r.1 r.2 :=
  fun l hl i hi hin ↦ by
    obtain ⟨s, hs, h1, h2⟩ := h
    obtain ⟨g1, g2⟩ := got_place hl hi
    have hap := segsOk_apart _ places_ok s (hps s hs) _ (by decide) (hd s hs)
    have hb := places_bound s (hps s hs)
    dsimp only at hap
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hin
    omega

/-! ## The tables -/

theorem small_spec : small.Inv ∧ (∀ y k, ¬ small.index.Mem y k) ∧ small.strides.size ≤ 1 ∧
    small.index.slots.size = 16 ∧ small.coarse.slots.size ≤ 20 ∧
    (∀ e ∈ small.index.slots.toList, e.2 < maxIndex) ∧
    ∀ e ∈ small.coarse.slots.toList, e.2 < maxIndex := by
  have hup : (0 : Nat) < maxIndex := by rw [maxIndex]; decide
  obtain ⟨h1, -, h3⟩ := GPow.Inv.new hup
  obtain ⟨s1, s2, s3, s4, s5⟩ := GPow.new_sizes hup
  exact ⟨h1, h3, s1, s2, s3, s4, s5⟩

theorem baby_inv : babyTable.Inv := by
  rw [babyTable_def]; exact (GPow.dense_spec (by rw [maxIndex]; decide)).1

theorem small_cap : smallHdr.cap.toNat = small.strides.size := by
  show (BitVec.ofNat 64 small.strides.size).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := small_spec.2.2.1; omega)]

theorem baby_cap : babyHdr.cap.toNat = babyTable.strides.size := by
  show (BitVec.ofNat 64 babyTable.strides.size).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := babyTable_sizes.1; omega)]

theorem small_addrs : smallHdr.strides.toNat = 0x7000 ∧ smallHdr.index.slots.toNat = 0x7100 ∧
    smallHdr.index.tags.toNat = 0x7200 ∧ smallHdr.coarse.slots.toNat = 0x7300 ∧
    smallHdr.coarse.tags.toNat = 0x7500 := by decide

theorem baby_addrs : babyHdr.strides.toNat = 0x100000 ∧ babyHdr.index.slots.toNat = 0x200000 ∧
    babyHdr.index.tags.toNat = 0xC00000 ∧ babyHdr.coarse.slots.toNat = 0xD00000 ∧
    babyHdr.coarse.tags.toNat = 0xD30000 := by decide

/-- The small table's blocks' places. -/
abbrev smallPl : List (Nat × Nat) :=
  [(0x7000, 0x100), (0x7100, 0x100), (0x7200, 0x10), (0x7300, 0x200), (0x7500, 0x20)]

/-- The baby table's blocks' places. -/
abbrev babyPl : List (Nat × Nat) :=
  [(0x100000, 0x4000), (0x200000, 0x800100), (0xC00000, 0x80010), (0xD00000, 0x20100),
    (0xD30000, 0x2010)]

theorem small_f2 : List.Forall₂ Rel (smallHdr.blocks small) smallPl := by
  obtain ⟨-, -, h3, h4, h5, -, -⟩ := small_spec
  obtain ⟨a1, a2, a3, a4, a5⟩ := small_addrs
  have hc := small_cap
  simp only [GPowHdr.blocks, IndexHdr.blocks, List.cons_append, List.nil_append]
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))) <;> simp only [Rel] <;> omega

theorem baby_f2 : List.Forall₂ Rel (babyHdr.blocks babyTable) babyPl := by
  obtain ⟨h1, h2, h3, -, -⟩ := babyTable_sizes
  obtain ⟨a1, a2, a3, a4, a5⟩ := baby_addrs
  have hc := baby_cap
  simp only [GPowHdr.blocks, IndexHdr.blocks, List.cons_append, List.nil_append]
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))) <;> simp only [Rel] <;> omega

theorem small_index_f2 :
    List.Forall₂ Rel (smallHdr.index.blocks small.index.slots.size) [(0x7100, 0x100), (0x7200, 0x10)] := by
  obtain ⟨-, -, -, h4, -, -, -⟩ := small_spec
  obtain ⟨-, a2, a3, -, -⟩ := small_addrs
  simp only [IndexHdr.blocks]
  refine .cons ?_ (.cons ?_ .nil) <;> simp only [Rel] <;> omega

/-- A table in its segments. -/
theorem gpowAt_segs {d : DataMem} {a : BitVec 64} {h : GPowHdr} {t : GPow} (hinv : t.Inv)
    (hcap : h.cap.toNat = t.strides.size) (hsz : t.index.slots.size < 2 ^ 32)
    (hcsz : t.coarse.slots.size < 2 ^ 32) (hexp : ∀ e ∈ t.index.slots.toList, e.2 < maxIndex)
    (hcexp : ∀ e ∈ t.coarse.slots.toList, e.2 < maxIndex) {n1 n2 n3 n4 n5 : Nat}
    (ho : HoldsAt d a (gpowObj h t))
    (hs : HoldsAt d h.strides (padTo n1 (stridesBytes t))) (hs' : 8 * t.strides.size ≤ n1)
    (hi : HoldsAt d h.index.slots (padTo n2 (slotsBytes t.index)))
    (hi' : 16 * t.index.slots.size ≤ n2)
    (ht : HoldsAt d h.index.tags (padTo n3 t.index.tags.toList)) (ht' : t.index.slots.size ≤ n3)
    (hc : HoldsAt d h.coarse.slots (padTo n4 (slotsBytes t.coarse)))
    (hc' : 16 * t.coarse.slots.size ≤ n4)
    (hct : HoldsAt d h.coarse.tags (padTo n5 t.coarse.tags.toList))
    (hct' : t.coarse.slots.size ≤ n5) : GPowAt d a h t :=
  gpowAt_of hinv hcap hsz hcsz hexp hcexp ho
    (Held.of_padTo hs (by rw [length_stridesBytes]; exact hs'))
    ⟨Held.of_padTo hi (by rw [length_slotsBytes]; exact hi'),
      Held.of_padTo ht (by rw [Array.length_toList, hinv.index_wf.tags]; exact ht')⟩
    ⟨Held.of_padTo hc (by rw [length_slotsBytes]; exact hc'),
      Held.of_padTo hct (by rw [Array.length_toList, hinv.coarse_wf.tags]; exact hct')⟩

theorem small_at (b : Bool) : GPowAt (dm b) 0x6000#64 smallHdr small := by
  obtain ⟨h1, -, h3, h4, h5, h6, h7⟩ := small_spec
  exact gpowAt_segs h1 small_cap (by omega) (by omega) h6 h7
    (Held.of_padTo (seg 6 rfl) (by rw [length_gpowObj _ _ h1.first_size]))
    (n1 := 0x100) (seg 7 rfl) (by omega) (n2 := 0x100) (seg 8 rfl) (by omega)
    (n3 := 0x10) (seg 9 rfl) (by omega) (n4 := 0x200) (seg 10 rfl) (by omega)
    (n5 := 0x20) (seg 11 rfl) (by omega)

/-- `TABLE`'s bytes once built. -/
theorem table_built_bytes :
    HoldsAt (dm true) 0x5000#64 (gpowObj babyHdr babyTable ++ (kBytes giantStep ++ w8 0)) :=
  Held.of_padTo (n := 664) (seg 5 rfl) (by
    rw [List.length_append, List.length_append, length_gpowObj _ _ baby_inv.first_size,
      length_kBytes, length_w8])

theorem baby_at : GPowAt (dm true) 0x5000#64 babyHdr babyTable := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := babyTable_sizes
  exact gpowAt_segs baby_inv baby_cap (by omega) (by omega) h4 h5 (Held.left table_built_bytes)
    (n1 := 0x4000) (seg 14 rfl) (by omega) (n2 := 0x800100) (seg 15 rfl) (by omega)
    (n3 := 0x80010) (seg 16 rfl) (by omega) (n4 := 0x20100) (seg 17 rfl) (by omega)
    (n5 := 0x2010) (seg 18 rfl) (by omega)

/-! ## The runtime and the stack -/

/-- The runtime state: it owns nothing; the two tables' blocks are live. -/
def σ1 : RtState := ⟨fun _ ↦ False, smallHdr.blocks small ++ babyHdr.blocks babyTable⟩

theorem small_mapped {b : Bool} : ∀ r ∈ smallHdr.blocks small, Mapped (dm b) r.1 r.2 := by
  obtain ⟨-, -, h3, h4, h5, -, -⟩ := small_spec
  have hc := small_cap
  intro r hr
  simp only [GPowHdr.blocks, IndexHdr.blocks, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact mapped_pad (seg 7 rfl) (by omega)
  · exact mapped_pad (seg 8 rfl) (by omega)
  · exact mapped_pad (seg 9 rfl) (by omega)
  · exact mapped_pad (seg 10 rfl) (by omega)
  · exact mapped_pad (seg 11 rfl) (by omega)

theorem baby_mapped {b : Bool} : ∀ r ∈ babyHdr.blocks babyTable, Mapped (dm b) r.1 r.2 := by
  obtain ⟨h1, h2, h3, -, -⟩ := babyTable_sizes
  have hc := baby_cap
  intro r hr
  simp only [GPowHdr.blocks, IndexHdr.blocks, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact mapped_pad (seg 14 rfl) (by omega)
  · exact mapped_pad (seg 15 rfl) (by omega)
  · exact mapped_pad (seg 16 rfl) (by omega)
  · exact mapped_pad (seg 17 rfl) (by omega)
  · exact mapped_pad (seg 18 rfl) (by omega)

theorem live_f2 : List.Forall₂ Rel σ1.live (smallPl ++ babyPl) := f2_append small_f2 baby_f2

theorem live_places_sub : ∀ s ∈ smallPl ++ babyPl, s ∈ places := by decide

theorem small_live {b : Bool} : BlocksLive σ1 (dm b) (smallHdr.blocks small) := fun r hr ↦
  ⟨List.mem_append_left _ hr, small_mapped r hr,
    by
      obtain ⟨s, hs, h⟩ := f2_mem small_f2 hr
      exact noWrap_in (live_places_sub s (List.mem_append_left _ hs)) h⟩

theorem baby_live {b : Bool} : BlocksLive σ1 (dm b) (babyHdr.blocks babyTable) := fun r hr ↦
  ⟨List.mem_append_right _ hr, baby_mapped r hr,
    by
      obtain ⟨s, hs, h⟩ := f2_mem baby_f2 hr
      exact noWrap_in (live_places_sub s (List.mem_append_right _ hs)) h⟩

theorem liveApart {b : Bool} : LiveApart σ1 (dm b) := by
  refine ⟨fun _ _ _ _ h ↦ h, (disjoint_in live_f2 live_places_sub (by decide)).2, fun r hr ↦ ?_⟩
  obtain ⟨s, hs, h1, h2⟩ := f2_mem live_f2 hr
  have hmap : Mapped (dm b) r.1 r.2 := by
    rcases List.mem_append.mp hr with hr | hr
    · exact small_mapped r hr
    · exact baby_mapped r hr
  have hge : 0x7000 ≤ s.1 ∧ s.1 + s.2 ≤ 0xD40000 :=
    (by decide : ∀ s ∈ smallPl ++ babyPl, 0x7000 ≤ s.1 ∧ s.1 + s.2 ≤ 0xD40000) s hs
  refine ⟨hmap, noWrap_in (live_places_sub s hs) ⟨h1, h2⟩, fun h0 ↦ ?_, by omega⟩
  rw [h0] at h1; simp at h1; omega

set_option maxRecDepth 100000 in
/-- The runtime's GOT slots hold its functions: the words from `0x1800`. -/
theorem gotSlots {b : Bool} : GotSlots σ1 (dm b) := by
  refine ⟨fun l hl ↦ ?_, fun r hr ↦ ?_, gotPairwise_of (base := 0x1800) fun l hl ↦ ?_⟩
  · obtain ⟨-, hj, hla, hm⟩ := got_labels l hl
    rw [gotAddr_eq hl, label_eq, hla]
    refine ⟨wordAt8 (holds_mem (List.mem_append_right _ hm)), ?_,
      fun _ _ h ↦ h⟩
    unfold NoWrap
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · exact gotApart_of_in live_places_sub (by decide) (f2_mem live_f2 hr)
  · have := (got_labels l hl).2.1
    rw [gotAddr_eq hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

section

variable {b : Bool} {m : MachineData} (hd : m.dmem = dm b) (hr : rspOf m = 0x70000008#64)
  {n : Nat} (hn : n ≤ stackBytes)
include hr hn

theorem stack_rel : Rel (stackRegion m n) stackPl := by
  have hn' : n ≤ 0x10000 := hn
  have e : (rspOf m - BitVec.ofNat 64 n).toNat = 0x70000008 - n := by
    rw [hr, toNat_sub_of_le (by simp; omega)]; simp
  simp only [Rel, stackRegion, rsp0, stackBytes, e]; omega

/-- A region in places other than the stack's is apart from the stack. -/
theorem apart_stack {ps : List (Nat × Nat)} (hps : ∀ s ∈ ps, s ∈ places) (hd' : ∀ s ∈ ps, s ≠ stackPl)
    {r : Region} (h : InPlace ps r) : Apart r.1 r.2 (rspOf m - BitVec.ofNat 64 n) (n + 8) :=
  apart_of_in (qs := [stackPl]) hps (by decide) (fun s hs t ht ↦ by
    rw [List.mem_singleton] at ht; rw [ht]; exact hd' s hs) h
    ⟨_, List.mem_singleton_self _, stack_rel hr hn⟩

include hd in
theorem stackOk_dm : StackOk m n := by
  have hs : HoldsAt (dm b) (BitVec.ofNat 64 (rsp0 - stackBytes)) (List.replicate stackBytes 0) :=
    seg 0 rfl
  have hret : HoldsAt (dm b) (BitVec.ofNat 64 rsp0) (wordBytes 0x12345678) := seg 1 rfl
  have hn' : n ≤ 0x10000 := hn
  refine ⟨by rw [hr]; show n ≤ 0x70000008; omega, by rw [hr]; decide, fun i hi ↦ ?_⟩
  rw [hd, hr]
  by_cases hlt : i < n
  · have e : 0x70000008#64 - BitVec.ofNat 64 n + BitVec.ofNat 64 i =
        BitVec.ofNat 64 (rsp0 - stackBytes) + BitVec.ofNat 64 (stackBytes - n + i) := by
      simp only [rsp0, stackBytes]; bv_omega
    rw [e, hs _ (by rw [List.length_replicate]; omega)]; rfl
  · have e : 0x70000008#64 - BitVec.ofNat 64 n + BitVec.ofNat 64 i =
        BitVec.ofNat 64 rsp0 + BitVec.ofNat 64 (i - n) := by
      simp only [rsp0]; bv_omega
    rw [e, hret _ (by rw [NativeRustc.length_wordBytes]; omega)]; rfl

theorem gotOffStack : GotOffStack m n := fun l hl i hi h ↦ by
  obtain ⟨g1, g2⟩ := got_place hl hi
  have := stack_rel hr hn
  simp only [Rel, stackRegion, rsp0, stackBytes] at this
  unfold scratchRet at h
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at h
  omega

include hd in
theorem rtPre : RtPre trivialRuntime n σ1 m :=
  ⟨stackOk_dm hd hr hn, trivial, by rw [hd]; exact liveApart, fun _ _ h ↦ h,
    by rw [hd]; exact gotSlots, gotOffStack hr hn⟩

/-- A region of the places `ps`, none the stack's: the constants' area. -/
theorem constArea_in {ps : List (Nat × Nat)} (hps : ∀ s ∈ ps, s ∈ places)
    (hd' : ∀ s ∈ ps, s ≠ stackPl) {a : BitVec 64} {k : Nat} (h : InPlace ps (a, k)) :
    ConstArea σ1 m n a k := by
  obtain ⟨s, hs, h1⟩ := h
  exact ⟨noWrap_in (hps s hs) h1, apart_stack hr hn hps hd' ⟨s, hs, h1⟩, fun _ _ h ↦ h⟩

include hd in
theorem hintsConsts : HintsConsts σ1 m n := by
  refine ⟨fun l hl ↦ ?_, ?_, ?_⟩
  · rw [lookup_addr hl, hd]
    exact ⟨seg 2 rfl, by decide,
      constArea_in hr hn (ps := [(0x1000, 16)]) (by decide) (by decide) ⟨_, List.mem_singleton_self _, by decide⟩⟩
  · rw [frob_addr, hd]
    exact frobeniusAt_of (Held.of_padTo (seg 3 rfl) (by rw [length_frob]))
  · rw [frob_addr]
    exact constArea_in hr hn (ps := [(0x2000, 6144)]) (by decide) (by decide)
      ⟨_, List.mem_singleton_self _, by decide⟩

theorem tableOffStack : TableOffStack m n := by
  unfold TableOffStack; rw [table_addr]
  exact apart_stack hr hn (ps := [(0x5000, 664)]) (by decide) (by decide)
    (r := (0x5000#64, 664)) ⟨_, List.mem_singleton_self _, by decide⟩

theorem vtableOffStack : VtableOffStack σ1 m n := by
  unfold VtableOffStack; rw [vtable_addr]
  exact constArea_in hr hn (ps := [(0x4020, 8)]) (by decide) (by decide)
    ⟨_, List.mem_singleton_self _, by decide⟩

end

theorem vtableAt {b : Bool} : VtableAt (dm b) := by
  unfold VtableAt; rw [vtable_addr, closure_label,
    show (0x4000#64 : BitVec 64) + 32#64 = 0x4020#64 by decide]
  exact ⟨wordAt8 (seg 4 rfl), by unfold NoWrap; decide⟩

theorem constsOffTable : ConstsOffTable := by
  unfold ConstsOffTable; rw [table_addr, frob_addr]
  refine ⟨fun l hl ↦ ?_, ?_⟩
  · rw [lookup_addr hl]
    exact apart_in (r := (0x1000#64, 16)) (r' := (0x5000#64, 664)) (s := (0x1000, 16))
      (t := (0x5000, 664)) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact apart_in (r := (0x2000#64, 6144)) (r' := (0x5000#64, 664)) (s := (0x2000, 6144))
      (t := (0x5000, 664)) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Regions in the places `ps`, apart from the constants'. -/
theorem constsOff_in {ps : List (Nat × Nat)} (hps : ∀ s ∈ ps, s ∈ places)
    (hd : ∀ s ∈ ps, s ≠ (0x1000, 16) ∧ s ≠ (0x2000, 6144)) {rs : List Region}
    (h : ∀ r ∈ rs, InPlace ps r) : ConstsOff rs := by
  intro r hr
  refine ⟨fun l hl ↦ ?_, ?_⟩
  · rw [lookup_addr hl]
    exact apart_of_in (ps := [(0x1000, 16)]) (by decide) hps (fun s hs t ht ↦ by
      rw [List.mem_singleton] at hs; rw [hs]; exact (hd t ht).1.symm)
      (r := (0x1000#64, 16)) ⟨_, List.mem_singleton_self _, by decide⟩ (h r hr)
  · rw [frob_addr]
    exact apart_of_in (ps := [(0x2000, 6144)]) (by decide) hps (fun s hs t ht ↦ by
      rw [List.mem_singleton] at hs; rw [hs]; exact (hd t ht).2.symm)
      (r := (0x2000#64, 6144)) ⟨_, List.mem_singleton_self _, by decide⟩ (h r hr)

/-- `TABLE`'s blocks: none, or the baby table's. -/
def tbOf : Bool → Option GPowHdr
  | true => some babyHdr
  | false => none

/-- Regions in the places `ps`, apart from `TABLE` and its blocks. -/
theorem offTable_in {ps : List (Nat × Nat)} (hps : ∀ s ∈ ps, s ∈ places)
    (hd : ∀ s ∈ ps, s ≠ (0x5000, 664) ∧ ∀ t ∈ babyPl, s ≠ t) (b : Bool) {rs : List Region}
    (h : ∀ r ∈ rs, InPlace ps r) : OffTable (tbOf b) rs := by
  intro r hr
  refine ⟨?_, fun hb hb' x hx ↦ ?_⟩
  · rw [table_addr]
    exact apart_of_in (qs := [(0x5000, 664)]) hps (by decide) (fun s hs t ht ↦ by
      rw [List.mem_singleton] at ht; rw [ht]; exact (hd s hs).1) (h r hr)
      (r' := (0x5000#64, 664)) ⟨_, List.mem_singleton_self _, by decide⟩
  · have e : hb = babyHdr := by cases b <;> simp [tbOf] at hb' ⊢; exact hb'.symm
    subst e
    exact apart_of_in (qs := babyPl) hps (by decide) (fun s hs t ht ↦ (hd s hs).2 t ht) (h r hr)
      (f2_mem baby_f2 hx)

theorem tableBlocksOffStack {b : Bool} {m : MachineData} (hr : rspOf m = 0x70000008#64) {n : Nat}
    (hn : n ≤ stackBytes) : TableBlocksOffStack (tbOf b) m n := by
  intro hb hb' x hx
  have e : hb = babyHdr := by cases b <;> simp [tbOf] at hb' ⊢; exact hb'.symm
  subst e
  exact apart_stack hr hn (ps := babyPl) (by decide) (by decide) (f2_mem baby_f2 hx)

theorem tableAt (b : Bool) : DlogTableAt σ1 (dm b) (tbOf b) := by
  dsimp only [DlogTableAt]
  rw [table_addr]
  refine ⟨mapped_pad (seg 5 rfl) (by decide), by unfold NoWrap; decide, fun _ _ h ↦ h,
    gotApart_of_in (ps := [(0x5000, 664)]) (by decide) (by decide) (r := (0x5000#64, 664))
      ⟨_, List.mem_singleton_self _, by decide⟩, ?_⟩
  cases b with
  | false =>
    have ht : HoldsAt (dm false) 0x5000#64 (padTo 664 tableNone) := seg 5 rfl
    exact wordAt_w8_4 (by decide) (Held.drop (Held.of_padTo ht (by
      rw [List.length_append, List.length_replicate, length_w8]))
      (by rw [List.length_replicate]))
  | true =>
    have h1 := Held.drop table_built_bytes (length_gpowObj _ _ baby_inv.first_size)
    have h2 := Held.drop h1 (length_kBytes _)
    rw [addr_add] at h2
    refine ⟨wordAt_w8_4 (by decide) h2, ?_⟩
    show GPowAt (dm true) (addrOf tableLabel) babyHdr babyTable ∧
      WordAt (dm true) (addrOf tableLabel + BitVec.ofNat 64 giantOff) 8 giantStep.lane.toNat ∧
      BlocksLive σ1 (dm true) (babyHdr.blocks babyTable) ∧
      ProverAsm.Statement.TranscriptTier.Disjoint
        ((addrOf tableLabel, tableBytes) :: babyHdr.blocks babyTable) ∧
      ConstsOff (babyHdr.blocks babyTable)
    rw [table_addr]
    exact ⟨baby_at, wordAt8 (Held.left h1), baby_live,
      disjoint_in (List.Forall₂.cons (by decide : Rel (0x5000#64, tableBytes) (0x5000, 664)) baby_f2)
        (by decide) (by decide),
      constsOff_in (ps := babyPl) (by decide) (by decide) fun r hr ↦ f2_mem baby_f2 hr⟩

/-! ## The preconditions hold -/

/-- The entry of a call on the `GPow` at `0x6000`, `x` and `bound` zero. -/
def mT (b : Bool) : MachineData := { regs := { rsp := 0x70000008, rdi := 0x6000 }, dmem := dm b }

theorem gpowPre (b : Bool) {n : Nat} (hn : n ≤ stackBytes) :
    GPowPre trivialRuntime n σ1 smallHdr small (mT b) := by
  have hd : (mT b).dmem = dm b := rfl
  have hr : rspOf (mT b) = 0x70000008#64 := rfl
  have hdi : reg (mT b) .rdi = 0x6000#64 := rfl
  have hobj : List.Forall₂ Rel ((0x6000#64, gpowBytes) :: smallHdr.blocks small)
      ((0x6000, 648) :: smallPl) := .cons (by decide) small_f2
  have hps : ∀ s ∈ (0x6000, 648) :: smallPl, s ∈ places := by decide
  refine ⟨rtPre hd hr hn, rfl, by rw [hr]; decide, hintsConsts hd hr hn, by
    rw [hdi]; exact small_at b, small_spec.1, ?_, ?_⟩
  · rw [hdi]
    refine ⟨small_live, mapped_pad (seg 6 rfl) (by decide), ?_, fun _ _ h ↦ h,
      gotApart_of_in (ps := [(0x6000, 648)]) (by decide) (by decide) (r := (0x6000#64, 648))
        ⟨_, List.mem_singleton_self _, by decide⟩⟩
    exact disjoint_in (.cons (stack_rel hr hn) hobj) (by decide) (by decide)
  · rw [hdi]
    exact constsOff_in hps (by decide) fun r hr ↦ f2_mem hobj hr

/-- **`GPow::find`'s and `GPow::log_miss`'s precondition holds**, `TABLE` not built
(`b = false`) or built (`b = true`). -/
theorem table_pre (b : Bool) {n : Nat} (hn : n ≤ stackBytes) :
    TablePre trivialRuntime n σ1 smallHdr small (tbOf b) (mT b) := by
  have hr : rspOf (mT b) = 0x70000008#64 := rfl
  have hdi : reg (mT b) .rdi = 0x6000#64 := rfl
  have hobj : List.Forall₂ Rel ((0x6000#64, gpowBytes) :: smallHdr.blocks small)
      ((0x6000, 648) :: smallPl) := .cons (by decide) small_f2
  refine ⟨gpowPre b hn, Nat.zero_le _, tableAt b, tableOffStack hr hn, vtableAt,
    vtableOffStack hr hn, constsOffTable, ?_, tableBlocksOffStack hr hn⟩
  rw [hdi]
  exact offTable_in (by decide) (by decide) b fun r hr ↦ f2_mem hobj hr

theorem table_pre_none {n : Nat} (hn : n ≤ stackBytes) :
    TablePre trivialRuntime n σ1 smallHdr small none (mT false) := table_pre false hn

theorem table_pre_some {n : Nat} (hn : n ≤ stackBytes) :
    TablePre trivialRuntime n σ1 smallHdr small (some babyHdr) (mT true) := table_pre true hn

/-- **`bounded_dlog`'s precondition holds**, its 32 bytes at `0x6000`. -/
theorem dlog_pre (b : Bool) {S : Nat} (hS : S + dlogFrame ≤ stackBytes) :
    DlogPre trivialRuntime S σ1 (tbOf b) (mT b) := by
  have hd : (mT b).dmem = dm b := rfl
  have hr : rspOf (mT b) = 0x70000008#64 := rfl
  have hdi : reg (mT b) .rdi = 0x6000#64 := rfl
  have hout : List.Forall₂ Rel [(0x6000#64, 32)] [(0x6000, 648)] := .cons (by decide) .nil
  refine ⟨rtPre hd hr hS, rfl, by rw [hr]; decide, hintsConsts hd hr hS, ?_, ?_, tableAt b,
    tableOffStack hr hS, vtableAt, vtableOffStack hr hS, constsOffTable, tableBlocksOffStack hr hS⟩
  · rw [hdi]
    refine ⟨(fun _ h ↦ nomatch h), mapped_pad (seg 6 rfl) (by decide), ?_,
      fun _ _ h ↦ h, gotApart_of_in (ps := [(0x6000, 648)]) (by decide) (by decide)
        (r := (0x6000#64, 32)) ⟨_, List.mem_singleton_self _, by decide⟩⟩
    exact disjoint_in (.cons (stack_rel hr hS) hout) (by decide) (by decide)
  · rw [hdi]
    exact offTable_in (by decide) (by decide) b fun r hr ↦ f2_mem hout hr

/-- `Index::insert`'s entry: the index of the `GPow` at `0x6000`, `x = 1`. -/
def mI : MachineData := { regs := { rsp := 0x70000008, rdi := 0x6018, rsi := 1 }, dmem := dm false }

/-- **`Index::insert`'s precondition holds**: the empty index of `GPow::new(0)`, `x = 1`. -/
theorem insert_pre {S : Nat} (hS1 : insertFrame ≤ S) (hS : S + insertFrame ≤ stackBytes) :
    InsertPre trivialRuntime S σ1 smallHdr.index small.index mI := by
  have hd : mI.dmem = dm false := rfl
  have hr : rspOf mI = 0x70000008#64 := rfl
  have hdi : reg mI .rdi = 0x6018#64 := rfl
  have hobj : List.Forall₂ Rel ((0x6018#64, indexBytes) :: smallHdr.index.blocks small.index.slots.size)
      ((0x6000, 648) :: [(0x7100, 0x100), (0x7200, 0x10)]) := .cons (by decide) small_index_f2
  have hidx : IndexAt (dm false) 0x6018#64 smallHdr.index small.index := by
    have := (small_at false).2.2.2.1
    rwa [show 0x6000#64 + BitVec.ofNat 64 indexOff = 0x6018#64 by decide] at this
  refine ⟨rtPre hd hr hS, rfl, hS1, by rw [hdi]; exact hidx, small_spec.1.index_wf, ?_, by decide,
    small_spec.2.1 _⟩
  rw [hdi]
  have hsub : ∀ r ∈ smallHdr.index.blocks small.index.slots.size, r ∈ smallHdr.blocks small :=
    fun r hr ↦ by
      simp only [GPowHdr.blocks]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hr)
  refine ⟨fun r hr ↦ small_live r (hsub r hr), ?_,
    disjoint_in (.cons (stack_rel hr hS) hobj) (by decide) (by decide), fun _ _ h ↦ h,
    gotApart_of_in (ps := [(0x6000, 648)]) (by decide) (by decide)
      (r := (0x6018#64, indexBytes)) ⟨_, List.mem_singleton_self _, by decide⟩⟩
  rw [show (0x6018#64 : BitVec 64) = 0x6000#64 + BitVec.ofNat 64 24 by decide]
  exact mapped_sub (seg 6 rfl) (by rw [length_padTo]; decide)

/-- **`GPow::new`'s precondition holds**, its 648 bytes at `0x6000`. -/
theorem gpow_new_pre {S : Nat} (hS : S + gpowNewFrame ≤ stackBytes) :
    GPowNewPre trivialRuntime S σ1 (mT false) := by
  have hd : (mT false).dmem = dm false := rfl
  have hr : rspOf (mT false) = 0x70000008#64 := rfl
  have hdi : reg (mT false) .rdi = 0x6000#64 := rfl
  have hobj : List.Forall₂ Rel [(0x6000#64, gpowBytes)] [(0x6000, 648)] := .cons (by decide) .nil
  refine ⟨rtPre hd hr hS, rfl, by rw [hr]; decide, hintsConsts hd hr hS, ?_, ?_⟩
  · rw [hdi]
    exact ⟨(fun _ h ↦ nomatch h), mapped_pad (seg 6 rfl) (by decide),
      disjoint_in (.cons (stack_rel hr hS) hobj) (by decide) (by decide), fun _ _ h ↦ h,
      gotApart_of_in (ps := [(0x6000, 648)]) (by decide) (by decide) (r := (0x6000#64, 648))
        ⟨_, List.mem_singleton_self _, by decide⟩⟩
  · rw [hdi]
    exact constsOff_in (ps := [(0x6000, 648)]) (by decide) (by decide) fun r hr ↦ f2_mem hobj hr

/-- The closure's entry: `data` at `0x8000`, holding the slot's address `0x8008`. -/
def mC : MachineData := { regs := { rsp := 0x70000008, rdi := 0x8000 }, dmem := dm false }

/-- **The `OnceLock` closure's precondition holds**: the slot at `0x8008` holds `TABLE`'s
address. -/
theorem table_closure_pre {S : Nat} (hS : S + closureFrame ≤ stackBytes) :
    TableClosurePre trivialRuntime S σ1 0x8008#64 mC := by
  have hd : mC.dmem = dm false := rfl
  have hr : rspOf mC = 0x70000008#64 := rfl
  have hdi : reg mC .rdi = 0x8000#64 := rfl
  have hall : List.Forall₂ Rel [stackRegion mC (S + closureFrame), (0x8000#64, 8), (0x8008#64, 8),
      (0x5000#64, tableBytes)] [stackPl, (0x8000, 8), (0x8008, 8), (0x5000, 664)] :=
    .cons (stack_rel hr hS) (.cons (by decide) (.cons (by decide) (.cons (by decide) .nil)))
  refine ⟨rtPre hd hr hS, rfl, by rw [hr]; decide, hintsConsts hd hr hS, ?_, ?_, fun _ _ h ↦ h,
    gotApart_of_in (ps := [(0x8008, 8)]) (by decide) (by decide) (r := (0x8008#64, 8))
      ⟨_, List.mem_singleton_self _, by decide⟩, ?_, ?_, fun _ _ h ↦ h, ?_, ?_⟩
  · rw [hdi]; exact wordAt8 (seg 12 rfl)
  · rw [table_addr]; exact wordAt8 (seg 13 rfl)
  · rw [table_addr]; exact mapped_of (seg 5 rfl) (by rw [tableBytes', length_padTo])
  · rw [hdi, table_addr]; exact disjoint_in hall (by decide) (by decide)
  · rw [table_addr]
    exact gotApart_of_in (ps := [(0x5000, 664)]) (by decide) (by decide)
      (r := (0x5000#64, giantOff + 8)) ⟨_, List.mem_singleton_self _, by decide⟩
  · rw [table_addr]
    exact constsOff_in (ps := [(0x8008, 8), (0x5000, 664)]) (by decide) (by decide) fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨_, List.mem_cons_self, by decide⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by decide⟩

/-- **`OnceLock::initialize`'s precondition holds**, `TABLE` not built or built. -/
theorem table_init_pre (b : Bool) {S : Nat} (hS : S + initFrame ≤ stackBytes) :
    TableInitPre trivialRuntime S σ1 (tbOf b) (mT b) := by
  have hd : (mT b).dmem = dm b := rfl
  have hr : rspOf (mT b) = 0x70000008#64 := rfl
  exact ⟨rtPre hd hr hS, rfl, by rw [hr]; decide, hintsConsts hd hr hS, tableAt b,
    tableOffStack hr hS, vtableAt, vtableOffStack hr hS, constsOffTable⟩

#guard_axioms ProverX64V3Clmul.Hints.Witness.table_pre_none
#guard_axioms ProverX64V3Clmul.Hints.Witness.table_pre_some
#guard_axioms ProverX64V3Clmul.Hints.Witness.dlog_pre
#guard_axioms ProverX64V3Clmul.Hints.Witness.insert_pre
#guard_axioms ProverX64V3Clmul.Hints.Witness.gpow_new_pre
#guard_axioms ProverX64V3Clmul.Hints.Witness.table_closure_pre
#guard_axioms ProverX64V3Clmul.Hints.Witness.table_init_pre

end ProverX64V3Clmul.Hints.Witness
