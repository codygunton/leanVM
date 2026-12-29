module

public import ProverAsm.Witness.WarmProve
public import ProverAsm.Witness.LayoutBuild
public import ProverAsm.Contract.Prove.BuildStart
import ProverAsm.Heavy

/-!
# One state at the entry of a table's fill, with no pool

The memory `dC` of a call of `SET`'s fill in a process that has detected two threads and has set up no pool, on each
host with the facts of `HostFacts`. It is the memory of the first entry (`dP`) but for:

- the heap: the two buffers of `TABLES`, each a block of `0x80000` bytes with the powers of `g`, at `0x10000020` and
`0x10080030`; the rest is free;
- the fill's arguments from `0x20000000`: the context, the windows' slices, a trace with no rows, a memory with no
pages, the padding row. Each window has the height `64`, so the fill has two tasks and would dispatch;
- `TOPOLOGY`: two threads; `TABLES`: built, with these buffers.

`ColdFill.lean` shows that the premises of a fill's contract hold there.
-/

namespace ProverAsm.Witness.ColdFill

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.Commit (w)
open ProverAsm.Witness.LayoutBuild (gpowList usz_ws wordAt_ws length_ws)
open ProverAsm.Witness.WarmProve (static_at static_rg static_one window_in)
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Commit (length_flatMap_toBytes)

attribute [-instance] ProverAsm.Witness.LayoutBuild.labelsB

@[expose] public section

/-! ## The bytes -/

/-- The bytes of the `k`-th buffer of `TABLES`. -/
def powB (k : Nat) : List UInt8 := (gpowList k).flatMap K.toBytes

theorem length_powB (k : Nat) : (powB k).length = 0x80000 := by
  rw [powB, length_flatMap_toBytes, gpowList, List.length_map, List.length_range]
  rfl

/-- The heap: the bump word, the word of the thread, and the two blocks with their headers. -/
def bytH (i : Nat) : UInt8 :=
  if i < 0x10000008 then UInt8.ofNat (0x10100030 / 256 ^ (i - 0x10000000))
  else if i < 0x10000018 then 0
  else if i < 0x10000020 then UInt8.ofNat (0x80000 / 256 ^ (i - 0x10000018))
  else if i < 0x10080020 then (powB 0).getD (i - 0x10000020) 0
  else if i < 0x10080028 then 0
  else if i < 0x10080030 then UInt8.ofNat (0x80000 / 256 ^ (i - 0x10080028))
  else if i < 0x10100030 then (powB 1).getD (i - 0x10080030) 0
  else 0

/-- The context's words: the padding row's `Vec` (8 words at `0x20000280`), the trace, the memory, no power, no
instruction, no input lane, the height. -/
def ctxWs : List Nat := [8, 0x20000280, 8, 0x20000180, 0x20000260, 8, 0, 8, 0, 8, 0, 64]

/-- The other arguments' words, from `0x20000100`: the eight windows' slices, the trace, the memory, the padding row. -/
def argWs : List Nat :=
  [0x21000000, 64, 0x21001000, 64, 0x21002000, 64, 0x21003000, 64, 0x21004000, 64, 0x21005000, 64, 0x21006000, 64,
      0x21007000, 64] ++
    (List.replicate 6 [0, 8, 0, 0]).flatten ++ [0, 8, 0, 0] ++ [0, 8, 0, 1] ++ List.replicate 8 0

/-- The arguments. -/
def bytA (i : Nat) : UInt8 :=
  if i < 0x20000060 then (ctxWs.flatMap w).getD (i - 0x20000000) 0
  else if 0x20000100 ≤ i ∧ i < 0x200002C0 then (argWs.flatMap w).getD (i - 0x20000100) 0
  else 0

/-- `TABLES`' words: two `Vec`s, and the `Once` word `0`. -/
def gptC : List Nat := [2 ^ 16, 0x10000020, 2 ^ 16, 2 ^ 16, 0x10080030, 2 ^ 16, 0]

section
variable [Kraken.Labels] {G C : Label → Nat}

/-- The windows of `TOPOLOGY` and of `TABLES`. -/
abbrev topoAt : Nat := idxAddr proveLabels topologyLabel
abbrev gptAt : Nat := idxAddr proveLabels gPowTablesLabel

/-- The memory's bytes, `TOPOLOGY` at `T` and `TABLES` at `Q`. -/
def bytC (T Q : Nat) (G C : Label → Nat) (i : Nat) : UInt8 :=
  if 0x10000000 ≤ i ∧ i < 0x20000000 then bytH i
  else if 0x20000000 ≤ i ∧ i < 0x28000000 then bytA i
  else if T ≤ i ∧ i < T + 24 then if i = T then 2 else 0
  else if Q ≤ i ∧ i < Q + 56 then (gptC.flatMap w).getD (i - Q) 0
  else bytP G C i

/-- The memory with the two statics at `T` and `Q`: every byte below `0x40001000`. -/
def dX (T Q : Nat) (G C : Label → Nat) : DataMem := writeBytes ∅ 0#64 (bytC T Q G C) 0x40001000

/-- The memory. -/
def dC (G C : Label → Nat) : DataMem := dX topoAt gptAt G C

variable {T Q : Nat}

theorem dX_get (p : BitVec 64) :
    (dX T Q G C).get? p = if p.toNat < 0x40001000 then some (bytC T Q G C p.toNat) else none := by
  rw [dX, get?_writeBytes _ _ _ _ _ (by decide), BitVec.sub_zero, Std.ExtHashMap.get?_eq_getElem?,
      Std.ExtHashMap.getElem?_empty]

theorem dX_at {A : Nat} (h : A < 0x40001000) : (dX T Q G C).get? (BitVec.ofNat 64 A) = some (bytC T Q G C A) := by
  rw [dX_get, nat_ofNat (by omega), ite_eq_left h]

theorem dX_some {p : BitVec 64} (h : p.toNat < 0x40001000) : ((dX T Q G C).get? p).isSome := by
  rw [dX_get, ite_eq_left h]
  rfl

theorem dX_mapped {A n : Nat} (h : A + n ≤ 0x40001000) : Mapped (dX T Q G C) (BitVec.ofNat 64 A) n := fun i hi ↦
  dX_some (by rw [nat_add (by omega)]; omega)

/-- The bytes of a list, from the memory's function of bytes. -/
theorem holds_of {A : Nat} {l : List UInt8} (hA : A + l.length ≤ 0x40001000)
    (h : ∀ i < l.length, bytC T Q G C (A + i) = l.getD i 0) : BytesAt (dX T Q G C) (BitVec.ofNat 64 A) l := fun i hi ↦
    by
  rw [← BitVec.ofNat_add, dX_at (by omega), h i hi, List.getD_eq_getElem _ _ hi]

/-- A word of the memory from its digits. -/
theorem word_of {A n v : Nat} (hA : A + n ≤ 0x40001000) (hv : v < 256 ^ n)
    (h : ∀ i < n, bytC T Q G C (A + i) = UInt8.ofNat (v / 256 ^ i)) : ProverAsm.Runtime.WordAt (dX T Q G C)
    (BitVec.ofNat 64 A) n v :=
  wordAt_of_digits hv fun i hi ↦ by rw [← BitVec.ofNat_add, dX_at (by omega), h i hi]

theorem bytC_heap {i : Nat} (h : 0x10000000 ≤ i ∧ i < 0x20000000) : bytC T Q G C i = bytH i := by
  unfold bytC
  rw [ite_eq_left h]

theorem bytC_args {i : Nat} (h : 0x20000000 ≤ i ∧ i < 0x28000000) : bytC T Q G C i = bytA i := by
  unfold bytC
  rw [ite_eq_right (by omega), ite_eq_left h]

theorem bytC_topo {o : Nat} (hT : T + 0x4000 ≤ 0x5000000) (ho : o < 24) : bytC T Q G C (T + o) = if o = 0 then 2 else
    0 := by
  unfold bytC
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  by_cases h0 : o = 0
  · exact (ite_eq_left (by omega)).trans (ite_eq_left h0).symm
  · exact (ite_eq_right (by omega)).trans (ite_eq_right h0).symm

theorem bytC_gpt {o : Nat} (hQ : Q + 0x4000 ≤ 0x5000000) (h : T + 24 ≤ Q ∨ Q + 56 ≤ T) (ho : o < 56) :
    bytC T Q G C (Q + o) = (gptC.flatMap w).getD o 0 := by
  unfold bytC
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left]

/-! ## The arguments -/

theorem ctx_holds : BytesAt (dX T Q G C) (BitVec.ofNat 64 0x20000000) (ctxWs.flatMap w) :=
  holds_of (by rw [length_ws]; decide) fun i hi ↦ by
    rw [length_ws, show ctxWs.length = 12 from rfl] at hi
    rw [bytC_args (by omega)]
    unfold bytA
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem arg_holds : BytesAt (dX T Q G C) (BitVec.ofNat 64 0x20000100) (argWs.flatMap w) :=
  holds_of (by rw [length_ws]; decide) fun i hi ↦ by
    rw [length_ws, show argWs.length = 56 from rfl] at hi
    rw [bytC_args (by omega)]
    unfold bytA
    rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-! ## The heap -/

/-- The runtime: `TABLES`' two buffers are live. -/
def σC : RtState := ⟨fun p ↦ InRange bumpW 16 p ∨ (0x10100030 ≤ p.toNat ∧ p.toNat < heapEnd) ∨
    InHdr ([] ++ [0x10000018, 0x10080028]) p,
  [(BitVec.ofNat 64 0x10000020, 0x80000), (BitVec.ofNat 64 0x10080030, 0x80000)], wtls 0, wthr 0, fun _ ↦ 0⟩

omit [Kraken.Labels] in
/-- What the runtime owns, by address. -/
theorem own_iff {p : BitVec 64} : σC.own p ↔ (0x10000000 ≤ p.toNat ∧ p.toNat < 0x10000010) ∨
    (0x10100030 ≤ p.toNat ∧ p.toNat < 0x20000000) ∨ (0x10000018 ≤ p.toNat ∧ p.toNat < 0x10000020) ∨
      (0x10080028 ≤ p.toNat ∧ p.toNat < 0x10080030) := by
  have r : ∀ {A n : Nat}, A + n < 2 ^ 64 → (InRange (BitVec.ofNat 64 A) n p ↔ A ≤ p.toNat ∧ p.toNat < A + n) := fun hA ↦
    ⟨fun h ↦ rgN h hA, fun h ↦ rgN' h hA⟩
  show InRange (BitVec.ofNat 64 0x10000000) 16 p ∨ (_ ∧ p.toNat < 0x20000000) ∨ InHdr _ p ↔ _
  rw [r (by decide)]
  refine or_congr_right (or_congr_right ⟨?_, ?_⟩)
  · rintro ⟨a, ha, h⟩
    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact .inl (rgN h (by decide))
    · exact .inr (rgN h (by decide))
  · rintro (h | h)
    · exact ⟨0x10000018, by simp, rgN' h (by decide)⟩
    · exact ⟨0x10080028, by simp, rgN' h (by decide)⟩

omit [Kraken.Labels] in
/-- A byte of a live block, by address. -/
theorem live_at {b : BitVec 64 × Nat} (hb : b ∈ σC.live) {q : BitVec 64} (h : InRange b.1 b.2 q) :
    (0x10000020 ≤ q.toNat ∧ q.toNat < 0x10080020) ∨ (0x10080030 ≤ q.toNat ∧ q.toNat < 0x10100030) := by
  have hb : b = (BitVec.ofNat 64 0x10000020, 0x80000) ∨ b = (BitVec.ofNat 64 0x10080030, 0x80000) :=
      by simpa [σC] using hb
  rcases hb with rfl | rfl
  · exact .inl (rgN h (by decide))
  · exact .inr (rgN h (by decide))

theorem hdr_word {A : Nat} (hA : A = 0x10000018 ∨ A = 0x10080028) : ProverAsm.Runtime.WordAt (dX T Q G C)
    (BitVec.ofNat 64 A) 8 0x80000 :=
  word_of (by omega) (by decide) fun i hi ↦ by
    rw [bytC_heap (by omega)]
    unfold bytH
    rcases hA with rfl | rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega),
        ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem heap_inv : HeapInv σC (dX T Q G C) 0x10100030 where
  bump := word_of (A := 0x10000000) (by decide) (by decide) fun i hi ↦ by
    rw [bytC_heap (by omega)]
    unfold bytH
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
  lo := by decide
  hi := by decide
  al := by decide
  ownBump i hi := .inl (LibcWitness.inRange_ofNat hi (by decide))
  free p h1 h2 := ⟨.inr (.inl ⟨h1, h2⟩), dX_some (Nat.lt_trans h2 (by decide))⟩
  live b hb := by
    have hb : b = (BitVec.ofNat 64 0x10000020, 0x80000) ∨ b = (BitVec.ofNat 64 0x10080030, 0x80000) :=
        by simpa [σC] using hb
    rcases hb with rfl | rfl
    · refine ⟨by decide, by decide, hdr_word (T := T) (Q := Q) (A := 0x10000018) (.inl rfl), fun i hi ↦ ?_⟩
      rw [show (BitVec.ofNat 64 0x10000020 - 8#64) = BitVec.ofNat 64 0x10000018 by decide, own_iff, nat_add (by omega)]
      omega
    · refine ⟨by decide, by decide, hdr_word (T := T) (Q := Q) (A := 0x10080028) (.inr rfl), fun i hi ↦ ?_⟩
      rw [show (BitVec.ofNat 64 0x10080030 - 8#64) = BitVec.ofNat 64 0x10080028 by decide, own_iff, nat_add (by omega)]
      omega
  owns := ⟨[0x10000018, 0x10080028], [], 0,
    .cons (a := heapStart) (hdr_word (.inl rfl)) (by decide) (.cons (a := 0x10080020) (hdr_word (.inr rfl)) (by decide)
        .nil),
    word_of (A := 0x10000008) (by decide) (by decide) fun i hi ↦ by
      rw [bytC_heap (by omega)]
      unfold bytH
      rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.zero_div]
      rfl,
    ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩, fun _ ↦ Iff.rfl⟩

/-- A buffer of `TABLES`. -/
theorem pow_holds : BytesAt (dX T Q G C) (BitVec.ofNat 64 0x10000020) (powB 0) ∧ BytesAt (dX T Q G C)
    (BitVec.ofNat 64 0x10080030) (powB 1) := by
  constructor <;> refine holds_of (by rw [length_powB]; decide) fun i hi ↦ ?_ <;> rw [length_powB] at hi <;>
      rw [bytC_heap (by omega)] <;> unfold bytH
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right
      (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-! ## The two statics, at any place -/

theorem topology_of (hT : T + 0x4000 ≤ 0x5000000) (e : addrOf topologyLabel = BitVec.ofNat 64 T) :
    TopologyAt 2 (dX T Q G C) := by
  have key : ∀ {o n v : Nat}, o + n ≤ 24 → v < 256 ^ n → (∀ i < n, (if o + i = 0 then (2 : UInt8) else 0) =
      UInt8.ofNat (v / 256 ^ i)) →
      ProverAsm.Runtime.WordAt (dX T Q G C) (BitVec.ofNat 64 (T + o)) n v := fun hn hv h ↦
    word_of (by omega) hv fun i hi ↦ by rw [Nat.add_assoc, bytC_topo hT (by omega), h i hi]
  refine ⟨2, 0, ?_, ?_, ?_, rfl, by decide⟩ <;> rw [e]
  · exact key (o := 0) (by decide) (by decide) (by decide)
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    exact key (by decide) (by decide) (by decide)
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
    exact key (by decide) (by decide) (by decide)

/-- **`TABLES` is built**, with the two live blocks as its buffers. -/
theorem tables_of (hQ : Q + 0x4000 ≤ 0x5000000) (h8 : Q % 8 = 0) (hd : T + 24 ≤ Q ∨ Q + 56 ≤ T)
    (e : addrOf gPowTablesLabel = BitVec.ofNat 64 Q) : GPowTablesAt σC (dX T Q G C) ∧
    ProverAsm.Contract.Layout.TablesBuilt (dX T Q G C) ∧
    gPowBlocks (dX T Q G C) = [(BitVec.ofNat 64 0x10000020, 0x80000), (BitVec.ofNat 64 0x10080030, 0x80000)] := by
  have hlen : (gptC.flatMap w).length = 56 := by rw [length_ws]; rfl
  have h : BytesAt (dX T Q G C) (addrOf gPowTablesLabel) (gptC.flatMap w) := by
    rw [e]
    exact holds_of (by rw [hlen]; omega) fun i hi ↦ bytC_gpt hQ hd (by rwa [hlen] at hi)
  have z : ∀ a : BitVec 64, a = a + BitVec.ofNat 64 0 := fun a ↦ (BitVec.add_zero a).symm
  have h4 : ProverAsm.Runtime.WordAt (dX T Q G C) (addrOf gPowTablesLabel + 48#64) 4 0 := by
    rw [e, show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ← BitVec.ofNat_add]
    exact word_of (by omega) (by decide) fun i hi ↦ by
      rw [Nat.add_assoc, bytC_gpt hQ hd (by omega)]
      exact (by decide : ∀ i < 4, (gptC.flatMap w).getD (48 + i) 0 = UInt8.ofNat (0 / 256 ^ i)) i hi
  have w0 := wordAt_ws h 0 (2 ^ 16) (by decide) (z _) rfl (by decide)
  have w1 := wordAt_ws h 1 0x10000020 (by decide) (b := off (addrOf gPowTablesLabel) (24 * 0 + 8)) rfl rfl (by decide)
  have w3 := wordAt_ws h 3 (2 ^ 16) (by decide) (b := off (addrOf gPowTablesLabel) (24 * 1)) rfl rfl (by decide)
  have w4 := wordAt_ws h 4 0x10080030 (by decide) (b := off (addrOf gPowTablesLabel) (24 * 1 + 8)) rfl rfl (by decide)
  have e0 : off (addrOf gPowTablesLabel) (24 * 0) = addrOf gPowTablesLabel := BitVec.add_zero _
  refine ⟨⟨fun i hi ho ↦ ?_, fun i hi ↦ ?_, ?_, ?_, .inr ⟨h4, fun k hk ↦ ?_⟩⟩, h4.2, ?_⟩
  · rw [own_iff, e, nat_add (by omega)] at ho
    omega
  · rw [e, ← BitVec.ofNat_add]
    exact dX_some (by rw [nat_ofNat (by omega)]; omega)
  · unfold NoWrap
    rw [e, nat_ofNat (by omega)]
    omega
  · rw [e, nat_ofNat (by omega)]
    exact h8
  · have hl : ∀ k, (gpowList k).length = 2 ^ 16 := fun k ↦ by rw [gpowList, List.length_map, List.length_range]
    have ks : ∀ {A : Nat} (k : Nat), A + 0x80000 ≤ 2 ^ 63 → BytesAt (dX T Q G C) (BitVec.ofNat 64 A) (powB k) →
        KsAt (dX T Q G C) (BitVec.ofNat 64 A) (gpowList k) := fun k hA hb ↦ ⟨by
      unfold NoWrap
      rw [hl, nat_ofNat (by omega)]
      omega, hb⟩
    match k, hk with
    | 0, _ =>
      exact ⟨BitVec.ofNat 64 0x10000020, 2 ^ 16, usz_ws h 0 _ (by decide) rfl rfl (by decide), usz_ws h 1 _ (by decide)
          rfl (nat_ofNat (A := 0x10000020) (by decide)).symm (BitVec.isLt _),
        usz_ws h 2 _ (by decide) rfl rfl (by decide), Nat.le_refl _, List.mem_cons_self, ks 0 (by decide) pow_holds.1⟩
    | 1, _ =>
      exact ⟨BitVec.ofNat 64 0x10080030, 2 ^ 16, usz_ws h 3 _ (by decide) rfl rfl (by decide), usz_ws h 4 _ (by decide)
          rfl (nat_ofNat (A := 0x10080030) (by decide)).symm (BitVec.isLt _),
        usz_ws h 5 _ (by decide) rfl rfl (by decide), Nat.le_refl _, List.mem_cons_of_mem _ List.mem_cons_self,
            ks 1 (by decide) pow_holds.2⟩
    | k + 2, h => exact absurd h (by omega)
  · unfold gPowBlocks
    dsimp only
    rw [ite_eq_left h4.2]
    show [(BitVec.ofNat 64 (wordOf _ (off _ (24 * 0 + 8)) 8), 8 * wordOf _ (off _ (24 * 0)) 8),
      (BitVec.ofNat 64 (wordOf _ (off _ (24 * 1 + 8)) 8), 8 * wordOf _ (off _ (24 * 1)) 8)] = _
    rw [e0, w0.2, w1.2, w3.2, w4.2, show 8 * 2 ^ 16 = 0x80000 from rfl]

/-- Off the heap, the arguments and the two statics, the memory is that of the first entry. -/
theorem dX_off {p : BitVec 64} (h : p.toNat < 0x10000000 ∨ 0x28000000 ≤ p.toNat) (h1 : p.toNat < T ∨ T + 24 ≤ p.toNat)
    (h2 : p.toNat < Q ∨ Q + 56 ≤ p.toNat) : (dX T Q G C).get? p = (dP G C).get? p := by
  have e : bytC T Q G C p.toNat = bytP G C p.toNat := by
    unfold bytC
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [dX_get, dP_get, e]

/-! ## The statics -/

omit [Kraken.Labels] in
theorem two_statics : ((topologyLabel, 24) : Label × Nat) ∈ proveImageAll.statics ∧
    ((gPowTablesLabel, 56) : Label × Nat) ∈ proveImageAll.statics ∧
    ((topologyLabel, 24) : Label × Nat) ≠ (gPowTablesLabel, 56) := by decide +kernel

/-- The windows of the two statics. -/
theorem windows_at (hF : HostFacts G C) : (0x1000000 ≤ topoAt ∧ topoAt + 0x4000 ≤ 0x5000000) ∧
    (0x1000000 ≤ gptAt ∧ gptAt + 0x4000 ≤ 0x5000000) ∧ (topoAt + 24 ≤ gptAt ∨ gptAt + 56 ≤ topoAt) := by
  obtain ⟨h1, h2, hne⟩ := two_statics
  obtain ⟨e1, a1, a2, -⟩ := static_at hF h1
  obtain ⟨e2, b1, b2, -⟩ := static_at hF h2
  have hA := (link_ok hF).apart _ h1 _ h2 hne
  unfold Apart at hA
  dsimp only at e1 e2 a1 a2 b1 b2 hA
  rw [e1, e2, nat_ofNat (by omega), nat_ofNat (by omega)] at hA
  exact ⟨⟨a1, a2⟩, ⟨b1, b2⟩, hA⟩

omit [Kraken.Labels] in
theorem in_window {T n x : Nat} (h : ¬ (x < T ∨ T + n ≤ x)) : T ≤ x ∧ x < T + n := by omega

theorem in_static {s : Label × Nat} (hF : HostFacts G C) (hs : s ∈ proveImageAll.statics) {A n : Nat}
    (hA : A = idxAddr proveLabels s.1)
    (hn : n = s.2) {q : BitVec 64} (h : ¬ (q.toNat < A ∨ A + n ≤ q.toNat)) : InRange (addrOf s.1) s.2 q := by
  subst hA hn
  obtain ⟨e, -, h2, h3⟩ := static_at hF hs
  rw [e]
  exact window_in (in_window h) h2 h3

/-- A byte below the heap that is in neither static is as at the first entry. -/
theorem dC_low (hF : HostFacts G C) {q : BitVec 64} (hq : q.toNat < 0x10000000) (h1 : ¬ InRange (addrOf topologyLabel)
    24 q)
    (h2 : ¬ InRange (addrOf gPowTablesLabel) 56 q) : (dC G C).get? q = (dP G C).get? q := by
  obtain ⟨m1, m2, -⟩ := two_statics
  exact dX_off (.inl hq) (Classical.byContradiction fun h ↦ h1 (in_static (s := (topologyLabel, 24)) (A := topoAt) (n :=
      24) hF m1 rfl rfl h))
    (Classical.byContradiction fun h ↦ h2 (in_static (s := (gPowTablesLabel, 56)) (A := gptAt) (n := 56) hF m2 rfl rfl
    h))

/-- Another static of the image is as at the first entry. -/
theorem dC_static (hF : HostFacts G C) {s : Label × Nat} (hs : s ∈ proveImageAll.statics) (h1 : s ≠ (topologyLabel, 24))
    (h2 : s ≠ (gPowTablesLabel, 56)) {q : BitVec 64} (hq : InRange (addrOf s.1) s.2 q) : (dC G C).get? q = (dP G C).get?
    q := by
  obtain ⟨m1, m2, -⟩ := two_statics
  have hr := static_rg hF hs hq
  have ha := static_at hF hs
  exact dC_low hF (by omega) (fun h ↦ h1 (static_one hF hs m1 hq h)) fun h ↦ h2 (static_one hF hs m2 hq h)

/-- What the program only reads is as at the first entry. -/
theorem dC_fixed (hF : HostFacts G C) {r : BitVec 64 × Nat} (hr : r ∈ proveImageAll.fixed) {q : BitVec 64}
    (hq : InRange r.1 r.2 q) :
    (dC G C).get? q = (dP G C).get? q := by
  obtain ⟨m1, m2, -⟩ := two_statics
  obtain ⟨A, e, h⟩ := region_at hF (List.mem_append_left _ hr)
  have hq' := hq
  rw [e] at hq'
  have hb := rgN hq' (by omega)
  have hoff := (link_ok hF).off r hr
  exact dC_low hF (by omega) (hoff _ (List.mem_map.mpr ⟨_, m1, rfl⟩) q hq) (hoff _ (List.mem_map.mpr ⟨_, m2, rfl⟩) q hq)

/-- A byte from the arguments on is as at the first entry. -/
theorem dC_high (hF : HostFacts G C) {q : BitVec 64} (hq : 0x28000000 ≤ q.toNat) : (dC G C).get? q = (dP G C).get? q :=
    by
  obtain ⟨⟨t1, t2⟩, ⟨p1, p2⟩, -⟩ := windows_at hF
  exact dX_off (.inr hq) (by omega) (by omega)

omit [Kraken.Labels] in
/-- A window's address is a multiple of `8`. -/
theorem idx_mod {L : List Label} {l : Label} {A : Nat} (h : A = idxAddr L l) : A % 8 = 0 := by
  subst h
  unfold idxAddr
  omega

/-- **Two threads are detected.** -/
theorem topology_at (hF : HostFacts G C) : TopologyAt 2 (dC G C) :=
  topology_of (T := topoAt) (windows_at hF).1.2 (static_at hF two_statics.1).1

/-- **`TABLES` is built**: its buffers are the two live blocks. -/
theorem tables_at (hF : HostFacts G C) : GPowTablesAt σC (dC G C) ∧ ProverAsm.Contract.Layout.TablesBuilt (dC G C) ∧
    gPowBlocks (dC G C) = [(BitVec.ofNat 64 0x10000020, 0x80000), (BitVec.ofNat 64 0x10080030, 0x80000)] := by
  obtain ⟨-, ⟨-, p2⟩, h3⟩ := windows_at hF
  exact tables_of (Q := gptAt) p2 (idx_mod (L := proveLabels) (l := gPowTablesLabel) (A := gptAt) rfl) h3
      (static_at hF two_statics.2.1).1

end

end

#guard_axioms heap_inv
#guard_axioms tables_at

end ProverAsm.Witness.ColdFill
