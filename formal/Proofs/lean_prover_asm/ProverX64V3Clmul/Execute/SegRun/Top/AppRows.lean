module

public import ProverX64V3Clmul.Execute.WalkMem.RowsMove
public import ProverX64V3Clmul.Pool.FinishCall.AppendCall
public import ProverX64V3Clmul.Trace.Append.Body.Out
import ProverAsm.Heavy

/-!
# The rows `RowSet::append` appends, by the parts' rows (x86-64)

`AppendCallPre` names the parts' values by words of memory, so they are the ones of any `Rows` there
(`RowsAt`): part `p`'s chunks are its header's, and its rows its number of rows (`partGeo`). `app_field` and
`app_count` then read an appended row (`TabOut.rows`) from the part's row: every field as in the part, the bytecode
count plus the part's offset at the row's pc. `flat_get`: the parts' rows one after the other, by part and row.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.WalkMem (RowsHdr RowsAt)
open ProverX64V3Clmul.Trace.Append (Tbl Parts PartsAt SrcRow CallG AppendCallPre)
open ProverX64V3Clmul.Trace.Append.Body (TabOut)

public section

/-- The rows of `C` chunks of `N`. -/
theorem sum_chunks (N : Nat) : ∀ C, ((List.range C).map fun c ↦ min 16384 (N - 16384 * c)).sum = min N (16384 * C)
  | 0 => by simp
  | C + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_chunks N C, List.map_singleton, List.sum_singleton]
    omega

/-- **The parts' lists one after the other**, by part and place. -/
theorem flat_get {α : Type} (F : Nat → List α) : ∀ (P i : Nat) (x : α), ((List.range P).flatMap F)[i]? = some x →
    ∃ p < P, ∃ k, (F p)[k]? = some x ∧ i = ((List.range p).map fun p ↦ (F p).length).sum + k
  | 0, i, x, h => by simp at h
  | P + 1, i, x, h => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.getElem?_append] at h
    split at h
    · obtain ⟨p, hp, k, h1, h2⟩ := flat_get F P i x h
      exact ⟨p, by omega, k, h1, h2⟩
    · next hl =>
      rw [List.length_flatMap] at h hl
      exact ⟨P, by omega, _, h, by omega⟩

theorem flat_length {α : Type} (F : Nat → List α) (P : Nat) :
    ((List.range P).flatMap F).length = ((List.range P).map fun p ↦ (F p).length).sum := List.length_flatMap

section
variable [Kraken.Labels] {rt : Runtime} {S Sw Sd : Nat} {G : CallG} {m : MachineData} {tb : Tbl}
  {hr : Nat → RowsHdr} {N : Nat → Nat}

/-- **A part's values are its `Rows`'**: its chunks' number, their addresses and their rows. -/
theorem partGeo (h : AppendCallPre rt S Sw Sd G m) {p : Nat} (hp : p < G.P)
    (hR : RowsAt m.dmem (G.rs p + BitVec.ofNat 64 tb.H) (hr p) (N p)) :
    G.nc tb p = (hr p).chunks.length ∧ ∀ c (hc : c < (hr p).chunks.length),
      G.src tb p c = ((hr p).chunks[c]).ptr ∧ G.cl tb p c = min 16384 (N p - 16384 * c) := by
  obtain ⟨hO, -, -, hC⟩ := hR
  have hP := h.parts tb
  have e : ∀ k, G.rs p + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 k = G.rs p + BitVec.ofNat 64 (tb.H + k) :=
    fun k ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have p1 := hO.2.1
  have p2 := hO.2.2.1
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, e] at p1
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, e] at p2
  have ecp : G.cp tb p = (hr p).outer.ptr := BitVec.eq_of_toNat_eq ((hP.cp p hp).2.symm.trans p1.2)
  have enc : G.nc tb p = (hr p).chunks.length := (hP.nc p hp).2.symm.trans p2.2
  refine ⟨enc, fun c hc ↦ ?_⟩
  have hv : (G.Q tb).vec p c = (hr p).outer.ptr + BitVec.ofNat 64 (24 * c) :=
    congrArg (· + BitVec.ofNat 64 (24 * c)) ecp
  have w1 := h.srcW tb p hp c (by rw [enc]; exact hc)
  have w2 := hP.cl p hp c (show c < G.nc tb p by rw [enc]; exact hc)
  rw [hv] at w1 w2
  exact ⟨BitVec.eq_of_toNat_eq (w1.2.symm.trans (hC c hc).2.2.1.2), w2.2.symm.trans (hC c hc).2.2.2.1.2⟩

/-- The rows before a part, and before a row of it. -/
theorem partRows_eq (h : AppendCallPre rt S Sw Sd G m)
    (hR : ∀ p < G.P, RowsAt m.dmem (G.rs p + BitVec.ofNat 64 tb.H) (hr p) (N p)) :
    (∀ p ≤ G.P, (G.Q tb).rowsBefore p 0 = ((List.range p).map N).sum) ∧
    ∀ p < G.P, ∀ i < N p, i / 16384 < G.nc tb p ∧ i % 16384 < G.cl tb p (i / 16384) ∧
      (G.Q tb).rowsBefore p (i / 16384) + i % 16384 = ((List.range p).map N).sum + i := by
  have hcl : ∀ p < G.P, ∀ C ≤ G.nc tb p, ((List.range C).map (G.cl tb p)).sum = min (N p) (16384 * C) := by
    intro p hp C hC
    obtain ⟨e1, e2⟩ := partGeo h hp (hR p hp)
    rw [← sum_chunks]
    refine congrArg List.sum (List.map_congr_left fun c hc ↦ ?_)
    exact (e2 c (by rw [← e1]; exact Nat.lt_of_lt_of_le (List.mem_range.1 hc) hC)).2
  have hnc : ∀ p < G.P, G.nc tb p = (N p + 16383) / 16384 := fun p hp ↦
    (partGeo h hp (hR p hp)).1.trans (hR p hp).2.2.1
  have hpr : ∀ p < G.P, (G.Q tb).partRows p = N p := fun p hp ↦ by
    refine (hcl p hp _ (Nat.le_refl _)).trans ?_
    rw [hnc p hp]
    omega
  have hb : ∀ p ≤ G.P, ((List.range p).map (G.Q tb).partRows).sum = ((List.range p).map N).sum := fun p hp ↦
    congrArg List.sum (List.map_congr_left fun q hq ↦ hpr q (Nat.lt_of_lt_of_le (List.mem_range.1 hq) hp))
  refine ⟨fun p hp ↦ ?_, fun p hp i hi ↦ ?_⟩
  · unfold Parts.rowsBefore
    rw [hb p hp, List.range_zero, List.map_nil, List.sum_nil, Nat.add_zero]
  · have h1 : i / 16384 < G.nc tb p := by rw [hnc p hp]; omega
    refine ⟨h1, ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := partGeo h hp (hR p hp)
      rw [(e2 _ (by rw [← e1]; exact h1)).2]
      omega
    · unfold Parts.rowsBefore
      rw [hb p (by omega), show ((List.range (i / 16384)).map ((G.Q tb).cl p)).sum = _ from
        hcl p hp _ (Nat.le_of_lt h1)]
      omega

/-- **An appended row's bytes**: row `i` of part `p`, whose pc, bytecode count and offset are `pc`, `br`, `off`. -/
theorem app_row (h : AppendCallPre rt S Sw Sd G m)
    (hR : ∀ p < G.P, RowsAt m.dmem (G.rs p + BitVec.ofNat 64 tb.H) (hr p) (N p)) {hc : VecHdr} {cp : Nat → BitVec 64}
    {d' : DataMem} (hT : TabOut tb G m hc cp d') {p i : Nat} (hp : p < G.P) (hi : i < N p) :
    ∃ pc br off, WordAt m.dmem (WalkMem.rowAddr (hr p) tb.kind.size i + BitVec.ofNat 64 tb.kind.pcOff) 4 pc ∧
      WordAt m.dmem (WalkMem.rowAddr (hr p) tb.kind.size i + BitVec.ofNat 64 tb.kind.brOff) 4 br ∧
      WordAt m.dmem (G.op p + BitVec.ofNat 64 (4 * pc)) 4 off ∧
      ∀ b < tb.kind.size, d'.get? (ProverAsm.Runtime.rowAddr tb.kind cp
          (G.start tb + (((List.range p).map N).sum + i)) +
          BitVec.ofNat 64 b) = some (if tb.kind.brOff ≤ b ∧ b < tb.kind.brOff + 4 then
            u32Byte ((br + off) % 2 ^ 32) (b - tb.kind.brOff)
          else (m.dmem.get? (WalkMem.rowAddr (hr p) tb.kind.size i + BitVec.ofNat 64 b)).getD 0) := by
  obtain ⟨h1, h2, h3⟩ := (partRows_eq h hR).2 p hp i hi
  obtain ⟨e1, e2⟩ := partGeo h hp (hR p hp)
  have hc : i / 16384 < (hr p).chunks.length := by rw [← e1]; exact h1
  have ea : G.src tb p (i / 16384) + BitVec.ofNat 64 (tb.kind.size * (i % 16384)) =
      WalkMem.rowAddr (hr p) tb.kind.size i := by
    unfold WalkMem.rowAddr
    rw [(e2 _ hc).1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
  obtain ⟨pc, br, off, w1, w2, -, w3, w4⟩ := h.rows tb p hp _ h1 _ h2
  rw [ea] at w1 w2
  refine ⟨pc, br, off, w1, w2, w3, fun b hb ↦ ?_⟩
  have hE : ((List.range p).map N).sum + i < (G.Q tb).rowsBefore G.P 0 := by
    rw [(partRows_eq h hR).1 _ (Nat.le_refl _)]
    have hmono : ∀ P, p < P → ((List.range p).map N).sum + N p ≤ ((List.range P).map N).sum := by
      intro P
      induction P with
      | zero => intro h; omega
      | succ P ih =>
        intro h
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
        · have := ih h
          omega
        · exact Nat.le_refl _
    have := hmono _ hp
    omega
  have := hT.rows (G.start tb + (((List.range p).map N).sum + i)) (Nat.le_add_right _ _)
    (Nat.add_lt_add_left hE _) b hb
  refine this.trans (congrArg some ?_)
  have hb' := w4 b hb
  rw [ea, Nat.add_assoc, h3] at hb'
  exact hb'

/-- **A field of an appended row** off the bytecode count is the part's. -/
theorem app_field (h : AppendCallPre rt S Sw Sd G m)
    (hR : ∀ p < G.P, RowsAt m.dmem (G.rs p + BitVec.ofNat 64 tb.H) (hr p) (N p)) {hc : VecHdr} {cp : Nat → BitVec 64}
    {d' : DataMem} (hT : TabOut tb G m hc cp d') {p i : Nat} (hp : p < G.P) (hi : i < N p)
    {o n v : Nat} (hle : o + n ≤ tb.kind.size) (hbr : o + n ≤ tb.kind.brOff ∨ tb.kind.brOff + 4 ≤ o)
    (hw : WordAt m.dmem (WalkMem.rowAddr (hr p) tb.kind.size i + BitVec.ofNat 64 o) n v) :
    WordAt d' (ProverAsm.Runtime.rowAddr tb.kind cp (G.start tb + (((List.range p).map N).sum + i)) +
      BitVec.ofNat 64 o) n v := by
  obtain ⟨_, _, _, _, _, _, hb⟩ := app_row h hR hT hp hi
  refine WalkMem.WordAt.of_shift hw fun k hk ↦ ?_
  have e : ∀ a : BitVec 64, a + BitVec.ofNat 64 o + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (o + k) := fun a ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e, e, hb (o + k) (by omega), ite_eq_right (by omega)]
  have := hw.1 k hk
  rw [e] at this
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 this
  rw [hx]
  rfl

/-- **An appended row's bytecode count** is the part's plus the part's offset at the row's pc. -/
theorem app_count (h : AppendCallPre rt S Sw Sd G m)
    (hR : ∀ p < G.P, RowsAt m.dmem (G.rs p + BitVec.ofNat 64 tb.H) (hr p) (N p)) {hc : VecHdr} {cp : Nat → BitVec 64}
    {d' : DataMem} (hT : TabOut tb G m hc cp d') {p i : Nat} (hp : p < G.P) (hi : i < N p)
    {pc br off : Nat}
    (h1 : WordAt m.dmem (WalkMem.rowAddr (hr p) tb.kind.size i + BitVec.ofNat 64 tb.kind.pcOff) 4 pc)
    (h2 : WordAt m.dmem (WalkMem.rowAddr (hr p) tb.kind.size i + BitVec.ofNat 64 tb.kind.brOff) 4 br)
    (h3 : WordAt m.dmem (G.op p + BitVec.ofNat 64 (4 * pc)) 4 off) :
    WordAt d' (ProverAsm.Runtime.rowAddr tb.kind cp (G.start tb + (((List.range p).map N).sum + i)) +
      BitVec.ofNat 64 tb.kind.brOff) 4 ((br + off) % 2 ^ 32) := by
  obtain ⟨pc', br', off', w1, w2, w3, hb⟩ := app_row h hR hT hp hi
  obtain rfl : pc = pc' := h1.2.symm.trans w1.2
  obtain rfl : br = br' := h2.2.symm.trans w2.2
  obtain rfl : off = off' := h3.2.symm.trans w3.2
  have hs : tb.kind.brOff + 4 ≤ tb.kind.size := by cases tb <;> decide
  refine wordAt_of_digits (by omega) fun k hk ↦ ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hb _ (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  rfl

end

end

#guard_axioms app_field
#guard_axioms app_count

end ProverX64V3Clmul.Execute.SegRun.Top
