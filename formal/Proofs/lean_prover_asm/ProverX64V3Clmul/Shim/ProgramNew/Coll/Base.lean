module

public import ProverX64V3Clmul.Shim.ProgramNew.Coll.Mem

/-!
# `Program::new`: the base regions and the blocks the function holds

At a cut built by `mk` (`Cuts.lean`), each of the eleven base regions is the frame or bytes the
function only reads (`base_cases`): the slot, the compiled program, the GOT slots, `TABLES`, the
jump tables. A block the function holds (in `RtIn`'s `nb`) is apart from all of them
(`apart_base`): its bytes were the runtime's or not data memory at the entry.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Coll

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

/-- A cut with the base regions and label regions of `mk`. -/
def BaseOk (c : Cut2) : Bool := c.rs.take 11 == baseRs && c.labels == labsIdx

/-- The `n` bytes from `x` and from `y`, with no byte in common, are apart. -/
theorem apart_of_bytes {x y : BitVec 64} {n m : Nat} (hx : NoWrap x n) (hy : NoWrap y m)
    (hn : 0 < n) (hm : 0 < m) (h : ∀ i < n, ¬InRange y m (x + BitVec.ofNat 64 i)) : Apart x n y m := by
  unfold NoWrap at hx hy
  unfold Apart
  by_contra hc
  rcases Nat.lt_or_ge x.toNat y.toNat with hl | hl
  · refine h (y.toNat - x.toNat) (by omega) ?_
    rw [inRange_iff hy, toNat_add_ofNat _ _ (by omega)]
    omega
  · refine h 0 (by omega) ?_
    rw [inRange_iff hy, toNat_add_ofNat _ _ (by omega)]
    omega

theorem baseRs_get : ∀ r (hr : r < labs.length), baseRs[r + 3]? = some (18 + r, labs[r].2) := by
  decide

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {cbs : List UInt8}
  {prog : List ProverAsm.Model.Execute.Op} {hints : List (Nat × List ProverAsm.Model.Execute.RHint)}
  {cbl : List HeapBlock} {m0 : MachineData} {k : Nat} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **A base region** is the frame (on the call's stack) or bytes the function only reads. -/
theorem base_cases (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz (Out σ0 S m0) (Hp σ0 m0) c P g st) (hc : BaseOk c = true) {r : Nat}
    (hr : r < 11) {b : BitVec 64} {n : Nat} (hb : (c.regions g)[r]? = some (b, n)) :
    (∀ i < n, scratchRet m0 S (b + BitVec.ofNat 64 i)) ∨ ∀ i < n, Mine σ0 S m0 (b + BitVec.ofNat 64 i) := by
  simp only [BaseOk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨hrs, hl⟩ := hc
  have hrs' : c.rs[r]? = baseRs[r]? := by rw [← hrs, List.getElem?_take_of_lt hr]
  rw [Cut.regions_get, hrs'] at hb
  have hlab : ∀ j (hj : j < labs.length), c.labels.lookup labs[j].1 = some (3 + j) := by
    intro j hj
    rw [hl]
    revert j
    decide
  have hg : ∀ j (hj : j < labs.length), g (18 + j) = (Kraken.label! labs[j].1).toBitVec := by
    intro j hj
    refine base_ghost hA (r := 3 + j) (n := labs[j].2) ?_ (hlab j hj)
    rw [← List.getElem?_take_of_lt (show 3 + j < 11 by revert j; decide), hrs]
    revert j
    decide
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  match r, hr with
  | 0, _ =>
    simp only [baseRs, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine .inl fun i hi => frame_stack hpre hS ?_ ?_ <;>
      rw [base17 hA, toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega),
        toNat_sub_ofNat (by omega)] <;> omega
  | 1, _ =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [show g Reg64.rdi.idx = reg m0 .rdi from hA.fixed.regs .rdi]
    exact .inr fun i hi => res_mine hpre hi
  | 2, _ =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [show g Reg64.rsi.idx = reg m0 .rsi from hA.fixed.regs .rsi]
    exact .inr fun i hi => cp_mine hpre hi
  | r + 3, hr =>
    have hj : r < labs.length := by simp [labs, gotLabs, gotSyms]; omega
    rw [baseRs_get r hj] at hb
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hg r hj]
    refine .inr fun i hi => ?_
    match r, hj with
    | 0, _ => exact got_mine hpre (l := "calloc") (by decide) hi
    | 1, _ => exact got_mine hpre (l := "malloc") (by decide) hi
    | 2, _ => exact got_mine hpre (l := "free") (by decide) hi
    | 3, _ => exact got_mine hpre (l := "memcpy") (by decide) hi
    | 4, _ => exact got_mine hpre (l := "memmove") (by decide) hi
    | 5, _ => exact (tables_safe hpre hi).1
    | 6, _ => exact (jt_safe hpre (t := jumpTables[0]) (by simp)
        (by simpa [labs, gotLabs, gotSyms, jumpTables] using hi)).1
    | 7, _ => exact (jt_safe hpre (t := jumpTables[1]) (by simp)
        (by simpa [labs, gotLabs, gotSyms, jumpTables] using hi)).1

/-- **A block the function holds is apart from a base region.** -/
theorem apart_base (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz (Out σ0 S m0) (Hp σ0 m0) c P g st) (hc : BaseOk c = true) {nb : List HeapBlock}
    {d : MachineData} (hrt : RtIn rt σ0 m0 nb d) {x : HeapBlock} (hx : x ∈ nb) {r : Nat} (hr : r < 11)
    {b : BitVec 64} {n : Nat} (hb : (c.regions g)[r]? = some (b, n)) (hnw : NoWrap b n) (hn : 0 < n) :
    Apart x.1 x.2 b n := by
  obtain ⟨-, σ, hrt', -, -, -, how, hnf⟩ := hrt
  have hl := (how.2 x hx).2.1
  have hxnw := (hrt'.2.1.1.2.2 x hl).2.1
  refine apart_of_bytes hxnw hnw (how.2 x hx).1 hn fun i hi hin => ?_
  obtain ⟨j, hj, he⟩ := off_of_inRange hnw hin
  rcases base_cases hpre hS hA hc hr hb with h | h
  · exact live_off_stack hpre hnf hl hi (he ▸ h j hj)
  · have hm := h j hj
    rw [← he] at hm
    rcases (how.2 x hx).2.2 i hi with ho | hu
    · exact hm.2.1 ho
    · have := hm.1; rw [Option.isNone_iff_eq_none.mp hu] at this; simp at this

end

end


/-! ## The phases across writes on the stack -/

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

omit [Host] in
theorem mem_nb_vec {extra : List HeapBlock} {g : Nat → BitVec 64} {d : MachineData} {cj : Nat}
    {b : HeapBlock} (hb : b ∈ extra) :
    b ∈ (g 31, 128 * r.prog.length) :: bytecodeBlocks d.dmem (nBlk r.prog.length) (g 65).toNat cj ++
      extra := List.mem_cons_of_mem _ (List.mem_append_right _ hb)

/-- **`PhaseG` across writes on the stack.** -/
theorem phaseG_stack (hr : r.Ok rt S) {cj : Nat} {ex : List HeapBlock} {g : Nat → BitVec 64}
    {d d' : MachineData} (h : PhaseG rt r cj ex g d) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df)
    (hR : ∀ a, R a → scratchRet r.m0 S a) : PhaseG rt r cj ex g d' := by
  obtain ⟨hb, h2⟩ := h
  have hrt := hb.2.2.2.2.2.2.2.2.2.2
  exact ⟨blkG_congr hb (RtIn.agree hr.2 hrt hs hR) (RtIn.stack hr.2 hrt hs hk hdf hR), h2⟩

/-- **`VecG` across writes on the stack.** -/
theorem vecG_stack (hr : r.Ok rt S) {cj : Nat} {es : List (Nat × Nat × Nat × Nat)}
    {g : Nat → BitVec 64} {d d' : MachineData} (h : VecG rt r cj es g d) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df)
    (hR : ∀ a, R a → scratchRet r.m0 S a) : VecG rt r cj es g d' := by
  obtain ⟨hp, he, h77, hL, hm, hnw⟩ := h
  have hrt := hp.1.2.2.2.2.2.2.2.2.2.2
  have ha := RtIn.agree hr.2 hrt hs hR
  have hbuf : ∀ i < 32 * es.length, d'.dmem.get? (g 73 + BitVec.ofNat 64 i) =
      d.dmem.get? (g 73 + BitVec.ofNat 64 i) := by
    intro i hi
    have hc : es.length ≠ 0 := by omega
    have := ha _ (mem_nb_vec (List.mem_append_right _ (mem_vecBlock hc))) i
      (by simp only; omega)
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  refine ⟨phaseG_stack hr hp hs hk hdf hR, elems_congr he fun i hi => ?_, h77, hL,
    mapped_congr hm hbuf, hnw⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact hbuf i hi

end

end ProverX64V3Clmul.Shim.ProgramNew.Coll
