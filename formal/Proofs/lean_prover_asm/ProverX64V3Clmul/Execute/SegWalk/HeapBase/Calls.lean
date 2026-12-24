module

public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Kit

/-!
# `heap_base::<Segment>` (x86-64): a call's leaf

A walk from a body state that ends at a call with RSP at the frame's base, the segment and the
result still in R12 and R14, and only the return address written (`callOk`, checked on each leaf's
state in `Walks`): `Body0.callLeaf` gives what `Body0.callPre` and `Body0.ofCall` take;
`henv_reg_ptr` a register at a region's base.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.HeapBase

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegMem)

public section

variable [Kraken.Labels] {c : Ctx} {σ1 : RtState} {h1 : SegHdrs} {s1 : SegMem GPow}
  {tb1 : Option GPowHdr} {st : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat}
  {rt0 : BitVec 64}

omit [Kraken.Labels] in
theorem callOk_iff {S : SState} : callOk S = true ↔
    S.reg .rsp = some (.ptr 0 0) ∧ S.reg .r14 = some (.ptr 2 0) ∧
      ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 8 := by
  simp only [callOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq]
  tauto

/-- **A call's leaf** from a body state: RSP 80 below the entry's, memory the body state's but the
return address, the result in R14, the direction flag clear. -/
theorem Body0.callLeaf (P : c.Pre) (B : Body0 c σ1 h1 s1 tb1 st) {S' : SState} {st1 : MachineData}
    (hwf : (henv c.F c.sa c.out st rs ro (fun _ ↦ 0) rt0).WFRo)
    (hm : Match (henv c.F c.sa c.out st rs ro (fun _ ↦ 0) rt0) S' st1) (hok : callOk S' = true) :
    rspOf st1 = c.R - 80#64 ∧ st1.df = false ∧ Kept st.dmem st1.dmem ∧
      SameOutside st.dmem st1.dmem (InRange (c.R - 80#64) 8) ∧ reg st1 .r14 = c.out := by
  obtain ⟨hrsp, hr14, hw⟩ := callOk_iff.1 hok
  have hF := P.F_toNat
  have htop := P.top
  have hT := P.T80'
  have hptr : ∀ {r : Reg64} {i : Nat} {b : BitVec 64},
      (henv c.F c.sa c.out st rs ro (fun _ ↦ 0) rt0).base i = b → S'.reg r = some (.ptr i 0) →
      reg st1 r = b := by
    intro r i b hb h
    show st1.regs.get64 r = b
    rw [hm.regs r _ h]
    show _ + BitVec.ofInt 64 0 = _
    rw [hb, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hnwF : NoWrap c.F 8 := by unfold NoWrap; rw [hF]; omega
  refine ⟨hptr henv_base0 hrsp, hm.df.trans B.df, hm.kept_ro hwf, fun p hp ↦ ?_,
    hptr henv_base2 hr14⟩
  refine hm.get?_mem0_ro hwf fun ⟨w, hwm, b, sz, hbs, h1, h2⟩ ↦ hp ?_
  obtain ⟨hr, hn⟩ := hw w hwm
  rw [hr] at hbs
  simp only [Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbs
  obtain ⟨rfl, rfl⟩ := hbs
  rw [ProverX64V3Clmul.Execute.SegWalk.inRange_toNat hnwF]
  omega

/-- **A register at a region's base** at a leaf. -/
theorem henv_reg_ptr {F sa out : BitVec 64} {st st1 : MachineData} {S' : SState}
    (hm : Match (henv F sa out st rs ro (fun _ ↦ 0) rt0) S' st1) {r : Reg64} {i : Nat} {b : BitVec 64}
    (hb : (henv F sa out st rs ro (fun _ ↦ 0) rt0).base i = b) (h : S'.reg r = some (.ptr i 0)) :
    reg st1 r = b := by
  show st1.regs.get64 r = b
  rw [hm.regs r _ h]
  show _ + BitVec.ofInt 64 0 = _
  rw [hb, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

end

end ProverX64V3Clmul.Execute.SegWalk.HeapBase
