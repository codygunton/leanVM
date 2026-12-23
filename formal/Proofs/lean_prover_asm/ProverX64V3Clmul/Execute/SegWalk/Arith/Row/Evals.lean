module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Plan
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Arith
public import ProverX64V3Clmul.Pool.Fixups.Common

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: the code's values at the cuts

- `rsp_at`: RSP `R` at a cut;
- `loads`: the segment's words the code loads, the machine's;
- `inLim_one`: a write range of a region as an address range;
- `own_evals`: the own test's conditions as numbers;
- `slotAddr_eval`, `used_word`: the page table's slot, `used`'s new word.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads (SegLoads low32_ofNat ult32 below_eval
  past_eval page_eval shr16)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (toNat_ofNat_lt)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {k : Nat} {r : RC}

namespace RC

/-- **RSP `R` at a cut** whose RSP is region 0's `8`. -/
theorem rsp_at {A : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = rs0 ++ more)
    (hrsp : A.S.reg .rsp = some (.ptr 0 8)) {Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At k A Q g st) :
    rspOf st.data = r.c.R := by
  show st.data.regs.get64 .rsp = _
  rw [hA.m.regs .rsp _ hrsp]
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
  rw [(base_gh (k := k) hrs hA.p.1).1]
  exact BitVec.sub_add_cancel _ _

/-- **The segment's words** at a cut, the machine on its segment. -/
theorem loads {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = rs0 ++ more)
    {g : Nat → BitVec 64} (hg : r.Gh g) {d : MachineData} {σc : RtState} {hc : SegHdrs}
    {sc : SegMem GPow} {tbc : Option GPowHdr}
    (H : SegHeld σc d.dmem r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc) :
    SegLoads (B.envAt k g d) hc sc r.c.pgt r.c.n :=
  Reads.segLoads H (base_gh (k := k) hrs hg).2.1

/-- The cell below `2^32`. -/
theorem ac_lt (P : r.Pre) : r.ac < 2 ^ 32 := by
  have := P.pre.acLt
  rw [show ProverAsm.Model.Execute.maxCells = 268435456 from rfl] at this
  omega

end RC

omit [Host] in
/-- **A write range of a region** as an address range. -/
theorem inLim_one {env : Env} {j lo hi sz : Nat} {b : BitVec 64}
    (hb : env.regions[j]? = some (b, sz)) (hnw : NoWrap b sz) (hhi : hi ≤ sz) {a : BitVec 64}
    (ha : InLim env [(j, lo, hi)] a) : InRange (b + BitVec.ofNat 64 lo) (hi - lo) a := by
  obtain ⟨q, hq, b', sz', hb', h1, h2⟩ := ha
  rw [List.mem_singleton] at hq
  subst hq
  rw [hb] at hb'
  simp only [Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  dsimp only at h1 h2
  have e : (b + BitVec.ofNat 64 lo).toNat = b.toNat + lo := by
    unfold NoWrap at hnw
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by unfold NoWrap at *; rw [e]; omega), e]
  omega

/-- **The own test's conditions and the page test**, as numbers. -/
theorem own_evals {env : Env} {hc : SegHdrs} {sc : SegMem GPow} {pgt : BitVec 64} {n ac : Nat}
    (L : SegLoads env hc sc pgt n) (h30 : env.vars 30 = BitVec.ofNat 64 ac) (hac : ac < 2 ^ 32) :
    (SBool.and (.not (.cmp .ult .W32 (.load 1 224 4) (.var 30)))
        (.not (.cmp .eq .W32 (.load 1 224 4) (.var 30)))).eval env = decide (ac < sc.seg.own.1.1) ∧
      (SBool.cmp .ult .W32 (.var 30) (.load 1 228 4)).eval env = decide (ac < sc.seg.own.1.2) ∧
      (SBool.and (.not (.cmp .ult .W32 (.load 1 232 4) (.var 30)))
        (.not (.cmp .eq .W32 (.load 1 232 4) (.var 30)))).eval env = decide (ac < sc.seg.own.2.1) ∧
      (SBool.not (.cmp .ult .W32 (.var 30) (.load 1 236 4))).eval env =
        decide (sc.seg.own.2.2 ≤ ac) ∧
      (SBool.not (.cmp .ult .W64 (.bin .shr .W32 (.var 30) (.lit 16)) (.load 1 80 8))).eval env =
        !decide (ac / pageCells < n) := by
  obtain ⟨l1, l2, l3, l4, -, l6, -, -, -, -, -, -, b1, b2, b3, b4, b5, -⟩ := L
  have he : NativeRustcX64.Sym.low .W32 ((Sym.var 30).eval env) = BitVec.ofNat 32 ac := by
    show NativeRustcX64.Sym.low .W32 (env.vars 30) = _
    rw [h30]; exact low32_ofNat ac
  refine ⟨below_eval l1 he b1 hac, ?_, below_eval l3 he b3 hac, past_eval l4 he b4 hac, ?_⟩
  · simp only [SBool.eval]
    exact ult32 he (by rw [l2]; exact low32_ofNat _) hac b2
  · have hp := page_eval (e := .var 30) h30 l6 hac b5
    simp only [SBool.eval] at hp ⊢
    rw [hp]

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Row
