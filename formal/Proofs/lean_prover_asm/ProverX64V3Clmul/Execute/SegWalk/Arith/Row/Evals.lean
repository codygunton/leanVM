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

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Row
