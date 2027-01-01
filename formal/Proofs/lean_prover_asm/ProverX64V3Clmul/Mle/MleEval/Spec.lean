module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Mle.MleEval.PathB
public import ProverX64V3Clmul.Mle.MleEval.PathC

/-!
# `mle_eval`'s contract (x86-64)

`mleEval_specIn`: `MleEvalSpecIn`, from `mle_eval`'s entry (`head`) through its three paths, no
coordinate (`pathA`), one or two (`pathB`), three or more (`pathC`), under its callees' contracts
(`malloc`, `free`, `fold_ladder`, and `packed_eq` for every dispatch of the thread), with
`evalStack Sc` bytes of stack. The runtime's live blocks each have a byte (`LivePos`), from `RtPre`'s
`LiveMapped` (`livePos_of_liveMapped`).
-/

namespace ProverX64V3Clmul.Mle.MleEval

open NativeRustcX64 LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime ProverAsm.Statement
  ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.MleEvalPar (MleEvalSpecIn)
open ProverAsm.Contract.Commit.Room (MallocVia)
open ProverX64V3Clmul.Field.MultilinearMleEval (code)
open ProverX64V3Clmul.Mle.FillTab (mleDisp)
open ProverX64V3Clmul.Mle.FoldLadder (FoldLadderSpec)
open ProverX64V3Clmul.Mle.PackedEq (PackedEqIn)

public section

variable [Host] {k : Nat}

/-- **`mle_eval`'s contract** (`MleEvalSpecIn`), under `packed_eq`'s for every dispatch of the thread
whose block is `tb`, `SCRATCH` at `off`. The run stops as `Stp` says: in `packed_eq`, after a failed `malloc` of its own (`mleCalls`), or at the
assertion on the table's size. -/
theorem mleEval_specIn (hp : Placed code k) {rt : Runtime} {S Sc : Nat} {cell tb : BitVec 64} {off T len n : Nat}
    {G : Label → MachineState → Prop} {Stp : MachineState → Prop}
    (hPE : ∀ pool wp (sc : Scratches) thr, sc.tbs 0 = tb → sc.off = off → ∀ r, PackedEqIn Stp rt rt Sc (mleDisp T pool wp cell sc thr) r)
    (hmal : ∀ n, 0 < n → MallocVia rt rt (G "malloc") Stp Sc n) (hNam : FailNames G Stp (mleCalls k))
    (hfold : FoldLadderSpec rt Sc) (hfree : FreeSpec rt Sc)
    (hS : evalStack Sc ≤ S) (hSc : 160 ≤ Sc) (hbad : len ≠ 2 ^ n → ∀ st, AtStop st → Stp st) :
    MleEvalSpecIn Stp rt S cell tb off T len n := by
  intro σ pool wp sc table point htb hoff hlenE hnE m0 hpre
  subst hlenE hnE
  have hpre0 := hpre
  obtain ⟨-, hal, hrt, -, -, hlen, -, hpl, hle, -⟩ := hpre0
  unfold evalStack at hS
  have hst := hrt.1
  have hpos : LivePos σ := livePos_of_liveMapped hrt.2.2.1.2.2
  have hst160 : StackOk m0 160 := ⟨by have := hst.1; omega, hst.2.1, fun i hi ↦ by
    have := hst.2.2 (S - 160 + i) (by omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 160 + i) =
      rspOf m0 - BitVec.ofNat 64 160 + BitVec.ofNat 64 i by bv_omega] at this⟩
  exact head hp hst160 hal (by rw [hpl]; exact hle)
    (fun _ h hd ↦ .inr (hbad (fun hc ↦ hd (by rw [hlen, hpl]; exact hc)) _ h))
    (fun _ H h0 ↦ pathA hp (by omega) hpre H h0)
    (fun _ H h1 h2 ↦ pathB hp hmal hNam hfold (by omega) hpre H h1 h2)
    (fun _ H h3 ↦ pathC hp (hPE pool wp sc σ.thr htb hoff) hmal hNam hfold hfree hS hSc hpos hpre H h3)

end

#guard_axioms ProverX64V3Clmul.Mle.MleEval.mleEval_specIn

end ProverX64V3Clmul.Mle.MleEval
