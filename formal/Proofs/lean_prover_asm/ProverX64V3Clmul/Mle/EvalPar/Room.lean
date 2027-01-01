module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Mle.EvalPar.Closed
public import ProverX64V3Clmul.Mle.FillTab.Small

/-!
# `mle_eval_par` with room in the heap (x86-64)

`mleEvalPar_room`: on the sizes of a table that `mle_eval_par` evaluates itself (`ParFits`, not `SmallTable`), for fewer
than `26` coordinates and `2^56` threads, its run stops only when one of its four allocations fails, which only `Full`
allows. The allocations take the runtime from `rt0` through `rt1`, `rt2` and `rt3` to `rt`. Both `fill_eq_table` calls
have
fewer than `16` coordinates, so they allocate nothing (`fill_small`), and a claim of the rows' job allocates nothing.
-/

namespace ProverX64V3Clmul.Mle.EvalPar

open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime hiding Disp
open ProverAsm.Contract.Commit.MleEvalPar ProverAsm.Contract.Commit.Room
open ProverX64V3Clmul.Mle.FillTab (fill_small)
open ProverX64V3Clmul.Mle.PackedEq (packed_eq_specIn)

public section

/-- **`mle_eval_par` from the runtime `rt0` to `rt`**, from the placed code of the functions it runs. The callees have
the stacks of `mleEvalPar_in_libc`. -/
theorem mleEvalPar_room [Host] {km kt kr kp kf kd : Nat}
    (hpm : Placed ProverX64V3Clmul.Field.MultilinearMleEvalPar.code km)
    (hpt : Placed ProverX64V3Clmul.Pool.Closure0Closure1.code kt)
    (hpr : Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code kr)
    (hpp : Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp)
    (hpf : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf)
    (hpd : Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd)
    {rt0 rt1 rt2 rt3 rt : Runtime} {Full : Prop} {S0 S : Nat} {tb cell : BitVec 64} {off T len n : Nat}
    (hok : ParFits len n) (hbig : ¬ SmallTable len n) (hn : n < 26) (hT : FewThreads T)
    (h01 : Weaker rt0 rt1) (h12 : Weaker rt1 rt2) (h23 : Weaker rt2 rt3) (h3 : Weaker rt3 rt)
    (hm1 : MallocTo rt0 rt1 Full S0 (24 * 2 ^ min n 10))
    (hp2 : PosixMemalignTo rt1 rt2 Full S0 64 (192 * (2 ^ min n 10 / 8)))
    (hm3 : MallocTo rt2 rt3 Full S0 (24 * 2 ^ (n - min n 10)))
    (hp4 : PosixMemalignTo rt3 rt Full S0 128 (128 * T))
    (hfit : rt.budget ≤ S0) (hfree2 : FreeSpec rt2 S0) (hfree : FreeSpec rt S0)
    (htls : TlsGetAddrSpec rt S0 tb)
    (hplt : PltJmp "__tls_get_addr")
    (hdr : ProverX64V3Clmul.Pool.MleEvalPar.MleDrain rt (claimStack S0) cell off) (hS : closedStack S0 ≤ S) :
    MleEvalParSpecIn (fun st ↦ Full ∧ AllocStop st) rt0 rt S cell tb off T len n := by
  obtain ⟨h24, h0t, -, h0c, -, h160, -⟩ := closed_budget S0
  exact mleEvalPar_run (G := fun _ _ ↦ Full) (St := max S0 24) (Sd := claimStack S0) hpm hpt hpr (h01.trans h12) h23 h3
    (fun h ↦ absurd h hbig)
    (fun pool wp sc thr r _ _ hr ↦ packed_eq_specIn (G := fun _ _ ↦ Full) hpp h01 h12 (hr ▸ (hm1.up h0c).via) (fun _ ↦ hr ▸ (hp2.up h0c).via)
      (hfree2.up h0c) (fill_small hpf hpd (by omega)) fun _ _ _ _ _ hf _ h ↦ ⟨hf, h.alloc⟩)
    (fun pool wp sc thr r _ _ hr ↦ fill_small hpf hpd (by omega))
    (hm3.up h0c).via (hp4.up h0c).via (hfree.up h0c) (htls.up h0c) hplt (htls.up h0t) (Nat.le_trans hfit h0t) h24
    (Nat.le_refl _) hdr (Nat.le_refl _) hS h160 (fun h ↦ absurd hok h) (fun _ h ↦ absurd hT h.not_few)
    fun _ _ _ _ _ hf _ h ↦ ⟨hf, h.alloc⟩

end

#guard_axioms ProverX64V3Clmul.Mle.EvalPar.mleEvalPar_room

end ProverX64V3Clmul.Mle.EvalPar
