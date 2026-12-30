module

public import ProverAsm.Commit.X64.Ood.Append
public import ProverAsm.Commit.X64.Ood.Join
public import ProverAsm.Heavy
public meta import ProverAsm.Commit.X64.Ood.Walks

/-!
# `ood_sample`'s run, under its callees' contracts

The fragment's cuts chained: from the start (`start_at`) `sample_vec` (`sv_call`), `mle_eval_par` (`me_call`), the
grind check and `duplex` (`cM_step`), the store (`cJ_step`), `do_reserve_and_handle` when the proof is full
(`res_call`, `cR_step`), the append to the stop (`cW_run`). The callees' contracts are hypotheses, each with its
stack budget `Sr + 8 ≤ S`. The end is `OodEnd`, which gives `OodPost`.
-/

namespace ProverAsm.Commit.X64.Ood

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.TranscriptTier (DuplexSpec ReserveSpec duplexStack)
open ProverAsm.Contract.Commit.MleEvalPar
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

public section

theorem pw_weak [Kraken.Labels] {rt rt' : Runtime} (hw : ProverAsm.Contract.Commit.Room.Weaker rt rt') {S : Nat}
    {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {sponge : Sponge} {proof : List UInt8}
    {buf : BitVec 64} {cap0 : Nat} {stack : List K} {m0 : MachineData} {g : Nat → BitVec 64} {d : MachineData}
    (h : PW rt S σ0 T pool wp cell sc sponge proof buf cap0 stack m0 g d) :
    PW rt' S σ0 T pool wp cell sc sponge proof buf cap0 stack m0 g d :=
  let ⟨σ, l, p, zc, zp, pv, hR, hr⟩ := h
  ⟨σ, l, p, zc, zp, pv, ⟨dispatchRt_weak hw hR.1, hR.2⟩, hr⟩

/-- **`ood_sample`'s run from the runtime `rt0` to `rt3`**: at `prove_execution`'s site (`proveOodLoc`), from directive
3677 to 3748 of the code placed at `k`, under the contracts of its callees, each called with `Sr + 8 ≤ S` bytes of stack
(`duplex` with its own). `sample_vec` takes the runtime to `rt1`, `mle_eval_par` to `rt2`, and
`do_reserve_and_handle` to `rt3`. The code between the calls does not panic, so the run stops only where a callee does
(`Stp`). -/
theorem ood_runIn [Host] {k : Nat} (hp : Placed code k) {rt0 rt1 rt2 rt3 : Runtime} {S Sr : Nat} {cell : BitVec 64}
    {Stp : MachineState → Prop} {B : Nat → Prop} (hw1 : ProverAsm.Contract.Commit.Room.Weaker rt0 rt1)
    (hw2 : ProverAsm.Contract.Commit.Room.Weaker rt1 rt2) (hw3 : ProverAsm.Contract.Commit.Room.Weaker rt2 rt3)
    (hS8 : 8 ≤ S) (hSr : Sr + 8 ≤ S) (hDS : duplexStack + 8 ≤ S) (hDup : DuplexSpec)
    {σ0 : RtState} {T : Nat} {pool wp : BitVec 64} {sc : Scratches} {sponge : Sponge} {proof : List UInt8}
    {buf : BitVec 64} {cap0 : Nat} {stack : List K} {m0 : MachineData}
    (hsv : ProverAsm.Transcript.X64Tier.SampleVec.CallSpecIn Stp rt0 rt1 Sr (proveOodLoc.logN m0))
    (hmle : MleEvalParSpecIn Stp rt1 rt2 Sr cell (sc.tbs 0) sc.off T stack.length (proveOodLoc.logN m0))
    (hRS : ∀ σ h, h.cap.toNat = cap0 → cap0 < proof.length + 24 →
      ProverAsm.Runtime.X64.ReserveFs.ReserveIn Stp B rt2 rt3 Sr σ h proof.length 24)
    (h : OodPre rt0 S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 3748) ∧
      OodEnd rt3 S σ0 T pool wp cell sc sponge proof buf cap0 stack m0 st.data) ∨ Stp st)
      ⟨m0, Host.addrOf (k + 3677)⟩ := by
  have h1 := oodPre_weak hw1 h
  have h2 := oodPre_weak hw2 h1
  have h3 := oodPre_weak hw3 h2
  have hW : ∀ g' st', At2 k m0 8 (OutO S σ0 pool wp T sc buf cap0 m0) (fun _ _ => False) cW
      (PW rt3 S σ0 T pool wp cell sc sponge proof buf cap0 stack m0) g' st' (rl1 σ0 T sc buf cap0) →
      Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 3748) ∧
        OodEnd rt3 S σ0 T pool wp cell sc sponge proof buf cap0 stack m0 st.data) ∨ Stp st) st' :=
    fun _ _ hA => (cW_run h3 hS8 hp hA).mono fun _ h => .inl h
  have hW2 : ∀ g' st', At2 k m0 8 (OutO S σ0 pool wp T sc buf cap0 m0) (fun _ _ => False) cW
      (PW rt2 S σ0 T pool wp cell sc sponge proof buf cap0 stack m0) g' st' (rl1 σ0 T sc buf cap0) →
      Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 3748) ∧
        OodEnd rt3 S σ0 T pool wp cell sc sponge proof buf cap0 stack m0 st.data) ∨ Stp st) st' :=
    fun _ _ hA => hW _ _ ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, pw_weak hw3 hA.p⟩
  have hJ : ∀ g' st', At2 k m0 8 (OutO S σ0 pool wp T sc buf cap0 m0) (fun _ _ => False) cJ
      (PJ rt2 S σ0 T pool wp cell sc sponge proof buf cap0 stack m0) g' st' (rl0 σ0 T sc) →
      Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 3748) ∧
        OodEnd rt3 S σ0 T pool wp cell sc sponge proof buf cap0 stack m0 st.data) ∨ Stp st) st' :=
    fun _ _ hA => cJ_step hp h2 hS8 hA (fun _ _ hlf hm hpc hret =>
      (res_call hw3 h2 hS8 hSr hRS hA hlf hm hpc hret).bind
        fun _ hs => hs.elim (fun hA2 => cR_step h3 hS8 hp hA2 hW) fun hs => .done _ (.inr hs)) hW2
  have hA0 := start_at (k := k) (P := P0 m0) (H := fun _ _ => False) h hS8
    (fun _ hp => outO_not (S := S) (σ0 := σ0) (pool := pool) (wp := wp) (T := T) (sc := sc) (buf := buf)
      (cap0 := cap0) hp) rfl
  refine c0_step hp hA0 fun st1 hm hpc hret => (sv_call hw1 h hSr hsv hA0 hm hpc hret).bind fun _ hs => ?_
  rcases hs with hS | hs
  · refine cS_step hp hS fun st3 hm3 hpc3 hret3 => (me_call hw2 h1 hS8 hSr hmle hS hm3 hpc3 hret3).bind fun _ h4 => ?_
    rcases h4 with hM | h4
    · exact cM_step hp h2 hS8 hM hDS hDup hJ
    · exact .done _ (.inr h4)
  · exact .done _ (.inr hs)

/-- **`ood_sample`'s run**, `OodSpec` with `OodEnd`. A stop is a failed allocation when the proof is short, the
threads are few, and the stack fits (`ParFits`): at `prove_execution`'s site (`proveOodLoc`), from directive 3677 to
3748 of the code placed at `k`, under the contracts of its callees `sample_vec`, `mle_eval_par`, `duplex` and
`do_reserve_and_handle`, each called with `Sr + 8 ≤ S` bytes of stack (`duplex` with its own). -/
theorem ood_run [Host] {k : Nat} (hp : Placed code k) {rt : Runtime} {S Sr : Nat} {cell tb : BitVec 64} {off : Nat}
     (hS8 : 8 ≤ S) (hSr : Sr + 8 ≤ S) (hDS : duplexStack + 8 ≤ S)
    (hsv : ProverAsm.Transcript.X64Tier.SampleVec.CallSpec rt Sr) (hmle : MleEvalParSpecAlloc rt Sr cell tb off)
    (hDup : DuplexSpec) (hRS : ProverAsm.Runtime.X64.ReserveFs.ReserveGrowSpec rt Sr) :
    ∀ σ T pool wp (sc : Scratches) sponge proof buf cap0 stack, sc.tbs 0 = tb → sc.off = off →
      ∀ m, OodPre rt S σ T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m →
        Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 3748) ∧
          OodEnd rt S σ T pool wp cell sc sponge proof buf cap0 stack m st.data) ∨
          AllocStopIf (proof.length < 2 ^ 61 ∧ FewThreads T ∧ ParFits stack.length (proveOodLoc.logN m)) st)
          ⟨m, Host.addrOf (k + 3677)⟩ := by
  intro σ0 T pool wp sc sponge proof buf cap0 stack htb hoff m0 h
  subst htb hoff
  exact ood_runIn
    (Stp := AllocStopIf (proof.length < 2 ^ 61 ∧ FewThreads T ∧ ParFits stack.length (proveOodLoc.logN m0)))
    hp ProverAsm.Contract.Commit.Room.Weaker.rfl ProverAsm.Contract.Commit.Room.Weaker.rfl
    ProverAsm.Contract.Commit.Room.Weaker.rfl hS8 hSr hDS hDup ((hsv.toIn _).mono fun _ h => h.to_if)
    ((hmle.toIn _ _ _).mono fun _ h => h.weaken And.right)
    (fun σ h' hc hlt => ProverAsm.Runtime.X64.ReserveFs.reserveIn_grow (hRS _) σ h' fun hq =>
      ⟨by rw [hc]; exact hlt, by have := hq.1; omega⟩) h

#guard_axioms ood_runIn
#guard_axioms ood_run

end

end ProverAsm.Commit.X64.Ood
