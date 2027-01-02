module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Mle.EvalPar.Closed
public import ProverX64V3Clmul.Mle.EqTab.Proof
public import ProverAsm.Contract.Commit.RoomNamed

/-!
# The evaluators with the calls that fail

`fill_eq_table`, `eq_table`, `packed_eq`, `mle_eval` and `mle_eval_par` from the placed code and the C library's contracts, with their stops named: for few
threads (`FewThreads`) and sizes that the code's assertions take, a stop is at `raw_vec::handle_error` after a `malloc` or a `posix_memalign`
of `fillCalls`, `eqTabCalls`, `packedCalls`, `mleCalls` or `parCalls` that told of a failure, in the run from the call's entry (`StopIf`, `failStage`). The
workers' claims make no allocation: every call of these lists is the caller's.
-/

namespace ProverX64V3Clmul.Mle.EvalPar

open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime hiding Disp
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.MleEvalPar
open ProverAsm.Contract.Commit.Room (allocsVia_from)
open ProverX64V3Clmul.Mle.FillTab (Disp FillTabPre FillTabPost)
open ProverX64V3Clmul.Mle.PackedEq (PackedEqPre PackedEqPost)
open ProverX64V3Clmul.Mle.MleEval (evalStack)

public section

variable [Host] {rt : Runtime} {S0 : Nat} {tb cell : BitVec 64} {off : Nat}

/-- **`fill_eq_table` with its stops named.** -/
theorem fillTab_named_libc {kf kd kj : Nat}
    (hpf : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf)
    (hpd : Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd)
    (hpj : Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj)
    (hfit : rt.budget ≤ S0) (hmal : MallocSpec rt S0) (hfree : FreeSpec rt S0) (htls : TlsGetAddrSpec rt S0 tb)
    (hplt : PltJmp "__tls_get_addr") (hdr : DrainSpec rt (claimStack S0) cell off) {X : Disp}
    (htb : X.tb = tb) (hcell : X.cell = cell) (hoff : X.off = off) (S : Nat) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (r : List E) :
    SpecNamed (failStage (fillCalls kf)) (FewThreads X.T) (Kraken.label! Field.MultilinearFillEqTable.entryLabel)
      (FillTabPre rt S (calleeStack S0) σ X lines r) (FillTabPost rt S σ X lines r) := fun m hm ↦
  StopIf.of_run (fillTab_in_libc hpf hpd hpj hfit
    (fun _ hn σ m' h ↦ (ProverAsm.Contract.Commit.Room.mallocVia_from ⟨m, _⟩ (hmal.up (closed_budget S0).2.2.2.1) hn σ m' h).mono
      fun _ ↦ Or.imp (fun ⟨h1, h2, ⟨h3, h4⟩, h5⟩ ↦ ⟨h1, h2, ⟨h3, fun h0 ↦ (h4 h0).failed (by decide)⟩, h5⟩) .inr)
    hfree htls hplt hdr htb hcell hoff .stopIf (fun h _ hs ↦ .inl (.inr ⟨h, hs⟩)) r S σ lines m hm)

/-- **`eq_table` with its stops named.** -/
theorem eqTable_named_libc {ke kf kd kj : Nat}
    (hpe : Placed ProverX64V3Clmul.Field.MultilinearEqTable.code ke)
    (hpf : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf)
    (hpd : Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd)
    (hpj : Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj)
    (hfit : rt.budget ≤ S0) (hmal : MallocSpec rt S0) (hfree : FreeSpec rt S0) (htls : TlsGetAddrSpec rt S0 tb)
    (hplt : PltJmp "__tls_get_addr") (hdr : DrainSpec rt (claimStack S0) cell off) {X : Disp}
    (htb : X.tb = tb) (hcell : X.cell = cell) (hoff : X.off = off) (S : Nat) (σ : RtState) (lines : Nat → BitVec 64 × Nat)
    (D : BitVec 64 → Prop) (r : List E) :
    SpecNamed (failStage (eqTabCalls ke ++ fillCalls kf)) (FewThreads X.T) (Kraken.label! Field.MultilinearEqTable.entryLabel)
      (EqTab.EqTabPre rt S (calleeStack S0) σ X lines D r) (EqTab.EqTabPost rt S σ X lines D r) := fun m hm ↦ by
  obtain ⟨-, -, -, h0c, -⟩ := closed_budget S0
  have hm1 : ∀ S1, S0 ≤ S1 → ∀ n, 0 < n → ProverAsm.Contract.Commit.Room.MallocVia rt rt (FailedFrom ⟨m, Kraken.label! Field.MultilinearEqTable.entryLabel⟩ "malloc")
      (fun st ↦ StopIf (failStage (eqTabCalls ke ++ fillCalls kf)) (FewThreads X.T) ⟨m, Kraken.label! Field.MultilinearEqTable.entryLabel⟩ st ∨
        ¬ Reaches ⟨m, Kraken.label! Field.MultilinearEqTable.entryLabel⟩ st) S1 n := fun S1 h1 _ hn σ m' h ↦
    (ProverAsm.Contract.Commit.Room.mallocVia_from _ (hmal.up h1) hn σ m' h).mono
      fun _ ↦ Or.imp (fun ⟨h1, h2, ⟨h3, h4⟩, h5⟩ ↦ ⟨h1, h2, ⟨h3, fun h0 ↦ (h4 h0).failed (by decide)⟩, h5⟩) .inr
  exact StopIf.of_run (EqTab.eq_table_in hpe (hm1 _ h0c) (FailNames.stopIf.sub fun _ h ↦ List.mem_append_left _ h)
    (fun r ↦ fillTab_in_libc hpf hpd hpj hfit (hm1 _ h0c) hfree htls hplt hdr htb hcell hoff (FailNames.stopIf.sub fun _ h ↦ List.mem_append_right _ h)
      (fun h _ hs ↦ .inl (.inr ⟨h, hs⟩)) r) S σ lines D r m hm)

/-- **`packed_eq` with its stops named.** -/
theorem packedEq_named_libc {kp kf kd kj : Nat}
    (hpp : Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp)
    (hpf : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf)
    (hpd : Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd)
    (hpj : Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj)
    (hfit : rt.budget ≤ S0) (hmal : MallocSpec rt S0) (hpma : PosixMemalignSpec rt S0)
    (hfree : FreeSpec rt S0) (htls : TlsGetAddrSpec rt S0 tb)
    (hplt : PltJmp "__tls_get_addr") (hdr : DrainSpec rt (claimStack S0) cell off) {X : Disp}
    (htb : X.tb = tb) (hcell : X.cell = cell) (hoff : X.off = off) (S : Nat) (σ : RtState) (lines : Nat → BitVec 64 × Nat)
    (D : BitVec 64 → Prop) (r : List E) :
    SpecNamed (failStage (packedCalls kp ++ fillCalls kf)) (FewThreads X.T) (Kraken.label! Field.MultilinearPackedEq.entryLabel)
      (PackedEqPre rt S (calleeStack S0) σ X lines D r) (PackedEqPost rt S σ X lines D r) := fun m hm ↦ by
  obtain ⟨-, -, -, h0c, -⟩ := closed_budget S0
  exact StopIf.of_run (packedEq_in_libc hpp hpf hpd hpj hfit ((allocsVia_from ⟨m, _⟩ (hmal.up h0c) (hpma.up h0c)).mono fun _ ↦ .inr)
    hfree htls hplt hdr htb hcell hoff .stopIf (fun h _ hs ↦ .inl (.inr ⟨h, hs⟩)) r S σ lines D m hm)

/-- **`mle_eval` with its stops named.** -/
theorem mleEval_named_libc {ke kp kl kf kd kj : Nat}
    (hpe : Placed ProverX64V3Clmul.Field.MultilinearMleEval.code ke)
    (hpp : Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp)
    (hpl : Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl)
    (hpf : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf)
    (hpd : Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd)
    (hpj : Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj)
    (hfit : rt.budget ≤ S0) (hmal : MallocSpec rt S0) (hpma : PosixMemalignSpec rt S0)
    (hfree : FreeSpec rt S0) (htls : TlsGetAddrSpec rt S0 tb)
    (hplt : PltJmp "__tls_get_addr") (hdr : DrainSpec rt (claimStack S0) cell off) {S : Nat}
    (hS : evalStack (calleeStack S0) ≤ S) : MleEvalSpecNamed (failStage (evalCalls ke kp kf)) rt S cell tb off :=
  fun σ T pool wp sc table point htb hoff m hm ↦ by
  obtain ⟨-, -, -, h0c, -⟩ := closed_budget S0
  exact StopIf.of_run (mleEval_in_libc hpe hpp hpl hpf hpd hpj hfit ((allocsVia_from ⟨m, _⟩ (hmal.up h0c) (hpma.up h0c)).mono fun _ ↦ .inr)
    hfree htls hplt hdr hS .stopIf (fun h _ hs ↦ .inl (.inr ⟨fun hc ↦ h hc.1, hs⟩)) (fun h _ hs ↦ .inl (.inr ⟨fun hc ↦ h hc.2, hs⟩))
    σ pool wp sc table point htb hoff rfl rfl m hm)

/-- **`mle_eval_par` with its stops named.** -/
theorem mleEvalPar_named_libc {km kt kr ke kp kl kf kd kj : Nat}
    (hpm : Placed ProverX64V3Clmul.Field.MultilinearMleEvalPar.code km)
    (hpt : Placed ProverX64V3Clmul.Pool.Closure0Closure1.code kt)
    (hpr : Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code kr)
    (hpe : Placed ProverX64V3Clmul.Field.MultilinearMleEval.code ke)
    (hpp : Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp)
    (hpl : Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl)
    (hpf : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf)
    (hpd : Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd)
    (hpj : Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj)
    (hfit : rt.budget ≤ S0) (hmal : MallocSpec rt S0) (hpma : PosixMemalignSpec rt S0)
    (hfree : FreeSpec rt S0) (htls : TlsGetAddrSpec rt S0 tb)
    (hplt : PltJmp "__tls_get_addr") (hdr : DrainSpec rt (claimStack S0) cell off) {S : Nat}
    (hS : closedStack S0 ≤ S) : MleEvalParSpecNamed (failStage (evalParCalls km ke kp kf)) rt S cell tb off :=
  fun σ T pool wp sc table point htb hoff m hm ↦ by
  obtain ⟨-, -, -, h0c, -⟩ := closed_budget S0
  exact StopIf.of_run (mleEvalPar_in_libc hpm hpt hpr hpe hpp hpl hpf hpd hpj hfit
    ((allocsVia_from ⟨m, _⟩ (hmal.up h0c) (hpma.up h0c)).mono fun _ ↦ .inr)
    hfree htls hplt hdr hS .stopIf (fun h _ hs ↦ .inl (.inr ⟨fun hc ↦ h hc.1, hs⟩)) (fun h _ hs ↦ .inl (.inr ⟨fun hc ↦ h hc.2, hs⟩))
    σ pool wp sc table point htb hoff rfl rfl m hm)

/-- **`mle_eval_par` with its stops named, for a small whole table too** (`SmallTable`, a point of fewer than three coordinates included). -/
theorem mleEvalPar_takes_named {km kt kr ke kp kl kf kd kj : Nat}
    (hpm : Placed ProverX64V3Clmul.Field.MultilinearMleEvalPar.code km)
    (hpt : Placed ProverX64V3Clmul.Pool.Closure0Closure1.code kt)
    (hpr : Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code kr)
    (hpe : Placed ProverX64V3Clmul.Field.MultilinearMleEval.code ke)
    (hpp : Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp)
    (hpl : Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl)
    (hpf : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf)
    (hpd : Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd)
    (hpj : Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj)
    (hfit : rt.budget ≤ S0) (hmal : MallocSpec rt S0) (hpma : PosixMemalignSpec rt S0)
    (hfree : FreeSpec rt S0) (htls : TlsGetAddrSpec rt S0 tb)
    (hplt : PltJmp "__tls_get_addr") (hdr : DrainSpec rt (claimStack S0) cell off) {S : Nat}
    (hS : closedStack S0 ≤ S) : ∀ σ T pool wp (sc : Scratches) table point, sc.tbs 0 = tb → sc.off = off →
      SpecNamed (failStage (evalParCalls km ke kp kf)) (FewThreads T ∧ (ParFits table.length point.length ∨ SmallTable table.length point.length)) (Kraken.label! mleEvalParLabel)
        (MleEvalParPre rt S σ T pool wp cell sc table point) (MleEvalParPost rt S σ T pool wp cell sc table point) :=
  fun σ T pool wp sc table point htb hoff m hm ↦ by
  obtain ⟨-, -, -, h0c, -⟩ := closed_budget S0
  exact StopIf.of_run (mleEvalPar_takes_libc hpm hpt hpr hpe hpp hpl hpf hpd hpj hfit
    ((allocsVia_from ⟨m, _⟩ (hmal.up h0c) (hpma.up h0c)).mono fun _ ↦ .inr)
    hfree htls hplt hdr hS .stopIf (fun h _ hs ↦ .inl (.inr ⟨fun hc ↦ h hc.1, hs⟩)) (fun h _ hs ↦ .inl (.inr ⟨fun hc ↦ h hc.2, hs⟩))
    σ pool wp sc table point htb hoff rfl rfl m hm)

end

#guard_axioms fillTab_named_libc
#guard_axioms eqTable_named_libc
#guard_axioms packedEq_named_libc
#guard_axioms mleEval_named_libc
#guard_axioms mleEvalPar_named_libc
#guard_axioms mleEvalPar_takes_named

end ProverX64V3Clmul.Mle.EvalPar
