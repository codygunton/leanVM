module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Mle.EvalPar.Proof
public import ProverX64V3Clmul.Mle.FillTab.Proof
public import ProverX64V3Clmul.Mle.MleEval.Spec
public import ProverX64V3Clmul.Mle.PackedEq.Proof
public import ProverX64V3Clmul.Mle.FoldLadder.Proof
public import ProverAsm.Runtime.Mono

/-!
# `mle_eval_par`'s and `mle_eval`'s contracts from the runtime's (x86-64)

`mleEvalPar_alloc_libc` and `mleEval_alloc_libc`: `MleEvalParSpecAlloc` and `MleEvalSpecAlloc`, and from them
`mleEvalPar_spec_libc` and `mleEval_spec_libc` (`MleEvalParSpec`, `MleEvalSpec`), from the placed code
of the functions they run and the runtime's contracts that those use, every callee's contract discharged: `mle_eval`
(`mleEval_specIn`), `packed_eq` (`packed_eq_specIn`), `fill_eq_table` (`fill_specIn`) and `fold_ladder` (`fold_ladder_spec`).
What stays a hypothesis:

- the placements (the ELF's functions);
- the contracts of `malloc`, `posix_memalign`, `free` and `__tls_get_addr` at the budget `S0`, and `drain`'s at
  `claimStack S0`.

`mleEvalPar_spec_placed` takes them from the end statements' bundle (`RuntimeContracts rt S0 Sw tb cell off`), with
`claimStack S0 ≤ Sw`: a worker's stack holds a claim of the rows' job.

The stacks, from the contracts' budget `S0`: the trampoline calls `__tls_get_addr` with `max S0 24` bytes, `152`
below its claim's entry (`claimStack`); `drain` needs `drainFrame` more, and the other callees fit in that
(`calleeStack`); `mle_eval_par` has `stackNeed` of it (`closedStack`).
-/

namespace ProverX64V3Clmul.Mle.EvalPar

open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime hiding Disp
open ProverAsm.Statement.Commit
open ProverAsm.Contract.Commit.MleEvalPar
open ProverX64V3Clmul.Mle.FillTab (Disp FillTabSpec FillTabIn mleDisp fill_specIn)
open ProverX64V3Clmul.Mle.PackedEq (PackedEqSpec PackedEqSpecAlloc PackedEqIn packed_eq_specIn)
open ProverAsm.Contract.Commit.Room (MallocVia AllocsVia Weaker mallocTo_of)
open ProverX64V3Clmul.Mle.FoldLadder (fold_ladder_spec)
open ProverX64V3Clmul.Mle.MleEval (evalStack mleEval_specIn)

@[expose] public section

/-- A claim's stack (`drain`'s budget): the trampoline's `152` bytes over `__tls_get_addr`'s. -/
def claimStack (S0 : Nat) : Nat := max S0 24 + 152

/-- The stack of every other callee's contract: `drain`'s, with its own frame. -/
def calleeStack (S0 : Nat) : Nat := claimStack S0 + drainFrame

/-- `mle_eval_par`'s stack: `max S0 24 + 2024`. -/
def closedStack (S0 : Nat) : Nat := stackNeed (calleeStack S0)

end

public section

/-- The stacks' relations. -/
theorem closed_budget (S0 : Nat) :
    24 ≤ max S0 24 ∧ S0 ≤ max S0 24 ∧ S0 ≤ claimStack S0 ∧ S0 ≤ calleeStack S0 ∧ 24 ≤ claimStack S0 ∧
      160 ≤ calleeStack S0 ∧ evalStack (calleeStack S0) ≤ closedStack S0 ∧ closedStack S0 = max S0 24 + 2024 := by
  unfold closedStack stackNeed evalStack calleeStack claimStack drainFrame
  omega

variable [Host] {rt : Runtime} {S0 Sw : Nat} {tb cell : BitVec 64} {off : Nat}

/-- **`fill_eq_table` from its placed code**, for a dispatch of the thread that `__tls_get_addr`'s contract names, with its stops in `Stp`. -/
theorem fillTab_in_libc {G : Label → MachineState → Prop} {Stp : MachineState → Prop} {kf kd kj : Nat}
    (hpf : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf)
    (hpd : Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd)
    (hpj : Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj)
    (hfit : rt.budget ≤ S0) (hmal : ∀ n, 0 < n → MallocVia rt rt (G "malloc") Stp (calleeStack S0) n) (hfree : FreeSpec rt S0) (htls : TlsGetAddrSpec rt S0 tb)
    (hplt : PltJmp "__tls_get_addr") (hdr : DrainSpec rt (claimStack S0) cell off) {X : Disp}
    (htb : X.tb = tb) (hcell : X.cell = cell) (hoff : X.off = off) (hNam : FailNames G Stp (fillCalls kf))
    (hfew : ¬ FewThreads X.T → ∀ st, AtStop st → Stp st) (r : List E) : FillTabIn Stp rt (calleeStack S0) X r := by
  subst htb hcell hoff
  obtain ⟨-, -, h0d, h0c, h24, -⟩ := closed_budget S0
  exact fill_specIn hpf hpd hpj hmal hNam hfew (hfree.up h0c) (htls.up h0c) hplt hdr (Nat.le_refl _) h24 (Nat.le_trans hfit h0d) r

/-- **`packed_eq` from its placed code**, as `fillTab_in_libc`. -/
theorem packedEq_in_libc {G : Label → MachineState → Prop} {Stp : MachineState → Prop} {kp kf kd kj : Nat}
    (hpp : Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp)
    (hpf : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf)
    (hpd : Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd)
    (hpj : Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj)
    (hfit : rt.budget ≤ S0) (hmal : AllocsVia rt G Stp (calleeStack S0)) (hfree : FreeSpec rt S0) (htls : TlsGetAddrSpec rt S0 tb)
    (hplt : PltJmp "__tls_get_addr") (hdr : DrainSpec rt (claimStack S0) cell off) {X : Disp}
    (htb : X.tb = tb) (hcell : X.cell = cell) (hoff : X.off = off) (hNam : FailNames G Stp (packedCalls kp ++ fillCalls kf))
    (hfew : ¬ FewThreads X.T → ∀ st, AtStop st → Stp st) (r : List E) : PackedEqIn Stp rt rt (calleeStack S0) X r := by
  obtain ⟨-, -, -, h0c, -⟩ := closed_budget S0
  exact packed_eq_specIn hpp Weaker.rfl Weaker.rfl (hmal.malloc _ (Nat.mul_pos (by decide) (Nat.two_pow_pos _))) (fun _ ↦ hmal.memalign _ _)
    (hfree.up h0c) (fillTab_in_libc hpf hpd hpj hfit hmal.malloc hfree htls hplt hdr htb hcell hoff (hNam.sub fun _ ↦ List.mem_append_right _) hfew r)
    (hNam.sub fun _ ↦ List.mem_append_left _)

/-- The allocations of `mle_eval` and of its callees. -/
@[expose] def evalCalls (ke kp kf : Nat) : List (Label × Int64) := mleCalls ke ++ (packedCalls kp ++ fillCalls kf)

/-- The allocations of `mle_eval_par` and of its callees. -/
@[expose] def evalParCalls (km ke kp kf : Nat) : List (Label × Int64) := parCalls km ++ evalCalls ke kp kf

/-- **`mle_eval` from the placed code of the functions it runs** and the contracts of the library and of `drain` that they use, with its stops
in `Stp`: a failed allocation of `evalCalls`, or any stop entry on a table that is not whole or for `2^56` threads or more. -/
theorem mleEval_in_libc {G : Label → MachineState → Prop} {Stp : MachineState → Prop} {ke kp kl kf kd kj T len n : Nat}
    (hpe : Placed ProverX64V3Clmul.Field.MultilinearMleEval.code ke)
    (hpp : Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp)
    (hpl : Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl)
    (hpf : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf)
    (hpd : Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd)
    (hpj : Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj)
    (hfit : rt.budget ≤ S0) (hmal : AllocsVia rt G Stp (calleeStack S0)) (hfree : FreeSpec rt S0) (htls : TlsGetAddrSpec rt S0 tb)
    (hplt : PltJmp "__tls_get_addr") (hdr : DrainSpec rt (claimStack S0) cell off) {S : Nat}
    (hS : evalStack (calleeStack S0) ≤ S) (hNam : FailNames G Stp (evalCalls ke kp kf))
    (hfew : ¬ FewThreads T → ∀ st, AtStop st → Stp st) (hbad : len ≠ 2 ^ n → ∀ st, AtStop st → Stp st) :
    MleEvalSpecIn Stp rt S cell tb off T len n := by
  obtain ⟨-, -, -, h0c, -, h160, -⟩ := closed_budget S0
  exact mleEval_specIn hpe
    (fun pool wp sc thr htb hoff ↦ packedEq_in_libc (X := mleDisp T pool wp cell sc thr) hpp hpf hpd hpj
      hfit hmal hfree htls hplt hdr htb rfl hoff (hNam.sub fun _ ↦ List.mem_append_right _) hfew)
    hmal.malloc (hNam.sub fun _ ↦ List.mem_append_left _) (fold_ladder_spec hpl (hfree.up h0c)) (hfree.up h0c) hS h160 hbad

/-- **`mle_eval_par` from the placed code of the functions it runs** (itself, the rows' trampoline and row evaluation, `mle_eval`,
`packed_eq`, `fold_ladder`, `fill_eq_table` with its trampoline, `fill_eq_doubling`) and the runtime's contracts they use, with its stops in
`Stp`: a failed allocation of `evalParCalls`, or any stop entry on sizes that the assertions do not take or for `2^56` threads or more. -/
theorem mleEvalPar_in_libc {G : Label → MachineState → Prop} {Stp : MachineState → Prop} {km kt kr ke kp kl kf kd kj T len n : Nat}
    (hpm : Placed ProverX64V3Clmul.Field.MultilinearMleEvalPar.code km)
    (hpt : Placed ProverX64V3Clmul.Pool.Closure0Closure1.code kt)
    (hpr : Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code kr)
    (hpe : Placed ProverX64V3Clmul.Field.MultilinearMleEval.code ke)
    (hpp : Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp)
    (hpl : Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl)
    (hpf : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf)
    (hpd : Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd)
    (hpj : Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj)
    (hfit : rt.budget ≤ S0) (hmal : AllocsVia rt G Stp (calleeStack S0)) (hfree : FreeSpec rt S0) (htls : TlsGetAddrSpec rt S0 tb)
    (hplt : PltJmp "__tls_get_addr") (hdr : DrainSpec rt (claimStack S0) cell off) {S : Nat}
    (hS : closedStack S0 ≤ S) (hNam : FailNames G Stp (evalParCalls km ke kp kf))
    (hfew : ¬ FewThreads T → ∀ st, AtStop st → Stp st) (hbad : ¬ ParFits len n → ∀ st, AtStop st → Stp st) :
    MleEvalParSpecIn Stp rt rt S cell tb off T len n := by
  obtain ⟨h24, h0t, -, h0c, -, h160, hev, -⟩ := closed_budget S0
  have hN2 : FailNames G Stp (evalCalls ke kp kf) := hNam.sub fun _ ↦ List.mem_append_right _
  have hN3 : FailNames G Stp (packedCalls kp ++ fillCalls kf) := hN2.sub fun _ ↦ List.mem_append_right _
  exact mleEvalPar_run (St := max S0 24) (Sd := claimStack S0) hpm hpt hpr Weaker.rfl Weaker.rfl Weaker.rfl
    (fun hsm ↦ mleEval_in_libc hpe hpp hpl hpf hpd hpj hfit hmal hfree htls hplt hdr (Nat.le_trans hev hS) hN2 hfew
      fun h ↦ absurd hsm.2 h)
    (fun pool wp sc thr r htb hoff _ ↦ packedEq_in_libc (X := mleDisp T pool wp cell sc thr) hpp hpf hpd hpj
      hfit hmal hfree htls hplt hdr htb rfl hoff hN3 hfew r)
    (fun pool wp sc thr r htb hoff _ ↦ fillTab_in_libc (X := mleDisp T pool wp cell sc thr) hpf hpd hpj
      hfit hmal.malloc hfree htls hplt hdr htb rfl hoff (hN3.sub fun _ ↦ List.mem_append_right _) hfew r)
    (hmal.malloc _ (Nat.mul_pos (by decide) (Nat.two_pow_pos _))) (hmal.memalign _ _) (hfree.up h0c) (htls.up h0c) hplt (htls.up h0t)
    (Nat.le_trans hfit h0t) h24 (Nat.le_refl _) (ProverX64V3Clmul.Pool.MleEvalPar.mleDrain_of hpt hpr hdr (Nat.le_trans hfit h0t) h24 (Nat.le_refl _))
    (Nat.le_refl _) hS h160 hbad hfew (hNam.sub fun _ ↦ List.mem_append_left _)

/-- **`packed_eq`'s contract with its stops told apart**, for a dispatch of the thread that `__tls_get_addr`'s contract
names. -/
theorem packedEq_alloc_libc {kp kf kd kj : Nat}
    (hpp : Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp)
    (hpf : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf)
    (hpd : Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd)
    (hpj : Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj)
    (hfit : rt.budget ≤ S0) (hmal : MallocSpec rt S0) (hpma : PosixMemalignSpec rt S0)
    (hfree : FreeSpec rt S0) (htls : TlsGetAddrSpec rt S0 tb)
    (hplt : PltJmp "__tls_get_addr") (hdr : DrainSpec rt (claimStack S0) cell off) {X : Disp}
    (htb : X.tb = tb) (hcell : X.cell = cell) (hoff : X.off = off) :
    PackedEqSpecAlloc rt (calleeStack S0) X := by
  obtain ⟨-, -, -, h0c, -⟩ := closed_budget S0
  exact fun S σ lines D r ↦ packedEq_in_libc (G := fun _ _ ↦ True) (Stp := AllocStopIf (FewThreads X.T)) hpp hpf hpd hpj hfit (.any (hmal.up h0c) (hpma.up h0c))
    hfree htls hplt hdr htb hcell hoff (fun _ _ _ _ _ _ _ h ↦ h.alloc.to_if) (fun h _ hs ↦ .dead hs h) r S σ lines D

/-- **`mle_eval`'s contract with its stops told apart** (`MleEvalSpecAlloc`), from the placed code of the functions
it runs and the contracts of the library and of `drain` that they use. -/
theorem mleEval_alloc_libc {ke kp kl kf kd kj : Nat}
    (hpe : Placed ProverX64V3Clmul.Field.MultilinearMleEval.code ke)
    (hpp : Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp)
    (hpl : Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl)
    (hpf : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf)
    (hpd : Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd)
    (hpj : Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj)
    (hfit : rt.budget ≤ S0) (hmal : MallocSpec rt S0) (hpma : PosixMemalignSpec rt S0)
    (hfree : FreeSpec rt S0) (htls : TlsGetAddrSpec rt S0 tb)
    (hplt : PltJmp "__tls_get_addr") (hdr : DrainSpec rt (claimStack S0) cell off) {S : Nat}
    (hS : evalStack (calleeStack S0) ≤ S) : MleEvalSpecAlloc rt S cell tb off := by
  obtain ⟨-, -, -, h0c, -⟩ := closed_budget S0
  exact fun σ T pool wp sc table point htb hoff ↦ mleEval_in_libc (G := fun _ _ ↦ True) (Stp := AllocStopIf (FewThreads T ∧ table.length = 2 ^ point.length))
    hpe hpp hpl hpf hpd hpj hfit (.any (hmal.up h0c) (hpma.up h0c)) hfree htls hplt hdr hS (fun _ _ _ _ _ _ _ h ↦ h.alloc.to_if)
    (fun h _ hs ↦ .dead hs fun hc ↦ h hc.1) (fun h _ hs ↦ .dead hs fun hc ↦ h hc.2) σ pool wp sc table point htb hoff rfl rfl

/-- **`mle_eval_par`'s contract with its stops told apart** (`MleEvalParSpecAlloc`), from the placed code of the
functions it runs (itself, the rows' trampoline and row evaluation, `mle_eval`, `packed_eq`, `fold_ladder`,
`fill_eq_table` with its trampoline, `fill_eq_doubling`) and the runtime's contracts they use: `malloc`,
`posix_memalign`, `free`, `__tls_get_addr` with its PLT entry, and
`drain` at a claim's budget; with `closedStack S0 = max S0 24 + 2024` bytes of stack. -/
theorem mleEvalPar_alloc_libc {km kt kr ke kp kl kf kd kj : Nat}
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
    (hS : closedStack S0 ≤ S) : MleEvalParSpecAlloc rt S cell tb off := by
  obtain ⟨-, -, -, h0c, -⟩ := closed_budget S0
  exact fun σ T pool wp sc table point htb hoff ↦ mleEvalPar_in_libc (G := fun _ _ ↦ True) (Stp := AllocStopIf (FewThreads T ∧ ParFits table.length point.length))
    hpm hpt hpr hpe hpp hpl hpf hpd hpj hfit (.any (hmal.up h0c) (hpma.up h0c)) hfree htls hplt hdr hS (fun _ _ _ _ _ _ _ h ↦ h.alloc.to_if)
    (fun h _ hs ↦ .dead hs fun hc ↦ h hc.1) (fun h _ hs ↦ .dead hs fun hc ↦ h hc.2) σ pool wp sc table point htb hoff rfl rfl

/-- **`fill_eq_table`'s contract**, from `fillTab_alloc_libc`. -/
theorem fillTab_spec_libc {kf kd kj : Nat}
    (hpf : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf)
    (hpd : Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd)
    (hpj : Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj)
    (hfit : rt.budget ≤ S0) (hmal : MallocSpec rt S0) (hfree : FreeSpec rt S0) (htls : TlsGetAddrSpec rt S0 tb)
    (hplt : PltJmp "__tls_get_addr") (hdr : DrainSpec rt (claimStack S0) cell off) {X : Disp}
    (htb : X.tb = tb) (hcell : X.cell = cell) (hoff : X.off = off) :
    FillTabSpec rt (calleeStack S0) X :=
  fun S σ lines r ↦ fillTab_in_libc (G := fun _ _ ↦ True) (Stp := AtStop) hpf hpd hpj hfit
    (fun _ hn ↦ (mallocTo_of (hmal.up (closed_budget S0).2.2.2.1) hn).via) hfree htls hplt hdr htb hcell hoff
    (fun _ _ _ _ _ _ _ h ↦ h.atStop) (fun _ _ h ↦ h) r S σ lines

/-- **`packed_eq`'s contract**, from `packedEq_alloc_libc`. -/
theorem packedEq_spec_libc {kp kf kd kj : Nat}
    (hpp : Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp)
    (hpf : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf)
    (hpd : Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd)
    (hpj : Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj)
    (hfit : rt.budget ≤ S0) (hmal : MallocSpec rt S0) (hpma : PosixMemalignSpec rt S0)
    (hfree : FreeSpec rt S0) (htls : TlsGetAddrSpec rt S0 tb)
    (hplt : PltJmp "__tls_get_addr") (hdr : DrainSpec rt (claimStack S0) cell off) {X : Disp}
    (htb : X.tb = tb) (hcell : X.cell = cell) (hoff : X.off = off) :
    PackedEqSpec rt (calleeStack S0) X :=
  (packedEq_alloc_libc hpp hpf hpd hpj hfit hmal hpma hfree htls hplt hdr htb hcell hoff).spec

/-- **`mle_eval`'s contract**, from `mleEval_alloc_libc`. -/
theorem mleEval_spec_libc {ke kp kl kf kd kj : Nat}
    (hpe : Placed ProverX64V3Clmul.Field.MultilinearMleEval.code ke)
    (hpp : Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp)
    (hpl : Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl)
    (hpf : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf)
    (hpd : Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd)
    (hpj : Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj)
    (hfit : rt.budget ≤ S0) (hmal : MallocSpec rt S0) (hpma : PosixMemalignSpec rt S0)
    (hfree : FreeSpec rt S0) (htls : TlsGetAddrSpec rt S0 tb)
    (hplt : PltJmp "__tls_get_addr") (hdr : DrainSpec rt (claimStack S0) cell off) {S : Nat}
    (hS : evalStack (calleeStack S0) ≤ S) : MleEvalSpec rt S cell tb off :=
  (mleEval_alloc_libc hpe hpp hpl hpf hpd hpj hfit hmal hpma hfree htls hplt hdr hS).spec

/-- **`mle_eval_par`'s contract**, from `mleEvalPar_alloc_libc`. -/
theorem mleEvalPar_spec_libc {km kt kr ke kp kl kf kd kj : Nat}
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
    (hS : closedStack S0 ≤ S) : MleEvalParSpec rt S cell tb off :=
  (mleEvalPar_alloc_libc hpm hpt hpr hpe hpp hpl hpf hpd hpj hfit hmal hpma hfree htls hplt hdr hS).spec

/-- `mle_eval_par`'s contract from the end statements' bundle (`RuntimeContracts`): `mleEvalPar_spec_libc`, with the
workers' stack `Sw` holding a claim. -/
theorem mleEvalPar_spec_placed {km kt kr ke kp kl kf kd kj : Nat}
    (hpm : Placed ProverX64V3Clmul.Field.MultilinearMleEvalPar.code km)
    (hpt : Placed ProverX64V3Clmul.Pool.Closure0Closure1.code kt)
    (hpr : Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code kr)
    (hpe : Placed ProverX64V3Clmul.Field.MultilinearMleEval.code ke)
    (hpp : Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp)
    (hpl : Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl)
    (hpf : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf)
    (hpd : Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd)
    (hpj : Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj)
    (hrt : RuntimeContracts rt S0 Sw tb cell off) (hSw : claimStack S0 ≤ Sw) {S : Nat}
    (hS : closedStack S0 ≤ S) : MleEvalParSpec rt S cell tb off := by
  obtain ⟨-, -, h0d, -⟩ := closed_budget S0
  obtain ⟨hfit, -, -, -, -, -, hmal, -, -, hpma, hfree, -, htls, hplt, -⟩ := hrt.1
  exact mleEvalPar_spec_libc hpm hpt hpr hpe hpp hpl hpf hpd hpj hfit.1 hmal hpma hfree htls hplt (hrt.2.1 _ h0d hSw) hS

end

#guard_axioms ProverX64V3Clmul.Mle.EvalPar.packedEq_spec_libc
#guard_axioms ProverX64V3Clmul.Mle.EvalPar.fillTab_spec_libc
#guard_axioms ProverX64V3Clmul.Mle.EvalPar.mleEval_spec_libc
#guard_axioms ProverX64V3Clmul.Mle.EvalPar.mleEvalPar_spec_libc
#guard_axioms ProverX64V3Clmul.Mle.EvalPar.mleEvalPar_spec_placed

end ProverX64V3Clmul.Mle.EvalPar
