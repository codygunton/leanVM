module

public import ProverAsm.Layout.TableFill.Jump.Head
public import ProverAsm.Layout.FillJob.JumpFill

/-!
# `JumpTable::fill`'s contract

`run`: the prologue, the windows' checks, the padding block and `__tls_get_addr` (`Jump.Steps`), then the generic run (`fn_run`) to the return.
`jump_spec`: `JUMP`'s contract (`FillClauseS`) from its trampoline's claims (`FillClaimS`); `jump_fill`: with these
claims proved, from the placed code.
-/

namespace ProverAsm.Layout.TableFill.Jump

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout
open ProverX64V3Clmul.Witness.TableFill3 (code)

public section

variable [Host] {k : Nat}

section
variable {c : Call} (he : Entry c) (hk : c.kind = .jump) (hS : O.fsz ≤ c.S) (hp : Placed code k)
include he hk hS hp

/-- **From the entry to `__tls_get_addr`'s return**, a pool set up or not. -/
theorem atHead {Sr : Nat} (hSr : Sr + O.fsz ≤ c.S) (hmc : MemcpySpec c.rt Sr) (htls : TlsGetAddrSpec c.rt Sr c.tb)
    (hplt : PltJmp "__tls_get_addr") : Eventually (step1 Host.exe)
      (fun st => ∃ y σc, AtHead fn k c (rspOf c.m0 - BitVec.ofNat 64 fn.fsz + 8#64) y σc st) ⟨c.m0, Host.addrOf k⟩ := by
  refine (toHead he hk hS hp).bind fun st1 ⟨_, h1⟩ => ?_
  refine (toJ he hk hS hp h1 h1.p).bind fun st2 h2 => ?_
  obtain ⟨_, h2⟩ := h2
  refine (toT he hk hS hp hSr hmc htls hplt h2).bind fun st3 h3 => ?_
  obtain ⟨_, h3⟩ := h3
  exact .done _ (fillHead he hk hS h3)

omit [Host] he hS hp in
/-- The function's numbers. -/
theorem fits {Sd : Nat} (hSd : O.fsz + Sd + drainFrame ≤ c.S) : Fits fn c Sd :=
  ⟨by decide, hSd, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), by
      rw [hk]; rfl, by decide⟩

/-- **The fill's run**: a stop or the return with `FillPost`. -/
theorem run (hw : c.cold = none) {Stp : MachineState → Prop} (hst : FillStop c.a.trace c.a.prog Stp) (hso : StopsOk Stp)
    {Sr Sd : Nat}
    (hSr : Sr + O.fsz ≤ c.S) (hSd : O.fsz + Sd + drainFrame ≤ c.S) (hmc : MemcpySpec c.rt Sr) (htls : TlsGetAddrSpec c.rt Sr
    c.tb)
    (hplt : PltJmp "__tls_get_addr") (hbud : c.rt.budget ≤ Sd + drainFrame) (hmem : MemSpecs c.rt c.rt.budget)
    (hD : FillClaimAt c.rt Sd .jump Stp)
    (hdr : DrainSpecMachine c.rt Sd c.cell c.sc.off) :
    Eventually (step1 Host.exe) (fun st => (st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧ FillPost c st.data)
        ∨ Stp st)
      ⟨c.m0, Host.addrOf k⟩ := by
  exact (atHead he hk hS hp hSr hmc htls hplt).bind fun st1 ⟨_, _, A⟩ =>
    fn_run he (fits hk hSd) fn_ok hp rfl hst hso hbud hmem (by rw [hk]; exact hD) hdr hw A

end

/-- **`JumpTable::fill`'s contract** at one stop (`FillClauseAt`): `Sr` bytes of stack for the C library's functions, `Sd` for a
claim. -/
theorem jump_spec_at {rt : Runtime} {S Sr Sd : Nat} {cell tb : BitVec 64} {off : Nat} (hp : Placed code k) (hSr : Sr + O.fsz ≤ S)
    (hSd : O.fsz + Sd + drainFrame ≤ S) (hmc : MemcpySpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr")
    (hbud : rt.budget ≤ Sd + drainFrame) (hmem : MemSpecs rt rt.budget) {Stp : MachineState → Prop} (hD : FillClaimAt rt Sd .jump Stp)
    (hdr : DrainSpecMachine rt Sd cell off) :
    FillClauseAt rt S cell tb off jumpVtable.fill .jump Stp := by
  intro σ T pool wp sc a hoff hst hso m he
  have hl : Kraken.label! jumpVtable.fill = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  subst hoff
  exact run (c := ⟨rt, S, σ, T, pool, wp, cell, tb, sc, .jump, a, m, none⟩) he rfl (show O.fsz ≤ S by omega) hp rfl
      hst hso hSr
      hSd hmc htls hplt hbud hmem hD hdr

/-- **`JumpTable::fill`'s contract** (`FillClauseS`), from the contract at one stop. -/
theorem jump_spec {rt : Runtime} {S Sr Sd : Nat} {cell tb : BitVec 64} {off : Nat} (hp : Placed code k) (hSr : Sr + O.fsz ≤ S)
    (hSd : O.fsz + Sd + drainFrame ≤ S) (hmc : MemcpySpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr")
    (hbud : rt.budget ≤ Sd + drainFrame) (hmem : MemSpecs rt rt.budget) (hD : FillClaimS rt Sd .jump)
    (hdr : DrainSpecMachine rt Sd cell off) :
    FillClauseS rt S cell tb off jumpVtable.fill .jump := by
  intro σ T pool wp sc a Stp hoff hst m he
  obtain ⟨Stp', hso, hst', hle⟩ := hst.dispatch
  exact (jump_spec_at hp hSr hSd hmc htls hplt hbud hmem (hD.claimAt Stp') hdr σ T pool wp sc a hoff hst' hso m he).mono
    fun _ h => h.imp_right (hle _)

/-- **`JumpTable::fill`'s contract with its trampoline's claims proved**: the trampoline and its callees placed. -/
theorem jump_fill {kt kc ki kf : Nat} {rt : Runtime} {S Sr Sd : Nat} {cell tb : BitVec 64} {off : Nat} (hp : Placed code k)
    (hpT : Placed ProverX64V3Clmul.Witness.Closure2Closure2.code kt) (hpC : Placed ProverX64V3Clmul.Verifier.FieldClmul.code kc)
    (hpI : Placed ProverX64V3Clmul.Field.F64Inv.code ki) (hpF : Placed ProverX64V3Clmul.Field.Gf264Frobenius.code kf)
    (hSr : Sr + O.fsz ≤ S) (hSd : O.fsz + Sd + drainFrame ≤ S) (hSm : FillTramp.Jump.O.fsz + (ProverX64V3Clmul.Field.Inv.invStack + 8) + rt.budget + 16 ≤ Sd)
    (hmc : MemcpySpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr") (hmem : MemSpecs rt rt.budget)
    (hdr : DrainSpecMachine rt Sd cell off) : FillClauseS rt S cell tb off jumpVtable.fill .jump :=
  jump_spec hp hSr hSd hmc htls hplt (by omega) hmem (fun _ _ _ _ _ _ _ hst => FillTramp.Jump.jump_claim hst hpT hpC hpI
      hpF le_rfl hSm) hdr

#guard_axioms jump_fill

end

end ProverAsm.Layout.TableFill.Jump
