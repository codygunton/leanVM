module

public import ProverAsm.Layout.TableFill.Keccak.Head
public import ProverAsm.Layout.TableFill.Keccak.Turns

/-!
# `KeccakTable::fill`'s contract

`run`: the prologue, the windows' checks, the padding block and `__tls_get_addr` (`Keccak.Steps`), then the generic run (`fn_run`) to the return.
`keccak_spec`: `KECCAK`'s contract (`FillClauseS`) from its trampoline's claims (`FillClaimS`), which its job's modules
supply.
-/

namespace ProverAsm.Layout.TableFill.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout
open ProverX64V3Clmul.Witness.TableFill4 (code)

public section

variable [Host] {k : Nat}

section
variable {c : Call} (he : Entry c) (hk : c.kind = .keccak) (hS : O.fsz ≤ c.S) (hp : Placed code k)
include he hk hS hp

/-- **From the entry to `__tls_get_addr`'s return**, a pool set up or not. -/
theorem atHead {Sr : Nat} (hSr : Sr + O.fsz ≤ c.S) (hmc : MemcpySpec c.rt Sr) (htls : TlsGetAddrSpec c.rt Sr c.tb)
    (hplt : PltJmp "__tls_get_addr") : Eventually (step1 Host.exe)
      (fun st => ∃ y σc, AtHead fn k c (rspOf c.m0 - BitVec.ofNat 64 fn.fsz + 8#64) y σc st) ⟨c.m0, Host.addrOf k⟩ := by
  refine (toHead he hk hS hp).bind fun st1 ⟨_, h1⟩ => ?_
  refine (toK he hk hS hp h1).bind fun st2 h2 => ?_
  obtain ⟨_, h2⟩ := h2
  refine (kChain he hk hS hp kOk_all 136 0 rfl _ _ h2).bind fun st3 h3 => ?_
  obtain ⟨_, h3⟩ := h3
  refine (toM1 he hk hS hp hSr hmc h3).bind fun st4 h4 => ?_
  obtain ⟨_, h4⟩ := h4
  refine (toP0 he hk hS hp h4).bind fun st5 ⟨_, h5⟩ => ?_
  refine (pChain he hk hS hp pOk_all 136 0 rfl _ _ h5).bind fun st6 h6 => ?_
  obtain ⟨_, h6⟩ := h6
  refine (toM2 he hk hS hp hSr hmc h6).bind fun st7 h7 => ?_
  obtain ⟨_, h7⟩ := h7
  refine (toT he hk hS hp hSr htls hplt h7).bind fun st8 ⟨_, h8⟩ => ?_
  exact .done _ (fillHead he hk hS h8)

omit [Host] he hS hp in
/-- The function's numbers. -/
theorem fits {Sd : Nat} (hSd : O.fsz + Sd + drainFrame ≤ c.S) : Fits fn c Sd :=
  ⟨by decide, hSd, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self))), by rw [hk]; rfl, by decide⟩

/-- **The fill's run**: a stop or the return with `FillPost`. -/
theorem run (hw : c.cold = none) {Stp : MachineState → Prop} (hst : FillStop c.a.trace c.a.prog Stp) (hso : StopsOk Stp)
    {Sr Sd : Nat}
    (hSr : Sr + O.fsz ≤ c.S) (hSd : O.fsz + Sd + drainFrame ≤ c.S) (hmc : MemcpySpec c.rt Sr) (htls : TlsGetAddrSpec c.rt Sr
    c.tb)
    (hplt : PltJmp "__tls_get_addr") (hbud : c.rt.budget ≤ Sd + drainFrame) (hmem : MemSpecs c.rt c.rt.budget)
    (hD : FillClaimAt c.rt Sd .keccak Stp)
    (hdr : DrainSpecMachine c.rt Sd c.cell c.sc.off) :
    Eventually (step1 Host.exe) (fun st => (st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧ FillPost c st.data)
        ∨ Stp st)
      ⟨c.m0, Host.addrOf k⟩ := by
  exact (atHead he hk hS hp hSr hmc htls hplt).bind fun st1 ⟨_, _, A⟩ =>
    fn_run he (fits hk hSd) fn_ok hp rfl hst hso hbud hmem (by rw [hk]; exact hD) hdr hw A

end

/-- **`KeccakTable::fill`'s contract** at one stop (`FillClauseAt`): `Sr` bytes of stack for the C library's functions, `Sd` for a
claim. -/
theorem keccak_spec_at {rt : Runtime} {S Sr Sd : Nat} {cell tb : BitVec 64} {off : Nat} (hp : Placed code k) (hSr : Sr + O.fsz ≤ S)
    (hSd : O.fsz + Sd + drainFrame ≤ S) (hmc : MemcpySpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr")
    (hbud : rt.budget ≤ Sd + drainFrame) (hmem : MemSpecs rt rt.budget) {Stp : MachineState → Prop} (hD : FillClaimAt rt Sd .keccak Stp)
    (hdr : DrainSpecMachine rt Sd cell off) :
    FillClauseAt rt S cell tb off keccakVtable.fill .keccak Stp := by
  intro σ T pool wp sc a hoff hst hso m he
  have hl : Kraken.label! keccakVtable.fill = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  subst hoff
  exact run (c := ⟨rt, S, σ, T, pool, wp, cell, tb, sc, .keccak, a, m, none⟩) he rfl (show O.fsz ≤ S by omega) hp rfl
      hst hso
      hSr hSd hmc htls hplt hbud hmem hD hdr

/-- **`KeccakTable::fill`'s contract** (`FillClauseS`), from the contract at one stop. -/
theorem keccak_spec {rt : Runtime} {S Sr Sd : Nat} {cell tb : BitVec 64} {off : Nat} (hp : Placed code k) (hSr : Sr + O.fsz ≤ S)
    (hSd : O.fsz + Sd + drainFrame ≤ S) (hmc : MemcpySpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr")
    (hbud : rt.budget ≤ Sd + drainFrame) (hmem : MemSpecs rt rt.budget) (hD : FillClaimS rt Sd .keccak)
    (hdr : DrainSpecMachine rt Sd cell off) :
    FillClauseS rt S cell tb off keccakVtable.fill .keccak := by
  intro σ T pool wp sc a Stp hoff hst m he
  obtain ⟨Stp', hso, hst', hle⟩ := hst.dispatch
  exact (keccak_spec_at hp hSr hSd hmc htls hplt hbud hmem (hD.claimAt Stp') hdr σ T pool wp sc a hoff hst' hso m he).mono
    fun _ h => h.imp_right (hle _)

#guard_axioms keccak_spec

end

end ProverAsm.Layout.TableFill.Keccak
