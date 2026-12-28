module

public import ProverAsm.Layout.TableFill.Keccak.Head
public import ProverAsm.Layout.TableFill.Keccak.Turns

/-!
# `KeccakTable::fill`'s contract

`run`: the prologue, the windows' checks, the padding block and `__tls_get_addr` (`Keccak.Steps`), then the generic run (`fn_run`) to the return.
`keccak_spec`: `KECCAK`'s contract (`FillClause`) from its trampoline's claims (`FillClaimIn`), which its job's modules supply.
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

/-- **The fill's run**: a stop or the return with `FillPost`. -/
theorem run {Sr Sd : Nat} (hSr : Sr + O.fsz ≤ c.S) (hSd : O.fsz + Sd + drainFrame ≤ c.S) (hmc : MemcpySpec Sr) (htls : TlsGetAddrSpec c.rt Sr c.tb)
    (hplt : PltJmp "__tls_get_addr") (hbud : c.rt.budget ≤ Sd + drainFrame) (hmem : MemSpecs c.rt.budget) (hD : FillClaimIn c.rt Sd .keccak)
    (hdr : DrainSpecMachine c.rt Sd c.cell c.sc.off) :
    Eventually (step1 Host.exe) (fun st => (st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧ FillPost c st.data) ∨ AtStop st)
      ⟨c.m0, Host.addrOf k⟩ := by
  refine (toHead he hk hS hp).bind fun st1 ⟨_, h1⟩ => ?_
  refine (toK he hk hS hp h1).bind fun st2 h2 => ?_
  rcases h2 with h2 | ⟨_, h2⟩
  · exact .done _ (.inr h2)
  refine (kChain he hk hS hp kOk_all 136 0 rfl _ _ h2).bind fun st3 h3 => ?_
  rcases h3 with h3 | ⟨_, h3⟩
  · exact .done _ (.inr h3)
  refine (toM1 he hk hS hp hSr hmc h3).bind fun st4 h4 => ?_
  rcases h4 with h4 | ⟨_, h4⟩
  · exact .done _ (.inr h4)
  refine (toP0 he hk hS hp h4).bind fun st5 ⟨_, h5⟩ => ?_
  refine (pChain he hk hS hp pOk_all 136 0 rfl _ _ h5).bind fun st6 h6 => ?_
  rcases h6 with h6 | ⟨_, h6⟩
  · exact .done _ (.inr h6)
  refine (toM2 he hk hS hp hSr hmc h6).bind fun st7 h7 => ?_
  rcases h7 with h7 | ⟨_, h7⟩
  · exact .done _ (.inr h7)
  refine (toT he hk hS hp hSr htls hplt h7).bind fun st8 ⟨_, h8⟩ => ?_
  obtain ⟨y, σc, A⟩ := fillHead he hk hS h8
  have hN : Fits fn c Sd := ⟨by decide, hSd, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), by rw [hk]; rfl, by decide⟩
  exact fn_run he hN fn_ok hp rfl hbud hmem (by rw [hk]; exact hD) hdr A

end

/-- **`KeccakTable::fill`'s contract** (`FillClause`): `Sr` bytes of stack for the C library's functions, `Sd` for a claim. -/
theorem keccak_spec {rt : Runtime} {S Sr Sd : Nat} {cell tb : BitVec 64} {off : Nat} (hp : Placed code k) (hSr : Sr + O.fsz ≤ S)
    (hSd : O.fsz + Sd + drainFrame ≤ S) (hmc : MemcpySpec Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr")
    (hbud : rt.budget ≤ Sd + drainFrame) (hmem : MemSpecs rt.budget) (hD : FillClaimIn rt Sd .keccak) (hdr : DrainSpecMachine rt Sd cell off) :
    FillClause rt S cell tb off keccakVtable.fill .keccak := by
  intro σ T pool wp sc a hoff m he
  have hl : Kraken.label! keccakVtable.fill = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  subst hoff
  exact run (c := ⟨rt, S, σ, T, pool, wp, cell, tb, sc, .keccak, a, m⟩) he rfl (show O.fsz ≤ S by omega) hp hSr hSd hmc htls hplt hbud hmem hD hdr

#guard_axioms keccak_spec

end

end ProverAsm.Layout.TableFill.Keccak
