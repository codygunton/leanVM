module

public import ProverAsm.Layout.TableFill.Set.Head
public import ProverAsm.Layout.FillJob.SetFill

/-!
# `SetTable::fill`'s contract

`toHead`: the prologue's walk takes the entry to the head. Then `toJ` and `toT` (`Set.Steps`) to `__tls_get_addr`'s return, and the generic run
(`fn_run`) from there to the return. `set_spec`: `SET`'s contract (`FillClauseS`), from the placed code of the fill, of
its trampoline and of
`verifier::field::clmul`, and from the contracts of the C library and of the pool (`DrainSpecMachine`).
-/

namespace ProverAsm.Layout.TableFill.Set

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout
open ProverX64V3Clmul.Witness.TableFill (code)

public section

variable [Host] {k : Nat}

section
variable {c : Call} (he : Entry c) (hk : c.kind = .set) (hS : O.fsz ≤ c.S) (hp : Placed code k)
include he hk hS hp

/-- **The prologue**: from the entry to the head, memory since the entry `MemAt`. -/
theorem toHead : Eventually (step1 Host.exe) (fun st => ∃ g, At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) head
    (fun _ d => MemAt c d) g st) ⟨c.m0, Host.addrOf k⟩ := by
  have hO := offsOk hk
  have hA := entry_at (k := k) he hS hO.n hO.pos (os := slots) (by decide) (H := fun _ _ => False)
    (P := fun _ d => MemAt c d) (MemAt.entry he)
  refine hA.walk hp wE ⟨trivial, trivial⟩ ⟨fun st1 hl => .done _ ⟨_, head_at he hS hO.n hO.pos hO.pad
    hO.rows hA hl.1 hl.2.2 (ex := [(50, .load 0 16 8), (51, .load 0 8 8), (52, .load 0 88 8)]) (by decide) wE_0
    wE_cov fun hfs => MemAt.step he hS (MemAt.entry he) hfs⟩, trivial⟩

/-- **From the entry to `__tls_get_addr`'s return**, a pool set up or not. -/
theorem atHead {Sr : Nat} (hSr : Sr + O.fsz ≤ c.S) (htls : TlsGetAddrSpec c.rt Sr c.tb)
    (hplt : PltJmp "__tls_get_addr") : Eventually (step1 Host.exe)
      (fun st => ∃ y σc, AtHead fn k c (rspOf c.m0 - BitVec.ofNat 64 fn.fsz + 8#64) y σc st) ⟨c.m0, Host.addrOf k⟩ := by
  refine (toHead he hk hS hp).bind fun st1 ⟨_, h1⟩ => ?_
  refine (toJ he hk hS hp h1 h1.p).bind fun st2 h2 => ?_
  obtain ⟨_, h2⟩ := h2
  refine (toT he hk hS hp hSr htls hplt h2).bind fun st3 h3 => ?_
  obtain ⟨_, h3⟩ := h3
  exact .done _ (fillHead he hk hS h3)

omit [Host] he hS hp in
/-- The function's numbers. -/
theorem fits {Sd : Nat} (hSd : O.fsz + Sd + drainFrame ≤ c.S) : Fits fn c Sd :=
  ⟨by decide, hSd, List.mem_cons_of_mem _ List.mem_cons_self, by rw [hk]; rfl, by decide⟩

/-- **The fill's run**: a stop or the return with `FillPost`. -/
theorem run (hw : c.cold = none) {Stp : MachineState → Prop} (hst : FillStop c.a.trace c.a.prog Stp) (hso : StopsOk Stp)
    {Sr Sd : Nat}
    (hSr : Sr + O.fsz ≤ c.S) (hSd : O.fsz + Sd + drainFrame ≤ c.S) (htls : TlsGetAddrSpec c.rt Sr c.tb)
    (hplt : PltJmp "__tls_get_addr") (hbud : c.rt.budget ≤ Sd + drainFrame) (hmem : MemSpecs c.rt c.rt.budget)
    (hD : FillClaimAt c.rt Sd .set Stp)
    (hdr : DrainSpecMachine c.rt Sd c.cell c.sc.off) :
    Eventually (step1 Host.exe) (fun st => (st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧ FillPost c st.data)
        ∨ Stp st)
      ⟨c.m0, Host.addrOf k⟩ := by
  exact (atHead he hk hS hp hSr htls hplt).bind fun st1 ⟨_, _, A⟩ =>
    fn_run he (fits hk hSd) fn_ok hp rfl hst hso hbud hmem (by rw [hk]; exact hD) hdr hw A

end

/-- **`SetTable::fill`'s contract** at one stop (`FillClauseAt`): `Sr` bytes of stack for `__tls_get_addr`, `Sd` for a claim. -/
theorem set_spec_at {rt : Runtime} {S Sr Sd : Nat} {cell tb : BitVec 64} {off : Nat} (hp : Placed code k) (hSr : Sr + O.fsz ≤ S)
    (hSd : O.fsz + Sd + drainFrame ≤ S) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr") (hbud : rt.budget ≤ Sd + drainFrame)
    (hmem : MemSpecs rt rt.budget) {Stp : MachineState → Prop} (hD : FillClaimAt rt Sd .set Stp) (hdr : DrainSpecMachine rt Sd cell off) :
    FillClauseAt rt S cell tb off setVtable.fill .set Stp := by
  intro σ T pool wp sc a hoff hst hso m he
  have hl : Kraken.label! setVtable.fill = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  subst hoff
  exact run (c := ⟨rt, S, σ, T, pool, wp, cell, tb, sc, .set, a, m, none⟩) he rfl (show O.fsz ≤ S by omega) hp rfl hst
      hso hSr
      hSd htls hplt hbud hmem hD hdr

/-- **`SetTable::fill`'s contract** (`FillClauseS`), from the contract at one stop. -/
theorem set_spec {rt : Runtime} {S Sr Sd : Nat} {cell tb : BitVec 64} {off : Nat} (hp : Placed code k) (hSr : Sr + O.fsz ≤ S)
    (hSd : O.fsz + Sd + drainFrame ≤ S) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr") (hbud : rt.budget ≤ Sd + drainFrame)
    (hmem : MemSpecs rt rt.budget) (hD : FillClaimS rt Sd .set) (hdr : DrainSpecMachine rt Sd cell off) :
    FillClauseS rt S cell tb off setVtable.fill .set := by
  intro σ T pool wp sc a Stp hoff hst m he
  obtain ⟨Stp', hso, hst', hle⟩ := hst.dispatch
  exact (set_spec_at hp hSr hSd htls hplt hbud hmem (hD.claimAt Stp') hdr σ T pool wp sc a hoff hst' hso m he).mono
    fun _ h => h.imp_right (hle _)

/-- **`SetTable::fill`'s contract with its trampoline's claims proved**: the trampoline and `verifier::field::clmul` placed, `Sm` bytes of stack for the
C library's functions. -/
theorem set_fill {kt kc : Nat} {rt : Runtime} {S Sr Sd : Nat} {cell tb : BitVec 64} {off : Nat} (hp : Placed code k)
    (hpT : Placed ProverX64V3Clmul.Witness.Closure0Closure22.code kt) (hpC : Placed ProverX64V3Clmul.Verifier.FieldClmul.code kc)
    (hSr : Sr + O.fsz ≤ S) (hSd : O.fsz + Sd + drainFrame ≤ S) (hSm : FillTramp.Set.O.fsz + 56 + rt.budget + 16 ≤ Sd)
    (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr") (hmem : MemSpecs rt rt.budget) (hdr : DrainSpecMachine rt Sd cell off) :
    FillClauseS rt S cell tb off setVtable.fill .set :=
  set_spec hp hSr hSd htls hplt (by omega) hmem (fun _ _ _ _ _ _ _ hst => FillTramp.Set.set_claim hst hpT hpC le_rfl
      hSm) hdr

#guard_axioms set_fill

end

end ProverAsm.Layout.TableFill.Set
