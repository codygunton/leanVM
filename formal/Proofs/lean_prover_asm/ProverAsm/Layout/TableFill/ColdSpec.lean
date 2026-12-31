module

public import ProverAsm.Layout.TableFill.ColdRun
public import ProverAsm.Layout.TableFill.Spec
import ProverAsm.Heavy

/-!
# The six fills in a process with no pool

`ColdClauseS`: one table's contract where no pool is set up. `cold_fills_spec`: every table's, from the premises of
`fills_spec` and the
contract of the pool's setup (`PoolUpAt`). `fnWalk` of each fill: the checks on its code where it sets the pool up.
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
    ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage ProverAsm.Layout.FnSite
open ProverAsm.Model.Witness.Tables (TableKind)
open ProverAsm.Runtime.X64.DispSite (PoolUpAt SetupNamed SetupRun)
open ProverX64V3Clmul.DispKit (NamedCall)

@[expose] public section

/-- **One table's contract in a process with no pool**, `n` threads detected: the fill `v` of the table `kind` returns
with `ColdPost`, or it ends at a
stop of `Stp`, which holds every stop entry unless the trace rows' instructions are their tables' (`FillStop`), or at a
stop `Gs` of the pool's setup. -/
def ColdClauseS [Host] (rt : Runtime) (S Si : Nat) (cell tb : BitVec 64) (off : Nat)
    (Pl : RtState → BitVec 64 × Nat → Nat → BitVec 64 → BitVec 64 → DataMem → Prop) (Gs : MachineState → Prop)
    (v : Kraken.Label)
    (kind : TableKind) : Prop :=
  ∀ σ T pool wp (sc : Scratches) a n Stp, sc.off = off → FillStop a.trace a.prog Stp → ∀ m,
    Entry ⟨rt, S, σ, T, pool, wp, cell, tb, sc, kind, a, m, some n⟩ → ColdFill ⟨rt, S, σ, T, pool, wp, cell, tb, sc,
        kind, a, m, some n⟩ n →
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ColdPost ⟨rt, S, σ, T, pool, wp, cell, tb, sc, kind, a, m, some n⟩ n Si Pl st.data) ∨ Stp st ∨
          Gs st) ⟨m, Kraken.label! v⟩

/-- Every table's contract in a process with no pool. -/
def ColdFillsSpecS [Host] (rt : Runtime) (S Si : Nat) (cell tb : BitVec 64) (off : Nat)
    (Pl : RtState → BitVec 64 × Nat → Nat → BitVec 64 → BitVec 64 → DataMem → Prop) (Gs : MachineState → Prop) : Prop :=
  ∀ v kind, (v, kind) ∈ tableKinds → ColdClauseS rt S Si cell tb off Pl Gs v.fill kind

/-- **`ColdClauseS` with the setup's call and return named.** -/
def ColdClauseBy [Host] (rt : Runtime) (S Si : Nat) (cell tb : BitVec 64) (off : Nat) (Pl : RtState → BitVec 64 × Nat → Nat → BitVec 64 → BitVec 64 → DataMem → Prop) (Gs : MachineState → Prop) (v : Kraken.Label) (kind : TableKind) : Prop :=
  ∀ σ T pool wp (sc : Scratches) a n Stp, sc.off = off → FillStop a.trace a.prog Stp → ∀ m,
    Entry ⟨rt, S, σ, T, pool, wp, cell, tb, sc, kind, a, m, some n⟩ → ColdFill ⟨rt, S, σ, T, pool, wp, cell, tb, sc, kind, a, m, some n⟩ n →
    SetupNamed rt Si tb off n Pl Gs (fun o st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ColdPostBy ⟨rt, S, σ, T, pool, wp, cell, tb, sc, kind, a, m, some n⟩ n Si Pl o st.data) ∨ Stp st) ⟨m, Kraken.label! v⟩

/-- Every table's contract in a process with no pool, with the setup's call and return named. -/
def ColdFillsSpecBy [Host] (rt : Runtime) (S Si : Nat) (cell tb : BitVec 64) (off : Nat) (Pl : RtState → BitVec 64 × Nat → Nat → BitVec 64 → BitVec 64 → DataMem → Prop) (Gs : MachineState → Prop) : Prop :=
  ∀ v kind, (v, kind) ∈ tableKinds → ColdClauseBy rt S Si cell tb off Pl Gs v.fill kind

end

public section

theorem Set.fnWalk : SetupWalk Set.fn [283, 476, 484, 492] 475 283 := by constructor <;> decide +kernel

theorem Deref.fnWalk : SetupWalk Deref.fn [389, 574, 581, 588] 573 389 := by constructor <;> decide +kernel

theorem Jump.fnWalk : SetupWalk Jump.fn [373, 558, 565, 572] 557 373 := by constructor <;> decide +kernel

theorem Arith.fnWalk : SetupWalk Arith.fn [392, 577, 584, 591] 576 392 := by constructor <;> decide +kernel

theorem Keccak.fnWalk : SetupWalk Keccak.fn [122, 307, 314, 321] 306 122 := by constructor <;> decide +kernel

section
variable [Host]

theorem ColdClauseBy.clause {rt : Runtime} {S Si : Nat} {cell tb : BitVec 64} {off : Nat} {Pl : RtState → BitVec 64 × Nat → Nat → BitVec 64 → BitVec 64 → DataMem → Prop} {Gs : MachineState → Prop} {v : Kraken.Label} {kind : TableKind}
    (h : ColdClauseBy rt S Si cell tb off Pl Gs v kind) : ColdClauseS rt S Si cell tb off Pl Gs v kind := fun σ T pool wp sc a n Stp ho hst m he hK ↦
  (h σ T pool wp sc a n Stp ho hst m he hK).eventually (fun _ h ↦ h.imp (fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3.post⟩) .inl) (fun _ h ↦ .inr (.inr h)) fun _ _ _ _ _ h ↦ h.imp (fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3.post⟩) .inl

/-- **A fill's run in a process with no pool, with the setup's call and return named**, from its run to `__tls_get_addr`'s return. -/
theorem cold_of_head_call {rt : Runtime} {C : FnC} {c : Call} (he : Entry c) {n : Nat} (K : ColdFill c n) {Sd : Nat} (hN : Fits C c Sd)
    {k : Nat} (hC : C.Ok)
    (hp : Placed C.code k) {cuts : List Nat} {back s' : Nat} (hW : SetupWalk C cuts back s') {Si : Nat}
    {Pl : RtState → BitVec 64 × Nat → Nat → BitVec 64 → BitVec 64 → DataMem → Prop} {Gs : MachineState → Prop}
    (hup : PoolUpAt c.rt Si c.tb c.sc.off Pl Gs)
    (hPl : PlaceOk c.tb c.sc.off Pl) (hSi : C.fsz + Si ≤ c.S) (h8 : 8 ≤ Si) {Stp : MachineState → Prop}
    (hst : FillStop c.a.trace c.a.prog Stp) (hbud : c.rt.budget ≤ Sd + drainFrame) (hmem : MemSpecs rt c.rt.budget)
    (hD : FillClaimS c.rt Sd c.kind) (hdr : DrainSpecMachine c.rt Sd c.cell c.sc.off)
    (hA : Eventually (step1 Host.exe) (fun st ↦ ∃ y σc, AtHead C k c (rspOf c.m0 - BitVec.ofNat 64 C.fsz + 8#64) y σc
    st)
      ⟨c.m0, Host.addrOf k⟩) :
    SetupNamed c.rt Si c.tb c.sc.off n Pl Gs (fun o st ↦ (st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧ ColdPostBy c n Si Pl o st.data) ∨ Stp st) ⟨c.m0, Host.addrOf k⟩ := by
  obtain ⟨Stp', hso, hst', hle⟩ := hst.dispatch
  exact NamedCall.pre hA fun st ⟨_, _, A⟩ ↦ (cold_run_call he K hN hC hp hW hup hPl hSi h8 rfl hst' hso hbud hmem (hD.claimAt Stp') hdr A).mono
    fun _ _ h ↦ h.imp_right (hle _)

/-- **A fill's run in a process with no pool**, from its run to `__tls_get_addr`'s return. -/
theorem cold_of_head {rt : Runtime} {C : FnC} {c : Call} (he : Entry c) {n : Nat} (K : ColdFill c n) {Sd : Nat} (hN : Fits C c Sd)
    {k : Nat} (hC : C.Ok)
    (hp : Placed C.code k) {cuts : List Nat} {back s' : Nat} (hW : SetupWalk C cuts back s') {Si : Nat}
    {Pl : RtState → BitVec 64 × Nat → Nat → BitVec 64 → BitVec 64 → DataMem → Prop} {Gs : MachineState → Prop}
    (hup : PoolUpAt c.rt Si c.tb c.sc.off Pl Gs)
    (hPl : PlaceOk c.tb c.sc.off Pl) (hSi : C.fsz + Si ≤ c.S) (h8 : 8 ≤ Si) {Stp : MachineState → Prop}
    (hst : FillStop c.a.trace c.a.prog Stp) (hbud : c.rt.budget ≤ Sd + drainFrame) (hmem : MemSpecs rt c.rt.budget)
    (hD : FillClaimS c.rt Sd c.kind) (hdr : DrainSpecMachine c.rt Sd c.cell c.sc.off)
    (hA : Eventually (step1 Host.exe) (fun st ↦ ∃ y σc, AtHead C k c (rspOf c.m0 - BitVec.ofNat 64 C.fsz + 8#64) y σc
    st)
      ⟨c.m0, Host.addrOf k⟩) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧ ColdPost c n Si Pl
        st.data) ∨
      Stp st ∨ Gs st) ⟨c.m0, Host.addrOf k⟩ :=
  (cold_of_head_call he K hN hC hp hW hup hPl hSi h8 hst hbud hmem hD hdr hA).eventually (fun _ h ↦ h.imp (fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3.post⟩) .inl) (fun _ h ↦ .inr (.inr h))
    fun _ _ _ _ _ h ↦ h.imp (fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3.post⟩) .inl

variable {rt : Runtime} {S Sr Sd Si k : Nat} {cell tb : BitVec 64} {off : Nat}
  {Pl : RtState → BitVec 64 × Nat → Nat → BitVec 64 → BitVec 64 → DataMem → Prop} {Gs : MachineState → Prop}

/-- **`SET`'s fill in a process with no pool, with the setup's call and return named.** -/
theorem Set.cold_spec_call (hp : Placed ProverX64V3Clmul.Witness.TableFill.code k) (hSr : Sr + Set.O.fsz ≤ S)
    (hSd : Set.O.fsz + Sd + drainFrame ≤ S)
    (hSi : Set.O.fsz + Si ≤ S) (h8 : 8 ≤ Si) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr")
    (hbud : rt.budget ≤ Sd + drainFrame) (hmem : MemSpecs rt rt.budget) (hD : FillClaimS rt Sd .set)
    (hdr : DrainSpecMachine rt Sd cell off)
    (hup : PoolUpAt rt Si tb off Pl Gs) (hPl : PlaceOk tb off Pl) : ColdClauseBy rt S Si cell tb off Pl Gs setVtable.fill
    .set := by
  intro σ T pool wp sc a n Stp hoff hst m he K
  have hl : Kraken.label! setVtable.fill = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  subst hoff
  exact cold_of_head_call he K (Set.fits rfl hSd) Set.fn_ok hp Set.fnWalk hup hPl hSi h8 hst hbud hmem hD hdr
    (Set.atHead he rfl (show Set.O.fsz ≤ S by omega) hp hSr htls hplt)

/-- **`SET`'s fill in a process with no pool.** -/
theorem Set.cold_spec (hp : Placed ProverX64V3Clmul.Witness.TableFill.code k) (hSr : Sr + Set.O.fsz ≤ S)
    (hSd : Set.O.fsz + Sd + drainFrame ≤ S)
    (hSi : Set.O.fsz + Si ≤ S) (h8 : 8 ≤ Si) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr")
    (hbud : rt.budget ≤ Sd + drainFrame) (hmem : MemSpecs rt rt.budget) (hD : FillClaimS rt Sd .set)
    (hdr : DrainSpecMachine rt Sd cell off)
    (hup : PoolUpAt rt Si tb off Pl Gs) (hPl : PlaceOk tb off Pl) : ColdClauseS rt S Si cell tb off Pl Gs setVtable.fill
    .set :=
  (Set.cold_spec_call hp hSr hSd hSi h8 htls hplt hbud hmem hD hdr hup hPl).clause

/-- **`DEREF`'s fill in a process with no pool, with the setup's call and return named.** -/
theorem Deref.cold_spec_call (hp : Placed ProverX64V3Clmul.Witness.TableFill2.code k) (hSr : Sr + Deref.O.fsz ≤ S)
    (hSd : Deref.O.fsz + Sd + drainFrame ≤ S)
    (hSi : Deref.O.fsz + Si ≤ S) (h8 : 8 ≤ Si) (hmc : MemcpySpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb)
    (hplt : PltJmp "__tls_get_addr")
    (hbud : rt.budget ≤ Sd + drainFrame) (hmem : MemSpecs rt rt.budget) (hD : FillClaimS rt Sd .deref)
    (hdr : DrainSpecMachine rt Sd cell off)
    (hup : PoolUpAt rt Si tb off Pl Gs) (hPl : PlaceOk tb off Pl) : ColdClauseBy rt S Si cell tb off Pl Gs
        derefVtable.fill
    .deref := by
  intro σ T pool wp sc a n Stp hoff hst m he K
  have hl : Kraken.label! derefVtable.fill = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  subst hoff
  exact cold_of_head_call he K (Deref.fits rfl hSd) Deref.fn_ok hp Deref.fnWalk hup hPl hSi h8 hst hbud hmem hD hdr
    (Deref.atHead he rfl (show Deref.O.fsz ≤ S by omega) hp hSr hmc htls hplt)

/-- **`DEREF`'s fill in a process with no pool.** -/
theorem Deref.cold_spec (hp : Placed ProverX64V3Clmul.Witness.TableFill2.code k) (hSr : Sr + Deref.O.fsz ≤ S)
    (hSd : Deref.O.fsz + Sd + drainFrame ≤ S)
    (hSi : Deref.O.fsz + Si ≤ S) (h8 : 8 ≤ Si) (hmc : MemcpySpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb)
    (hplt : PltJmp "__tls_get_addr")
    (hbud : rt.budget ≤ Sd + drainFrame) (hmem : MemSpecs rt rt.budget) (hD : FillClaimS rt Sd .deref)
    (hdr : DrainSpecMachine rt Sd cell off)
    (hup : PoolUpAt rt Si tb off Pl Gs) (hPl : PlaceOk tb off Pl) : ColdClauseS rt S Si cell tb off Pl Gs
        derefVtable.fill
    .deref :=
  (Deref.cold_spec_call hp hSr hSd hSi h8 hmc htls hplt hbud hmem hD hdr hup hPl).clause

/-- **`JUMP`'s fill in a process with no pool, with the setup's call and return named.** -/
theorem Jump.cold_spec_call (hp : Placed ProverX64V3Clmul.Witness.TableFill3.code k) (hSr : Sr + Jump.O.fsz ≤ S)
    (hSd : Jump.O.fsz + Sd + drainFrame ≤ S)
    (hSi : Jump.O.fsz + Si ≤ S) (h8 : 8 ≤ Si) (hmc : MemcpySpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb)
    (hplt : PltJmp "__tls_get_addr")
    (hbud : rt.budget ≤ Sd + drainFrame) (hmem : MemSpecs rt rt.budget) (hD : FillClaimS rt Sd .jump)
    (hdr : DrainSpecMachine rt Sd cell off)
    (hup : PoolUpAt rt Si tb off Pl Gs) (hPl : PlaceOk tb off Pl) : ColdClauseBy rt S Si cell tb off Pl Gs
        jumpVtable.fill
    .jump := by
  intro σ T pool wp sc a n Stp hoff hst m he K
  have hl : Kraken.label! jumpVtable.fill = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  subst hoff
  exact cold_of_head_call he K (Jump.fits rfl hSd) Jump.fn_ok hp Jump.fnWalk hup hPl hSi h8 hst hbud hmem hD hdr
    (Jump.atHead he rfl (show Jump.O.fsz ≤ S by omega) hp hSr hmc htls hplt)

/-- **`JUMP`'s fill in a process with no pool.** -/
theorem Jump.cold_spec (hp : Placed ProverX64V3Clmul.Witness.TableFill3.code k) (hSr : Sr + Jump.O.fsz ≤ S)
    (hSd : Jump.O.fsz + Sd + drainFrame ≤ S)
    (hSi : Jump.O.fsz + Si ≤ S) (h8 : 8 ≤ Si) (hmc : MemcpySpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb)
    (hplt : PltJmp "__tls_get_addr")
    (hbud : rt.budget ≤ Sd + drainFrame) (hmem : MemSpecs rt rt.budget) (hD : FillClaimS rt Sd .jump)
    (hdr : DrainSpecMachine rt Sd cell off)
    (hup : PoolUpAt rt Si tb off Pl Gs) (hPl : PlaceOk tb off Pl) : ColdClauseS rt S Si cell tb off Pl Gs
        jumpVtable.fill
    .jump :=
  (Jump.cold_spec_call hp hSr hSd hSi h8 hmc htls hplt hbud hmem hD hdr hup hPl).clause

/-- **`XOR` and `MUL`'s fill in a process with no pool, with the setup's call and return named.** -/
theorem Arith.cold_spec_call (hp : Placed ProverX64V3Clmul.Witness.TableFill5.code k) (hSr : Sr + 8176 ≤ S)
    (hSd : 8176 + Sd + drainFrame ≤ S)
    (hSi : 8176 + Si ≤ S) (h8 : 8 ≤ Si) (hmc : MemcpySpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb)
    (hplt : PltJmp "__tls_get_addr")
    (hbud : rt.budget ≤ Sd + drainFrame) (hmem : MemSpecs rt rt.budget) {x : Bool} (hD : FillClaimS rt Sd (.arith x))
    (hdr : DrainSpecMachine rt Sd cell off)
    (hup : PoolUpAt rt Si tb off Pl Gs) (hPl : PlaceOk tb off Pl) : ColdClauseBy rt S Si cell tb off Pl Gs
        arithVtable.fill
    (.arith x) := by
  intro σ T pool wp sc a n Stp hoff hst m he K
  have hl : Kraken.label! arithVtable.fill = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  subst hoff
  refine cold_of_head_call he K (Arith.fits (x := x) rfl hSd) Arith.fn_ok hp Arith.fnWalk hup hPl hSi h8 hst hbud hmem hD hdr
      ?_
  cases x
  · exact Arith.atHeadF he rfl (show 8176 ≤ S by omega) hp hSr hmc htls hplt
  · exact Arith.atHeadT he rfl (show 8176 ≤ S by omega) hp hSr hmc htls hplt

/-- **`XOR` and `MUL`'s fill in a process with no pool.** -/
theorem Arith.cold_spec (hp : Placed ProverX64V3Clmul.Witness.TableFill5.code k) (hSr : Sr + 8176 ≤ S)
    (hSd : 8176 + Sd + drainFrame ≤ S)
    (hSi : 8176 + Si ≤ S) (h8 : 8 ≤ Si) (hmc : MemcpySpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb)
    (hplt : PltJmp "__tls_get_addr")
    (hbud : rt.budget ≤ Sd + drainFrame) (hmem : MemSpecs rt rt.budget) {x : Bool} (hD : FillClaimS rt Sd (.arith x))
    (hdr : DrainSpecMachine rt Sd cell off)
    (hup : PoolUpAt rt Si tb off Pl Gs) (hPl : PlaceOk tb off Pl) : ColdClauseS rt S Si cell tb off Pl Gs
        arithVtable.fill
    (.arith x) :=
  (Arith.cold_spec_call hp hSr hSd hSi h8 hmc htls hplt hbud hmem hD hdr hup hPl).clause

/-- **`KECCAK`'s fill in a process with no pool, with the setup's call and return named.** -/
theorem Keccak.cold_spec_call (hp : Placed ProverX64V3Clmul.Witness.TableFill4.code k) (hSr : Sr + Keccak.O.fsz ≤ S)
    (hSd : Keccak.O.fsz + Sd + drainFrame ≤ S)
    (hSi : Keccak.O.fsz + Si ≤ S) (h8 : 8 ≤ Si) (hmc : MemcpySpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb)
    (hplt : PltJmp "__tls_get_addr")
    (hbud : rt.budget ≤ Sd + drainFrame) (hmem : MemSpecs rt rt.budget) (hD : FillClaimS rt Sd .keccak)
    (hdr : DrainSpecMachine rt Sd cell off)
    (hup : PoolUpAt rt Si tb off Pl Gs) (hPl : PlaceOk tb off Pl) : ColdClauseBy rt S Si cell tb off Pl Gs
        keccakVtable.fill
    .keccak := by
  intro σ T pool wp sc a n Stp hoff hst m he K
  have hl : Kraken.label! keccakVtable.fill = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  subst hoff
  exact cold_of_head_call he K (Keccak.fits rfl hSd) Keccak.fn_ok hp Keccak.fnWalk hup hPl hSi h8 hst hbud hmem hD hdr
    (Keccak.atHead he rfl (show Keccak.O.fsz ≤ S by omega) hp hSr hmc htls hplt)

/-- **`KECCAK`'s fill in a process with no pool.** -/
theorem Keccak.cold_spec (hp : Placed ProverX64V3Clmul.Witness.TableFill4.code k) (hSr : Sr + Keccak.O.fsz ≤ S)
    (hSd : Keccak.O.fsz + Sd + drainFrame ≤ S)
    (hSi : Keccak.O.fsz + Si ≤ S) (h8 : 8 ≤ Si) (hmc : MemcpySpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb)
    (hplt : PltJmp "__tls_get_addr")
    (hbud : rt.budget ≤ Sd + drainFrame) (hmem : MemSpecs rt rt.budget) (hD : FillClaimS rt Sd .keccak)
    (hdr : DrainSpecMachine rt Sd cell off)
    (hup : PoolUpAt rt Si tb off Pl Gs) (hPl : PlaceOk tb off Pl) : ColdClauseS rt S Si cell tb off Pl Gs
        keccakVtable.fill
    .keccak :=
  (Keccak.cold_spec_call hp hSr hSd hSi h8 hmc htls hplt hbud hmem hD hdr hup hPl).clause

/-- **The fills' contract in a process with no pool, with the setup's call and return named**, `Sr` bytes of stack for the C library's functions, `Sd` for a claim and `Si` for the pool's setup. -/
theorem cold_fills_spec_call {kS kD kJ kK kA tS tD tJ tA kC kI kF : Nat}
    (hpS : Placed ProverX64V3Clmul.Witness.TableFill.code kS)
    (hpD : Placed ProverX64V3Clmul.Witness.TableFill2.code kD) (hpJ : Placed ProverX64V3Clmul.Witness.TableFill3.code
    kJ)
    (hpK : Placed ProverX64V3Clmul.Witness.TableFill4.code kK) (hpA : Placed ProverX64V3Clmul.Witness.TableFill5.code
    kA)
    (htS : Placed ProverX64V3Clmul.Witness.Closure0Closure22.code tS)
    (htD : Placed ProverX64V3Clmul.Witness.Closure0Closure23.code tD)
    (htJ : Placed ProverX64V3Clmul.Witness.Closure2Closure2.code tJ)
    (htA : Placed ProverX64V3Clmul.Witness.Closure0Closure24.code tA)
    (hpC : Placed ProverX64V3Clmul.Verifier.FieldClmul.code kC) (hpI : Placed ProverX64V3Clmul.Field.F64Inv.code kI)
    (hpF : Placed ProverX64V3Clmul.Field.Gf264Frobenius.code kF)
    (hSr : Sr + 72464 ≤ S) (hSd : 72464 + Sd + drainFrame ≤ S) (hSs : FillTramp.Set.O.fsz + 56 + rt.budget + 16 ≤ Sd)
    (hSe : FillTramp.Deref.O.fsz + 56 + rt.budget + 16 ≤ Sd) (hSj : FillTramp.Jump.O.fsz +
    (ProverX64V3Clmul.Field.Inv.invStack + 8) + rt.budget + 16 ≤ Sd)
    (hSa : FillTramp.Arith.O.fsz + 56 + rt.budget + 16 ≤ Sd) (hmc : MemcpySpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb)
    (hplt : PltJmp "__tls_get_addr")
    (hmem : MemSpecs rt rt.budget) (hdr : DrainSpecMachine rt Sd cell off) (hK : FillClaimS rt Sd .keccak)
    (hSi : 72464 + Si ≤ S) (h8 : 8 ≤ Si) (hup : PoolUpAt rt Si tb off Pl Gs) (hPl : PlaceOk tb off Pl) :
    ColdFillsSpecBy rt S Si cell tb off Pl Gs := by
  have leR : ∀ {n}, n ≤ 72464 → Sr + n ≤ S := fun hn => Nat.le_trans (Nat.add_le_add_left hn Sr) hSr
  have leD : ∀ {n}, n ≤ 72464 → n + Sd + drainFrame ≤ S := fun hn => by omega
  have leI : ∀ {n}, n ≤ 72464 → n + Si ≤ S := fun hn => by omega
  intro v kind hk
  simp only [tableKinds, tableVtables, ProverAsm.Model.Witness.Tables.tables, List.zip_cons_cons, List.zip_nil_right,
    List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hk
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Arith.cold_spec_call hpA (leR (n := 8176) (by decide)) (leD (n := 8176) (by decide)) (leI (n := 8176) (by decide))
      h8 hmc htls hplt (by omega) hmem
      (fun _ _ _ _ _ _ _ hst => FillTramp.Arith.arith_claim true hst htA hpC le_rfl hSa) hdr hup hPl
  · exact Arith.cold_spec_call hpA (leR (n := 8176) (by decide)) (leD (n := 8176) (by decide)) (leI (n := 8176) (by decide))
      h8 hmc htls hplt (by omega) hmem
      (fun _ _ _ _ _ _ _ hst => FillTramp.Arith.arith_claim false hst htA hpC le_rfl hSa) hdr hup hPl
  · exact Set.cold_spec_call hpS (leR (n := 2352) (by decide)) (leD (n := 2352) (by decide)) (leI (n := 2352) (by decide)) h8
      htls hplt (by omega) hmem
      (fun _ _ _ _ _ _ _ hst => FillTramp.Set.set_claim hst htS hpC le_rfl hSs) hdr hup hPl
  · exact Deref.cold_spec_call hpD (leR (n := 8176) (by decide)) (leD (n := 8176) (by decide)) (leI (n := 8176) (by decide))
      h8 hmc htls hplt (by omega) hmem
      (fun _ _ _ _ _ _ _ hst => FillTramp.Deref.deref_claim hst htD hpC le_rfl hSe) hdr hup hPl
  · exact Jump.cold_spec_call hpJ (leR (n := 7664) (by decide)) (leD (n := 7664) (by decide)) (leI (n := 7664) (by decide))
      h8 hmc htls hplt (by omega) hmem
      (fun _ _ _ _ _ _ _ hst => FillTramp.Jump.jump_claim hst htJ hpC hpI hpF le_rfl hSj) hdr hup hPl
  · exact Keccak.cold_spec_call hpK hSr hSd hSi h8 hmc htls hplt (by omega) hmem hK hdr hup hPl

/-- **The fills' contract in a process with no pool**, `Sr` bytes of stack for the C library's functions, `Sd` for a
claim and `Si` for the pool's setup. -/
theorem cold_fills_spec {kS kD kJ kK kA tS tD tJ tA kC kI kF : Nat}
    (hpS : Placed ProverX64V3Clmul.Witness.TableFill.code kS)
    (hpD : Placed ProverX64V3Clmul.Witness.TableFill2.code kD) (hpJ : Placed ProverX64V3Clmul.Witness.TableFill3.code
    kJ)
    (hpK : Placed ProverX64V3Clmul.Witness.TableFill4.code kK) (hpA : Placed ProverX64V3Clmul.Witness.TableFill5.code
    kA)
    (htS : Placed ProverX64V3Clmul.Witness.Closure0Closure22.code tS)
    (htD : Placed ProverX64V3Clmul.Witness.Closure0Closure23.code tD)
    (htJ : Placed ProverX64V3Clmul.Witness.Closure2Closure2.code tJ)
    (htA : Placed ProverX64V3Clmul.Witness.Closure0Closure24.code tA)
    (hpC : Placed ProverX64V3Clmul.Verifier.FieldClmul.code kC) (hpI : Placed ProverX64V3Clmul.Field.F64Inv.code kI)
    (hpF : Placed ProverX64V3Clmul.Field.Gf264Frobenius.code kF)
    (hSr : Sr + 72464 ≤ S) (hSd : 72464 + Sd + drainFrame ≤ S) (hSs : FillTramp.Set.O.fsz + 56 + rt.budget + 16 ≤ Sd)
    (hSe : FillTramp.Deref.O.fsz + 56 + rt.budget + 16 ≤ Sd) (hSj : FillTramp.Jump.O.fsz +
    (ProverX64V3Clmul.Field.Inv.invStack + 8) + rt.budget + 16 ≤ Sd)
    (hSa : FillTramp.Arith.O.fsz + 56 + rt.budget + 16 ≤ Sd) (hmc : MemcpySpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb)
    (hplt : PltJmp "__tls_get_addr")
    (hmem : MemSpecs rt rt.budget) (hdr : DrainSpecMachine rt Sd cell off) (hK : FillClaimS rt Sd .keccak)
    (hSi : 72464 + Si ≤ S) (h8 : 8 ≤ Si) (hup : PoolUpAt rt Si tb off Pl Gs) (hPl : PlaceOk tb off Pl) :
    ColdFillsSpecS rt S Si cell tb off Pl Gs :=
  fun _ _ hk ↦ (cold_fills_spec_call hpS hpD hpJ hpK hpA htS htD htJ htA hpC hpI hpF hSr hSd hSs hSe hSj hSa hmc htls hplt hmem hdr hK hSi h8 hup hPl _ _ hk).clause

end

#guard_axioms cold_fills_spec_call
#guard_axioms cold_fills_spec
#guard_axioms ColdClauseBy.clause
#guard_axioms cold_of_head_call
#guard_axioms Set.cold_spec_call
#guard_axioms Deref.cold_spec_call
#guard_axioms Jump.cold_spec_call
#guard_axioms Arith.cold_spec_call
#guard_axioms Keccak.cold_spec_call

end

end ProverAsm.Layout.TableFill
