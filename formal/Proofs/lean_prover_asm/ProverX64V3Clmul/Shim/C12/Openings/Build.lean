import ProverX64V3Clmul.Runtime.Threads.Pool.SiteKit
import ProverAsm.Layout.X64.Build.D3.Join
import ProverAsm.Layout.X64.Build.Front
import ProverX64V3Clmul.Shim.C12.PowersSafeTarget
import ProverAsm.Heavy

/-!
# C12.11, clauses 12 and 14, and C12.12: the build's dispatches are reached from its entry

`to_powers_span`: from the entry of `prove_execution`'s build (directive 118, `BuildPreAt`) with a pool of two threads or more and
more than `4096` words in the run, the run is at the store that opens `g_powers`' dispatch (`D1.AtOpen`, with what `d1_core`
takes of the vtable, the constant and the frame), or at a stop. `to_writer`: from S3's end (directive 1856, which `build_1856` reaches from the
same entry), with two threads and more than `512` inputs, the run is at the store that opens the committed writer's dispatch, a `DispSite` site, with
all premises of `DispSite.disp_run` (`Pt`, `AtOpen`, `JobTo`).
-/

namespace Deployment.C12.Openings

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.D1 ProverAsm.Layout.X64.Build.T

section Powers
variable [Host] {Stp : MachineState → Prop} {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **`g_powers`' opening is reached** from the build's entry, with two threads or more and more than `4096` words. -/
theorem to_powers_span [StopOk Stp a] (hp : Placed code k) (h : BuildPreAt .none rt S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr")
    (hT : 2 ≤ T) (hT64 : T < 2 ^ 64) (hn : 4096 < a.run.span) :
    Eventually (step1 Host.exe) (fun o ↦ Stp o ∨ ∃ σ' base n, D1.AtOpen k rt σ0 T pool wp cell sc a m0 σ' base n o ∧ 0 < n)
      ⟨m0, Host.addrOf (k + 118)⟩ := by
  have : StopOkC ⟨[LibSite.c "malloc" (Host.addrOf (k + 187)) VecExit], [], [], []⟩ Stp a :=
    StopOkC.of_stopOk (fun s hs _ he ↦ by
      obtain rfl := List.mem_singleton.1 hs
      exact he) fun _ hd ↦ absurd hd List.not_mem_nil
  have hp : PlacedBut 1856 code k := hp
  have hS8 : 8 ≤ S := by omega
  have hst : AtB k σ0 T sc a (tb + addrOf inTaskDtpoffLabel) m0 c0 (P0 m0) (startG (tb + addrOf inTaskDtpoffLabel) m0)
      ⟨m0, Host.addrOf (k + c0.i)⟩ :=
    (start_at h hS8 (fun q hq hx ↦ hq (let ⟨r, hr, hin⟩ := hx; ⟨r, List.mem_append_left _ hr, hin⟩)) rfl).toRel
  refine (s1_named (Stp := Stp) (G := ⟨[LibSite.c "malloc" (Host.addrOf (k + 187)) VecExit], [], [], []⟩) List.mem_cons_self hp h
    hSr hmal hst).bind fun s hs ↦ ?_
  rcases hs with ⟨g, hA⟩ | hs
  swap
  · exact .done _ (.inl hs)
  refine (cZ_step hp h hSr htls hplt hA).bind fun s ⟨g, hA⟩ ↦ (cT_step hp h hS8 hA).bind fun s ⟨g, hA⟩ ↦
    (cD_step hp h hS8 hA).bind fun s hs ↦ ?_
  have e : (g 26).toNat = a.run.span := by
    rw [hA.p.1.1.1.2.2.2.2.1 26 (by decide) (by decide)]
    exact nS_span h
  rcases hs with ⟨h1, -⟩ | ⟨-, g, hg, hA⟩
  · rw [e, show threadsOf none T = T from rfl, Nat.mod_eq_of_lt hT64] at h1
    omega
  · have e : (⟨s.data, Host.addrOf (k + 230)⟩ : MachineState) = s :=
      by rw [show Host.addrOf (k + 230) = s.pc from hA.pc.symm]
    have hN : 4096 < nOf g := hg
    exact e ▸ (pub_open hp (.inl rfl) h hS8 hT hA).mono fun o ⟨σ', _, ho, _⟩ ↦ .inr ⟨σ', _, _, ho, by omega⟩

/-- **C12.12's premises hold at `g_powers`' dispatch**, reached from the build's entry: at the opening `o`, for the sequential view
`m` of `drain`'s call, the job is published, its words and its live buffer of `n` words are in place, and for each stack view
`drain`'s entry, the pool's bytes and the job's bytes hold (all in `AtJob`). So its claims are safe there
(`powersClaimsSafe_holds`), and no claim stops. Or the run is at a stop before. -/
theorem to_powers_claims [StopOk Stp a] (hp : Placed code k) {kt : Nat}
    (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt)
    (h : BuildPreAt .none rt S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr")
    {Sd : Nat} (hd : DrainSpecMachine rt Sd cell sc.off) (h40 : 40 ≤ Sd) (hSd : Sd + drainFrame + 8 ≤ S)
    (hbud : rt.budget ≤ Sd + drainFrame) (hT : 2 ≤ T) (hT64 : T < 2 ^ 64) (hn : 4096 < a.run.span) :
    Eventually (step1 Host.exe) (fun o ↦ Stp o ∨ ∃ σ' base n m slot, D1.AtOpen k rt σ0 T pool wp cell sc a m0 σ' base n o ∧
      D1.AtJob rt σ' T wp cell sc (rspOf m0) Sd base n o m ∧ 0 < n ∧ (base, 8 * n) ∈ σ'.live ∧
      ∀ stk mem, ProverAsm.Runtime.Placed Sd T stk σ' m mem →
        ∃ (X : Type) (I : X → Conf → Prop) (fp : X → Conf → Nat → Foot),
          Safe (dispOf rt Sd T sc.tbs sc.off (d1Job (rspOf m0) n) cell σ' sc.lines 0 m slot (fun _ ↦ False) (fun _ ↦ False) stk mem)
            (fun γ d ↦ RtAt rt γ.rt d ∧ (base, 8 * n) ∈ γ.rt.live ∧
              ∀ j < n, WordAt d (base + BitVec.ofNat 64 (8 * j)) 8 (ProverX64V3Clmul.Pool.GPowers.gWord j).toNat) I fp)
      ⟨m0, Host.addrOf (k + 118)⟩ := by
  refine (to_powers_span hp h hSr hmal htls hplt hT hT64 hn).mono fun o ho ↦ ho.imp_right fun ⟨σ', base, n, hO, hn0⟩ ↦ ?_
  have J := (d1_job hp hpT h hd h40 hSd hbud hT hO).1
  obtain ⟨slot, out, J0, I0, hA, hinv, hcell, hJ⟩ := id J
  have hlive : (base, 8 * n) ∈ σ'.live := (hO.buf.resolve_left (by omega)).1
  refine ⟨σ', base, n, _, slot, hO, J, hn0, hlive, fun stk mem hP ↦ ?_⟩
  exact Deployment.C12.Target.powersClaimsSafe_holds kt rt Sd T sc.off n (8 * n) σ' sc.lines sc.tbs _ cell _ _ _ _ base slot
    (fun _ ↦ False) hpT h40 (by omega) hn0 le_rfl hlive (by obtain ⟨_, _, _, _, _, h6, _⟩ := hA.pre; exact h6) hinv hA.there.ids hcell stk mem hP (hA.entry stk mem)
    (hA.pool stk mem) (hJ stk mem)

end Powers

section Writer
open ProverAsm.Runtime.X64.DispSite (SiteC Pt JobTo)
open ProverAsm.Layout.X64.Build.Disp ProverAsm.Layout.X64.Build.D3 ProverAsm.Layout.X64.Build.S3
open ProverAsm.Witness.X64.Tramp.Run (runCalls runCalls_exits)

/-- **All premises of `DispSite.disp_run`** on the states: the test `s`, the opening `o`, the job. -/
def AtDispSite [Host] (C : SiteC) (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (mE : MachineData) (F : BitVec 64) (Sd : Nat) (o : MachineState) : Prop :=
  ∃ l σ s rs job J R W End Wr stop, Pt C rt S σ0 T pool wp cell sc mE F Sd l σ s rs ∧
    ProverAsm.Runtime.X64.DispSite.AtOpen C k rt σ0 T pool wp cell sc mE rs F l σ s o ∧ StopsOk stop ∧
    JobTo C rt S σ0 T pool wp cell sc mE F Sd l σ job J R W End Wr stop s

/-- A job of effects at a site (`DispSite.JobAt`) is a job of the site (`JobTo`), its end the effects' run. -/
theorem jobTo_of [Host] {C : SiteC} {rt : Runtime} {S Sd : Nat} {σ0 σ : RtState} {T : Nat} {pool wp cell F : BitVec 64}
    {sc : Scratches} {mE s : MachineData} {l : Nat → BitVec 64 × Nat} {job : Job} {J Wr : BitVec 64 → Prop}
    {R W : Claim → BitVec 64 → Prop} {eff : Claim → DataMem → DataMem} {stop : MachineState → Prop}
    (hJ : ProverAsm.Runtime.X64.DispSite.JobAt C rt S σ0 T pool wp cell sc mE F Sd l σ job J R W eff Wr stop s) :
    ∃ End, JobTo C rt S σ0 T pool wp cell sc mE F Sd l σ job J R W End Wr stop s :=
  ⟨fun m d σ' l' ↦ DrainEnd Sd T job 0 eff (LateFree σ wp T sc.tbs) rt σ sc.tbs sc.off l m { m with dmem := d } σ' l',
    { hJ with
      run := fun {_ m _ _ _ _} hD h1 h2 h3 ↦ (hJ.run hD h1 h2 h3).mono fun st hx ↦
        hx.imp_right fun ⟨a, b, c, ⟨σ', l', h⟩, w⟩ ↦
          ⟨a, b, c, ⟨σ', l', h.step, h.hole, h.saved.2, hJ.loc (m' := { m with dmem := st.data.dmem }) h h1, h⟩, w,
            h.ids wp hD.there.array.1⟩ }⟩

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}
  {a : BuildArgs} {m0 : MachineData}

/-- **The committed writer's opening is reached** from S3's end (1856), with two threads and more than `512` inputs. -/
theorem to_writer (hp : Placed code k) {kR kL kLin S'' Sd : Nat}
    (hpR : Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL)
    (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin)
    (h : BuildPreAt .none rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hL : a.LanesHeld) (hT : 2 ≤ T) (hT64 : T < 2 ^ 64)
    (hbud : rt.budget ≤ S'') (hS : S'' + 2728 ≤ Sd) (hSd : Sd + 768 ≤ S)
    (hlin : ProverAsm.Statement.Keccak.linearStack ≤ S'' + 1328) (hd : DrainSpecMachine rt Sd cell sc.off)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k m0 c1856 (S3.PD none rt S σ0 T pool wp cell sc a k tb m0) g st)
    (hN : 512 < a.blocks.size) :
    Eventually (step1 Host.exe) (AtDispSite (site3At 1892) k rt (S + 2880) σ0 T pool wp cell sc (entryM m0) (rspOf m0) Sd) st := by
  have hS8 : 8 ≤ S := by omega
  have hSd' : Sd + drainFrame + 8 ≤ S := by show Sd + 128 + 8 ≤ S; omega
  have hhu : HoleUnmapped m0.dmem := h.hole
  obtain ⟨L, σ, hRw, -, A⟩ := S3.at3_of h hL hS8 hA
  refine (at3_head hp h hS8 hS hlin A).bind fun s1 ⟨perf, eff, hTT, H, _, _⟩ ↦ ?_
  have hTT : perf + eff = T := hTT
  rcases H.pc with ⟨-, hlt⟩ | ⟨hpc, -⟩
  · rw [hTT, Nat.mod_eq_of_lt hT64, A.r12] at hlt
    omega
  obtain ⟨P, K⟩ := head_facts h hS8 hS hlin A H
  have hColL : ∀ q, InRange (g 204) (8 * (50 * 2 ^ L)) q → LooseF σ0 T sc [] m0 q := fun q hq ↦ (A.colB q hq).2
  have hrbx : (reg s1.data .rbx).toNat = 2 ^ L / 512 := by rw [H.rbx, A.rbx]
  have hv : (runVtableLabel, runTrampoline) ∈ buildJobVtables := by decide
  have J := job_of (C := site3At 1892) ⟨rfl, rfl⟩ h hS8 hSd' hT hv P rfl
    (run_jobAt (i := 1892) hpR hpL hpLin K rfl rfl hrbx hColL hbud hd (hhu.of_kept P.hole))
  have Q := pt_of (C := site3At 1892) site3_ok h hT hv P hSd'
  refine (ProverAsm.Runtime.X64.DispSite.at_open (C := site3At 1892) site3_ok.toOk hp Q hpc H.rsp (H.df.trans A.df)).mono fun o O ↦
    have ⟨End, hE⟩ := jobTo_of J
    ⟨_, _, _, _, _, _, _, _, End, _, _, Q, O, claimNull_ok (runCalls_exits (k := kR)), hE⟩

/-- **The committed writer's opening is reached from the build's entry** (118), with two threads and more than `512` inputs, or the
run is at a stop. -/
theorem to_writer_build {Stp : MachineState → Prop} [StopOk Stp a] (hp : Placed code k) {kt kj kR kL kLin Sr Ss S'' Sd : Nat}
    (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt)
    (hpJ : Placed ProverX64V3Clmul.Witness.SplitStackClosure3Closure0.code kj)
    (hpR : Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL)
    (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin)
    (h : BuildPreAt .none rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hL : a.LanesHeld) (hT : 2 ≤ T) (hT64 : T < 2 ^ 64)
    (hSr : Sr + 8 ≤ S) (hSs : Ss + 8 ≤ S) (hmal : MallocSpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb)
    (hplt : PltJmp "__tls_get_addr")
    (hbud : rt.budget ≤ S'') (hS : S'' + 2728 ≤ Sd) (hSd : Sd + 768 ≤ S)
    (hlin : ProverAsm.Statement.Keccak.linearStack ≤ S'' + 1328) (hd : DrainSpecMachine rt Sd cell sc.off)
    (hal : RustAllocSpec rt Sr) (hfree : FreeSpec rt Sr) (hres : ReserveS Stp rt Sr) (hsort : SortS Stp rt Ss)
    (hms : MemsetSpec rt Sr) (hbl : BlockLanesS Stp rt Sr) (hN : 512 < a.blocks.size) :
    Eventually (step1 Host.exe) (fun o ↦ Stp o ∨
      AtDispSite (site3At 1892) k rt (S + 2880) σ0 T pool wp cell sc (entryM m0) (rspOf m0) Sd o) ⟨m0, Host.addrOf (k + 118)⟩ := by
  refine (build_1856 (Stp := Stp) hp hpT hpJ h hSr hSs hmal htls hplt hd (by omega)
    (by show Sd + 128 + 8 ≤ S; omega) hal hfree hres hsort hms hbl).bind fun s hs ↦ ?_
  rcases hs with ⟨g, hA⟩ | hs
  · exact (to_writer hp hpR hpL hpLin h hL hT hT64 hbud hS hSd hlin hd hA hN).mono fun _ h ↦ .inr h
  · exact .done _ (.inl hs)

/-- **A `DispSite` site at its opening, in the pool's form** (`SiteAtOpen`), its job's bytes as before the publication. -/
theorem AtDispSite.form {C : SiteC} {k : Nat} {rt : Runtime} {S Sd : Nat} {σ0 : RtState} {T : Nat} {pool wp cell F : BitVec 64} {sc : Scratches} {mE : MachineData}
    {o : MachineState} (hC : C.Ok) (hPl : C.Plain) (hbud : rt.budget ≤ Sd + drainFrame) (h : AtDispSite C k rt S σ0 T pool wp cell sc mE F Sd o) :
    ∃ (σ : RtState) (job : Job) (J : BitVec 64 → Prop) (s : DataMem), ProverAsm.Threads.Pool.SiteAtOpen C.row k rt Sd T cell pool F job (fun d ↦ ∀ q, J q → d.get? q = s.get? q) o
      (C.row.view k Sd T pool wp F σ.thr o.data) := by
  obtain ⟨_, σ, s, _, job, J, _, _, _, _, _, P, O, -, JT⟩ := h
  exact ⟨σ, job, J, s.dmem, ProverAsm.Runtime.X64.DispSite.siteAtOpen hPl P O (ProverAsm.Runtime.X64.DispSite.at_call hC P O JT.toJobSt) hbud fun _ h ↦ h⟩

omit [Host] in
/-- The committed writer's site meets the premises of `AtDispSite.form`. -/
theorem writer_plain : (site3At 1892).Ok ∧ (site3At 1892).Plain := ⟨site3_ok.toOk, rfl, rfl, rfl, rfl, rfl⟩

end Writer

#guard_axioms to_powers_span
#guard_axioms to_powers_claims
#guard_axioms to_writer
#guard_axioms to_writer_build
#guard_axioms AtDispSite.form
#guard_axioms writer_plain

end Deployment.C12.Openings
