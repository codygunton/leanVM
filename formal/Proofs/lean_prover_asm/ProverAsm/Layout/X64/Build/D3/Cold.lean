module

public import ProverAsm.Layout.X64.Build.D3.From3
public import ProverAsm.Layout.X64.Build.Disp.Cold
public import ProverAsm.Layout.X64.Build.D2.Cold
public import ProverAsm.Layout.X64.Build.S3.Run

/-!
# `run`'s dispatch (D3) with no pool: 1856 to 1895 (x86-64)

`d3_cold`: from S3's end with no pool: `run`'s tasks on the build's own thread, to S4's start (2009) with still no
pool; or the setup of
the pool (7042), to a stop inside it or to 1895, where the dispatch goes on (`Cold3`).

`cold_2009`: the build with no pool from S2's end (1038) to S4's start, over both sites.
-/

namespace ProverAsm.Layout.X64.Build.D3

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.Disp ProverAsm.Layout.X64.Build.S3
open ProverAsm.Runtime.X64.DispSite (ColdEnd PoolUpAt SetupNamed SetupRun)
open ProverX64V3Clmul.DispKit (NamedCall)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

@[expose] public section

/-- **S3's facts at 1856** with the runtime `σ` named: the cut, the rows' numbers, the witness's buffers and D3's own
facts. -/
def From3 [Host] (cold : Option Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches)
    (a : BuildArgs) (cd : Nat) (tb : BitVec 64) (m0 : MachineData) (L : Nat) (σ : RtState) (g : Nat → BitVec 64)
        (s : MachineState) :
    Prop :=
  AtT cd m0 c1856 (S3.PD cold rt S σ0 T pool wp cell sc a cd tb m0) g s ∧ RowsAt a L g ∧
    PV cold rt S σ0 T pool wp cell sc a cd tb m0 (fun σ' ba b d ↦ σ' = σ ∧ Pad3 σ0 T sc m0 a L g σ' ba b d) g s.data ∧
    At3 cold cd rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 sc.lines []
        (fun _ ↦ False) σ a.blocksBuf (g 204)
      (g 209) a.blocks.size L (g 208).toNat s

/-- **2009 with no pool**: `run`'s tasks done on the build's own thread, from the state `s` at 1856, a cut with the
ghosts `g`. -/
def Lone3 [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (n : Nat) (pool wp cell tb : BitVec 64) (off : Nat)
    (line : BitVec 64 × Nat) (a : BuildArgs) (cd : Nat) (m0 : MachineData) (g : Nat → BitVec 64)
    (s e : MachineState) : Prop :=
  ∃ L σ σ1 l1, From3 (some n) rt S σ0 1 pool wp cell (coldScratch tb off line) a cd tb m0 L σ g s ∧
    End3 (some n) cd rt S σ0 1 pool wp cell (coldScratch tb off line) a (tb + addrOf inTaskDtpoffLabel) m0
      (coldScratch tb off line).lines [] (fun _ ↦ False) σ a.blocksBuf (g 204) a.blocks.size L s.data σ1 l1 e

/-- **1895 with a new pool**: S3's facts at the state `s` of the run (1856), the facts at its state `d` at the test
(1892), the first
pool made from there (`ColdEnd`). The runtime `σ` before the setup is the one of all these facts. -/
def Cold3 [Host] (rt : Runtime) (Si S : Nat) (σ0 : RtState) (n : Nat) (pool wp cell tb : BitVec 64) (off : Nat)
    (line : BitVec 64 × Nat) (a : BuildArgs) (cd S'' Sd : Nat) (m0 : MachineData) (g : Nat → BitVec 64)
    (s e : MachineState) : Prop :=
  e.pc = Host.addrOf (cd + 1895) ∧ ∃ d L σ m σ' p wp', From3 (some n) rt S σ0 1 pool wp cell
      (coldScratch tb off line) a cd tb m0 L σ g s ∧
    Test3 (some n) cd rt S σ0 1 pool wp cell (coldScratch tb off line) a (tb + addrOf inTaskDtpoffLabel) m0
      (coldScratch tb off line).lines [] (fun _ ↦ False) σ S'' Sd
      (env3 (rspOf m0) a.blocksBuf (g 204) (g 209) a.blocks.size L (g 208).toNat) s.data d ∧
    ColdEnd rt Si σ tb off line n (rspOf m0) (PlAt tb off) d.data m e.data σ' p wp'

/-- **`Cold3` with the pool of the setup's call `r`**, entered with the data `m`. -/
def Cold3By [Host] (rt : Runtime) (Si S : Nat) (σ0 : RtState) (n : Nat) (pool wp cell tb : BitVec 64) (off : Nat) (line : BitVec 64 × Nat) (a : BuildArgs) (cd S'' Sd : Nat) (m0 : MachineData) (g : Nat → BitVec 64)
    (s : MachineState) (m : MachineData) (r : SetupRun) (e : MachineState) : Prop :=
  e.pc = Host.addrOf (cd + 1895) ∧ ∃ d L, From3 (some n) rt S σ0 1 pool wp cell (coldScratch tb off line) a cd tb m0 L r.σ g s ∧
    Test3 (some n) cd rt S σ0 1 pool wp cell (coldScratch tb off line) a (tb + addrOf inTaskDtpoffLabel) m0 (coldScratch tb off line).lines [] (fun _ ↦ False) r.σ S'' Sd
      (env3 (rspOf m0) a.blocksBuf (g 204) (g 209) a.blocks.size L (g 208).toNat) s.data d ∧
    ColdEnd rt Si r.σ tb off line n (rspOf m0) (PlAt tb off) d.data m e.data r.σ' r.p r.wp

end

public section

section
variable [Host] {rt : Runtime} {S Si off n : Nat} {σ0 : RtState} {pool wp cell tb : BitVec 64}
  {line : BitVec 64 × Nat} {a : BuildArgs} {cd : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {s : MachineState}

theorem Cold3By.cold3 {S'' Sd : Nat} {m : MachineData} {r : SetupRun} {e : MachineState} (h : Cold3By rt Si S σ0 n pool wp cell tb off line a cd S'' Sd m0 g s m r e) : Cold3 rt Si S σ0 n pool wp cell tb off line a cd S'' Sd m0 g s e :=
  let ⟨h1, d, L, h2, h3, h4⟩ := h; ⟨h1, d, L, _, m, _, _, _, h2, h3, h4⟩

/-- **D3 with no pool, with the setup's call and return named**: from S3's end (1856) to S4's start (2009) and no call of the setup is named, or past the test of `POOL` (1895) with the pool of the call `r` (`Cold3By`); or the stop of a claim after one of its `calloc`s failed. -/
theorem d3_cold_call {Gs : MachineState → Prop} (hp : NativeRustcX64.Sym.PlacedBut 2010 code cd) {kR kL kLin S'' Sd : Nat}
    (hpR : Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL)
    (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin) (hup : PoolUpAt rt Si tb off (PlAt tb off) Gs)
        (hl : ImageLink proveImage tb)
    (hi : ImageOffFrame S tb m0) (hc : ColdAt proveImage rt σ0 tb off line m0)
    (h : BuildPreAt (some n) rt S σ0 1 pool wp cell tb (coldScratch tb off line) proveBuildLoc a m0) (hL : a.LanesHeld)
    (hlt : n < 2 ^ 64)
    (h8 : 8 ≤ Si) (hSi : Si + 8 ≤ S) (hbud : rt.budget ≤ S'') (hS : S'' + 2728 ≤ Sd) (hSd : Sd + 768 ≤ S)
    (hlin : ProverAsm.Statement.Keccak.linearStack ≤ S'' + 1328) (hd : DrainSpecMachine rt Sd cell off)
        (Lo : LoneLib rt tb)
    (hA : AtT cd m0 c1856 (S3.PD (some n) rt S σ0 1 pool wp cell (coldScratch tb off line) a cd tb m0) g s) :
    SetupNamed rt Si tb off n (PlAt tb off) Gs (fun o e ↦ ClaimNull (ProverAsm.Witness.X64.Tramp.Run.runCalls kR) e ∨ o = none ∧ Lone3 rt S σ0 n pool wp cell tb off line a cd m0 g s e ∨
      ∃ c b r, o = some (c, b, r) ∧ Cold3By rt Si S σ0 n pool wp cell tb off line a cd S'' Sd m0 g s c.data r e) s := by
  obtain ⟨L, σ, hR, hV, h3⟩ := at3_of h hL (by omega) hA
  have F : From3 (some n) rt S σ0 1 pool wp cell (coldScratch tb off line) a cd tb m0 L σ g s := ⟨hA, hR, hV, h3⟩
  refine NamedCall.pre (run_site_at hp hpR hpL hpLin h hbud hS hSd hlin hd Lo h.hole h3) fun d hd ↦ ?_
  rcases hd with hx | ⟨σ1, l1, E⟩ | ⟨-, hT⟩
  · exact .none (.done _ (.inl hx))
  · exact .none (.done _ (.inr (.inl ⟨rfl, L, σ, σ1, l1, F, E⟩)))
  · obtain ⟨hpc, hn, perf, eff, -, H, P, -⟩ := id hT
    refine (cold_pool_call hp coldOk3 hup hl hi hc h hn hlt h8 hSi P hpc H.rsp (H.df.trans h3.df)).map (fun _ ⟨_, _, _, _, _, h, _⟩ ↦ nomatch h) (fun _ h ↦ h)
      fun c b r hb ↦ ⟨r, hb, fun e ⟨_, _, σ', p, wp', ho, hpc', _, E⟩ ↦ ?_⟩
    cases ho
    exact .inr (.inr ⟨c, b, _, rfl, hpc', d, L, F, hT, E⟩)

/-- **D3 with no pool**: from S3's end (1856) to S4's start (2009) with no pool, or to a stop where the allocator
fails; or to a stop
inside the setup, or past the test of `POOL` (1895) with a pool. -/
theorem d3_cold {Gs : MachineState → Prop} (hp : NativeRustcX64.Sym.PlacedBut 2010 code cd) {kR kL kLin S'' Sd : Nat}
    (hpR : Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL)
    (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin) (hup : PoolUpAt rt Si tb off (PlAt tb off) Gs)
        (hl : ImageLink proveImage tb)
    (hi : ImageOffFrame S tb m0) (hc : ColdAt proveImage rt σ0 tb off line m0)
    (h : BuildPreAt (some n) rt S σ0 1 pool wp cell tb (coldScratch tb off line) proveBuildLoc a m0) (hL : a.LanesHeld)
    (hlt : n < 2 ^ 64)
    (h8 : 8 ≤ Si) (hSi : Si + 8 ≤ S) (hbud : rt.budget ≤ S'') (hS : S'' + 2728 ≤ Sd) (hSd : Sd + 768 ≤ S)
    (hlin : ProverAsm.Statement.Keccak.linearStack ≤ S'' + 1328) (hd : DrainSpecMachine rt Sd cell off)
        (Lo : LoneLib rt tb)
    (hA : AtT cd m0 c1856 (S3.PD (some n) rt S σ0 1 pool wp cell (coldScratch tb off line) a cd tb m0) g s) :
    Eventually (step1 Host.exe) (fun e ↦ FailStop e ∨ Lone3 rt S σ0 n pool wp cell tb off line a cd m0 g s e ∨
      Gs e ∨ Cold3 rt Si S σ0 n pool wp cell tb off line a cd S'' Sd m0 g s e) s :=
  (d3_cold_call hp hpR hpL hpLin hup hl hi hc h hL hlt h8 hSi hbud hS hSd hlin hd Lo hA).eventually (fun _ h ↦ h.imp ProverAsm.Witness.X64.Tramp.Run.runCalls_fail (·.elim (fun h ↦ .inl h.2) fun ⟨_, _, _, h, _⟩ ↦ nomatch h)) (fun _ h ↦ .inr (.inr (.inl h)))
    fun _ _ _ _ _ h ↦ h.imp ProverAsm.Witness.X64.Tramp.Run.runCalls_fail (·.elim (fun h ↦ nomatch h.1) fun ⟨_, _, _, _, h⟩ ↦ .inr (.inr h.cold3))

/-- **The build with no pool from S2's end (1038)**: to S4's start (2009) with still no pool, or to a stop in `Stp` or
inside the setup, or
past the test of `POOL` of the pad tail (`Cold2`) or of `run` (`Cold3`) with a pool. -/
theorem cold_2009 {Gs : MachineState → Prop} {Stp : MachineState → Prop} [hst : StopOk Stp a] {Sr kR kL kLin S'' Sd
    : Nat} (hp : Placed code cd)
    (hpR : Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL)
    (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin) (hup : PoolUpAt rt Si tb off (PlAt tb off) Gs)
        (hl : ImageLink proveImage tb)
    (hi : ImageOffFrame S tb m0) (hc : ColdAt proveImage rt σ0 tb off line m0)
    (h : BuildPreAt (some n) rt S σ0 1 pool wp cell tb (coldScratch tb off line) proveBuildLoc a m0) (hL : a.LanesHeld)
    (hlt : n < 2 ^ 64)
    (h8 : 8 ≤ Si) (hSi : Si + 8 ≤ S) (hSr : Sr + 8 ≤ S) (hms : MemsetSpec rt Sr) (hbl : BlockLanesS Stp rt Sr)
        (hbud : rt.budget ≤ S'')
    (hS : S'' + 2728 ≤ Sd) (hSd : Sd + 768 ≤ S) (hlin : ProverAsm.Statement.Keccak.linearStack ≤ S'' + 1328)
    (hd : DrainSpecMachine rt Sd cell off) (Lo : LoneLib rt tb)
    (hA : AtB cd σ0 1 (coldScratch tb off line) a (tb + addrOf inTaskDtpoffLabel) m0 c1038 (PEAt
        (some n) rt S σ0 1 pool wp cell
      (coldScratch tb off line) a cd tb (tb + addrOf inTaskDtpoffLabel) m0) g s) :
    Eventually (step1 Host.exe) (fun e ↦ Stp e ∨ (∃ g s, Lone3 rt S σ0 n pool wp cell tb off line a cd m0 g s e) ∨
      Gs e ∨ D2.Cold2 rt Si S σ0 n pool wp cell tb off line a cd m0 e ∨
      ∃ g s, Cold3 rt Si S σ0 n pool wp cell tb off line a cd S'' Sd m0 g s e) s := by
  refine (D2.d2_cold hp hup hl hi hc h hlt h8 hSi hSr hms hA).bind fun e1 h1 ↦ ?_
  rcases h1 with ⟨_, h1⟩ | h1 | h1
  · refine Eventually.bind (s3_run (Stp := Stp) hp h hSr hbl h1) fun e2 h2 ↦ ?_
    rcases h2 with ⟨_, h2⟩ | h2
    · refine (d3_cold hp hpR hpL hpLin hup hl hi hc h hL hlt h8 hSi hbud hS hSd hlin hd Lo h2).mono fun e he ↦ ?_
      rcases he with he | he | he | he
      · exact .inl (hst.fail _ he)
      · exact .inr (.inl ⟨_, _, he⟩)
      · exact .inr (.inr (.inl he))
      · exact .inr (.inr (.inr (.inr ⟨_, _, he⟩)))
    · exact .done _ (.inl h2)
  · exact .done _ (.inr (.inr (.inl h1)))
  · exact .done _ (.inr (.inr (.inr (.inl h1))))

end

end

#guard_axioms cold_2009
#guard_axioms d3_cold_call
#guard_axioms d3_cold
#guard_axioms Cold3By.cold3

end ProverAsm.Layout.X64.Build.D3
