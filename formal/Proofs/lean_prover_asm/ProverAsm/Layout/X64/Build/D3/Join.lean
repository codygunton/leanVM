module

public import ProverAsm.Layout.X64.Build.D3.From3
public import ProverAsm.Layout.X64.Build.S3.Join

/-!
# From the build's fragment's start (118) to the end of D3's site (2009) (x86-64)

`build_2009`: `build_1856` with D3's site.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open ProverAsm.Witness.X64.Tramp.Run (runCalls runCalls_fail)
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.D2 ProverAsm.Layout.X64.Build.S3

set_option Elab.async false

public section

/-- **D3's site is done** (`st`, 2009), from the cut `s` at 1856 with the ghosts `g`: S3's facts `PD` at `s`, and `End3`
from `s`. -/
@[expose] def JoinedAt [Host] (cold : Option Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat)
    (pool wp cell : BitVec 64)
    (sc : Scratches) (a : BuildArgs) (cd : Nat)
    (tb : BitVec 64) (m0 : MachineData) (g : Nat → BitVec 64) (s st : MachineState) : Prop :=
  ∃ L σ σ1 l1, AtT cd m0 c1856 (S3.PD cold rt S σ0 T pool wp cell sc a cd tb m0) g s ∧ RowsAt a L g ∧
    PV cold rt S σ0 T pool wp cell sc a cd tb m0 (fun σ' ba b d ↦ σ' = σ ∧ S3.Pad3 σ0 T sc m0 a L g σ' ba b d) g s.data
        ∧
    D3.At3 cold cd rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 sc.lines []
        (fun _ ↦ False) σ a.blocksBuf
        (g 204) (g 209)
      a.blocks.size L (g 208).toNat s ∧
    D3.End3 cold cd rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 sc.lines []
        (fun _ ↦ False) σ a.blocksBuf
        (g 204)
      a.blocks.size L s.data σ1 l1 st

/-- **The state after D3's site** (2009), or a stop in `Stp`. The committed stack's length and address at 1856 are `Q`.
-/
@[expose] def At2009 [Host] (cold : Option Nat) (Stp : MachineState → Prop) (Q : BitVec 64 × BitVec 64) (rt : Runtime)
    (S : Nat)
    (σ0 : RtState) (T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches) (a : BuildArgs) (cd : Nat)
    (tb : BitVec 64) (m0 : MachineData) (st : MachineState) : Prop :=
  Stp st ∨ ∃ g s, (g 94, g 95) = Q ∧ JoinedAt cold rt S σ0 T pool wp cell sc a cd tb m0 g s st

section
variable [Host] {Q : BitVec 64 × BitVec 64} {rt₀ rt : Runtime} {S Sr Ss Sd S2 : Nat} {σ0 : RtState} {T : Nat}
    {pool wp cell tb : BitVec 64}
    {sc : Scratches} {a : BuildArgs}
  {cd kt kj kR kL kLin : Nat} {m0 : MachineData}

/-- **1856 to 2009**: D3's site from the cut at 1856, with its state `s` and its ghosts `g`, or the stop of a claim after one of its
`calloc`s failed. -/
theorem site_null (hp : PlacedBut 2010 code cd)
    (hpR : Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL)
    (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc
    proveBuildLoc a m0) (hL : a.LanesHeld)
    (hd : DrainSpecMachine rt Sd cell sc.off) (hbud : rt.budget ≤ S2) (hS2 : S2 + 2728 ≤ Sd) (hSd : Sd + 768 ≤ S)
    (hlin : ProverAsm.Statement.Keccak.linearStack ≤ S2 + 1328) (Lo : LoneLib rt (sc.tbs 0))
    {g : Nat → BitVec 64} {s : MachineState} (hA : AtT cd m0 c1856
        (S3.PD none rt S σ0 T pool wp cell sc a cd tb m0) g s) :
    Eventually (step1 Host.exe) (fun st ↦ ClaimNull (runCalls kR) st ∨ JoinedAt none rt S σ0 T pool wp cell sc a cd tb m0 g s st) s := by
  obtain ⟨L, σ, hR, hV, h3⟩ := at3_of h hL (by omega) hA
  exact (D3.run_siteB hp hpR hpL hpLin h hbud hS2 hSd hlin hd Lo h.hole h3).mono fun _ hy ↦
    hy.imp_right fun ⟨σ1, l1, he⟩ ↦ ⟨L, σ, σ1, l1, hA, hR, hV, h3, he⟩

/-- `site_null` with a failed allocation's stop in `Stp`. -/
theorem site_2009 {Stp : MachineState → Prop} [hs : StopOk Stp a] (hp : PlacedBut 2010 code cd)
    (hpR : Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL)
    (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc
    proveBuildLoc a m0) (hL : a.LanesHeld)
    (hd : DrainSpecMachine rt Sd cell sc.off) (hbud : rt.budget ≤ S2) (hS2 : S2 + 2728 ≤ Sd) (hSd : Sd + 768 ≤ S)
    (hlin : ProverAsm.Statement.Keccak.linearStack ≤ S2 + 1328) (Lo : LoneLib rt (sc.tbs 0))
    {g : Nat → BitVec 64} {s : MachineState} (hA : AtT cd m0 c1856
        (S3.PD none rt S σ0 T pool wp cell sc a cd tb m0) g s) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ JoinedAt none rt S σ0 T pool wp cell sc a cd tb m0 g s st) s :=
  (site_null hp hpR hpL hpLin h hL hd hbud hS2 hSd hlin Lo hA).mono fun _ hy ↦ hy.imp_left fun h ↦ hs.fail _ (runCalls_fail h)

/-- **118 to 2009**: with D3's site, or to a stop in `Stp`. -/
theorem build_2009 {Stp : MachineState → Prop} [StopOk Stp a] (hp : Placed code cd)
    (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt)
    (hpJ : Placed ProverX64V3Clmul.Witness.SplitStackClosure3Closure0.code kj)
    (hpR : Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL)
    (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin) (h : BuildPreAt .none rt S σ0 T pool wp cell tb sc
    proveBuildLoc a m0) (hL : a.LanesHeld)
    (hSr : Sr + 8 ≤ S) (hSs : Ss + 8 ≤ S) (hmal : MallocSpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb)
    (hplt : PltJmp "__tls_get_addr")
    (hd : DrainSpecMachine rt Sd cell sc.off) (hbud : rt.budget ≤ S2) (hS2 : S2 + 2728 ≤ Sd) (hSd : Sd + 768 ≤ S)
    (hSf : Sd + drainFrame + 8 ≤ S)
    (hlin : ProverAsm.Statement.Keccak.linearStack ≤ S2 + 1328) (Lo : LoneLib rt (sc.tbs 0)) (hal : RustAllocSpec rt Sr)
    (hfree : FreeSpec rt Sr) (hres : ReserveS Stp rt Sr) (hsort : SortS Stp rt Ss)
    (hms : MemsetSpec rt Sr)
    (hbl : BlockLanesS Stp rt Sr) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ Q, At2009 none Stp Q rt S σ0 T pool wp cell sc a cd tb m0 st)
      ⟨m0, Host.addrOf (cd + 118)⟩ :=
  (build_1856 (Stp := Stp) hp hpT hpJ h hSr hSs hmal htls hplt hd (by omega) hSf hal hfree hres hsort hms hbl).bind
      fun s hx ↦ by
    rcases hx with ⟨g, hA⟩ | hx
    · exact (site_2009 hp hpR hpL hpLin h hL hd hbud hS2 hSd hlin Lo hA).mono fun _ hy ↦
        ⟨(g 94, g 95), hy.imp id fun hy ↦ ⟨g, s, rfl, hy⟩⟩
    · exact .done _ ⟨(0, 0), .inl hx⟩

end

end

#guard_axioms ProverAsm.Layout.X64.Build.site_null
#guard_axioms ProverAsm.Layout.X64.Build.build_2009

end ProverAsm.Layout.X64.Build
