module

public import ProverX64V3Clmul.Execute.ExecOnce.ProveBuildEach
public import ProverX64V3Clmul.Execute.ExecOnce.BuildFirst
import ProverX64V3Clmul.Runtime.OwnEndMask
import ProverX64V3Clmul.Runtime.DispKit.LibDf
import ProverAsm.Heavy

/-!
# The build in one execution of Prove, with the first arrival at each cut (x86-64)

**`prove_build_first`**, **`prove_build_first_on`**: `prove_build_each` and `prove_build_on`, but each cut is at the **first** place from the last one on that is at its address, or a stop of the build comes no later than this place (`CutOrStopFirst`). The older form excludes, before a stop, only a place at the cut with its
claim: a run that is at 1856, 2009 or 2656 without the claim there, and that fails an allocation later, meets it. It does not meet this one. `CutOrStopFirst.each`: this form gives the older one.

**One more premise, `hB`**: the library has its contracts also at the three hosts with data at a cut (`LibraryOff`). In words: a call of the library, while it runs, does not come to the cut. It does not follow from the contracts at the first host, which say how a call ends and not where it runs. That the code of our own functions does not come there is proved
(`calleesAt`).

**What is said of the whole future stays so**: a stop in the setup of `POOL` can be a call that `r` makes and never returns from (`PoolOwn`, case `own`). It is a fact of `r` itself, also after the cut (`poolInit_own_mask`).

**Not said**: where `r` is at no state at 118 with `BuildStart`, nothing of its places at 1856, 2009 and 2656. The place at 2658 is one after 2656, not the first one.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowBlocks)
open ProverAsm.Commit.X64.Ood.Entry (LendOff)
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Statement.Commit (off)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (RunTo SetupStop OwnEnd OwnEnd.from PoolInitIn Trace EachTrace Runs TopoOwn PoolOwn OrOff Visits CanIn namedLeg)
open ProverX64V3Clmul.Execute.SegRun.Top (HeadsOnOf HeadsOnOf.map)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim.StartK (startWrites)
open scoped List

@[expose] public section

/-- **At a place `j` from `i`, before which no place from `i` on is at the cut's address (`At`): the cut (`At j`) with its claim (`Cut j`, and from there `Then j`), or a stop (`Stop j`) that is not the cut with its claim.** So the first arrival at the address has the claim, or a stop comes no later than it. -/
def CutOrStopFirst (At Stop Cut Then : Nat → Prop) (i : Nat) : Prop :=
  ∃ j, i ≤ j ∧ (∀ k, i ≤ k → k < j → ¬ At k) ∧ (Stop j ∧ ¬ (At j ∧ Cut j) ∨ At j ∧ Cut j ∧ Then j)

/-- **The library's contracts at the host with data at the address `c`**, for a stretch that ends at `c`: no call of the library comes to `c` before its end. -/
def LibraryOff [H : Host] (c : Int64) (rt : Runtime) (S Sw So : Nat) (tb cell : BitVec 64) (tlsOff : Nat) : Prop :=
  @ProveLibraryDf (H.mask (AtBad (· = c))) rt S Sw So tb cell tlsOff

/-- **The build in the execution `r` from its start at the place `i1`** (118), with the arguments `a`: the window (1856), from there the join (2009), from there the build's end (2656) with `PacketPlaces`; each
cut at the first place from the last cut on that is at its address, or a stop of this build (`Stop`, `StopAt`) with no place before it at this address (`CutOrStopFirst`). `pi`: the public input. -/
def FirstPlaces [Host] (r : Nat → MachineState) (b : ProverX64V3Clmul.Shim.Ctx) (H : BitVec 64 → Prop) (tb : BitVec 64) (tlsOff cd : Nat) (x : ProverAsm.Statement.Input) (pi : BitVec 64) (σ : RtState) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (i1 : Nat) : Prop :=
  let S := execStack b + 8
  let m := (r i1).data
  let Stop := StopAt r b.rt cd tb tlsOff m
  let At := fun d i ↦ (r i).pc = Host.addrOf (cd + d)
  CutOrStopFirst (At 1856) Stop (fun i2 ↦ ∃ σw, WindowAt b.rt S σ σw tb tlsOff a m (r i2).data)
    (fun i2 ↦ CutOrStopFirst (At 2009) Stop (fun i3 ↦ ProverAsm.Statement.Commit.KsAt (r i3).data.dmem (stateBase (r i2).data) (keccakInputsOf a.blocks (shape a).n).toList)
      (CutOrStopFirst (At 2656) Stop (fun i4 ↦ PacketPlaces r b H tb tlsOff cd x pi hold a m (r i2).data i4) fun _ ↦ True) i2) i1

/-- **`BuildOrEnd` with the first arrival at each cut** (`FirstPlaces`). -/
def FirstOrEnd [Host] (md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode) {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (tlsOff cd : Nat) (M : BitVec 64 → Prop) (t : Option Hints.GPowHdr) (x : ProverAsm.Statement.Input)
    {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (r : Nat → MachineState) : Prop :=
  let Start := fun i0 i1 ↦ BuildStart b (sharedMem tb M t) tb tlsOff cd x ex.memory Rp.steps (r i0) (r i1)
  let Ends := fun i ↦ RunStop md (TopoOwn r b.rt tb) (PoolOwn r b.rt tb tlsOff) AllocCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb tlsOff cd (r i)
  (∃ i0 i1 σ M' hold a, i0 ≤ i1 ∧ Start i0 i1 σ M' hold a ∧ FirstPlaces r b (sharedMem tb M t) tb tlsOff cd x (reg (r i0).data .r8) σ hold a i1) ∨
    (∀ i0 i1 σ M' hold a, i0 ≤ i1 → ¬ Start i0 i1 σ M' hold a) ∧
      ((∃ i, EarlyBack C₀ b tb tlsOff M x (r i)) ∨
        (∃ i program m1 y es, ProverX64V3Clmul.Shim.StartProgram x program ∧ SerialRun x program m1 y es ∧ LateBack Block b tb tlsOff M t x program y es (r i)) ∨
        ∃ i, Ends i ∧ ∀ j < i, ¬ Ends j)

/-- **`BuildOrStartEnd` with the first arrival at each cut** (`FirstOrEnd`). -/
def FirstOrStartEnd [Host] (md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode) {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (tlsOff cd : Nat) (M : BitVec 64 → Prop) (t : Option Hints.GPowHdr)
    (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (V : ProverAsm.Runtime.Hrk.Seen) (e : BitVec 64) (r : Nat → MachineState) : Prop :=
  FirstOrEnd md C₀ b tb tlsOff cd M t x Rp r ∨
    (∀ i0 i1 σ M' hold a, i0 ≤ i1 → ¬ BuildStart b (sharedMem tb M t) tb tlsOff cd x ex.memory Rp.steps (r i0) (r i1) σ M' hold a) ∧
      ∃ i, ProverX64V3Clmul.Shim.StartK.StartRefusedAt b V e r i ∨ ProverX64V3Clmul.Shim.StartK.StartEndlessAt b e r i ∨ ProverX64V3Clmul.Shim.StartK.StartBlockedAt b r i

end

public section

section
variable {At Stop Cut Then : Nat → Prop} {i : Nat}

/-- From the first place with the cut or a stop. `hT`: a stop at the cut's own place gives what follows it. -/
theorem CutOrStopFirst.of_first (h : ∃ j, i ≤ j ∧ (Stop j ∨ At j ∧ Cut j ∧ Then j) ∧ ∀ k, i ≤ k → k < j → ¬ At k) (hT : ∀ j, Stop j → Then j) : CutOrStopFirst At Stop Cut Then i := by
  obtain ⟨j, hj, h, hn⟩ := h
  refine ⟨j, hj, hn, ?_⟩
  by_cases hc : At j ∧ Cut j
  · exact .inr ⟨hc.1, hc.2, h.elim (hT j) (·.2.2)⟩
  · exact .inl ⟨h.resolve_right fun h ↦ hc ⟨h.1, h.2.1⟩, hc⟩

/-- **This form gives the older one**, where what follows a cut does (`h'`). -/
theorem CutOrStopFirst.each {Then' : Nat → Prop} (h : CutOrStopFirst At Stop Cut Then i) (h' : ∀ j, Then j → Then' j) : CutOrStop Stop (fun j ↦ At j ∧ Cut j) Then' i := by
  obtain ⟨j, hj, hn, h⟩ := h
  exact ⟨j, hj, h.imp (fun ⟨h1, h2⟩ ↦ ⟨h1, fun k hk hkj hc ↦ (Nat.lt_or_eq_of_le hkj).elim (fun hlt ↦ hn k hk hlt hc.1) fun e ↦ h2 (e ▸ hc)⟩) fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h' _ h3⟩⟩

end

section
variable [H₀ : Host] {b : ProverX64V3Clmul.Shim.Ctx} {H M : BitVec 64 → Prop} {σ : RtState} {tb : BitVec 64} {tlsOff cd : Nat} {a : BuildArgs} {x : ProverAsm.Statement.Input} {hold : List (BitVec 64 × Nat)} {r : Nat → MachineState} {i1 : Nat} {pi : BitVec 64}

/-- The first arrivals give the places of the older form. -/
theorem FirstPlaces.each (h : FirstPlaces r b H tb tlsOff cd x pi σ hold a i1) : BuildPlaces r b H tb tlsOff cd x pi σ hold a i1 :=
  CutOrStopFirst.each h fun _ h ↦ h.each fun _ h ↦ h.each fun _ h ↦ h

/-- The library of the build, from the one of Prove. -/
private theorem coldLibs {Sw So : Nat} {cell : BitVec 64} (B : ProveLibraryDf b.rt b.S Sw So tb cell tlsOff) :
    ColdLibsDf b.rt (execStack b + 8) b.rt.budget (b.rt.budget + 51888) (max b.rt.budget 39656) b.rt.budget (b.rt.budget + 8) tb tlsOff :=
  have b1 := B.build
  ColdLibsDf.of_contracts B.contracts B.df (by show b.rt.budget + 124488 ≤ b.S - 3968 + 8; omega) B.worker

/-- The setup of `POOL`, from the library of Prove. -/
private theorem poolEnds {Sw So : Nat} {cell : BitVec 64} (B : ProveLibraryDf b.rt b.S Sw So tb cell tlsOff) (S : Nat) (hS : b.rt.budget ≤ S) : ProverX64V3Clmul.DispKit.PoolInitEnds b.rt S tb tlsOff :=
  (B.df.up hS).pool

/-- **From the build's start on, the first place at the address of each cut has its claim, or a stop comes no later.** -/
theorem BuildStart.first {i0 κ Sw So : Nat} {cell : BitVec 64} {img : MemoryImage κ} {steps : Array Step} (h : BuildStart b H tb tlsOff cd x img steps (r i0) (r i1) σ M hold a) (hr : Trace r)
    (hl : ListPlaced) (hm : MorePlaced) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd) (B : ProveLibraryDf b.rt b.S Sw So tb cell tlsOff)
    (hB : ∀ d ∈ [1856, 2009, 2656], LibraryOff (Host.addrOf (cd + d)) b.rt b.S Sw So tb cell tlsOff) :
    FirstPlaces r b H tb tlsOff cd x (reg (r i0).data .r8) σ hold a i1 := by
  obtain ⟨-, h118, F, hR, hpow, Z, R, H', σ0, m0, n, unit, cap, buf, t, hLd, hI, E, hfrom, hbuild, hblocks⟩ := h
  have hs : r i1 = ⟨(r i1).data, Host.addrOf (cd + 118)⟩ := by rw [← h118]
  have stop : ∀ {i : Nat}, i1 ≤ i → BuildStopOf (OrOff (PoolOwn r b.rt tb tlsOff) r) b.rt cd tb tlsOff (r i1).data (r i) → StopAt r b.rt cd tb tlsOff (r i1).data i :=
    stopAt_of hr B.df hs
  have hE : ∀ n ∈ [1856, 2009, 2656], ∀ d, @PoolInitIn (cutHost H₀ (cd + n)) (OrOff (PoolOwn r b.rt tb tlsOff) r) (ProverX64V3Clmul.Runtime.holeRt b.rt d) (b.rt.budget + 8) tb tlsOff := fun n hn d ↦
    @PoolInitIn.hole (cutHost H₀ (cd + n)) _ _ _ _ _ (ProverX64V3Clmul.DispKit.poolInit_own_mask hr B.df (Nat.le_add_right _ 8) fun _ hS ↦ @poolEnds (cutHost H₀ (cd + n)) _ _ _ _ _ _ (hB n hn) _ hS) d
  obtain ⟨i2, a2, h, n2⟩ := build_first hr hs (runCode hl hm hcd) F (coldLibs B) hpow hR hfrom.ready hfrom.safe (fun n hn ↦ @coldLibs (cutHost H₀ (cd + n)) _ _ _ _ _ _ (hB n hn)) (fun _ ↦ hE)
  have last : ∀ {C A : Nat → Prop} j, StopAt r b.rt cd tb tlsOff (r i1).data j → CutOrStopFirst A (StopAt r b.rt cd tb tlsOff (r i1).data) C (fun _ ↦ True) j :=
    fun j hj ↦ .of_first ⟨j, Nat.le_refl _, .inl hj, fun k h1 h2 ↦ absurd h1 (Nat.not_le.2 h2)⟩ fun _ _ ↦ trivial
  refine .of_first ⟨i2, a2, h.imp (stop a2) fun ⟨p2, hw, i3, a3, h, n3⟩ ↦ ⟨p2, hw, ?_⟩, n2⟩ fun j hj ↦ .of_first ⟨j, Nat.le_refl _, .inl hj, fun k h1 h2 ↦ absurd h1 (Nat.not_le.2 h2)⟩ last
  refine .of_first ⟨i3, a3, h.imp (stop (Nat.le_trans a2 a3)) fun ⟨p3, hk, i4, a4, h, n4⟩ ↦ ⟨p3, hk, ?_⟩, n3⟩ last
  refine .of_first ⟨i4, a4, h.imp (stop (Nat.le_trans a2 (Nat.le_trans a3 a4))) fun ⟨p4, h⟩ ↦ ⟨p4, ?_, trivial⟩, n4⟩ fun _ _ ↦ trivial
  obtain ⟨σb, T, pool, wp, sc, chunk, w, c1, c2, c3, c4, c5, -, c6, c7, c8, -, -, -, h⟩ := h
  obtain ⟨i5, a5, p5, σd, d1, d2, d3, d4, d5, d6, d7, _, d8, d9, d10⟩ := h.along_trace hr rfl
  exact ⟨σb, T, pool, wp, sc, chunk, w, c1, c2, c3, c4, c5, c6, c7, c8, i5, a5, p5, σd, d1, d2, d4, d5, d6, d7,
    AtCommit.of_packet c1 c2 p5 d2 d3 d4 d8 d9 d10 hLd hI E hfrom hbuild hblocks hR.image⟩

end

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **One execution of Prove comes to the build's start, and from there each cut is at the first place at its address, or a stop comes no later; or it is at no state at 118 with `BuildStart`, and Prove returned or it is at a listed state** (`FirstOrEnd`). -/
theorem prove_build_first {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode}
    -- How much is said of a stop in `segments::run`: `.any` asks nothing, `.alloc` asks `eventsFit x.adv = true`.
    (hmd : md.Ok x.adv)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    -- The same at the three hosts with data at a cut: no call of the library comes to the cut.
    (hB : ∀ d ∈ [1856, 2009, 2656], LibraryOff (Host.addrOf (cd + d)) b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `start`'s contract at Prove's call. It has no end for a refused request for random bytes.
    (hstart : StartEnds ProverX64V3Clmul.Runtime.AllocAbort shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `r` is one execution from the entry, which goes on as long as the machine can step.
    {r : Nat → MachineState} (hr : Trace r) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩) :
    FirstOrEnd md C₀ b tb off cd M t x Rp r :=
  (prove_build_each hmd hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts hr h0).imp_left fun ⟨i0, i1, σ, M', hold, a, hle, h, _⟩ ↦
    ⟨i0, i1, σ, M', hold, a, hle, h, h.first hr hl hm hcd B hB⟩

/-- **`prove_build_first` where `start`'s random bytes come from the contracts of the single calls that ask for them** (`HrkCallsOn`), as in `prove_build_on`. -/
theorem prove_build_first_on {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode}
    -- How much is said of a stop in `segments::run`: `.any` asks nothing, `.alloc` asks `eventsFit x.adv = true`.
    (hmd : md.Ok x.adv)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    -- The same at the three hosts with data at a cut: no call of the library comes to the cut.
    (hB : ∀ d ∈ [1856, 2009, 2656], LibraryOff (Host.addrOf (cd + d)) b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `r` is one execution from the entry, which goes on as long as the machine can step.
    {r : Nat → MachineState} (hr : Trace r) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The five functions for random bytes: what holds if a call returns. Not that it returns, nor that it succeeds.
    {V : ProverAsm.Runtime.Hrk.Seen} {e : BitVec 64} (hL : ProverAsm.Runtime.Hrk.HrkCallsOn r b.rt b.rt.budget e V) (hmask : ProverAsm.Runtime.Hrk.PathMaskAt b.m0.dmem) :
    FirstOrStartEnd md C₀ b tb off cd M t x Rp V e r :=
  (prove_build_on hmd hl hm hp hcd hpl hks hke L E hlk hxo hT0 B hge h1 h2 h3 I hMx hv hρ hex Rp hparts hr h0 hL hmask).imp_left fun h ↦ h.imp_left fun ⟨i0, i1, σ, M', hold, a, hle, h, _⟩ ↦
    ⟨i0, i1, σ, M', hold, a, hle, h, h.first hr hl hm hcd B hB⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.BuildStart.first
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_build_first
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_build_first_on
