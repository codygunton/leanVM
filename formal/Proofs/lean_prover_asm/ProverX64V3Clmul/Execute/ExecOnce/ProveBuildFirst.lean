module

public import ProverX64V3Clmul.Execute.ExecOnce.ProveBuildEach
public import ProverX64V3Clmul.Execute.ExecOnce.BuildOutside
public import ProverX64V3Clmul.Execute.ExecOnce.FrontOutside
import ProverAsm.Heavy

/-!
# One execution of Prove through the build, with no wrong arrival outside the dispatches (x86-64)

**`prove_build_first_on`**: `prove_build_on`, and each arrival at one of five addresses is accounted for, unless it is inside a dispatch of the pool (`InDispatch`). The addresses are the build's start (118), the build's three cuts (1856, 2009, 2656) and Prove's return.

- *From the build's start on* (`CutOrStopFirst`): each place from the last cut on that is at the next cut's address, before the one that the theorem names, is inside a dispatch.
- *Before the build's start, and on an execution that is never there* (`FirstOrStartEnd`): each place at one of the five addresses, before the build's start or the end that the theorem names, is inside a dispatch.

So a run that is at such an address without its claim, and that fails an allocation later, does not meet this theorem, if the wrong arrival is outside the dispatches.

**Premises more than those of `prove_build_on`**: the C library's answers (`LibraryAnswers`), and that what is neither the prover's own code nor a dispatch passes none of the five addresses, nor `drain`'s entry (`PassesFront`): the setups of `TOPOLOGY` and `POOL`, the stub of `__tls_get_addr`, `getenv` of `DBG_PROF`, and
each request for random bytes up to its return. Of a dispatch nothing is asked: its contract does not say which addresses it passes, and so the text says nothing of the places inside it.

**What is said of the whole future stays so**: a stop in the setup of `POOL` can be a call that `r` makes and never returns from (`PoolOwn`, case `own`). It is a fact of `r` itself, also after the cut (`poolInit_own_mask`).

**Not said**: after the build's start, nothing of the places at Prove's return address. The place at 2658 is one after 2656, not the first one.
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
open ProverX64V3Clmul.DispKit (InDispatch PassesNot LibraryAnswers RunTo SetupStop OwnEnd OwnEnd.from PoolInitIn Trace EachTrace Runs TopoOwn PoolOwn OrOff Visits CanIn namedLeg)
open ProverX64V3Clmul.Execute.SegRun.Top (HeadsOnOf HeadsOnOf.map)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim.StartK (startWrites)
open scoped List

@[expose] public section

/-- **At a place `j` from `i`: the cut (`At j`) with its claim (`Cut j`, and from there `Then j`), or a stop (`Stop j`) that is not the cut with its claim. Each place from `i` up to `j` that is at the cut's address (`At`) is inside a dispatch of the pool (`In`).** So the first arrival at the address outside the dispatches has the claim, or
a stop comes no later than it. -/
def CutOrStopFirst (At : Nat → Prop) (In : Nat → Nat → Prop) (Stop Cut Then : Nat → Prop) (i : Nat) : Prop :=
  ∃ j, i ≤ j ∧ (∀ k, i ≤ k → k < j → At k → In i k) ∧ (Stop j ∧ ¬ (At j ∧ Cut j) ∨ At j ∧ Cut j ∧ Then j)

/-- **The setup of `POOL` and the stub of `__tls_get_addr` pass none of the build's three cuts, nor `drain`'s entry** (`PassesNot`), for `prove_execution` placed at `cd`. -/
def PassesNoCut [Host] (cd : Nat) (rt : Runtime) (tb : BitVec 64) (tlsOff : Nat) : Prop :=
  ∀ d ∈ [1856, 2009, 2656], PassesNot (fun q ↦ q = Host.addrOf (cd + d) ∨ q = Kraken.label! drainLabel) rt tb tlsOff

/-- **The build in the execution `r` from its start at the place `i1`** (118), with the arguments `a`: the window (1856), from there the join (2009), from there the build's end (2656) with `PacketPlaces`; each
cut or a stop of this build (`Stop`, `StopAt`), with each place before, from the last cut on, at the cut's address inside a dispatch (`CutOrStopFirst`). `pi`: the public input; `Sw`: the largest stack of a dispatch. -/
def FirstPlaces [Host] (r : Nat → MachineState) (b : ProverX64V3Clmul.Shim.Ctx) (H : BitVec 64 → Prop) (tb : BitVec 64) (tlsOff cd : Nat) (Sw : Nat) (x : ProverAsm.Statement.Input) (pi : BitVec 64) (σ : RtState) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (i1 : Nat) : Prop :=
  let S := execStack b + 8
  let m := (r i1).data
  let Stop := StopAt r b.rt cd tb tlsOff m
  let At := fun d i ↦ (r i).pc = Host.addrOf (cd + d)
  let In := InDispatch b.rt b.rt.budget Sw (tb + addrOf workerIdDtpoffLabel) tlsOff r
  CutOrStopFirst (At 1856) In Stop (fun i2 ↦ ∃ σw, WindowAt b.rt S σ σw tb tlsOff a m (r i2).data)
    (fun i2 ↦ CutOrStopFirst (At 2009) In Stop (fun i3 ↦ ProverAsm.Statement.Commit.KsAt (r i3).data.dmem (stateBase (r i2).data) (keccakInputsOf a.blocks (shape a).n).toList)
      (CutOrStopFirst (At 2656) In Stop (fun i4 ↦ PacketPlaces r b H tb tlsOff cd x pi hold a m (r i2).data i4) fun _ ↦ True) i2) i1

/-- **One execution `r` of Prove from its entry**: it comes to the build's start and goes through the build, or it comes to an end of the call without it.

- *The build's start*, at the places `i0` (`prove_execution`'s entry) and `i1` (118, `BuildStart`), and from there `FirstPlaces`. Each place before `i1` at the address of the build's start, of a cut of the build or of Prove's return (`WrongPlace`) is inside a dispatch of the pool (`InDispatch`), or an end of the call came no later.
- *No build's start* at any place of `r`. Then `r` comes to an end of the call, and `i` is the first place with one. **Each place before at the address of the build's start, of a cut or of Prove's return is inside a dispatch.** So a run that comes to one of these addresses with no claim, and is at an end later, does not meet this.

The ends: Prove's return before `cpu::prove`'s call (`EarlyBack`) and with status 18 (`LateBack`); a stop that `RunStop` lists; and `start` without random bytes, as the system refused them (`StartRefusedAt`), is asked again for ever (`StartEndlessAt`) or gives no answer (`StartBlockedAt`). -/
def FirstOrStartEnd [Host] (md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode) {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (tlsOff cd Sw : Nat) (M : BitVec 64 → Prop) (t : Option Hints.GPowHdr)
    (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (V : ProverAsm.Runtime.Hrk.Seen) (e : BitVec 64) (r : Nat → MachineState) : Prop :=
  let Start := fun i0 i1 ↦ BuildStart b (sharedMem tb M t) tb tlsOff cd x ex.memory Rp.steps (r i0) (r i1)
  let End := fun i ↦ EarlyBack C₀ b tb tlsOff M x (r i) ∨
    (∃ program m1 y es, ProverX64V3Clmul.Shim.StartProgram x program ∧ SerialRun x program m1 y es ∧ LateBack Block b tb tlsOff M t x program y es (r i)) ∨
    RunStop md (TopoOwn r b.rt tb) (PoolOwn r b.rt tb tlsOff) AllocCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb tlsOff cd (r i) ∨
    ProverX64V3Clmul.Shim.StartK.StartRefusedAt b V e r i ∨ ProverX64V3Clmul.Shim.StartK.StartEndlessAt b e r i ∨ ProverX64V3Clmul.Shim.StartK.StartBlockedAt b r i
  let Wrong := fun l ↦ WrongPlace b cd (r l).pc ∧ ¬ InDispatch b.rt b.rt.budget Sw (tb + addrOf workerIdDtpoffLabel) tlsOff r 0 l
  (∃ i0 i1 σ M' hold a, i0 ≤ i1 ∧ Start i0 i1 σ M' hold a ∧ FirstPlaces r b (sharedMem tb M t) tb tlsOff cd Sw x (reg (r i0).data .r8) σ hold a i1 ∧ ∀ l < i1, Wrong l → ∃ i ≤ l, End i) ∨
    (∀ i0 i1 σ M' hold a, i0 ≤ i1 → ¬ Start i0 i1 σ M' hold a) ∧ ∃ i, End i ∧ (∀ j < i, ¬ End j) ∧ ∀ l < i, ¬ Wrong l

end

public section

/-- From a place with the cut or a stop. `hT`: a stop at the cut's own place gives what follows it. -/
theorem CutOrStopFirst.of_place {At Stop Cut Then : Nat → Prop} {In : Nat → Nat → Prop} {i : Nat} (h : ∃ j, i ≤ j ∧ (Stop j ∨ At j ∧ Cut j ∧ Then j) ∧ ∀ k, i ≤ k → k < j → At k → In i k) (hT : ∀ j, Stop j → Then j) : CutOrStopFirst At In Stop Cut Then i := by
  obtain ⟨j, hj, h, hn⟩ := h
  refine ⟨j, hj, hn, ?_⟩
  by_cases hc : At j ∧ Cut j
  · exact .inr ⟨hc.1, hc.2, h.elim (hT j) (·.2.2)⟩
  · exact .inl ⟨h.resolve_right fun h ↦ hc ⟨h.1, h.2.1⟩, hc⟩

/-- Its part for the build's cuts. -/
theorem PassesFront.noCut [Host] {b : ProverX64V3Clmul.Shim.Ctx} {cd off : Nat} {tb e : BitVec 64} {r : Nat → MachineState} {V : ProverAsm.Runtime.Hrk.Seen} (h : PassesFront b cd tb off r e V) : PassesNoCut cd b.rt tb off :=
  fun d hd ↦ (h.passes _ (.inr ⟨d, List.mem_cons_of_mem _ hd, rfl⟩)).toPassesNot

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {H M : BitVec 64 → Prop} {σ : RtState} {tb : BitVec 64} {tlsOff cd : Nat} {a : BuildArgs} {x : ProverAsm.Statement.Input} {hold : List (BitVec 64 × Nat)} {r : Nat → MachineState} {i1 : Nat}

/-- **From the build's start on, each place outside the dispatches at the address of the next cut has its claim, or a stop comes no later.** -/
theorem BuildStart.first {i0 κ Sw So : Nat} {cell : BitVec 64} {img : MemoryImage κ} {steps : Array Step} (h : BuildStart b H tb tlsOff cd x img steps (r i0) (r i1) σ M hold a) (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp)
    (hl : ListPlaced) (hm : MorePlaced) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd) (B : ProveLibraryDf b.rt b.S Sw So tb cell tlsOff) (hA : LibraryAnswers b.rt b.rt.budget tb) (hP : PassesNoCut cd b.rt tb tlsOff) :
    FirstPlaces r b H tb tlsOff cd Sw x (reg (r i0).data .r8) σ hold a i1 := by
  obtain ⟨-, h118, F, hR, hpow, Z, R, H', σ0, m0, n, unit, cap, buf, t, hLd, hI, E, hfrom, hbuild, hblocks⟩ := h
  have hs : r i1 = ⟨(r i1).data, Host.addrOf (cd + 118)⟩ := by rw [← h118]
  have b1 := B.build
  obtain ⟨kd, hkd⟩ := drain_placed hl
  have hcell : cell = tb + addrOf workerIdDtpoffLabel := B.contracts.1.2.1
  have stop : ∀ {i : Nat}, i1 ≤ i → BuildStopOf (OrOff (PoolOwn r b.rt tb tlsOff) r) b.rt cd tb tlsOff (r i1).data (r i) → StopAt r b.rt cd tb tlsOff (r i1).data i :=
    stopAt_of hr hbase B.df hs
  obtain ⟨i2, a2, h, n2⟩ := build_outside hr hbase hs (runCode hl hm hcd) hkd F hA (hcell ▸ B.contracts) B.df (by show b.rt.budget + 124488 ≤ b.S - 3968 + 8; omega) B.worker hP hpow hR hfrom.ready hfrom.safe
  have last : ∀ {C A : Nat → Prop} {In : Nat → Nat → Prop} j, StopAt r b.rt cd tb tlsOff (r i1).data j → CutOrStopFirst A In (StopAt r b.rt cd tb tlsOff (r i1).data) C (fun _ ↦ True) j :=
    fun j hj ↦ .of_place ⟨j, Nat.le_refl _, .inl hj, fun k h1 h2 ↦ absurd h1 (Nat.not_le.2 h2)⟩ fun _ _ ↦ trivial
  refine .of_place ⟨i2, a2, h.imp (stop a2) fun ⟨p2, hw, i3, a3, h, n3⟩ ↦ ⟨p2, hw, ?_⟩, n2⟩ fun j hj ↦ .of_place ⟨j, Nat.le_refl _, .inl hj, fun k h1 h2 ↦ absurd h1 (Nat.not_le.2 h2)⟩ last
  refine .of_place ⟨i3, a3, h.imp (stop (Nat.le_trans a2 a3)) fun ⟨p3, hk, i4, a4, h, n4⟩ ↦ ⟨p3, hk, ?_⟩, n3⟩ last
  refine .of_place ⟨i4, a4, h.imp (stop (Nat.le_trans a2 (Nat.le_trans a3 a4))) fun ⟨p4, h⟩ ↦ ⟨p4, ?_, trivial⟩, n4⟩ fun _ _ ↦ trivial
  obtain ⟨σb, T, pool, wp, sc, chunk, w, c1, c2, c3, c4, c5, -, c6, c7, c8, -, -, -, -, h⟩ := h
  obtain ⟨i5, a5, p5, σd, d1, d2, d3, d4, d5, d6, d7, _, d8, d9, d10⟩ := h.along_trace hr hbase rfl
  exact ⟨σb, T, pool, wp, sc, chunk, w, c1, c2, c3, c4, c5, c6, c7, c8, i5, a5, p5, σd, d1, d2, d4, d5, d6, d7,
    AtCommit.of_packet c1 c2 p5 d2 d3 d4 d8 d9 d10 hLd hI E hfrom hbuild hblocks hR.image⟩

end

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **One execution of Prove comes to the build's start and goes through the build, or to an end of the call; and it was at no wrong place outside the dispatches before** (`FirstOrStartEnd`). `start`'s random bytes come from the contracts of the single calls that ask for them (`HrkCallsOn`), as in `prove_build_on`. -/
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
    -- The C library's answers.
    (hA : LibraryAnswers b.rt b.rt.budget tb)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `r` is one execution from the entry, which goes on as long as the machine can step.
    {r : Nat → MachineState} (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The five functions for random bytes: what holds if a call returns. Not that it returns, nor that it succeeds.
    {V : ProverAsm.Runtime.Hrk.Seen} {e : BitVec 64} (hL : ProverAsm.Runtime.Hrk.HrkCallsOn r b.rt b.rt.budget e V) (hmask : ProverAsm.Runtime.Hrk.PathMaskAt b.m0.dmem)
    -- What is neither the prover's code nor a dispatch passes no wrong place.
    (hP : PassesFront b cd tb off r e V) :
    FirstOrStartEnd md C₀ b tb off cd Sw M t x Rp V e r := by
  obtain rfl := I.cellEq
  have wrong : ∀ l, WrongPlace b cd (r l).pc ∧ ¬ InDispatch b.rt b.rt.budget Sw (tb + addrOf workerIdDtpoffLabel) off r 0 l → _ := fun l h ↦
    front_outside (C₀ := C₀) (Block := Block) hmd hl hm hp hcd hpl hks L E hlk hxo hT0 B hA h1 h2 h3 I hMx hv hρ hex Rp hparts hr hbase h0 hP hmask h.1 h.2
  classical
  by_cases hs : ∃ i1 i0 σ M' hold a, i0 ≤ i1 ∧ BuildStart b (sharedMem tb M t) tb off cd x ex.memory Rp.steps (r i0) (r i1) σ M' hold a
  · obtain ⟨i0, σ, M', hold, a, hle, h⟩ := Nat.find_spec hs
    refine .inl ⟨i0, _, σ, M', hold, a, hle, h, h.first hr hbase hl hm hcd B hA hP.noCut, fun l hl hw ↦ ?_⟩
    rcases wrong l hw with ⟨j0, j1, σ, M', hold, a, g1, g2, g⟩ | ⟨i, hi, g⟩
    · exact (Nat.find_min hs (Nat.lt_of_le_of_lt g2 hl) ⟨j0, σ, M', hold, a, g1, g⟩).elim
    · exact ⟨i, hi, g.imp_right (·.imp_right (·.imp_right .inl))⟩
  have hs' : ∀ i0 i1 σ M' hold a, i0 ≤ i1 → ¬ BuildStart b (sharedMem tb M t) tb off cd x ex.memory Rp.steps (r i0) (r i1) σ M' hold a := fun i0 i1 σ M' hold a hle h ↦ hs ⟨i1, i0, σ, M', hold, a, hle, h⟩
  refine .inr ⟨hs', ?_⟩
  have he : ∃ i, EarlyBack C₀ b tb off M x (r i) ∨
    (∃ program m1 y es, ProverX64V3Clmul.Shim.StartProgram x program ∧ SerialRun x program m1 y es ∧ LateBack Block b tb off M t x program y es (r i)) ∨
    RunStop md (TopoOwn r b.rt tb) (PoolOwn r b.rt tb off) AllocCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd (r i) ∨
    ProverX64V3Clmul.Shim.StartK.StartRefusedAt b V e r i ∨ ProverX64V3Clmul.Shim.StartK.StartEndlessAt b e r i ∨ ProverX64V3Clmul.Shim.StartK.StartBlockedAt b r i := by
    rcases prove_build_on (C₀ := C₀) (Block := Block) hmd hl hm hp hcd hpl hks hke L E hlk hxo hT0 B hge h1 h2 h3 I hMx hv hρ hex Rp hparts hr hbase h0 hL hmask with (⟨i0, i1, σ, M', hold, a, hle, h, -⟩ | ⟨-, h⟩) | ⟨-, i, h⟩
    · exact (hs' i0 i1 σ M' hold a hle h).elim
    · rcases h with ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h, -⟩
      · exact ⟨i, .inl h⟩
      · exact ⟨i, .inr (.inl h)⟩
      · exact ⟨i, .inr (.inr (.inl h))⟩
    · exact ⟨i, .inr (.inr (.inr h))⟩
  refine ⟨Nat.find he, Nat.find_spec he, fun _ ↦ Nat.find_min he, fun l hl hw ↦ ?_⟩
  rcases wrong l hw with ⟨j0, j1, σ, M', hold, a, g1, -, g⟩ | ⟨i, hi, g⟩
  · exact hs' j0 j1 σ M' hold a g1 g
  · exact Nat.find_min he (Nat.lt_of_le_of_lt hi hl) (g.imp_right (·.imp_right (·.imp_right .inl)))

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.BuildStart.first
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_build_first_on
