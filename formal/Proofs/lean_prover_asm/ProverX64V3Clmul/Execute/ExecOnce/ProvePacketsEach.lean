module

public import ProverX64V3Clmul.Execute.ExecOnce.ProveRunOwn
import ProverX64V3Clmul.Execute.ExecOnce.CommitReadyOn
import ProverX64V3Clmul.Runtime.MetPlaces
import ProverAsm.Heavy

/-!
# The build's window and the packet, at their places in one execution of Prove (x86-64)

**`prove_packets_each`**: `r` is one execution from Prove's entry, which goes on as long as the machine can step. Then at least one of these holds (`PlacesOrEnd`).

- `r` has six places, in this order: `prove_execution`'s entry, the build's start (118), the window (1856), the join of the lanes' fill (2009), the build's end (2656), the end of the trace's drop (2658). At them `BuildCuts` holds: the build's arguments at 118 are
  those of the run that the statement's executor has; `WindowAt` at 1856, with no premise on the writer of the `KECCAK` state; the state's words at 2009; **the packet at 2656 and at 2658, for one state of the pool and one witness** (`PacketPair`); and at 2658 all that
  the next stage gets (`AtCommit`).
- Prove returned at a place of `r` before `cpu::prove`'s call (`EarlyBack`). The input is valid and the rate is taken, so where the callees have no run the status is 4: an allocation failed in the decoding (`noRun_status`).
- Prove returned at a place of `r` with status 18, since the stack of the run's layout is too large (`LateBack`).
- `r` is at a state that `RunStop` lists, at the least place with such a state.

**A listed state in a setup** (`TopoOwn`, `PoolOwn`) is one of two. `own`: it is the entry of a call of the setup that `r` makes; `r` never returns from this call, and comes to a stop at a later place. `other`: `r` made a call of the setup that returned, and another way through this
call comes to the listed state before it returns. That `r` is at this state inside the call is not said.

**The premises** are those of `prove_run`. `hmd`: with `md = .alloc` no instruction's hints may look at more than `2 ^ 30 - 8` cells (`eventsFit`). With `md = .any` this is not asked, and a listed state can also be the entry of a capacity overflow or of `resume_unwind`.

**Not said.**
- That `r` came to no other stop before the listed state: only the states that `RunStop` lists for this `md` are excluded there. Nor if it is before the window or after it: the cases do not exclude each other.
- That `r` itself makes the call of `layout_of`, or of the build's setup of `POOL`, that a listed state names: these start at 69 or at 118 of a run that is possible from the entry.
- That the pool and the witness of `EndCut`, of `PacketPair` and of `AtCommit` are the same: each has names of its own. With one thread there is no pool, and `pool` and `wp` stand for nothing.
- What Prove does where a request for random bytes is refused: the contract of `start` (`hstart`) has no such end. Why an allocation fails: a failed allocation is said by the addresses of labels (`AllocAbort`). Anything after 2658.
- At 2656 `EndCut` has the regions that the drop needs, and for each way on from there the state at 2658 or a failed allocation. `PacketPair` has the state that `r` has at 2658, with no such alternative and without these regions.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowBlocks)
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Statement.Commit (off)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (Trace Runs TopoOwn PoolOwn OrOff Visits namedLeg)
open ProverX64V3Clmul.Execute.SegRun.Top (HeadsOnOf)
open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)
open scoped List

@[expose] public section

/-- **The packet at the build's end `e` (2656) and at the end `f` of the trace's drop (2658)**, for one state of the pool, one set of scratches and one witness `w` that the model builds from the arguments `a`. With one thread there is no pool, and `pool` and `wp` stand for nothing. At `e` the trace's blocks are live. The drop frees these blocks and no
other, and the witness's, the layout's and the program's tables' blocks are the same at both. `m`: the build's start; `cut`: the window. -/
def PacketPair [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (tlsOff : Nat) (x : ProverAsm.Statement.Input) (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m cut : MachineData) (e f : MachineState) : Prop :=
  ∃ σb σd T pool wp sc chunk w, 0 < chunk ∧ ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w ∧
    TraceAt e.data.dmem (proveBuildLoc.trace m) a.trace a.bytecodeCount a.counts ∧
    let freed := traceBlocks e.data.dmem (proveBuildLoc.trace m)
    freed = traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ∧
    PacketAt rt S σb tb tlsOff x pi a hold freed m cut T pool wp sc w e.data ∧ (ProgramPowersAt σb e.data.dmem ∧ TablesBuilt e.data.dmem) ∧
    σd.live = freed.foldl List.erase σb.live ∧
    PacketAt rt S σd tb tlsOff x pi a hold [] m cut T pool wp sc w f.data ∧ (ProgramPowersAt σd f.data.dmem ∧ TablesBuilt f.data.dmem) ∧
    witnessBlocks f.data.dmem (proveBuildLoc.witness m) = witnessBlocks e.data.dmem (proveBuildLoc.witness m) ∧
    layoutBlocks a.layout f.data.dmem (frameAt m 1896) = layoutBlocks a.layout e.data.dmem (frameAt m 1896) ∧
    gPowBlocks f.data.dmem = gPowBlocks e.data.dmem

/-- **What the six states of the build have**: `q`: `prove_execution`'s entry; `s`: the build's start (118); `w`: the window (1856); `j`: the join of the lanes' fill (2009); `e`: the build's end (2656); `f`: the end of the trace's drop (2658). `img`, `steps`: the run of the
statement's executor. -/
def BuildCuts [Host] (b : ProverX64V3Clmul.Shim.Ctx) (H : BitVec 64 → Prop) (tb : BitVec 64) (tlsOff cd : Nat) (x : ProverAsm.Statement.Input) {κ : Nat} (img : MemoryImage κ) (steps : Array Step) (q s w j e f : MachineState) : Prop :=
  let S := execStack b + 8
  let pi := reg q.data .r8
  q.pc = Host.addrOf cd ∧ s.pc = Host.addrOf (cd + 118) ∧ w.pc = Host.addrOf (cd + 1856) ∧ j.pc = Host.addrOf (cd + 2009) ∧ e.pc = Host.addrOf (cd + 2656) ∧ f.pc = Host.addrOf (cd + 2658) ∧
  ∃ (σ : RtState) (hold : List (BitVec 64 × Nat)) (a : BuildArgs), ProverAsm.Contract.Prove.Handoff.Entry b.rt S σ tb tlsOff x pi img steps hold a s.data ∧
    (∃ σw, WindowAt b.rt S σ σw tb tlsOff a s.data w.data) ∧
    ProverAsm.Statement.Commit.KsAt j.data.dmem (stateBase w.data) (keccakInputsOf a.blocks (shape a).n).toList ∧
    EndCut b.rt S cd tb tlsOff x pi hold a s.data w.data e ∧ PacketPair b.rt S tb tlsOff x pi hold a s.data w.data e f ∧
    ∃ σd T pool wp sc v, AtCommit b H S cd tb tlsOff x pi hold a s.data w.data σd T pool wp sc v f

/-- **What one execution `r` of Prove from `b` came to**: the six states of the build at places in their order (`BuildCuts`); or a return of Prove before `cpu::prove`'s call, or with status 18; or a state that `RunStop` lists, at the least place of `r` with such a state.
More than one can hold. `M`, `t`: the memory of an earlier call and `TABLES` at the call. `Rp`: the replay of the statement's execution `ex`. -/
def PlacesOrEnd [Host] (md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode) {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd : Nat) (M : BitVec 64 → Prop) (t : Option Hints.GPowHdr) (x : ProverAsm.Statement.Input)
    {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (r : Nat → MachineState) : Prop :=
  let Ends := fun i ↦ RunStop md (TopoOwn r b.rt tb) (PoolOwn r b.rt tb off) AllocCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd (r i)
  (∃ i0 i1 i2 i3 i4 i5, i0 ≤ i1 ∧ i1 ≤ i2 ∧ i2 ≤ i3 ∧ i3 ≤ i4 ∧ i4 ≤ i5 ∧ BuildCuts b (sharedMem tb M t) tb off cd x ex.memory Rp.steps (r i0) (r i1) (r i2) (r i3) (r i4) (r i5)) ∨
    (∃ i, EarlyBack C₀ b tb off M x (r i)) ∨
    (∃ i program m1 y es, ProverX64V3Clmul.Shim.StartProgram x program ∧ SerialRun x program m1 y es ∧ LateBack Block b tb off M t x program y es (r i)) ∨
    ∃ i, Ends i ∧ ∀ j < i, ¬ Ends j

end

public section

section
variable [Host] {Block : Type} {b : ProverX64V3Clmul.Shim.Ctx} {H M : BitVec 64 → Prop} {tb : BitVec 64} {tlsOff cd S k ke : Nat} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input} {pi : BitVec 64}
  {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} {program : ProverAsm.Model.Shim.Program} {y : WalkState GPow} {es : List Emit} {hold : List (BitVec 64 × Nat)} {a : BuildArgs}
  {bl0 : List HeapBlock} {σ σ0 : RtState} {m0 m cut : MachineData} {D L : List MachineState} {e f : MachineState} {Ep : MachineState → Prop}

/-- **The packet at both states**, from the end of the drop on the path. The clauses that do not speak of the runtime are from `EndCut`. -/
theorem _root_.ProverAsm.Contract.Prove.Handoff.DropDone.pair {rt : Runtime} (h : DropDone rt S k σ M tb tlsOff x pi hold a m cut e f) (he : EndCut rt S k tb tlsOff x pi hold a m cut e) :
    PacketPair rt S tb tlsOff x pi hold a m cut e f := by
  obtain ⟨_, _, _, _, _, _, _, -, -, -, h1, -, ⟨⟨-, h2⟩, h3⟩, -⟩ := he
  obtain ⟨σb, T, pool, wp, sc, chunk, w, a1, a2, a3, a4, -, -, -, σd, a5, a6, -, a7, a8, a9, a10, -⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hT, -⟩ := id a4
  exact ⟨σb, σd, T, pool, wp, sc, chunk, w, a1, a2, a3, h1, a4, ⟨⟨hT, h2⟩, h3⟩, a5, a6, a7, a8, a9, a10⟩

/-- The six states, on the path from `prove_execution`'s entry with no error end. -/
theorem EntryWhole.cuts (h : EntryWhole Ep False H Block PagesOf b tb tlsOff cd Hm x Rp program y es bl0 σ0 m0 L D) :
    ∃ q s w j e f, [q, s, w, j, e, f] <+ L ∧ BuildCuts b H tb tlsOff cd x ex.memory Rp.steps q s w j e f := by
  obtain ⟨q, -, hq, _, _, -, -, -, σ1, _, _, _, _, _, _, h⟩ := h
  rcases h with ⟨_, -, h | ⟨-, _, -, h⟩⟩ | ⟨d, m2, σ, M, a, -, -, hE, w, j, -, h1, h2, h3, h4, h⟩
  · exact h.1.elim
  · exact h.1.elim
  -- the build's start as a state
  obtain ⟨s, rfl, hs⟩ : ∃ s : MachineState, s.data = m2 ∧ s.pc = Host.addrOf (cd + 118) := ⟨⟨m2, _⟩, rfl, rfl⟩
  rw [show (⟨s.data, Host.addrOf (cd + 118)⟩ : MachineState) = s by rw [← hs]] at h
  obtain ⟨A, hA, e, f, hf, h5, h6, -, h7, h8⟩ : ∃ A, _ <+ A ∧ EndWhole b H (execStack b + 8) cd σ M tb tlsOff x (reg q.data .r8) _ a s.data w L A :=
    h.elim fillsTo_after fun ⟨_, _, _, _, h⟩ ↦ fillsTo_after h
  have hpc : f.pc = Host.addrOf (cd + 2658) := by
    obtain ⟨_, _, _, _, _, _, h⟩ := h8
    exact h.pc
  have h9 := h6.endCut
  have h10 := h7.pair h9
  refine ⟨q, s, w, j, e, f, .trans ?_ hf, hq, hs, h1, h3, h5, hpc, σ, _, a, hE, h2, h4, h9, h10, h8⟩
  have h0 : [q, s, w, j] <+ A := by
    refine .trans ?_ hA
    simp only [List.append_assoc]
    exact .trans (.cons_cons q (.cons _ (.refl _))) (List.sublist_append_right D _)
  simpa using (h0.append_right [e]).append_right [f]

/-- **`RunOut.built` has the six states on its path**, in their order. It takes the fields of that case. -/
theorem cuts_of_steps {c : SegRun.Top.Ctx} (h : HeadsOnOf namedLeg true (fun _ ↦ False) tlsOff (ReturnedWhole Ep False H Block PagesOf b tb tlsOff cd S k ke Hm x Rp program y es bl0 σ0 m0 m L) L c D) :
    ∃ q s w j e f, [q, s, w, j, e, f] <+ L ∧ BuildCuts b H tb tlsOff cd x ex.memory Rp.steps q s w j e f := by
  obtain ⟨_, -, -, _, h⟩ := h
  obtain ⟨_, -, _, -, -, -, -, ⟨-, h⟩ | ⟨-, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, h⟩⟩ := passesOn_after h
  · exact h.cuts
  · exact h.cuts

end

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **One execution of Prove has the window at 1856 and the packet at 2656 and at 2658, at places in this order; or Prove returned; or it is at a listed state** (`PlacesOrEnd`). -/
theorem prove_packets_each {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode}
    -- How much is said of a stop in `segments::run`: `.any` asks nothing, `.alloc` asks `eventsFit x.adv = true`.
    (hmd : md.Ok x.adv)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`. It has no end for a refused request for random bytes.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `r` is one execution from the entry, which goes on as long as the machine can step.
    {r : Nat → MachineState} (hr : Trace r) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩) :
    PlacesOrEnd md C₀ b tb off cd M t x Rp r := by
  let Ends := fun i ↦ RunStop md (TopoOwn r b.rt tb) (PoolOwn r b.rt tb off) AllocCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd (r i)
  obtain ⟨n, h⟩ := prove_run_own (C₀ := C₀) hmd hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts hr h0
  obtain ⟨T, ⟨h, hown⟩, hpl⟩ := h.places
  have at_ : ∀ {q : MachineState}, q ∈ T → ∃ i, r i = q := fun hq ↦ by
    obtain ⟨i, -, h, -⟩ := hpl [_] (List.singleton_sublist.2 hq)
    exact ⟨i, h⟩
  cases h with
  | refused path _ back =>
    obtain ⟨i, rfl⟩ := at_ (path.subset (List.mem_append_right _ (List.mem_singleton_self _)))
    exact .inr (.inl ⟨i, back⟩)
  | late path _ _ made serial back =>
    obtain ⟨i, rfl⟩ := at_ (path.subset (List.mem_append_right _ (List.mem_singleton_self _)))
    exact .inr (.inr (.inl ⟨i, _, _, _, _, made, serial, back⟩))
  | stopped mem stop =>
    have hs := hown _ mem stop
    obtain ⟨i, rfl⟩ := at_ mem
    classical
    have hi : ∃ i, Ends i := ⟨i, hs⟩
    exact .inr (.inr (.inr ⟨Nat.find hi, Nat.find_spec hi, fun j hj ↦ Nat.find_min hi hj⟩))
  | built _ _ _ _ _ _ _ steps =>
    obtain ⟨_, _, _, _, _, _, hs, hc⟩ := cuts_of_steps steps
    obtain ⟨i0, -, rfl, i1, a1, rfl, i2, a2, rfl, i3, a3, rfl, i4, a4, rfl, i5, a5, rfl, -⟩ := hpl _ hs
    exact .inl ⟨i0, i1, i2, i3, i4, i5, a1, a2, a3, a4, a5, hc⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverAsm.Contract.Prove.Handoff.DropDone.pair
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.cuts_of_steps
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_packets_each
