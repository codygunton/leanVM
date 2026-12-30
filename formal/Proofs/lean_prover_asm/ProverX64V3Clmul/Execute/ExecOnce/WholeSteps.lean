module

public import ProverX64V3Clmul.Execute.ExecOnce.ProvePasses
public import ProverX64V3Clmul.Execute.ExecOnce.WholePath
public import ProverAsm.Contract.Prove.Handoff.BuildInPool
public import ProverX64V3Clmul.Execute.SegRun.Top.PassesHeads
import ProverAsm.Heavy

/-!
# A path of Prove with no stop has all its steps (x86-64)

In `ProveSteps` and `ProvePasses` a stop ends a chain in the place of the next state, and the path may still go on. Here: if no state of the path is at a stop entry (`NoStop`), no chain ends early.

- `BuildWhole`: 1856, 2009, the call and the return of each of the six fills, 2656 with a ready pool, 2658 (`EndWhole`), in one chain; `ExecutionInWhole`: 69, 118 and `BuildWhole`, or an end with
  an error; `EntryWhole`: `prove_execution`'s entry and `ExecutionInWhole`;
- `ReturnedWhole`: the return of the first call of `execute_once`; after `None` the second call, its walk, the walk's return and its return; then `EntryWhole`;
- **`ProveSteps.whole`**: with the first dispatch, its join and `finish`'s entry; **`ProvePasses.whole`**: with every pass of `segments::run`; `HeadsOn.pass` says that none is left out.

What is left are the ends with an error: Prove's return for a bad input (`ReturnK`), and `FrontErr` in `prove_execution`.

**Not said**: that the run has no stop. The other clauses of `ProveSteps` and `ProvePasses` (`SeedOn`, `ReturnOn`, `BuildOn`) are not repeated.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowBlocks)
open ProverAsm.Layout.X64.Build.S4 (WarmCall ColdCall WarmDone ColdDone FillsTo)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts fieldOf)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Execute.SegRun.Top (AtRet AtLaunch JoinedCut GoesOn FinishOr HeadsOn HeadsOn.map HeadsOn.pass PassHead)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Face44)
open ProverX64V3Clmul.Execute.WalkMem (rowsHeld)
open ProverX64V3Clmul.Runtime (AllocAbort holeRt)
open ProverX64V3Clmul.Shim.ProveExec (At69)
open ProverX64V3Clmul.Shim (cpuProveLabel atStop_of_atAllocFailure)
open ProverX64V3Clmul.Shim.ExecuteWith (OnceLeft)
open scoped List

@[expose] public section

/-- **The end `e` of the build (2656) and the end `f` of the trace's drop (2658)**, after the states `C`, for the cut `w` at 1856: what the process keeps at `e`, with a ready pool, and at `f`. -/
def EndWhole [Host] (rt : Runtime) (S k : Nat) (σ : RtState) (M : BitVec 64 → Prop) (tb : BitVec 64) (tlsOff : Nat) (x : ProverAsm.Statement.Input) (pi : BitVec 64) (hold : List (BitVec 64 × Nat))
    (a : BuildArgs) (m : MachineData) (w : MachineState) (L C : List MachineState) : Prop :=
  ∃ e f, C ++ [e] ++ [f] <+ L ∧ e.pc = Host.addrOf (k + 2656) ∧ RetainedCut rt S k σ M tb tlsOff x pi hold a m w.data e ∧ PoolUpAt2656 tb tlsOff e.data ∧
    DropDone rt S k σ M tb tlsOff x pi hold a m w.data e f

/-- **The build from its start `m` at 118, the last of `D`, with no early end**: the window `w` (1856), the lanes' join `j` (2009), the call and the return of each of the six fills, and `EndWhole`. -/
def BuildWhole [Host] (rt : Runtime) (S Si k : Nat) (σ : RtState) (M : BitVec 64 → Prop) (tb : BitVec 64) (tlsOff : Nat) (x : ProverAsm.Statement.Input)
    (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData) (L D : List MachineState) : Prop :=
  ∃ w j, D ++ [w] ++ [j] <+ L ∧ w.pc = Host.addrOf (k + 1856) ∧ (∃ σw, WindowAt rt S σ σw tb tlsOff a m w.data) ∧ j.pc = Host.addrOf (k + 2009) ∧
    ProverAsm.Statement.Commit.KsAt j.data.dmem (stateBase w.data) (keccakInputsOf a.blocks (shape a).n).toList ∧
    let rt' := holeRt rt m.dmem
    (FillsTo L (WarmCall FailStop rt' (S - 8) (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a) (WarmDone rt' (S - 8) (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a)
        (fun _ ↦ False) (EndWhole rt S k σ M tb tlsOff x pi hold a m w L) 6 0 (D ++ [w] ++ [j]) ∨
      PoolUninit m.dmem ∧ ∃ n, 2 ≤ n ∧ TopologyAt n m.dmem ∧
        let Stp := ColdEndStop rt' Si tb tlsOff ⟨m, Host.addrOf (k + 118)⟩
        FillsTo L
          (fun t s ↦ ColdCall Stp rt' (S - 8) Si (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a t n s ∨ WarmCall Stp rt' (S - 8) (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a t s)
          (fun t s r ↦ ColdDone rt' (S - 8) Si (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a t n s r ∨ WarmDone rt' (S - 8) (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a t s r)
          (fun _ ↦ False) (EndWhole rt S k σ M tb tlsOff x pi hold a m w L) 6 0 (D ++ [w] ++ [j]))

/-- **From `prove_execution`'s entry `mx`, the last of `D`, with no early end**: 69, 118 with the build's arguments `a`, and `BuildWhole`. Or `prove_execution`'s end with an error (`Err`), at the
place of 69 or of 118. -/
def ExecutionInWhole [Host] (rt : Runtime) (S Si k : Nat) (tb : BitVec 64) (off : Nat) (x : ProverAsm.Statement.Input) {κ : Nat} (img : MemoryImage κ) (steps : Array Step) (bl : List HeapBlock)
    (mx : MachineData) (Err : MachineState → Prop) (L D : List MachineState) : Prop :=
  (∃ s, D ++ [s] <+ L ∧ (Err s ∨ s.pc = Host.addrOf (k + 69) ∧ ∃ s', D ++ [s] ++ [s'] <+ L ∧ Err s')) ∨
  ∃ (d m1 : MachineData) (σ : RtState) (M : BitVec 64 → Prop) (a : BuildArgs), D ++ [⟨d, Host.addrOf (k + 69)⟩] ++ [⟨m1, Host.addrOf (k + 118)⟩] <+ L ∧ At69 mx d ∧
    ProverAsm.Contract.Prove.Handoff.Entry rt S σ tb off x (reg mx .r8) img steps (bl ++ gPowBlocks m1.dmem) a m1 ∧
    BuildWhole rt S Si k σ M tb off x (reg mx .r8) (bl ++ gPowBlocks m1.dmem) a m1 L (D ++ [⟨d, Host.addrOf (k + 69)⟩] ++ [⟨m1, Host.addrOf (k + 118)⟩])

/-- **`prove_execution`'s entry `q` with the published run**, after the states `D`, and `ExecutionInWhole` from it. -/
def EntryWhole [Host] (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState)
    (m0 : MachineData) (L D : List MachineState) : Prop :=
  ∃ q, D ++ [q] <+ L ∧ q.pc = Host.addrOf cd ∧ ∃ (C : Callees (EntryTypes RunTrace Block)) (P : Nat), y.1.pages ≤ P ∧
    AtExecutionWith (OwnBlocks σ0 (Hm m0.dmem)) C (runRepr Block) b.rt tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0 (Hm m0.dmem) σ0 m0 b.S (b.S - 1024) x program bl0 x.rho q ∧
    ∃ σ1 ebl kbl T pool wp sc, ExecutionInWhole b.rt (execStack b + 8) (b.rt.budget + 8) cd tb off x ex.memory Rp.steps bl0 q.data (FrontErr (warmHold σ1 tb T pool wp sc q.data.dmem) C b.rt (execStack b)
      cd σ1 x program (withPages (serialExec program y es) P) ⟨y.2.2.toList⟩ ebl kbl x.rho q.data) L (D ++ [q])

/-- **From a state in the first call of `execute_once` at `m`, the last of `D`, with no early end**: its return `r` with its postcondition. If the result is not `None`: `EntryWhole`. If it is `None`:
the second call at `m2` with its precondition for the runtime and the shared memory that the first call left (`OnceLeft`), its call `w` of `walk::<Mem>`, the walk's return `e`, the second call's return `r2`, each with what `SecondOn` says of it, and `EntryWhole`. -/
def ReturnedWhole [Host] (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd S k ke : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState)
    (m0 m : MachineData) (L D : List MachineState) : Prop :=
  let Post := ExecuteOncePost (publishVocab tb off σ0 m0 m0.dmem) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedRepr Block) b.rt (S + segRunFrame + frameSize)
  ∃ r, D ++ [r] <+ L ∧ r.pc = retOf m ∧ rspOf r.data = rspOf m + 8#64 ∧ Post σ0 (Hm m0.dmem) program true m r.data ∧
    ((fieldOf r.data.dmem (reg m .rdi) 0 ≠ 2 ^ 64 - 1 ∧ EntryWhole Block b tb off cd Hm x Rp program y es bl0 σ0 m0 L (D ++ [r])) ∨
      fieldOf r.data.dmem (reg m .rdi) 0 = 2 ^ 64 - 1 ∧ ∃ (m2 : MachineData) (σ1 : RtState) (H1 : BitVec 64 → Prop) (w e r2 : MachineState),
        D ++ [r] ++ [⟨m2, Kraken.label! executeOnceLabel⟩] ++ [w] ++ [e] ++ [r2] <+ L ∧
        OnceLeft (publishVocab tb off σ0 m0 m0.dmem) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedRepr Block) b.rt (S + segRunFrame + frameSize) σ0 (Hm m0.dmem) program true m r.data σ1 H1 ∧
        ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (Hm m0.dmem) p) σ0 m0 shimRepr b.rt (S + segRunFrame + frameSize) σ1 H1 x program bl0 false m2 ∧
        w.pc = Host.addrOf ke ∧ retOf w.data = Host.addrOf (k + 1250) ∧
        (∃ (K : WalkMem.MemWalkKit) (σ : RtState) (bl : List Region) (t : Option Hints.GPowHdr), K.Held = rowsHeld.Held ∧
          WalkCall K b.rt (S + 2448) σ (onePlan program) x.prog (firstState x program) [] .never bl t w ∧ e.pc = retOf w.data ∧ rspOf e.data = rspOf w.data + 8#64 ∧
          WalkMem.WalkMemPost K b.rt (S + 2448) σ (onePlan program) x.prog (firstState x program) [] .never bl w.data e.data) ∧
        r2.pc = retOf m2 ∧ rspOf r2.data = rspOf m2 + 8#64 ∧ Post σ1 H1 program false m2 r2.data ∧
        EntryWhole Block b tb off cd Hm x Rp program y es bl0 σ0 m0 L (D ++ [r] ++ [⟨m2, Kraken.label! executeOnceLabel⟩] ++ [w] ++ [e] ++ [r2]))

end

public section

section
variable {L D : List MachineState}

private theorem mem_last {α : Type} {L D : List α} {a : α} (h : D ++ [a] <+ L) : a ∈ L := h.subset (List.mem_append_right _ (List.mem_singleton_self a))

/-- With no stop on the path, the fills' chain does not end early. -/
theorem fillsTo_noStop {Call : Nat → MachineState → Prop} {Done : Nat → MachineState → MachineState → Prop} {Stp : MachineState → Prop} {P P' : List MachineState → Prop} (hS : ∀ q ∈ L, ¬ Stp q)
    (hP : ∀ C, P C → P' C) : ∀ {n t : Nat} {C : List MachineState}, FillsTo L Call Done Stp P n t C → FillsTo L Call Done (fun _ ↦ False) P' n t C
  | 0, _, _, h => hP _ h
  | _ + 1, _, _, ⟨c, h1, h2⟩ => ⟨c, h1, .inr (by
      obtain ⟨h3, r, h4, h5⟩ := h2.resolve_left (hS c (mem_last h1))
      obtain ⟨h6, h7⟩ := h5.resolve_left (hS r (mem_last h4))
      exact ⟨h3, r, h4, .inr ⟨h6, fillsTo_noStop hS hP h7⟩⟩)⟩

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {tb cell : BitVec 64} {off cd S k ks ke : Nat}

/-- **The build's chain with no early end.** -/
theorem buildInCuts_whole {rt : Runtime} {Si : Nat} {σ : RtState} {M : BitVec 64 → Prop} {x : ProverAsm.Statement.Input} {pi : BitVec 64} {hold : List (BitVec 64 × Nat)} {a : BuildArgs}
    {m : MachineData} (h : BuildInCuts rt S Si k σ M tb off x pi hold a m L D) (hn : NoStop L) : BuildWhole rt S Si k σ M tb off x pi hold a m L D := by
  have fin : ∀ {w : MachineState} {C : List MachineState}, EndOn (BuildStop rt k tb off m) k (KeptOn rt S k σ M tb off x pi hold a m) w L C → EndWhole rt S k σ M tb off x pi hold a m w L C := by
    rintro w C ⟨e, he, h⟩
    obtain ⟨e1, e2, f, hf, h⟩ := h.resolve_left fun h ↦ hn e (mem_last he) (buildStop_atStop h)
    exact ⟨e, f, hf, e1, e2, e2.pool, h.resolve_left fun h ↦ hn f (mem_last hf) (allocationStop_atStop h)⟩
  rcases h with h | ⟨hu, n, h2, hT, h⟩ <;>
  · obtain ⟨w, hw, h⟩ := h
    obtain ⟨⟨w1, w2⟩, j, hj, h⟩ := h.resolve_left fun h ↦ hn w (mem_last hw) (buildStop_atStop h)
    obtain ⟨⟨j1, j2⟩, h⟩ := h.resolve_left fun h ↦ hn j (mem_last hj) (buildStop_atStop h)
    refine ⟨w, j, hj, w1, w2, j1, j2, ?_⟩
    first
    | exact .inl (fillsTo_noStop (fun q hq h ↦ hn q hq (FailStop.atStop h)) (fun _ ↦ fin) h)
    | exact .inr ⟨hu, n, h2, hT, fillsTo_noStop (fun q hq h ↦ hn q hq (coldEndStop_atStop h)) (fun _ ↦ fin) h⟩

/-- **`prove_execution` with no early end.** -/
theorem executionIn_whole {Block : Type} {Bs : HeapBlock → Prop} {cold : Option Nat} {C : Callees (EntryTypes RunTrace Block)} {Z : BitVec 64 → Prop} {σ0 σ : RtState} {m0 mx : MachineData} {rt : Runtime}
    {Si T : Nat} {pool wp : BitVec 64} {sc : Scratches} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block)}
    {kss : ProverAsm.Model.Orch.Blocks} {bl ebl kbl : List HeapBlock} {ρ κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    (h : ExecutionIn Bs cold C Z σ0 m0 rt S Si k σ T pool wp cell tb sc off x program e kss bl ebl kbl ρ img steps mx L D) (hn : NoStop L) :
    ExecutionInWhole rt (S + 8) Si k tb off x img steps bl mx (FrontErr (warmHold σ tb T pool wp sc mx.dmem) C rt S k σ x program e kss ebl kbl ρ mx) L D := by
  obtain ⟨s, hs, h | ⟨d, rfl, h69, s', hs', h⟩⟩ := h
  · exact .inl ⟨s, hs, .inl h⟩
  rcases h with h | h | ⟨m1, σ1, a, rfl, -, hE, -, -, M, t, -, -, -, -, hb⟩
  · exact .inl ⟨_, hs, .inr ⟨rfl, s', hs', h⟩⟩
  · exact absurd (layoutStopIn_atStop h) (hn s' (mem_last hs'))
  · exact .inr ⟨d, m1, σ1, M, a, hs', h69, hE, buildInCuts_whole hb hn⟩

section
variable {Block : Type} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input} {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} {program : ProverAsm.Model.Shim.Program}
  {y : WalkState GPow} {es : List Emit} {bl0 : List HeapBlock} {σ0 : RtState} {m0 m : MachineData}

theorem EntryOn.whole (h : EntryOn Block b tb off cd Hm x Rp program y es bl0 σ0 m0 L D) (hn : NoStop L) : EntryWhole Block b tb off cd Hm x Rp program y es bl0 σ0 m0 L D := by
  obtain ⟨q, hq, mx, P, C, rfl, hP, -, e1, -, σ1, ebl, kbl, cold, T, pool, wp, sc, h⟩ := h
  exact ⟨_, hq, rfl, C, P, hP, e1, σ1, ebl, kbl, T, pool, wp, sc, executionIn_whole h hn⟩

/-- **From a state in the first call of `execute_once` with no early end.** -/
theorem ReturnedOn.whole (h : ReturnedOn Block b tb off cd S k ke Hm x Rp program y es bl0 σ0 m0 m L D) (hn : NoStop L) :
    ReturnedWhole Block b tb off cd S k ke Hm x Rp program y es bl0 σ0 m0 m L D := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨⟨r1, r2, r3⟩, h⟩ := h.resolve_left fun h ↦ hn r (mem_last hr) h.atStop
  refine ⟨r, hr, r1, r2, r3, h.imp (fun h ↦ ⟨h.1, EntryOn.whole h.2 hn⟩) fun ⟨h0, h⟩ ↦ ⟨h0, ?_⟩⟩
  obtain ⟨m2, σ1, H1, -, g0, g1, w, hw, h⟩ := h
  obtain ⟨⟨w1, w2⟩, K, σ, bl, t, w3, w4, e, he, h⟩ := h.resolve_left fun h ↦ hn w (mem_last hw) h.atStop
  obtain ⟨⟨e1, e2, e3⟩, r', hr', ⟨g2, g3, g4⟩, h⟩ := h.resolve_left fun h ↦ hn e (mem_last he) (atStop_of_atAllocFailure h.1)
  exact ⟨m2, σ1, H1, w, e, r', hr', g0, g1, w1, w2, ⟨K, σ, bl, t, w3, w4, e1, e2, e3⟩, g2, g3, g4, EntryOn.whole h hn⟩

end

/-- **A path of Prove with no stop has all its steps, in order** (`ProveSteps`). `Sp`: the stops of `start`, which are stop entries. Else Prove returned with an error of the input. `J`: after the
launch the join and `finish`'s entry (`FinishOr`), if the path names a launch. -/
theorem ProveSteps.whole {Block : Type} {Sp : MachineState → Prop} {C₀ : Callees (EntryTypes RunTrace Block)} {H : BitVec 64 → Prop} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input}
    {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} (h : ProveSteps Sp C₀ b tb cell off cd S k ks ke H Hm x Rp L D) (hSp : ∀ st, Sp st → AtStop st) (hn : NoStop L) :
    ∃ r q, D ++ [r] ++ [q] <+ L ∧ StartReturned shimRepr b tb x r ∧ (ReturnK C₀ b tb x q ∨
      ∃ (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState) (m0 m : MachineData) (c : SegRun.Top.Ctx) (u : MachineState) (J : List MachineState),
        q = ⟨m0, Kraken.label! cpuProveLabel⟩ ∧ AtProve b tb cell off Hm x σ0 program bl0 m0 ∧ RunCall b.rt tb off S ks x program m c ∧
        ((AtRet c u ∧ J = []) ∨ ∃ s t yp p n j c' f, AtLaunch c s t yp p n u ∧ GoesOn c off c' ∧ JoinedCut c' s t yp p n j ∧ FinishOr c' s t yp p n f ∧ J = [j] ++ [f]) ∧
        ReturnedWhole Block b tb off cd S k ke Hm x Rp program y es bl0 σ0 m0 m L
          (D ++ [r] ++ [q] ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [u] ++ J)) := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨h1, q, hq, h⟩ := h.resolve_left fun h ↦ hn r (mem_last hr) (hSp r h)
  refine ⟨r, q, hq, h1, h.imp_right ?_⟩
  rintro ⟨m0, σ0, program, bl0, m1, y, es, rfl, hA, -, -, -, -, -, m, _, -, -, -, -, q, hq, h⟩
  obtain ⟨c, hc, rfl, u, hu, h⟩ := h.resolve_left fun h ↦ hn q (mem_last hq) h.atStop
  rcases h.resolve_left fun h ↦ hn u (mem_last hu) h.atStop with ⟨h1, h⟩ | ⟨s, t, yp, p, n, -, h1, j, hj, h⟩
  · exact ⟨program, y, es, bl0, σ0, m0, m, c, u, [], rfl, hA, hc, .inl ⟨h1, rfl⟩, by rw [List.append_nil]; exact h.whole hn⟩
  · obtain ⟨c', h2, h3, f, hf, h⟩ := h.resolve_left fun h ↦ hn j (mem_last hj) h.atStop
    obtain ⟨h4, h⟩ := h.resolve_left fun h ↦ hn f (mem_last hf) h.atStop
    exact ⟨program, y, es, bl0, σ0, m0, m, c, u, [j] ++ [f], rfl, hA, hc, .inr ⟨s, t, yp, p, n, j, c', f, h1, h2, h3, h4, rfl⟩, by rw [← List.append_assoc]; exact h.whole hn⟩

/-- **A path of Prove with no stop has every pass of `segments::run`, and all other steps, in order** (`ProvePasses`). The list of passes has no stop, and each pass of the model's run is in it: for
each `n` where the model's run has its pass `n` at `s`, a state of the path is at the loop's head for `s`. -/
theorem ProvePasses.whole {Block : Type} {Sp : MachineState → Prop} {C₀ : Callees (EntryTypes RunTrace Block)} {H : BitVec 64 → Prop} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input}
    {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} (h : ProvePasses Sp C₀ b tb cell off cd S k ks ke H Hm x Rp L D) (hSp : ∀ st, Sp st → AtStop st) (hn : NoStop L) :
    ∃ r q, D ++ [r] ++ [q] <+ L ∧ StartReturned shimRepr b tb x r ∧ (ReturnK C₀ b tb x q ∨
      ∃ (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState) (m0 m : MachineData) (c : SegRun.Top.Ctx),
        q = ⟨m0, Kraken.label! cpuProveLabel⟩ ∧ AtProve b tb cell off Hm x σ0 program bl0 m0 ∧ RunCall b.rt tb off S ks x program m c ∧
        D ++ [r] ++ [q] ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [⟨c.m0, Host.addrOf c.k⟩] <+ L ∧
        HeadsOn (fun _ ↦ False) off (ReturnedWhole Block b tb off cd S k ke Hm x Rp program y es bl0 σ0 m0 m L) L c
          (D ++ [r] ++ [q] ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [⟨c.m0, Host.addrOf c.k⟩]) ∧
        ∀ (n : Nat) (s : WalkState GPow), PassHead c.plan c.threads c.x0 n s → ∃ c' st, st ∈ L ∧ Face44 c' s st) := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨h1, q, hq, h⟩ := h.resolve_left fun h ↦ hn r (mem_last hr) (hSp r h)
  refine ⟨r, q, hq, h1, h.imp_right ?_⟩
  rintro ⟨m0, σ0, program, bl0, m1, y, es, rfl, hA, -, -, -, -, -, m, _, -, -, -, -, q, hq, h⟩
  obtain ⟨c, hc, rfl, h⟩ := h.resolve_left fun h ↦ hn q (mem_last hq) h.atStop
  replace h := HeadsOn.map (fun q hq h ↦ hn q hq (WayStopOf.atStop h)) (fun _ h ↦ ReturnedOn.whole h hn) h
  exact ⟨program, y, es, bl0, σ0, m0, m, c, rfl, hA, hc, hq, h, fun _ _ hp ↦ h.pass hp⟩

end

end

#guard_axioms ProveSteps.whole
#guard_axioms ProvePasses.whole

end ProverX64V3Clmul.Execute.ExecOnce
