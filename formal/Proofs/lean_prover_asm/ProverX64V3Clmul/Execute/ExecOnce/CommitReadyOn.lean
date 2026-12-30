module

public import ProverX64V3Clmul.Execute.ExecOnce.Handover
import ProverAsm.Heavy

/-!
# The state at 2658 with its states on the path of the call (x86-64)

`CommitReady` says what the state at 2658 has, and names three states before it: `prove_execution`'s entry, the build's start (118) and the window (1856). It does not say that the run passed them.
**`CommitReadyOn D L f`** says it: after the states `D` of the path `L` come the entry, 118, 1856, the build's end (2656) and `f` (2658), in this order. `CommitReadyOn.ready` gives `CommitReady` back.

- **`RunOut.readyOn`**: `prove_run`'s end, for each of its cases: `CommitReadyOn` after Prove's entry, `start`'s return, the call of `cpu::prove`, the first call of `execute_once` and its call of
  `segments::run`; or a state of the path is at Prove's return address, or at a stop (`prove_run`'s end says more of the return). `readyOn_of_steps` gives the first from the fields of `RunOut.built`;
- **`CommitReadyOn.commitPre`**: the commitment's precondition at `f`, for the witness of the build whose states are on the path.

**Limits.** That a state is on the path says that there is a run from the entry through it, not that it is the first one at its place, and not that each run to `f` passed it. The states between `segments::run`'s call and `prove_execution`'s entry, and the six fills, are in
`RunOut.built`, not here.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Ood.Entry (OodStart startLoc)
open ProverAsm.Commit.X64.Keep (ImageSource)
open ProverAsm.Layout.X64.Build.S4 (FillsTo)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open ProverX64V3Clmul.DispKit (Runs namedLeg)
open ProverX64V3Clmul.Execute.SegRun.Top (HeadsOnOf PassesOn PassStep WalksOn OverOn LaunchOn)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open scoped List

@[expose] public section

/-- **The state `f` at 2658 with all that the next stage gets, and the states that this names on the path `L`**, after the states `D`: `prove_execution`'s entry `mx` with the published run, the build's
start `m1` (118) with the arguments `a`, the window `w` (1856), the build's end `e` (2656) and `f`, in this order. The other names are as in `CommitReady`. `M`: the memory that the process keeps. -/
def CommitReadyOn [CallShape] [Host] (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (H : BitVec 64 → Prop) (tb : BitVec 64) (off cd : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState) (m0 : MachineData)
    (D L : List MachineState) (f : MachineState) : Prop :=
  ∃ (P : Nat) (C : Callees (EntryTypes RunTrace Block)) (mx : MachineData) (σ1 : RtState) (M : BitVec 64 → Prop) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m1 : MachineData) (w e : MachineState),
    D ++ [⟨mx, Host.addrOf cd⟩] ++ [⟨m1, Host.addrOf (cd + 118)⟩] ++ [w] ++ [e] ++ [f] <+ L ∧
    (P = y.1.pages ∨ P = y.1.pages + 1 ∧ y.1.used = y.1.pages * ProverAsm.Model.Execute.page) ∧
    (∀ p w i, C.executeWith p w i = (.ok (withPages (serialExec program y es) P), ⟨y.2.2.toList⟩)) ∧
    AtExecutionWith (OwnBlocks σ0 (Hm m0.dmem)) C (runRepr Block) b.rt tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0 (Hm m0.dmem) σ0 m0 b.S (b.S - 1024) x program bl0 x.rho
      ⟨mx, Host.addrOf cd⟩ ∧
    ProverAsm.Contract.Prove.Handoff.Entry b.rt (execStack b + 8) σ1 tb off x (reg mx .r8) ex.memory Rp.steps hold a m1 ∧
    w.pc = Host.addrOf (cd + 1856) ∧ (∃ σw, WindowAt b.rt (execStack b + 8) σ1 σw tb off a m1 w.data) ∧
    e.pc = Host.addrOf (cd + 2656) ∧ RetainedCut b.rt (execStack b + 8) cd σ1 M tb off x (reg mx .r8) hold a m1 w.data e ∧
    ∃ σ T pool wp sc v, AtCommit b H (execStack b + 8) cd tb off x (reg mx .r8) hold a m1 w.data σ T pool wp sc v f

end

public section

section
variable [Host] {Block : Type} {b : ProverX64V3Clmul.Shim.Ctx} {H : BitVec 64 → Prop} {tb : BitVec 64} {off cd S k ks ke : Nat} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input}
  {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} {program : ProverAsm.Model.Shim.Program} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit}
  {bl0 : List HeapBlock} {σ0 : RtState} {m0 m : MachineData} {D D' L : List MachineState} {f : MachineState} {W Et Ep Stop : MachineState → Prop} {End : List MachineState → Prop}

/-- Fewer states before. -/
theorem CommitReadyOn.anti [CallShape] (h : CommitReadyOn Block b H tb off cd Hm x Rp program y es bl0 σ0 m0 D' L f) (hD : D <+ D') : CommitReadyOn Block b H tb off cd Hm x Rp program y es bl0 σ0 m0 D L f := by
  obtain ⟨P, C, mx, σ1, M, hold, a, m1, w, e, hp, h⟩ := h
  exact ⟨P, C, mx, σ1, M, hold, a, m1, w, e, ((((hD.append_right _).append_right _).append_right _).append_right _ |>.append_right _).trans hp, h⟩

theorem CommitReadyOn.mem [CallShape] (h : CommitReadyOn Block b H tb off cd Hm x Rp program y es bl0 σ0 m0 D L f) : f ∈ L := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hp, -⟩ := h
  exact hp.subset (List.mem_append_right _ (List.mem_singleton_self f))

/-- **`CommitReady`**, without the path. -/
theorem CommitReadyOn.ready [CallShape] (h : CommitReadyOn Block b H tb off cd Hm x Rp program y es bl0 σ0 m0 D L f) : CommitReady Block b H tb off cd Hm x Rp program y es bl0 σ0 m0 f := by
  obtain ⟨P, C, mx, σ1, _, hold, a, m1, w, _, -, h1, h2, h3, h4, -, -, -, -, h5⟩ := h
  exact ⟨P, C, mx, σ1, hold, a, m1, w.data, h1, h2, h3, h4, h5⟩

/-- **`CommitPre` at 2658**, with `ood_sample`'s start and the image there, for the witness that the model builds from the arguments `a`; and `a` is what the build's start `m1` on the path has. -/
theorem CommitReadyOn.commitPre_on [CallShape] (h : CommitReadyOn Block b H tb off cd Hm x Rp program y es bl0 σ0 m0 D L f) (hc : CommitLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8)) :
    f.pc = Host.addrOf (cd + 2658) ∧ ∃ (mx m1 : MachineData) (σ1 : RtState) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches)
        (v : ProverAsm.Model.Witness.Columns.StackWitness) (chunk : Nat),
      D ++ [⟨mx, Host.addrOf cd⟩] ++ [⟨m1, Host.addrOf (cd + 118)⟩] ++ [f] <+ L ∧
      ProverAsm.Contract.Prove.Handoff.Entry b.rt (execStack b + 8) σ1 tb off x (reg mx .r8) ex.memory Rp.steps hold a m1 ∧ RunRows x.prog ex.memory Rp.steps a ∧
      0 < chunk ∧ ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some v ∧
      CommitPre b.rt (execStack b + 8) σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc startLoc v.q.toList f.data ∧
      OodStart (execStack b + 8) σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc v.q.toList f.data ∧ ImageSource (execStack b + 8) σ T (tb + addrOf workerIdDtpoffLabel) sc f.data := by
  obtain ⟨_, _, mx, σ1, _, hold, a, m1, _, _, hp, -, -, -, F, -, -, -, -, σ, T, pool, wp, sc, v, h⟩ := h
  have h8 := Nat.le_add_left 8 (execStack b)
  obtain ⟨chunk, h0, hb⟩ := h.built
  refine ⟨h.pc, mx, m1, σ1, hold, a, σ, T, pool, wp, sc, v, chunk, .trans ?_ hp, F, F.rows, h0, hb, h.commitPre F h8 hc hw, h.oodStart F h8, h.imageSource F h8⟩
  exact ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).append_right _

/-- **`commitPre_on` for the C entry's program** (`shimRepr`). -/
theorem CommitReadyOn.commitPre (h : CommitReadyOn Block b H tb off cd Hm x Rp program y es bl0 σ0 m0 D L f) (hc : CommitLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8)) :
    f.pc = Host.addrOf (cd + 2658) ∧ ∃ (mx m1 : MachineData) (σ1 : RtState) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches)
        (v : ProverAsm.Model.Witness.Columns.StackWitness) (chunk : Nat),
      D ++ [⟨mx, Host.addrOf cd⟩] ++ [⟨m1, Host.addrOf (cd + 118)⟩] ++ [f] <+ L ∧
      ProverAsm.Contract.Prove.Handoff.Entry b.rt (execStack b + 8) σ1 tb off x (reg mx .r8) ex.memory Rp.steps hold a m1 ∧ RunRows x.prog ex.memory Rp.steps a ∧
      0 < chunk ∧ ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some v ∧
      CommitPre b.rt (execStack b + 8) σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc startLoc v.q.toList f.data ∧
      OodStart (execStack b + 8) σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc v.q.toList f.data ∧ ImageSource (execStack b + 8) σ T (tb + addrOf workerIdDtpoffLabel) sc f.data :=
  CommitReadyOn.commitPre_on h hc hw

/-! ## The passes, with the states before them kept -/

/-- The end of the walks, after the states before them. -/
private theorem walksOn_after {c : SegRun.Top.Ctx} {pc mk r k : Nat} {s : WalkState GPow} {Over Fin : List MachineState → MachineState → Prop}
    (h : WalksOn (namedLeg L Stop) c pc mk Over Fin r k s D) : ∃ D' q, D <+ D' ∧ (Over D' q ∨ Fin D' q) := by
  induction r generalizing k s D with
  | zero =>
    obtain ⟨q, -, h⟩ := h
    exact ⟨D, q, .refl _, h⟩
  | succ r ih =>
    obtain ⟨q, -, h | ⟨_, -, -, h⟩⟩ := h
    · exact ⟨D, q, .refl _, .inl h⟩
    · obtain ⟨D', q', h1, h2⟩ := ih h
      exact ⟨D', q', (List.sublist_append_left _ _).trans h1, h2⟩

private theorem passStep_after {ws : Bool} {Rec : SegRun.Top.Ctx → WalkState GPow → List MachineState → Prop} {c : SegRun.Top.Ctx} {s : WalkState GPow}
    (h : PassStep namedLeg ws Stop off End L Rec c s D) : ∃ D' q, D <+ D' ∧ (OverOn Stop End Rec c s D' q ∨ LaunchOn namedLeg Stop off End L Rec c s D' q) := by
  cases ws with
  | false =>
    obtain ⟨-, q, -, h⟩ := h
    exact ⟨D, q, .refl _, by simpa only [OverOn, or_assoc] using h⟩
  | true =>
    obtain ⟨v, -, -, q, -, h | ⟨_, _, -, -, -, h⟩⟩ := h
    · exact ⟨_, q, List.sublist_append_left _ _, .inl h⟩
    · obtain ⟨D', q', h1, h2⟩ := walksOn_after h
      exact ⟨D', q', ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).trans h1, h2⟩

/-- **With no stop, the passes come to their end**, after the states before them. -/
theorem passesOn_after {ws : Bool} : ∀ {k : Nat} {c : SegRun.Top.Ctx} {s : WalkState GPow} {D : List MachineState}, PassesOn namedLeg ws (fun _ ↦ False) off End L k c s D → ∃ D', D <+ D' ∧ End D'
  | 0, _, _, _, h => h.elim
  | _ + 1, _, _, D, h => by
    have one : ∀ {A : List MachineState} {q : MachineState}, A <+ A ++ [q] := List.sublist_append_left _ _
    have next : ∀ {A B : List MachineState}, D <+ A → A <+ B → (∃ D', B <+ D' ∧ End D') → ∃ D', D <+ D' ∧ End D' := fun h1 h2 ⟨D', h3, h4⟩ ↦ ⟨D', (h1.trans h2).trans h3, h4⟩
    obtain ⟨A, q, hA, h⟩ := passStep_after h
    rcases h with (h | ⟨-, -, h⟩ | ⟨_, _, -, -, -, h⟩) | ⟨_, _, _, _, -, _, -, h⟩
    · exact h.elim
    · exact ⟨_, hA.trans one, h⟩
    · exact next hA one (passesOn_after h)
    rcases h with h | ⟨_, -, -, _, -, h⟩
    · exact h.elim
    rcases h with h | ⟨-, -, -, h⟩ | ⟨-, _, -, h⟩
    · exact h.elim
    · exact ⟨_, hA.trans (one.trans (one.trans one)), h⟩
    rcases h with h | ⟨_, -, -, -, h⟩
    · exact h.elim
    · exact next hA (one.trans (one.trans (one.trans one))) (passesOn_after h)

omit [Host] in
/-- With no stop, the fills come to their end, after the states before them. -/
theorem fillsTo_after {Call : Nat → MachineState → Prop} {Done : Nat → MachineState → MachineState → Prop} : ∀ {n t : Nat} {C : List MachineState}, FillsTo L Call Done (fun _ ↦ False) End n t C →
    ∃ C', C <+ C' ∧ End C'
  | 0, _, _, h => ⟨_, .refl _, h⟩
  | _ + 1, _, _, ⟨_, _, h⟩ => by
    obtain ⟨-, _, -, h⟩ := h.resolve_left id
    obtain ⟨C', h1, h2⟩ := fillsTo_after (h.resolve_left id).2
    exact ⟨C', ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).trans h1, h2⟩

/-! ## The steps of `prove_run` -/

/-- **The steps from `prove_execution`'s entry with no error end at 2658**, with their states on the path. -/
theorem EntryWhole.readyOn [CallShape] (h : EntryWhole Ep False H Block PagesOf b tb off cd Hm x Rp program y es bl0 σ0 m0 L D) (hv : ProverAsm.Statement.ValidInput x) (made : ProverX64V3Clmul.Shim.StartProgram x program)
    (hser : SerialRun x program m1 y es) : ∃ f, CommitReadyOn Block b H tb off cd Hm x Rp program y es bl0 σ0 m0 D L f := by
  obtain ⟨⟨mx, _⟩, -, rfl, C, P, hP, hC, e1, σ1, _, _, _, _, _, _, h⟩ := h
  rcases h with ⟨_, -, h | ⟨-, _, -, h⟩⟩ | ⟨d, m2, σ, M, a, -, -, hE, w, j, -, h1, h2, -, -, h⟩
  · exact h.1.elim
  · exact h.1.elim
  obtain ⟨A, hA, e, f, hf, h3, h4, -, -, h5⟩ : ∃ A, _ <+ A ∧ EndWhole b H (execStack b + 8) cd σ M tb off x (reg mx .r8) _ a m2 w L A :=
    h.elim fillsTo_after fun ⟨_, _, _, _, h⟩ ↦ fillsTo_after h
  have one : ∀ {A : List MachineState} {q : MachineState}, A <+ A ++ [q] := List.sublist_append_left _ _
  refine ⟨f, P, C, mx, σ, M, _, a, m2, w, e, (List.Sublist.append_right (List.Sublist.append_right (.trans ?_ hA) _) _).trans hf, hser.pages_cases hv made hP.1 hP.2, hC, e1, hE, h1, h2, h3, h4, h5⟩
  exact ((one.append_right _).append_right _).trans one

theorem ReturnedWhole.readyOn [CallShape] (h : ReturnedWhole Ep False H Block PagesOf b tb off cd S k ke Hm x Rp program y es bl0 σ0 m0 m L D) (hv : ProverAsm.Statement.ValidInput x)
    (made : ProverX64V3Clmul.Shim.StartProgram x program) (hser : SerialRun x program m1 y es) : ∃ f, CommitReadyOn Block b H tb off cd Hm x Rp program y es bl0 σ0 m0 D L f := by
  have one : ∀ {A : List MachineState} {q : MachineState}, A <+ A ++ [q] := List.sublist_append_left _ _
  obtain ⟨_, -, -, -, -, ⟨-, h⟩ | ⟨-, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, h⟩⟩ := h
  · exact (h.readyOn hv made hser).imp fun _ h ↦ h.anti one
  · exact (h.readyOn hv made hser).imp fun _ h ↦ h.anti (one.trans (one.trans (one.trans (one.trans one))))

/-- **The steps of `RunOut.built` end at 2658**, with the states of `CommitReady` on the path, after the states `D` up to the call of `segments::run`. It takes the fields of that case. -/
theorem readyOn_of_steps [CallShape] {c : SegRun.Top.Ctx} (steps : HeadsOnOf namedLeg true (fun _ ↦ False) off (ReturnedWhole Ep False H Block PagesOf b tb off cd S k ke Hm x Rp program y es bl0 σ0 m0 m L) L c D)
    (hv : ProverAsm.Statement.ValidInput x) (made : ProverX64V3Clmul.Shim.StartProgram x program) (hser : SerialRun x program m1 y es) :
    ∃ f, CommitReadyOn Block b H tb off cd Hm x Rp program y es bl0 σ0 m0 D L f := by
  obtain ⟨_, -, -, _, h⟩ := steps
  obtain ⟨_, h1, h⟩ := passesOn_after h
  exact (h.readyOn hv made hser).imp fun _ h ↦ h.anti ((List.sublist_append_left _ _).trans h1)

/-- **The end of `prove_run`, with its states on the path**: `f` at 2658 (`CommitReadyOn`), after Prove's entry, `start`'s return `r`, `cpu::prove`'s call at `m0`, the first call of `execute_once` at `m` and
its call `c` of `segments::run`; or a state of the path is at Prove's return address, or at a stop. -/
theorem RunOut.readyOn [CallShape] {Lc : LayoutEnds} {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {C₀ : Callees (EntryTypes RunTrace Block)} {M : BitVec 64 → Prop} {t : Option Hints.GPowHdr} (h : RunOut md W Et Ep Lc C₀ b tb off cd S k ks ke M t x Rp L)
    (hv : ProverAsm.Statement.ValidInput x) :
    (∃ (r : MachineState) (program : ProverAsm.Model.Shim.Program) (m1 : ProverAsm.Model.Execute.Mem GPow) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState) (m0 m : MachineData)
        (c : SegRun.Top.Ctx) (f : MachineState),
      StartReturned callRepr b tb x r ∧ AtProve b tb (tb + addrOf workerIdDtpoffLabel) off (callMem tb M t) x σ0 program bl0 m0 ∧ ProverX64V3Clmul.Shim.StartProgram x program ∧
      SerialRun x program m1 y es ∧ ¬ StackTooLarge Block program y es ∧ RunCall b.rt tb off S ks x program m c ∧
      CommitReadyOn Block b (sharedMem tb M t) tb off cd (callMem tb M t) x Rp program y es bl0 σ0 m0
        ([⟨b.m0, Host.addrOf b.k⟩] ++ [r] ++ [⟨m0, Kraken.label! cpuProveLabel⟩] ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [⟨c.m0, Host.addrOf c.k⟩]) L f) ∨
    ∃ q ∈ L, q.pc = retOf b.m0 ∨ RunStop md Et Ep Lc (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q := by
  cases h with
  | refused path _ back => exact .inr ⟨_, path.subset (by simp), .inl back.ret.1⟩
  | late path _ _ _ _ back => exact .inr ⟨_, path.subset (by simp), .inl back.ret.1⟩
  | stopped mem stop => exact .inr ⟨_, mem, .inr stop⟩
  | built _ started at_ made serial fits call steps =>
    obtain ⟨f, h⟩ := readyOn_of_steps steps hv made serial
    exact .inl ⟨_, _, _, _, _, _, _, _, _, _, f, started, at_, made, serial, fits, call, h⟩

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.CommitReadyOn.commitPre
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.readyOn_of_steps
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.RunOut.readyOn
