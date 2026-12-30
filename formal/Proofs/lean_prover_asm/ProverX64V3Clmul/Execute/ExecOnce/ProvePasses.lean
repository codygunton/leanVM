module

public import ProverX64V3Clmul.Execute.ExecOnce.ProveSteps
public import ProverX64V3Clmul.Execute.SegRun.Top.PassesOnPath
import ProverX64V3Clmul.Execute.ExecOnce.PublishThroughSecond
import ProverX64V3Clmul.Execute.ExecOnce.SecondThrough
import ProverX64V3Clmul.Execute.ExecOnce.OncePasses
import ProverX64V3Clmul.Execute.ExecOnce.SeedStops
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverX64V3Clmul.Shim.Drop.Prog.Spec
import ProverAsm.Heavy

/-!
# One run of Prove on one path, with every pass of `segments::run` (x86-64)

`prove_steps` names the first dispatch of `segments::run` only. **`prove_passes`** has every pass of its loop, in the order of the model's passes, between the call of `segments::run` at the seed and
the return of the first call of `execute_once` (`CallsOn`, `HeadsOn`): each head of the loop; from it the pass's calls of `walk::<Mem>` in their order (to the first mark, then to iterations 1 to
5); then the launch, the join and `finish`'s entry of the pass's dispatch, or the next head with no dispatch; and the epilogue after the last pass, or after a dispatch whose segments or merge fail.
The number of passes is finite, by the steps of the run. All that comes before and after is as in `prove_steps`.

**`prove_passes_stops`** has in `l` every state of the run, and says that no leg of the chain passes one of its own stops: a stop that is named is the first of its leg (`firstLeg`).

**Not said.** That no earlier state was at the pc of a named one; the returns of a pass's walks; the fills' contracts are at the runtime that owns the hole's unmapped bytes (`BuildInCuts`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts fieldOf)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState planNew)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Statement.TranscriptTier (Region)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (LegRead namedLeg firstLeg leg_first Runs OnPath Steps Can SetupStops SetupStopIn setupStops_abort)
open ProverX64V3Clmul.Execute.SegRun.Top (HeadsOnOf HeadsOnOf.first)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop joinStop_ok allocAbort_ok)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverX64V3Clmul.Execute.WalkMem (rowsHeld)
open scoped List

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)

@[expose] public section

/-- **From `cpu::prove`'s call at `m0`, the last of `D`, on the path `L`**, in this order: the first call of `execute_once` at `m`, the call `c` of `segments::run` at the seed,
all passes of its loop up to its epilogue (`HeadsOn`), and `ReturnedOn`. -/
def CallsOnOf [Host] (F : LegRead) (ws : Bool) (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd S k ks ke : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState)
    (m0 : MachineData) (L D : List MachineState) : Prop :=
  ∃ (m : MachineData) (bl : List HeapBlock), D ++ [⟨m, Kraken.label! executeOnceLabel⟩] <+ L ∧ OwnOnce b tb off (S + segRunFrame + frameSize) Hm x program bl0 σ0 m0 bl true m ∧
    SeedOn b tb off S k ks ke x program σ0 true m L (D ++ [⟨m, Kraken.label! executeOnceLabel⟩]) ∧ ReturnOn Block b tb off S Hm program y es σ0 m0 true m L (D ++ [⟨m, Kraken.label! executeOnceLabel⟩]) ∧
    ∃ q, F L (WayStop b tb off) (D ++ [⟨m, Kraken.label! executeOnceLabel⟩]) q ∧ (WayStop b tb off q ∨ ∃ c, RunCall b.rt tb off S ks x program m c ∧ q = ⟨c.m0, Host.addrOf c.k⟩ ∧
      HeadsOnOf F ws (WayStop b tb off) off (fun D ↦ ReturnedOnOf F Block b tb off cd S k ke Hm x Rp program y es bl0 σ0 m0 m L D) L c (D ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [q]))

/-- **`CallsOnOf` where each state is only named on the path**, and of the walks of a pass only the first. -/
def CallsOn [Host] (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd S k ks ke : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState)
    (m0 : MachineData) (L D : List MachineState) : Prop :=
  CallsOnOf namedLeg false Block b tb off cd S k ks ke Hm x Rp program y es bl0 σ0 m0 L D

/-- **From Prove's entry `b`, the last of `D`, on the path `L`**, for the statement's execution `ex` on the input and its replay `Rp`: `start`'s return, or one of its stops `Sp`; then `cpu::prove`'s
call at `m0` on the `program` that `start` made, or Prove's return with an error of the input (`ReturnK`). There: what the call has (`AtProve`, `PublishStart`), the executor's
image (`ExecLoaded`), `TABLES` built, the caller's blocks (`EntryBlocks`), and the program's serial run `y`, `es`. From it, for this one program and this one run, `CallsOn`. -/
def ProvePassesOf [Host] (F : LegRead) (ws : Bool) {Block : Type} (Sp : MachineState → Prop) (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off cd S k ks ke : Nat)
    (H : BitVec 64 → Prop) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (L D : List MachineState) : Prop :=
  ∃ r, F L Sp D r ∧ (Sp r ∨ StartReturned shimRepr b tb x r ∧
    ∃ q, D ++ [r] ++ [q] <+ L ∧ (ReturnK C₀ b tb x q ∨ ∃ (m0 : MachineData) (σ0 : RtState) (program : ProverAsm.Model.Shim.Program) (bl0 : List HeapBlock)
        (m1 : ProverAsm.Model.Execute.Mem GPow) (y : WalkState GPow) (es : List Emit),
      q = ⟨m0, Kraken.label! cpuProveLabel⟩ ∧ AtProve b tb cell off Hm x σ0 program bl0 m0 ∧ PublishStart b.rt tb off b.S x program bl0 x.rho σ0 (Hm m0.dmem) m0 ∧
      ExecLoaded (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (Hm m0.dmem) p) σ0 m0 tb off ∧ TablesBuilt m0.dmem ∧
      EntryBlocks b H (Hm m0.dmem) σ0 m0 ∧ SerialRun x program m1 y es ∧
      CallsOnOf F ws Block b tb off cd S k ks ke Hm x Rp program y es bl0 σ0 m0 L (D ++ [r] ++ [q])))

/-- **`ProvePassesOf` where each state is only named on the path**, and of the walks of a pass only the first. -/
def ProvePasses [Host] {Block : Type} (Sp : MachineState → Prop) (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off cd S k ks ke : Nat)
    (H : BitVec 64 → Prop) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (L D : List MachineState) : Prop :=
  ProvePassesOf namedLeg false Sp C₀ b tb cell off cd S k ks ke H Hm x Rp L D

end

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

theorem CallsOnOf.first {ws : Bool} {Hm : DataMem → BitVec 64 → Prop} {Rp : ReplayFacts x.prog x.input ex} {program : ProverAsm.Model.Shim.Program} {y : WalkState GPow} {es : List Emit} {bl0 : List HeapBlock}
    {σ0 : RtState} {m0 : MachineData} {L D : List MachineState} (h : CallsOnOf namedLeg ws Block b tb off cd S k ks ke Hm x Rp program y es bl0 σ0 m0 L D) :
    CallsOnOf firstLeg ws Block b tb off cd S k ks ke Hm x Rp program y es bl0 σ0 m0 L D := by
  obtain ⟨m, bl, a1, a2, a3, a4, h⟩ := h
  exact ⟨m, bl, a1, a2, a3, a4, leg_first h fun _ ⟨c, h1, h2, h⟩ ↦ ⟨c, h1, h2, HeadsOnOf.first (fun _ ↦ ReturnedOn.first) h⟩⟩

/-- **The chain of `ProvePassesOf`, each leg up to its first stop** (`firstLeg`): where a stop may stand in the place of the next state, no state of the leg before the one that is named is in the set of
these stops. So a stop that is named is the first of its leg, and a leg that goes on met none. `SeedOn`, `ReturnOn` and `BuildOn`, which stand beside the chain, stay as they are. -/
theorem ProvePassesOf.first {ws : Bool} {Sp : MachineState → Prop} {H : BitVec 64 → Prop} {Hm : DataMem → BitVec 64 → Prop} {Rp : ReplayFacts x.prog x.input ex} {L D : List MachineState}
    (h : ProvePassesOf namedLeg ws Sp C₀ b tb cell off cd S k ks ke H Hm x Rp L D) : ProvePassesOf firstLeg ws Sp C₀ b tb cell off cd S k ks ke H Hm x Rp L D :=
  leg_first h fun _ ⟨h1, q, hq, h⟩ ↦ ⟨h1, q, hq, h.imp_right fun ⟨m0, σ0, program, bl0, m1, y, es, a1, a2, a3, a4, a5, a6, a7, h⟩ ↦
    ⟨m0, σ0, program, bl0, m1, y, es, a1, a2, a3, a4, a5, a6, a7, CallsOnOf.first h⟩⟩

/-- **`prove_steps_of`, with every pass of `segments::run`** (`CallsOn`), as a fact of each path from Prove's entry. `ws`: with all calls of `walk::<Mem>` of each pass. The premises are those of `prove_steps_of`. -/
theorem prove_passes_can {ws : Bool} {Sp : MachineState → Prop}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that this run makes, with its stops `Sp`. `StartSpecAlloc` gives it for a failed allocation (`AllocAbort`).
    (hstart : StartEnds Sp shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Can ⟨b.m0, Host.addrOf b.k⟩ [] ⟨b.m0, Host.addrOf b.k⟩ (fun L ↦ ProvePassesOf namedLeg ws Sp C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp L [⟨b.m0, Host.addrOf b.k⟩]) := by
  have K := runCode hl hm hcd
  obtain ⟨_, hcp⟩ := K.cpuProve
  obtain ⟨_, hcw⟩ := K.executeWith
  obtain ⟨c1, c2', c3⟩ := execCode_of_listPlaced hl
  obtain ⟨-, -, ⟨_, hkm⟩, hvar, hget⟩ := execFns_of_listPlaced hl hm
  have b1 := B.build
  have b2 := B.once
  have hlib := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S - 1024 by omega)
  have hlib' := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S by omega)
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  obtain ⟨kd, hkd⟩ := isa_placed hl 31 rfl
  obtain ⟨kh, hkh⟩ := isa_placed hl 19 rfl
  have hdrop := fun PR ↦ ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) PR hkd hkh B.df hlib0.2.2.2.2.2.2.2.2.1 (by omega)
  obtain rfl := I.cellEq
  refine .next (entry_started I.hyp I.image hp hstart L.path I.hole I.ready.random I.live fun q hq hx ↦
    I.apart q (.inl (.inl (.inl (I.ready.tablesMem q hq)))) (.inr (.inl hx))) fun r hr _ _ ↦ ?_
  rcases hr with hr | hr
  swap
  · exact .pure fun _ hL ↦ ⟨r, hL, .inl hr⟩
  replace hr : StartReturned shimRepr b tb x r := hr
  -- `start` returns the witness in blocks that `owned` names
  refine .next (started_to_cpu_prove (C := C₀) (G := fun PR l ↦ ∃ Lw : List HeapBlock, PR = owned Lw ∧ ∀ c ∈ Lw, c ∈ l) I.hyp (ObjectsAt.extra hxo) I.image I.hole I.ready I.safe I.mapped rfl
    I.inputHole I.apart hp I.keys I.inputMapped (fun _ _ _ _ h ha ↦ by
      obtain ⟨Lw, h1, h2⟩ := startPost_owned h ha
      exact ⟨owned Lw, hdrop _, ⟨Lw, rfl, h1⟩, h2⟩) I.live hlib'.2.2.2.2.2.2.2.2.1 hr) fun q hq r0 r1 ↦ ?_
  rcases hq with ⟨hpc, _, σ0, program, bl0, ⟨Lw, rfl, hLw⟩, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ | hq
  swap
  · exact .pure fun _ hL ↦ ⟨r, (List.sublist_append_left _ _).trans hL, .inr ⟨hr, q, hL, .inl hq⟩⟩
  obtain ⟨m0, pc⟩ := q
  obtain rfl : pc = Kraken.label! cpuProveLabel := hpc
  have a2' := cpuPre_owned a2
  have a3' : SharedCall shimRepr tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0 (callMem tb M t m0.dmem) b.S σ0 program bl0 m0 := { a3 with inputs := inputsOff_owned a3.inputs }
  have hs : PublishStart b.rt tb off b.S x program bl0 x.rho σ0 (callMem tb M t m0.dmem) m0 := publish_start a2' a3' a7 hρ L.path
  have hld := ExecLoaded.at_call_of hxo I.ready.table hMx a8 a3 hlk c3
  have hA : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off (callMem tb M t) x σ0 program bl0 m0 := ⟨a1, a2', a3', callerPlaces_of I.hyp.toEntryBase a6 a5⟩
  obtain ⟨m1, y, es, hser, -⟩ := serialRun_of_execute hv a1 hex
  have hr0 := r0.trans r1
  have once := once_tied (Block := Block) hpl hks hkm c1 c2' c3 hs hld a1 hv hser B.contracts B.df (envLookup_once hvar hget hge hs B.contracts h1 h3) h1 h2 h3 ⟨b.m0, Host.addrOf b.k⟩
  -- the stops of `execute_once`'s way, in the run from Prove's entry
  let G (st : MachineState) : Prop := WayStop b tb off st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st
  have gone : ∀ {st : MachineState}, G st → Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st → WayStop b tb off st := fun h hr ↦ h.resolve_right fun hn ↦ hn hr
  -- the return of the first call, and after it `prove_execution`'s entry
  have hso := publish_through_second hcp hcw hs a3' a4.2 (e := serialExec (Block := Block) program y es) (ks := ⟨y.2.2.toList⟩) (So := S + segRunFrame + frameSize) hlib.1 (by omega) (by omega)
  refine Can.mono (P := fun L ↦ CallsOnOf namedLeg ws Block b tb off cd S k ks ke (callMem tb M t) x Rp program y es bl0 σ0 m0 L ([(⟨b.m0, Host.addrOf b.k⟩ : MachineState)] ++ [r] ++ [(⟨m0, Kraken.label! cpuProveLabel⟩ : MachineState)])) ?_
    fun _ hL h ↦ ⟨r, (List.sublist_append_left _ _).trans hL, .inr ⟨hr, _, hL, .inr ⟨m0, σ0, program, bl0, m1, y, es, rfl, hA, hs, hld, a4.2, a9, hser, h⟩⟩⟩
  refine .next hso fun st' ⟨w, hw, hc, _, hgo⟩ _ r2 ↦ ?_
  obtain ⟨m, pc⟩ := st'
  obtain rfl : pc = Kraken.label! executeOnceLabel := hc.pc
  obtain ⟨p1, p2⟩ := (hc.own hw hρ a2 ⟨tabled_start hs.shared.1, hs.shared.2⟩ a3.inputs a3.hole (fun q hq ↦ a3.live q (.inl hq)) (fun _ ↦ .inl) (fun _ ↦ .inr)
    (V := publishVocab tb off σ0 m0 m0.dmem) (Z := callMine b.S m0) (Sc := b.S - 1024) (So := S + segRunFrame + frameSize) (by omega) (by omega)).own hLw
  have A : OwnOnce b tb off (S + segRunFrame + frameSize) (callMem tb M t) x program bl0 σ0 m0 bl0 true m := ⟨a1, a3', hr0, hs, hld, a4.2, p1, p2, r2⟩
  refine ((seed_onPath hl hm hpl hks hke L B hge h1 h2 h3 I hv hser A).and ((Can.next (once σ0 (callMem tb M t m0.dmem) program bl0 true m
    { p1 with prog := ProverAsm.Model.End.programAt_only.2 ⟨p1.prog, rfl⟩, inputs := p1.inputs })
    (P := fun L ↦ ReturnOn Block b tb off S (callMem tb M t) program y es σ0 m0 true m L
      ([] ++ [⟨b.m0, Host.addrOf b.k⟩] ++ [r] ++ [⟨m0, Kraken.label! cpuProveLabel⟩] ++ [⟨m, Kraken.label! executeOnceLabel⟩])) fun e he k0 k1 ↦ .pure fun _ hL ↦ ⟨e, hL, ?_⟩).and ?_)).mono
      fun _ hL ⟨j1, j2, j3⟩ ↦ ⟨m, bl0, hL, A, j1, j2, j3⟩
  · rcases he with he | he
    · exact .inr he
    · exact .inl (he.resolve_right fun hn ↦ hn (k0.trans k1))
  -- from `prove_execution`'s entry
  have enter : ∀ {C : List MachineState} {a : MachineState}, Eventually (step1 Host.exe) (fun st ↦ ∃ (C : Callees (EntryTypes RunTrace Block)) (P : Nat), (serialExec (Block := Block) program y es).mem.pages ≤ P ∧
        (∀ p w i, C.executeWith p w i = (.ok (withPages (serialExec program y es) P), ⟨y.2.2.toList⟩)) ∧ AtExecutionWith (OwnBlocks σ0 (callMem tb M t m0.dmem)) C (runRepr Block) b.rt tb
          (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0 (callMem tb M t m0.dmem) σ0 m0 b.S (b.S - 1024) x program bl0 x.rho st ∧ TablesBuilt st.data.dmem) a →
      Can ⟨b.m0, Host.addrOf b.k⟩ C a (fun L ↦ EntryOn Block b tb off cd (callMem tb M t) x Rp program y es bl0 σ0 m0 L (C ++ [a])) := fun h ↦ by
    refine .next h fun e ⟨C, P, hP, hC, e1, e2⟩ _ _ ↦ ?_
    obtain ⟨mx, pc⟩ := e
    obtain rfl : pc = Host.addrOf cd := e1.1.trans (hcd.label (j := 0) rfl)
    obtain ⟨σ1, _, _, ebl, kbl, cold, T, pool, wp, sc, hran, hrun⟩ := execution_inCuts (b0 := ⟨b.m0, Host.addrOf b.k⟩)
      K L E B hv (runsProg_of_serial hv a1 hser hex Rp hparts hP (hC _ _ _)) hA e1 e2
    obtain ⟨he, rfl⟩ := Prod.mk.inj ((hC _ _ _).symm.trans hran)
    obtain rfl := Except.ok.inj he
    exact hrun.mono fun _ hL h ↦ ⟨_, hL, mx, P, C, rfl, hP, hC, e1, e2, σ1, ebl, kbl, cold, T, pool, wp, sc, h⟩
  -- the stops of a call of `execute_once`
  have hset : SetupStops G (b.rt.withBudget b.rt.budget) tb off := setupStops_abort (fun _ h _ ↦ .inl (.inl h.1)) fun _ h ↦ .inr h
  have key := envLookup_once hvar hget hge hs B.contracts h1 h3
  -- from a state after which each run comes to the return
  have back : ∀ {C : List MachineState} {a : MachineState}, Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
        ExecuteOncePost (publishVocab tb off σ0 m0 m0.dmem) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedRepr Block) b.rt (S + segRunFrame + frameSize) σ0 (callMem tb M t m0.dmem) program true
          m st'.data) ∨ G st') a →
      Can ⟨b.m0, Host.addrOf b.k⟩ C a (fun L ↦ ReturnedOn Block b tb off cd S k ke (callMem tb M t) x Rp program y es bl0 σ0 m0 m L (C ++ [a])) := fun h ↦ by
    refine .next h fun r he k0 k1 ↦ ?_
    rcases he with he | he
    swap
    · exact .pure fun _ hL ↦ ⟨r, hL, .inl (gone he (k0.trans k1))⟩
    obtain ⟨σ1, H1, hleft⟩ := id he.2.2
    by_cases hnone : fieldOf r.data.dmem (reg m .rdi) 0 = 2 ^ 64 - 1
    swap
    · refine (enter ((hgo r he.1 he.2.1 σ1 H1 hleft).mono fun st h ↦ ?_)).mono fun _ hL h ↦ ⟨r, hL, .inr ⟨he, .inl ⟨hnone, h⟩⟩⟩
      exact h.elim (fun h ↦ h.2) fun h ↦ absurd h.1 hnone
    -- the second call
    refine Can.mono ?_ fun _ hL h ↦ ⟨r, hL, .inr ⟨he, .inr ⟨hnone, h⟩⟩⟩
    refine .next (hgo r he.1 he.2.1 σ1 H1 hleft) fun c2 hc2 _ _ ↦ ?_
    obtain ⟨-, g1, g2, g3⟩ := hc2.resolve_left fun h ↦ h.1 hnone
    obtain ⟨m2, pc⟩ := c2
    obtain rfl : pc = Kraken.label! executeOnceLabel := g1
    replace g2 : ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (callMem tb M t m0.dmem) p) σ0 m0 shimRepr b.rt (S + segRunFrame + frameSize) σ1 H1 x program bl0
      false m2 := { g2 with prog := (ProverAsm.Model.End.programAt_only.1 g2.prog).1, inputs := g2.inputs }
    refine Can.mono ?_ fun _ hL h ↦ ⟨m2, σ1, H1, hL, hleft, g2, h⟩
    refine .next (second_through (Block := Block) (Stp := G) (Cs := AllocAbort) (S := S) (Sc := Sc) (rt := b.rt) (Sl := b.rt.budget) hpl c1 c2' hs hld a1 hv hser B.contracts B.df
      key h1 h2 h3 (fun _ h ↦ .inl (.inl (.inl h.1))) (fun _ h ↦ h) allocAbort_ok hset g2) fun w hw k0 k1 ↦ ?_
    rcases hw with hw | ⟨-, w1, w2, KW, σw, bl', tw, w3, w4, w5⟩
    · exact .pure fun _ hL ↦ ⟨w, hL, .inl (gone hw (k0.trans k1))⟩
    replace w1 : w.pc = Host.addrOf ke := w1.trans (hke.label (j := 0) ExecuteMem.entry_at)
    refine Can.mono ?_ fun _ hL h ↦ ⟨w, hL, .inr ⟨⟨w1, w2⟩, KW, σw, bl', tw, w3, w4, h⟩⟩
    refine .next w4.returns fun e he _ _ ↦ ?_
    rcases he with he | he
    · exact .pure fun _ hL ↦ ⟨e, hL, .inl he⟩
    refine Can.mono ?_ fun _ hL h ↦ ⟨e, hL, .inr ⟨he, h⟩⟩
    refine .next (w5 e he.1 he.2.1 he.2.2) fun r2 hr2 _ _ ↦ ?_
    exact (enter (g3 r2 hr2.1 hr2.2.1 hr2.2.2)).mono fun _ hL h ↦ ⟨r2, hL, hr2, h⟩
  have way := once_passes (ws := ws) (Block := Block) (Stp := G) (Sp := WayStop b tb off) (b0 := ⟨b.m0, Host.addrOf b.k⟩) (Cs := AllocAbort) (ks := ks) (S := S) (Sc := Sc) (rt := b.rt) (Sl := b.rt.budget) hpl hkm c1 c2' c3 hks hs hld a1 hv hser B.contracts B.df
    key h1 h2 h3 (fun _ h ↦ .inl (.inl (.inl h.1))) (fun _ h ↦ h) allocAbort_ok hset (fun _ h hr ↦ gone h hr) (fun _ h ↦ .inl (.inl h)) p1
  refine .next way fun q hq k0 k1 ↦ ?_
  rcases hq with hq | ⟨c, hcall, hqe, hthr⟩
  · exact .pure fun _ hL ↦ ⟨q, hL, .inl (gone hq (k0.trans k1))⟩
  replace hcall : RunCall b.rt tb off S ks x program m c := hcall
  refine Can.mono ?_ fun _ hL h ↦ ⟨q, hL, .inr ⟨c, hcall, hqe, h⟩⟩
  exact hthr (fun L D ↦ ReturnedOn Block b tb off cd S k ke (callMem tb M t) x Rp program y es bl0 σ0 m0 m L D) _ fun _ _ h ↦ back h

/-- **`prove_steps_of`, with every pass of `segments::run`** (`CallsOn`). The premises are those of `prove_steps_of`. -/
theorem prove_passes_of {Sp : MachineState → Prop}
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    (hstart : StartEnds Sp shimRepr b tb x R)
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ProvePasses Sp C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) [⟨b.m0, Host.addrOf b.k⟩]) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_passes_can hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts).path

/-- **`prove_passes_of` with all states of the run, each leg up to its first stop.** `l` has every state of the run up to `st` (`Steps`). Where a stop may stand in the place of the next
state, the run met none of these stops between the chain so far and the state that is named (`firstLeg`). Each pass has all its calls of `walk::<Mem>` in their order, before its launch. -/
theorem prove_passes_stops {Sp : MachineState → Prop}
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    (hstart : StartEnds Sp shimRepr b tb x R)
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ProvePassesOf firstLeg true Sp C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) [⟨b.m0, Host.addrOf b.k⟩]) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_passes_can hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts).steps.mono fun _ ⟨l, h1, h2⟩ ↦ ⟨l, h1, ProvePassesOf.first h2⟩

/-- **One run of Prove, pass by pass.** `prove_passes_of` with `start`'s contract in the form that is proved, whose only stop is a failed allocation (`StartSpecAlloc`). -/
theorem prove_passes
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ProvePasses AllocAbort C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) [⟨b.m0, Host.addrOf b.k⟩]) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_passes_of hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ (fun m _ hm ↦ (hstart _ _ _ _ _ m hm).mono fun _ h ↦ h.imp_right fun h ↦ h.resolve_right id) hex Rp hparts

/-- **The same at the first call of a process**, which has no pool. The premises are those of `prove_inOrder_first`. -/
theorem prove_passes_first
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    (L : BuildRunLink) (hg : NoWrap (addrOf ProverAsm.Statement.Build.X64.gPowInitVtableLabel) 40) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink)
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hI : LoadedImage entryImage b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (hP : ProcessStart b.σ₀ tb off b.m0.dmem)
    (I : ProveInput b x R) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ProvePasses AllocAbort C₀ b tb (tb + addrOf workerIdDtpoffLabel) off cd S k ks ke (sharedMem tb (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none)
        (callMem tb (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l)
        [⟨b.m0, Host.addrOf b.k⟩]) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_passes hl hm hp hcd hpl hks hke L E hlk (execOnlyAt_first hI) B hge h1 h2 h3
    (EntryImage.legalCall_first hp hg (hI.mono proveAll_sub_entry) hP I) ((execOnlyAt_first hI).first_off proveImage_statics hI.loader.scratch) hv hρ hstart hex Rp hparts

end

#guard_axioms prove_passes_of
#guard_axioms prove_passes_stops
#guard_axioms prove_passes
#guard_axioms prove_passes_first

end ProverX64V3Clmul.Execute.ExecOnce
