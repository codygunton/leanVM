module

public import ProverX64V3Clmul.Execute.ExecOnce.ProvePasses
public import ProverX64V3Clmul.Execute.SegRun.Top.SegPasses
import ProverX64V3Clmul.Execute.SegRun.Top.SegRunOnce
import ProverAsm.Heavy

/-!
# The bound on the links at each pass of the run (x86-64)

`FinishFrame` asks `LinksBy s`: the lists of linked cells at the pass's state `s` are bounded by its steps. The loop of `segments::run` keeps this bound itself:

- `PassHead.loopBy`: in the model's run, each pass has the loop's bounds (`LoopBy`) if the first has them;
- `PassesOn.linked`: the same for the passes on a path of the machine. `LinkedOn` is `PassesOn` with `LinksBy s` at each pass, for each
  reading of the legs and with the later walks of a pass or without;
- **`prove_links`**: in a legal call of Prove, each pass of the call of `segments::run` has `LinksBy s`. The run can stop, or Prove can return, before that call; it can also stop in a pass.
  `prove_links_or` is the same with any further ends `E'` that the premise allows as stops of `start`; `prove_links` is the case with none.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute (WalkState Plan)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (LinksBy)
open ProverX64V3Clmul.DispKit (LegRead)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial
open scoped List

@[expose] public section

/-- **`PassesOn` with `LinksBy s` at each pass**, the first and each later one. -/
def LinkedOn [Host] (F : LegRead) (ws : Bool) (Stop : MachineState → Prop) (off : Nat) (End : List MachineState → Prop) (L : List MachineState) :
    Nat → Ctx → WalkState GPow → List MachineState → Prop
  | 0 => fun _ _ _ ↦ False
  | k + 1 => fun c s D ↦ LinksBy s ∧ PassStep F ws Stop off End L (LinkedOn F ws Stop off End L k) c s D

end

public section

/-- **Each pass of the model's run has the loop's bounds**, if the first has them. -/
theorem PassHead.loopBy {plan : Plan} {threads n : Nat} {x0 s : WalkState GPow} (h : PassHead plan threads x0 n s) (h0 : LoopBy x0) : LoopBy s := by
  induction h with
  | first => exact h0
  | next _ hw hb ih => exact ih.pass hw hb

section
variable [Host] {F : LegRead} {ws : Bool} {Stop : MachineState → Prop} {off : Nat} {End End' : List MachineState → Prop} {L : List MachineState}

/-- One pass from a state with the loop's bounds, with another reading `Rec'` of what follows it: the next state has the bounds too. -/
private theorem PassStep.next {Rec Rec' : Ctx → WalkState GPow → List MachineState → Prop} (hE : ∀ D, End D → End' D) (hR : ∀ c w D, LoopBy w → Rec c w D → Rec' c w D) {c : Ctx} {s : WalkState GPow}
    {D : List MachineState} (hs : LoopBy s) (h : PassStep F ws Stop off End L Rec c s D) : PassStep F ws Stop off End' L Rec' c s D := by
  have over : ∀ D q, OverOn Stop End Rec c s D q → OverOn Stop End' Rec' c s D q := fun D q h ↦
    h.imp_right (.imp (fun ⟨a1, a2, a3⟩ ↦ ⟨a1, a2, hE _ a3⟩) fun ⟨y, w, a1, a2, a3, a4⟩ ↦ ⟨y, w, a1, a2, a3, hR _ _ _ (hs.pass (threads := c.threads) a1 ⟨_, a2, rfl⟩) a4⟩)
  have launch : ∀ D q, LaunchOn F Stop off End L Rec c s D q → LaunchOn F Stop off End' L Rec' c s D q := by
    rintro D q ⟨t, yp, p, n, a1, j, hj, h⟩
    refine ⟨t, yp, p, n, a1, j, hj, h.imp_right ?_⟩
    rintro ⟨c', a2, a3, f, hf, h⟩
    refine ⟨c', a2, a3, f, hf, h.imp_right (.imp (fun ⟨b1, b2, b3, b4⟩ ↦ ⟨b1, b2, b3, hE _ b4⟩) ?_)⟩
    rintro ⟨b1, h, hh, b2⟩
    exact ⟨b1, h, hh, b2.imp_right fun ⟨w, d1, d2, d3, d4⟩ ↦ ⟨w, d1, d2, d3, hR _ _ _ (hs.pass d1 d2) d4⟩⟩
  cases ws with
  | false =>
    obtain ⟨h0, q, hq, h⟩ := h
    refine ⟨h0, q, hq, ?_⟩
    rcases h with h | h | h | h
    · exact .inl h
    · exact .inr (.inl ⟨h.1, h.2.1, hE _ h.2.2⟩)
    · exact (over D q (.inr (.inr h))).imp_right (.imp_right .inl)
    · exact .inr (.inr (.inr (launch D q h)))
  | true =>
    obtain ⟨v, hv, a1, q, hq, h⟩ := h
    refine ⟨v, hv, a1, q, hq, h.imp (over _ q) fun ⟨y, mk, b1, b2, b3, h⟩ ↦ ⟨y, mk, b1, b2, b3, h.mono ?_ launch⟩⟩
    exact fun ⟨q, hq, h⟩ hX ↦ ⟨q, hq, h.imp (over _ q) (hX q)⟩

/-- **Each pass on the path has `LinksBy`**, if the first has the loop's bounds. `hE`: what follows the last pass can say less. -/
theorem PassesOn.linked (hE : ∀ D, End D → End' D) : ∀ {k : Nat} {c : Ctx} {s : WalkState GPow} {D : List MachineState}, LoopBy s → PassesOn F ws Stop off End L k c s D →
    LinkedOn F ws Stop off End' L k c s D
  | 0, _, _, _, _, h => h
  | _ + 1, _, _, _, hs, h => ⟨hs.sizes.links, PassStep.next hE (fun _ _ _ ↦ PassesOn.linked hE) hs h⟩

end

end

end ProverX64V3Clmul.Execute.SegRun.Top

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Orch (Callees)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (OnPath namedLeg)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)
open ProverX64V3Clmul.Execute.SegRun.Top (LinkedOn PassesOn.linked)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Face44)
open scoped List

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **What a path of `prove_passes` says of the links**: a stop of `start` in `Sp`, Prove's return, a stop of `execute_once`'s way, or all passes with `LinksBy`. -/
theorem links_of_passes [CallShape] {Sp : MachineState → Prop} {Rp : ReplayFacts x.prog x.input ex} {l : List MachineState}
    (h : ProvePasses Sp C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) [⟨b.m0, Host.addrOf b.k⟩]) :
    (∃ q ∈ l, Sp q ∨ ReturnK C₀ b tb x q ∨ WayStop b tb off q) ∨
      ∃ (program : ProverAsm.Model.Shim.Program) (m : MachineData) (c : SegRun.Top.Ctx) (h : MachineState) (D : List MachineState) (n : Nat),
        ProverX64V3Clmul.Shim.StartProgram x program ∧ RunCall b.rt tb off S ks x program m c ∧ D ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [h] <+ ⟨b.m0, Host.addrOf b.k⟩ :: l ∧ Face44 c c.x0 h ∧
        LinkedOn namedLeg false (WayStop b tb off) off (fun _ ↦ True) (⟨b.m0, Host.addrOf b.k⟩ :: l) n c c.x0 (D ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [h]) := by
  have mem : ∀ (D : List MachineState) (q : MachineState), (⟨b.m0, Host.addrOf b.k⟩ :: (D ++ [q]) : List MachineState) <+ ⟨b.m0, Host.addrOf b.k⟩ :: l → q ∈ l := fun D q h ↦
    (List.cons_sublist_cons.1 h).subset (List.mem_append_right D (List.mem_singleton_self q))
  obtain ⟨r, hr, h | ⟨-, q, hq, h | ⟨m0, σ0, program, bl0, m1, y, es, rfl, A, -, -, -, -, -, h⟩⟩⟩ := h
  · exact .inl ⟨r, mem [] r hr, .inl h⟩
  · exact .inl ⟨q, mem [r] q hq, .inr (.inl h)⟩
  obtain ⟨m, bl, -, -, -, -, q, hq, h | ⟨c, call, rfl, h⟩⟩ := h
  · exact .inl ⟨q, mem [r, ⟨m0, Kraken.label! cpuProveLabel⟩, ⟨m, Kraken.label! executeOnceLabel⟩] q hq, .inr (.inr h)⟩
  obtain ⟨f, hf, hF, n, h⟩ := h
  exact .inr ⟨program, m, c, f, _, n, A.made, call, hf, hF, h.linked (fun _ _ ↦ trivial) (call.seed ▸ SegRun.Top.loopBy_seed)⟩

/-- **The links from `start`'s return `r`**: the run from Prove's entry through `r` comes to an end of `prove_links`, with no stop of `start`. -/
theorem links_of_started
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
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- the state at `start`'s return
    {r : MachineState} (hr : StartReturned shimRepr b tb x r) (h0 : ProverX64V3Clmul.DispKit.Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ r) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ((∃ q ∈ l, ReturnK C₀ b tb x q ∨ WayStop b tb off q) ∨
        ∃ (program : ProverAsm.Model.Shim.Program) (m : MachineData) (c : SegRun.Top.Ctx) (h : MachineState) (D : List MachineState) (n : Nat),
          ProverX64V3Clmul.Shim.StartProgram x program ∧ RunCall b.rt tb off S ks x program m c ∧ D ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [h] <+ ⟨b.m0, Host.addrOf b.k⟩ :: l ∧ Face44 c c.x0 h ∧
          LinkedOn namedLeg false (WayStop b tb off) off (fun _ ↦ True) (⟨b.m0, Host.addrOf b.k⟩ :: l) n c c.x0 (D ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [h]))) r := by
  refine (passes_of_started hasAlloc_cause (ws := false) (Sp := fun _ ↦ False) (C₀ := C₀) (md := .any) (N := PagesFrom) (Xr := fun _ ↦ True) (X := fun _ _ _ _ _ _ ↦ True) (fun _ _ h ↦ h.1) trivial (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ ↦ .wide)
    hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hex Rp hparts (fun _ _ _ ↦ trivial) (fun _ _ _ _ _ _ ↦ .pure fun _ _ ↦ trivial) hr [r] r ⟨h0, .refl _⟩ (.refl _)).mono fun st ⟨l, hl, _, h⟩ ↦ ⟨l, hl, ?_⟩
  exact (links_of_passes (h _ (.refl _)).passes).imp_left fun ⟨q, hq, h⟩ ↦ ⟨q, hq, h.resolve_left id⟩

/-- **`prove_links`, where `start` may also stop in `E'`.** `hstart` is asked at each state that `AtStart` allows for this call. -/
theorem prove_links_or {E' : MachineState → Prop}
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
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ((∃ q ∈ l, (AllocAbort q ∨ E' q) ∨ ReturnK C₀ b tb x q ∨ WayStop b tb off q) ∨
        ∃ (program : ProverAsm.Model.Shim.Program) (m : MachineData) (c : SegRun.Top.Ctx) (h : MachineState) (D : List MachineState) (n : Nat),
          ProverX64V3Clmul.Shim.StartProgram x program ∧ RunCall b.rt tb off S ks x program m c ∧ D ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [h] <+ ⟨b.m0, Host.addrOf b.k⟩ :: l ∧ Face44 c c.x0 h ∧
          LinkedOn namedLeg false (WayStop b tb off) off (fun _ ↦ True) (⟨b.m0, Host.addrOf b.k⟩ :: l) n c c.x0 (D ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [h]))) ⟨b.m0, Host.addrOf b.k⟩ := by
  refine (prove_passes_of (Sp := fun st ↦ AllocAbort st ∨ E' st) (C₀ := C₀) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts).mono fun _ ⟨l, hl, h⟩ ↦ ⟨l, hl, links_of_passes h⟩

/-- **`LinksBy` at each pass of the run**: on the path `L` from Prove's entry there is `start`'s stop, Prove's return with an error of the input, or a stop of `execute_once`'s way (`WayStop`); or the call `c` of
`segments::run` for the program that `start` made, the head of its loop, and all its passes from there, each with `LinksBy` (`LinkedOn`). The premises are those of `prove_passes`. -/
theorem prove_links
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
      ((∃ q ∈ l, AllocAbort q ∨ ReturnK C₀ b tb x q ∨ WayStop b tb off q) ∨
        ∃ (program : ProverAsm.Model.Shim.Program) (m : MachineData) (c : SegRun.Top.Ctx) (h : MachineState) (D : List MachineState) (n : Nat),
          ProverX64V3Clmul.Shim.StartProgram x program ∧ RunCall b.rt tb off S ks x program m c ∧ D ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [h] <+ ⟨b.m0, Host.addrOf b.k⟩ :: l ∧ Face44 c c.x0 h ∧
          LinkedOn namedLeg false (WayStop b tb off) off (fun _ ↦ True) (⟨b.m0, Host.addrOf b.k⟩ :: l) n c c.x0 (D ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [h]))) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_links_or (E' := fun _ ↦ False) (C₀ := C₀) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ (fun m _ hm ↦ hstart _ _ _ _ _ m hm) hex Rp hparts).mono
    fun _ ⟨l, hl, h⟩ ↦ ⟨l, hl, h.imp_left fun ⟨q, hq, h⟩ ↦ ⟨q, hq, h.imp_left fun h ↦ h.resolve_right id⟩⟩
end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.PassHead.loopBy
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.PassesOn.linked
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.links_of_started
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_links
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_links_or
