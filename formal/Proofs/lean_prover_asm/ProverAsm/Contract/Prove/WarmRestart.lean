module

public import ProverAsm.Contract.Prove.LateLink
public import ProverAsm.Contract.Prove.TableShared
import ProverAsm.Heavy

/-!
# The warm set from `prove_execution`'s entry, after an `execute_with` that dispatched

`execute_with` dispatches, so the pool's memory at `prove_execution`'s entry is not that of Prove's entry. This file
starts the warm set there. The state comes from `ProveExecutionShared`'s precondition, so from `cpu::prove`'s walk:

- the shared memory's state (`readyVocab`): the pool ready, `TABLES`, `IN_TASK` clear;
- `SegCall` from `cpu::prove`'s entry `m0`: what the image fixes is as at `m0` (`callImage_seg`).

`warmBase_shared`: the warm state (`WarmBase`) at `prove_execution`'s entry. `heldPre_shared`: the set is held there,
    off
the call's stack, its objects and blocks. **`prove_execution_to_ood_shared`**: the run to 3748, whether or not
`execute_with` dispatched.

**Not covered**: a pool that was not set up at the start `ms` (`hwarm`). The shared state then allows a pool that is
    still
not set up at `prove_execution`'s entry.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)
open ProverX64V3Clmul.Hints (tableLabel)
open ProverAsm.Model.End (HeapBlock fieldOf)
open ProverAsm.Model.End.Repr (shimRepr)
open LeanVM LeanVM.Prover

@[expose] public section

section
variable [Kraken.Labels] {Z : BitVec 64 → Prop} {σe σ σs : RtState} {me m ms : MachineData} {tb cell : BitVec 64}
  {off n n' unit : Nat} {R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat} {H : BitVec 64 → Prop} {q : BitVec 64}

/-- **The image at a later state**: `RunSeg` leaves alone what the image fixes, and takes no byte of the statics and the
thread-locals for the runtime or a block. `hoff`: the new call's stack and its RSI's 32 bytes are off the image. -/
theorem callImage_seg (h : CallImage proveImage σe tb off n unit R buf cap me) (hs : RunSeg Z σe me σ m)
    (hZ : ∀ q, Z q → ¬ InRegions proveImage.fixed q)
    (hoff : ∀ r ∈ (proveImage.fixed ++ proveImage.writable) ++ proveImage.cells tb, ∀ q, InRange r.1 r.2 q →
      ¬ scratchRet m n' q ∧ ¬ InRange (reg m .rsi) 32 q) :
    CallImage proveImage σ tb off n' 0 (fun _ ↦ False) 0 0 m := by
  have hsame : ∀ r ∈ proveImage.fixed, ∀ q, InRange r.1 r.2 q → m.dmem.get? q = me.dmem.get? q := fun r hr q hq ↦
    hs.same q fun hx ↦ fixed_new h.held hZ hx ⟨r, hr, hq⟩
  have keep : ∀ r ∈ (proveImage.fixed ++ proveImage.writable) ++ proveImage.cells tb,
      (Mapped me.dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → OffRun σe n unit R buf cap me q) →
      Mapped m.dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → OffRun σ n' 0 (fun _ ↦ False) 0 0 m q := fun r hr ⟨hm, ho⟩ ↦ by
    have hsrc : ∀ q, InRange r.1 r.2 q → ¬ SrcByte σe me q := fun q hq hx ↦ by
      rcases hx with hx | hx | ⟨b, hb, hx⟩
      · exact (ho q hq).1 hx
      · exact ProverAsm.Runtime.not_none_of_some (BarFix.mapped hm hq) hx
      · exact (ho q hq).2.1 b hb hx
    refine ⟨fun i hi ↦ ?_, fun q hq ↦ ⟨fun hx ↦ hsrc q hq (hs.own q hx), fun b hb hx ↦ hsrc q hq (hs.live b hb q hx),
        ?_⟩⟩
    · have hx := fun hn ↦ hsrc _ (inRange_offset hi) (hs.gone _ hn)
      cases hg : m.dmem.get? (r.1 + BitVec.ofNat 64 i) with
      | none => exact (hx (by rw [hg]; rfl)).elim
      | some _ => rfl
    · rintro (hx | hx | hx | hx)
      · exact hx
      · exact (hoff r hr q hq).2 hx
      · unfold InRange at hx
        omega
      · exact (hoff r hr q hq).1 hx
  exact {
    link := h.link
    file := h.file.of_same hsame
    loader := h.loader.of_same hsame
    held := {
      held := fun r hr ↦ keep r (List.mem_append_left _ hr) (h.held.held r hr)
      cells := fun r hr ↦ keep r (List.mem_append_right _ hr) (h.held.cells r hr)
      cellsNoWrap := h.held.cellsNoWrap
      cellsGot := h.held.cellsGot
      cellsOff := h.held.cellsOff
      cellsApart := h.held.cellsApart } }

omit [Kraken.Labels] in
theorem statics_shared : ∀ l ∈ proveImage.statics, l ∈ readyStatics ∨ l ∈ startStatics ∨
    l = (statxStateLabel, 1) ∨ l = (hrkOsFunctions, 8) ∨ l = (tableLabel, ProverX64V3Clmul.Hints.tableBytes) :=
        by decide +kernel

omit [Kraken.Labels] in
theorem locals_shared : ∀ l ∈ proveImage.locals, l = (scratchDtpoffLabel, scratchCellBytes) ∨
    l = (workerIdDtpoffLabel, 8) ∨ l = (inTaskDtpoffLabel, 1) ∨ l = (keysDtpoffLabel, 24) ∨
      l = (spawnHooksDtpoffLabel, 16) := by decide +kernel

/-- **The image's statics and the dispatcher's thread-locals are in the shared memory.** -/
theorem image_shared (ho : ScratchDtpoff off) (h : (readyVocab tb cell off σs ms).Sh.At σ m.dmem H)
    (hq : InRegions (proveImage.writable ++ proveImage.cells tb) q) : H q := by
  obtain ⟨H₁, H₂, ⟨⟨M, hr, hH₁⟩, -, hcw, -⟩, ⟨t, -, hH₂, -⟩, hH⟩ := h
  have hS : StatByte tb q → H q := fun hx ↦ (hH q).mpr (.inl ((hH₁ q).mpr (.inr hx)))
  have hO : OwnThread tb cell off q → H q := fun hx ↦ (hH q).mpr (.inl ((hH₁ q).mpr (.inl (hr.thread q hx))))
  obtain ⟨r, hr, hx⟩ := hq
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
    rcases statics_shared l hl with hl | hl | rfl | rfl | rfl
    · exact hS (stat_ready hl hx)
    · exact hS (.inr (.inl ⟨l, hl, hx⟩))
    · exact hS (.inr (.inr (.inl ⟨(addrOf statxStateLabel, 1), by simp [topoStatics], hx⟩)))
    · exact hS (.inr (.inr (.inl ⟨(addrOf hrkOsFunctions, 8), by simp [topoStatics, hrkOsFunctions], hx⟩)))
    · exact (hH q).mpr (.inr ((hH₂ q).mpr (.inl hx)))
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
    rcases locals_shared l hl with rfl | rfl | rfl | rfl | rfl
    · refine hO (.inl ?_)
      unfold scratchCell
      rw [show BitVec.ofNat 64 off = addrOf scratchDtpoffLabel from ho]
      exact hx
    · refine hO (.inr (.inl ?_))
      rw [hcw]
      exact hx
    · exact hO (.inr (.inr (.inl hx)))
    · exact hS (.inr (.inr (.inl ⟨(tb + addrOf keysDtpoffLabel, 24), by simp [topoStatics], hx⟩)))
    · exact hO (.inr (.inr (.inr hx)))

variable {T : Nat} {pool wp : BitVec 64} {sc : Scratches}

/-- **What the warm set holds is the hole, the image's fixed bytes and shared memory**, and each block that it hides has
a shared byte. -/
theorem warm_shared (h : (readyVocab tb cell off σs ms).Sh.At σ m.dmem H)
    (hP : ∀ p, PoolMem pool wp T m.dmem p ∨ InRegions (sc.regions T) p ∨ (∃ i < T, ThreadWord sc.tbs i p) ∨
      2 ≤ T ∧ LateOwn σ T sc.tbs p → H p) (hT : ∀ p, InRegions (gPowBlocks m.dmem) p → H p)
    (hla : LiveApart σ m.dmem) :
    (∀ b ∈ σ.live, WarmBlock σ T pool wp sc m.dmem b → Meets H b) ∧
      ∀ q, (warmHold σ tb T pool wp sc m.dmem).F q → InHole q ∨ InRegions proveImage.fixed q ∨ HeldMem σ H q := by
  have hb : ∀ b ∈ σ.live, WarmBlock σ T pool wp sc m.dmem b → Meets H b := fun b hb hw ↦ by
    have h0 : 0 < b.2 := (hla.2.2 b hb).2.2.2.2.1
    have hin : InRange b.1 b.2 b.1 := inRange_self h0
    rcases hw with ⟨h2, rfl | rfl | ⟨i, hi, ho, rfl⟩ | ⟨i, hi0, hi, rfl⟩⟩ | ⟨i, hi, rfl⟩ | hw
    · exact ⟨_, hP _ (.inl ⟨h2, .inl hin⟩), hin⟩
    · exact ⟨_, hP _ (.inl ⟨h2, .inr (.inl hin)⟩), hin⟩
    · have hp : InRange (threadOf m.dmem wp i + BitVec.ofNat 64 threadParker) 4
          (threadOf m.dmem wp i + BitVec.ofNat 64 threadParker) := inRange_self (by decide)
      exact ⟨_, hP _ (.inl ⟨h2, .inr (.inr ⟨i, hi, ho, hp⟩)⟩), inRange_parker hp⟩
    · exact ⟨_, hP _ (.inr (.inr (.inr ⟨h2, .inl ⟨i, hi0, hi, .inl hin⟩⟩))), hin⟩
    · exact ⟨_, hP _ (.inr (.inl ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
        List.mem_cons_of_mem _ List.mem_cons_self⟩, hin⟩)), hin⟩
    · exact ⟨_, hT _ ⟨b, hw, hin⟩, hin⟩
  refine ⟨hb, fun q hq ↦ ?_⟩
  obtain ⟨H₁, H₂, ⟨⟨M, hr, hH₁⟩, -, -, -⟩, -, hH⟩ := h
  have hS : StatByte tb q → H q := fun hx ↦ (hH q).mpr (.inl ((hH₁ q).mpr (.inr hx)))
  rcases hq with hq | (hq | ⟨r, hr', hx⟩ | hq | ⟨i, hi, hq⟩) | ⟨b, hbl, hw, hx⟩
  · exact .inl hq
  · exact .inr (.inl hq)
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr'
    refine .inr (.inr (.inl ?_))
    rcases List.mem_append.mp hl with hl | hl
    · refine hS (stat_ready (l := l) ?_ hx)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;> simp [readyStatics]
    · exact hS (.inr (.inl ⟨l, hl, hx⟩))
  · exact .inr (.inr (.inl ((hH q).mpr (.inl ((hH₁ q).mpr (.inl (hr.thread q (.inr (.inr (.inl hq))))))))))
  · refine .inr (.inr (.inl ?_))
    rcases hq with hq | hq
    · exact hP q (.inr (.inl ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hq⟩))
    · exact hP q (.inr (.inr (.inl ⟨i, hi, hq⟩)))
  · exact .inr (.inr (.inr ⟨b, hbl, hb b hbl hw, hx⟩))

end

section
variable [Host] {Trace Block : Type} {XR : ExecRepr Trace Block} {rt : Runtime} {Z : BitVec 64 → Prop}
  {σ0 σ σs : RtState} {m0 mx ms : MachineData} {H : BitVec 64 → Prop} {S : Nat} {tb cell : BitVec 64} {off n unit : Nat}
  {R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat} {x : ProverAsm.Statement.Input}
  {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock}
  {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes Trace Block)} {ks : ProverAsm.Model.Orch.Blocks}
  {ρ : Nat}

/-- **`prove_execution`'s entry in `cpu::prove`'s run from `m0`**: `ProveExecutionShared`'s precondition, for the pinned
prover's shared memory. -/
def SharedEntry (XR : ExecRepr Trace Block) (rt : Runtime) (tb cell : BitVec 64) (off : Nat) (σs : RtState)
    (ms : MachineData) (Z : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) (S : Nat) (σ : RtState)
    (H : BitVec 64 → Prop) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program)
    (bl : List HeapBlock) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes Trace Block))
    (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock) (ρ : Nat) (m : MachineData) : Prop :=
  ProveExecutionFreedPre shimRepr XR rt S σ x program bl e ks ebl kbl ρ m ∧
    SharedAt (readyVocab tb cell off σs ms).whole S σ H
      [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .rdx, 296), (reg m .rcx, 24), (reg m .r8, 48)] m ∧
    (∀ b ∈ bl ++ ebl ++ kbl, ¬ Meets H b) ∧
    SegCall Z σ0 m0 S [(reg m .rdi, 296), (reg m .rdx, 296), (reg m .rcx, 24)] σ m ∧
    SegReads Z σ0 m0 [(reg m .rsi, 216), (reg m .r8, 48)] ∧ HeldIn Z σ0 m0 σ H

/-- **The warm state at `prove_execution`'s entry**, with the warm set held there. `himg`: the image at `cpu::prove`'s
entry `m0`; `hZ`: what the run may write holds no byte that the image fixes; `hwarm`: the pool was set up at the start
`ms`; `hthr`: no other thread's `SCRATCH` has the dispatcher's `IN_TASK`. -/
theorem warmBase_shared (h : SharedEntry XR rt tb cell off σs ms Z σ0 m0 S σ H x program bl e ks ebl kbl ρ mx)
    (himg : CallImage proveImage σ0 tb off n unit R buf cap m0) (hZ : ∀ q, Z q → ¬ InRegions proveImage.fixed q)
    (hu : HoleUnmapped m0.dmem) (hwarm : ¬ PoolUninit ms.dmem)
    (hthr : ∀ T, TopologyAt T mx.dmem → ∀ i, 0 < i → i < T →
      ¬ InRange (scratchCell (σ.tls i) off) scratchCellBytes (tb + addrOf inTaskDtpoffLabel)) :
    ∃ T pool wp sc, WarmBase σ mx tb off S 0 (fun _ ↦ False) 0 0 T pool wp cell sc ∧ GPowTablesAt σ mx.dmem ∧
      ProveExecutionHeldPre (warmHold σ tb T pool wp sc mx.dmem) shimRepr XR rt S σ x program bl e ks ebl kbl ρ mx := by
  obtain ⟨hpre, hsh, hbl, hsc, hrd, hin⟩ := h
  have hsh1 : (readyVocab tb cell off σs ms).Sh.At σ mx.dmem H := hsh.1
  obtain ⟨H₁, H₂, h1, -, hH⟩ := id hsh1
  obtain ⟨⟨M, hr, hH₁⟩, -, hcw, ht⟩ := h1
  have hM : ∀ p, M p → H p := fun p hp ↦ (hH p).mpr (.inl ((hH₁ p).mpr (.inl hp)))
  obtain ⟨T, pool, wp, sc, htb, hoff, hpr, hpm⟩ := hr.pool.resolve_left fun hc ↦ (ht.2 hwarm).2 hc.once
  have hRt := hpre.1.1
  have hobj := hpre.1.2.2.2.2.2.2.2.2.2.2.2
  have hla := hRt.2.2.1
  have hfix : ∀ {q}, HeapByte Z σ0 m0 q → ¬ InRegions proveImage.fixed q := fun hx ↦ fixed_new himg.held hZ hx
  have hgotf : ∀ {q}, GotByte q → ¬ InRegions proveImage.fixed q := fun ⟨l, hl, hx⟩ ⟨r, hr, hq⟩ ↦ by
    obtain ⟨i, hi, rfl⟩ := range_offset hx
    exact himg.link.got r (List.mem_append_left _ hr) l hl i hi hq
  -- no byte of the image is on the stack or in RSI's object
  have himg' : CallImage proveImage σ tb off S 0 (fun _ ↦ False) 0 0 mx := by
    refine callImage_seg himg hsc.1 hZ fun r hr q hq ↦ ?_
    have h32 : InRange (reg mx .rsi) 32 q → InRange (reg mx .rsi) 216 q := fun hx ↦
      Nat.lt_of_lt_of_le hx (show 32 ≤ 216 by decide)
    rw [List.append_assoc] at hr
    rcases List.mem_append.mp hr with hr | hr
    · refine ⟨fun hx ↦ hfix (hsc.2 q (.inl hx)) ⟨r, hr, hq⟩, fun hx ↦ ?_⟩
      exact (hrd q ⟨_, List.mem_cons_self, h32 hx⟩).elim (fun hx ↦ hfix hx ⟨r, hr, hq⟩) fun hx ↦ hgotf hx ⟨r, hr, hq⟩
    · have hs := hsh.2 q (.inl (image_shared himg.loader.scratch hsh1 ⟨r, hr, hq⟩))
      exact ⟨hs.1, fun hx ↦ hs.2 (reg mx .rsi, 216) (by simp) (h32 hx)⟩
  have hhole : HoleUnmapped mx.dmem := hsc.1.holeUnmapped hu
  obtain ⟨hmeet, hF⟩ := warm_shared (tb := tb) hsh1 (fun p hp ↦ hM p (hpm p hp))
      (fun p hp ↦ hM p (hr.tablesMem p hp)) hla
  have hW : WarmBase σ mx tb off S 0 (fun _ ↦ False) 0 0 T pool wp cell sc := {
    image := himg'
    poolReady := hpr
    tbs := htb
    offEq := hoff
    inTask := hr.inTask
    hole := hhole
    cells := fun i hi q hq ↦ by
      refine hfix (hin q (.inl (hM q (hpm q ?_))))
      rcases hq with hq | hq
      · exact .inr (.inl ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hq⟩)
      · exact .inr (.inr (.inl ⟨i, hi, hq⟩))
    threads := fun i h0 hi ↦ by
      rw [hoff, ← (hpr.1.2.2.2.1 i hi).2.2.2.2.1]
      exact hthr T hpr.1.1 i h0 hi }
  have hheld := warmHold_held himg' hla hpr hhole
  refine ⟨T, pool, wp, sc, hW, hr.tables, hpre, { hheld with
    stack := fun q hq hx ↦ ?_
    got := warm_got himg' hpr hRt.2.2.2.2.1 hhole }, fun o ho i hi hq ↦ ?_, fun b hb hL ↦
      hbl b hb (hmeet b (mem_warm.mp hL).1 (mem_warm.mp hL).2)⟩
  · rcases hF q hq with hq | hq | hq
    · obtain ⟨i, hi, rfl⟩ := range_offset hx
      exact hole_isSome hhole (hRt.1.2.2 i hi) hq
    · exact hfix (hsc.2 q (.inl hx)) hq
    · exact (hsh.2 q hq).1 hx
  · have hx : InRange o.1 o.2 (o.1 + BitVec.ofNat 64 i) := inRange_offset hi
    rcases hF _ hq with hq | hq | hq
    · exact hole_isSome hhole ((hobj o ho).1 i hi) hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl
      · exact hfix (hsc.2 _ (.inr ⟨_, by simp, hx⟩)) hq
      · exact (hrd _ ⟨_, by simp, hx⟩).elim (hfix · hq) (hgotf · hq)
      · exact hfix (hsc.2 _ (.inr ⟨_, by simp, hx⟩)) hq
      · exact hfix (hsc.2 _ (.inr ⟨_, by simp, hx⟩)) hq
      · exact (hrd _ ⟨_, by simp, hx⟩).elim (hfix · hq) (hgotf · hq)
    · exact (hsh.2 _ hq).2 o ho hx

/-- **`prove_execution` from its entry in `cpu::prove`'s run to the end of `ood_sample` (3748)**, whether or not
`execute_with` dispatched before. The pool was set up at the start `ms`: an earlier call did it.

The premises that no theorem of the package gives are those of `prove_execution_to_ood_warm`, for each pool's names, and
`warmBase_shared`'s. `h` is what `cpu_prove_shared` gives at the call. -/
theorem prove_execution_to_ood_shared {k : Nat} {S : Nat}
    {C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes Trace Block)}
    (h : SharedEntry XR rt tb cell off σs ms Z σ0 m0 (S + ProverX64V3Clmul.Shim.ProveExec.hF.P + 8) σ H x program bl e
      ks ebl kbl ρ mx)
    (himg : CallImage proveImage σ0 tb off n unit R buf cap m0) (hZ : ∀ q, Z q → ¬ InRegions proveImage.fixed q)
    (hu : HoleUnmapped m0.dmem) (hwarm : ¬ PoolUninit ms.dmem)
    (hthr : ∀ T, TopologyAt T mx.dmem → ∀ i, 0 < i → i < T →
      ¬ InRange (scratchCell (σ.tls i) off) scratchCellBytes (tb + addrOf inTaskDtpoffLabel))
    (hP : ProverAsm.Commit.X64.Absorb.CodePlaced ProverAsm.Commit.X64.Keep.commitCode)
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) {k2 Sf Sl S0 Sw : Nat}
    (hp2 : Placed ProverX64V3Clmul.Shim.Drop.Trace.code1.code k2) (hdk : NativeRustcX64.DfKept)
    (hSf : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf) (hSl : Sl ≤ S)
    (hlo : LayoutOfImageSpec rt Sl)
    (hX : ProverX64V3Clmul.Shim.ProveExec.HeadRepr XR)
    (hbuild : ∀ T pool wp sc, BuildStage rt (S + 8) T k pool wp cell tb sc fun σ2 lines' m1 m2 ↦
      BuildMore (S + 8) σ2 T lines' m1 m2)
    (hargs : ∀ T pool wp sc d σ1 m1,
      At118 rt (warmHold σ tb T pool wp sc mx.dmem) mx (S + 8) σ T pool wp cell tb sc mx d σ1 m1 →
      ∃ a, ArgsKnown (warmHold σ tb T pool wp sc mx.dmem) d m1 a ∧
        BuildPre rt (S + 8) σ1 T pool wp cell tb sc proveBuildLoc a m1)
    (hc : CommitLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8))
    (hR : RuntimeContracts rt S0 Sw tb cell off) (hSw : ProverAsm.Commit.X64.Keep.jobStack S0 ≤ Sw)
    (hS : ProverAsm.Commit.X64.Keep.commitStack S0 ≤ S + 8) (hbc : ProverAsm.Runtime.BcmpSpecDf S0)
    (hL : ProverX64V3Clmul.Shim.ProveExec.LayoutPre (S + ProverX64V3Clmul.Shim.ProveExec.hF.P + 8) σ mx)
    (hM : LateCaller σ mx) :
    ∃ T pool wp sc, WarmBase σ mx tb off (S + ProverX64V3Clmul.Shim.ProveExec.hF.P + 8) 0 (fun _ ↦ False) 0 0 T pool wp
        cell sc ∧
      Eventually (step1 Host.exe) (fun st ↦
        (st.pc = Host.addrOf (k + 3748) ∧ AtOod rt (S + 8) T pool wp cell sc
          (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
          (publicInputDigest x.input) st.data) ∨
        FrontErr (warmHold σ tb T pool wp sc mx.dmem) C rt S k σ x program e ks ebl kbl ρ mx st ∨ AtStop st)
        ⟨mx, Host.addrOf k⟩ := by
  obtain ⟨T, pool, wp, sc, hW, hT, hpre⟩ := warmBase_shared h himg hZ hu hwarm hthr
  exact ⟨T, pool, wp, sc, hW, prove_execution_to_ood_warm (C := C)
      hP hW hT hpre.1.1.1.2.2.1 hp hp2 hdk hSf hfree hSl hlo
    hX (hbuild T pool wp sc) (hargs T pool wp sc) hc hw hR hSw hS hbc hpre hL hM⟩

end

end

#guard_axioms callImage_seg
#guard_axioms warm_shared
#guard_axioms warmBase_shared
#guard_axioms prove_execution_to_ood_shared

end ProverAsm.Contract.Prove.EntryImage
