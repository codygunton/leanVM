module

public import ProverX64V3Clmul.Ntt.GatheredRun.SrcGroup
import all ProverX64V3Clmul.Ntt.GatheredRun.SrcWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.BlockWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.LoopWalks
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure, for a source in place: its loops over blocks and tasks, and its return

- `src_blocks_run`: the blocks of a task, the last one first. `src_task_run`: a task, from its head (166) to its end
  (160).
- `src_task_next`: from the end of a task to the next task, or to the end of the loop (1516).
- `src_tasks_run`: the claim's tasks.
- `src_tail_run`: from the end of the loop to the claim's return.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)

set_option Elab.async false

@[expose] public section

/-- **At a border between tasks**, at the directive `i`: the registers that the code keeps. -/
structure AtBorder [Host] {κ : SrcKind} (X : SrcCx κ) (k i t u : Nat) (s : MachineState) : Prop where
  pc : s.pc = Host.addrOf (k + i)
  at' : SrcAt X t u s
  r15 : reg s.data .r15 = X.y.pass
  r12 : κ = .inPlace → reg s.data .r12 = X.y.ntt

/-- **At the return of the claim**, from the memory `d` at the end of its loop: the ABI's registers, the scratch at rest
with the same block, and no change of memory but the worker's cell. -/
structure SrcRet [Kraken.Labels] {κ : SrcKind} (X : SrcCx κ) (d : DataMem) (s : MachineState) : Prop where
  pc : s.pc = retOf X.m0
  rsp : rspOf s.data = rspOf X.m0 + 8#64
  regs : ∀ g, calleeSaved g = true → reg s.data g = reg X.m0 g
  df : s.data.df = false
  scr : ScratchAt s.data.dmem (cellOf X.D X.c) X.line
  kept : Kept d s.data.dmem
  same : SameOutside d s.data.dmem (InRange (cellOf X.D X.c) scratchCellBytes)

/-- **Each task runs**, from its head (166) to its end (160). -/
def TaskRun [Host] {κ : SrcKind} (X : SrcCx κ) (k : Nat) : Prop :=
  ∀ (t : Nat) (st : MachineState), X.c.start ≤ t → t < X.c.stop → AtBorder X k 166 t X.top st →
    X.Run (fun s => X.D.stop s ∨ AtBorder X k 160 t X.y.gp.firstBlock s) st

end

public section

variable [Host] {κ : SrcKind} {N0 k t : Nat} {st : MachineState}

/-- The bytes of the frame are not the worker's cell. -/
theorem SrcIn.cell_frame {X : SrcCx κ} {d : DataMem} (T : SrcOk X N0) (H : SrcIn X d) : ∀ q,
    InRange (cellOf X.D X.c) scratchCellBytes q → ¬ InRange (fr X.m0 0) 520 q := fun q hq h => by
  obtain ⟨h0, h560⟩ := H.stack T
  exact H.cell T hq (.inr (.inr (frame_in h0 (by omega) h)))

section
variable {X : SrcCx .inPlace}

/-! ## The blocks of a task -/

/-- **The blocks of a task**, from its block `fb + n` down to the window's first one. -/
theorem src_blocks_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (hL : RunLayersWide N0)
    (T : SrcOk X N0) (h1 : X.c.start ≤ t) (h2 : t < X.c.stop) :
    ∀ (n : Nat) (st : MachineState), X.y.gp.firstBlock + n < X.top → SrcAt X t (X.y.gp.firstBlock + n + 1) st →
      AtHeadW k X.y X.m0 (cellOf X.D X.c) X.line X.len t (X.y.gp.firstBlock + n + 1) st →
      SrcStageAt X.y X.D.mem st.data.dmem X.line.1 X.y.gp.firstBlock t →
      X.Run (fun s => X.D.stop s ∨ AtBorder X k 160 t X.y.gp.firstBlock s) st := by
  intro n
  induction n with
  | zero =>
    intro st hn A W hS
    refine (src_block_run hk hL T h1 h2 (Nat.le_refl _) hn A W hS).bindR fun s h => ?_
    rcases h with h | ⟨d, E, -⟩
    · exact .done _ (.inl h)
    obtain ⟨h0, h560⟩ := E.at'.mem.stack T
    refine Eventually.monoR (toRun (block_next hk h0 (by omega) (fun q hq => E.at'.mem.stk_map hq)
      (E.at'.mem.cell_frame T) (E.at'.mem.reads T) (fun q hq => (SrcCx.stk_acc hq).1) (fun q hq => (SrcCx.stk_acc hq).2)
      E.pc E.at'.task (E.r12 rfl) E.first E.cur E.idx)) fun s' ⟨hF, _, h⟩ => .inr ?_
    obtain ⟨hpc, hT, h15, h12⟩ := h (Nat.le_refl _)
    exact ⟨hpc, E.at'.frame T hF hT, h15, fun _ => h12⟩
  | succ n ih =>
    intro st hn A W hS
    refine (src_block_run hk hL T h1 h2 (Nat.le_add_right _ _) hn A W hS).bindR fun s h => ?_
    rcases h with h | ⟨d, E, hS'⟩
    · exact .done _ (.inl h)
    have hlt : X.y.gp.firstBlock < X.y.gp.firstBlock + (n + 1) := by omega
    obtain ⟨h0, h560⟩ := E.at'.mem.stack T
    refine (toRun (block_next hk h0 (by omega) (fun q hq => E.at'.mem.stk_map hq)
      (E.at'.mem.cell_frame T) (E.at'.mem.reads T) (fun q hq => (SrcCx.stk_acc hq).1) (fun q hq => (SrcCx.stk_acc hq).2)
      E.pc E.at'.task (E.r12 rfl) E.first E.cur E.idx)).bindR fun s' ⟨hF, h, _⟩ => ?_
    have W' := h hlt
    obtain ⟨g1, -⟩ := E.at'.mem.groups T
    exact ih s' (by omega) (E.at'.frame T hF W'.task) W' ((hS' hlt).move hF.same fun q hq h =>
      E.at'.mem.off T (.inr (g1 q hq)) (frame_in h0 (by omega) h))

/-- **A task**, from its head (166) to its end (160), for a pass in place. -/
theorem src_task_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (hL : RunLayersWide N0)
    (T : SrcOk X N0) : TaskRun X k := by
  intro t st h1 h2 B
  have hb : 0 < X.y.nBlocks :=
    Nat.div_pos (Nat.le_of_dvd T.held T.site.gpOk.held) (block_pos (gp := X.y.gp))
  refine (gather_task hk T h1 h2 hb B.at' B.pc B.r15 (B.r12 rfl)).bindR fun s1 F => ?_
  obtain ⟨h0, h560⟩ := F.at'.mem.stack T
  refine (toRun (blocks_start hk h0 (by omega) (fun q hq => F.at'.mem.stk_map hq) (F.at'.mem.cell_frame T)
    F.at'.mem.inv (F.at'.mem.reads T) (fun q hq => (SrcCx.stk_acc hq).1) (fun q hq => (SrcCx.stk_acc hq).2) hb F.pc
    F.at'.task)).bindR fun s2 ⟨hF, W⟩ => ?_
  have e : X.top = X.y.gp.firstBlock + (X.y.nBlocks - 1) + 1 := by
    unfold SrcCx.top
    omega
  obtain ⟨g1, -⟩ := F.at'.mem.groups T
  have A := F.at'.frame T hF W.task
  have W : AtHeadW k X.y X.m0 (cellOf X.D X.c) X.line X.len t X.top s2 := W
  rw [e] at A W
  exact src_blocks_run hk hL T h1 h2 (X.y.nBlocks - 1) s2 (by omega) A W (F.stage.move hF.same fun q hq h =>
    F.at'.mem.off T (.inr (g1 q hq)) (frame_in h0 (by omega) h))

end

/-! ## The tasks of the claim -/

variable {X : SrcCx κ}

omit [Host] in
/-- The task's slot is none of the words of the loop's frame. -/
theorem winWords_task {κ : SrcKind} {y : GJob κ} {m0 : MachineData} {cell : BitVec 64} {line : BitVec 64 × Nat}
    {w : Nat × BitVec 64} (hw : w ∈ winWords y m0 cell line) : w.1 + 8 ≤ 64 ∨ 72 ≤ w.1 := by
  simp only [winWords, keptWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> simp only <;> decide

/-- **From the end of a task** (160): to the next task, or to the end of the loop. -/
theorem src_task_next [κ.Win] (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (T : SrcOk X N0)
    (ht : t < X.c.stop) (B : AtBorder X k 160 t X.y.gp.firstBlock st) : X.Run (fun s => (t + 1 ≠ X.c.stop →
      AtBorder X k 166 (t + 1) X.top s) ∧ (t + 1 = X.c.stop → AtBorder X k 1516 (t + 1) X.top s)) st := by
  obtain ⟨S1, hw, hs, hr⟩ := wWNext_run
  simp only [regsOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨r1, r2, r3⟩ := hr
  have A := B.at'
  obtain ⟨h0, h560⟩ := A.mem.stack T
  have hN : 512 ≤ X.D.S := by omega
  have E := A.mem.reads T
  have hfs : ∀ q, InRange (fr X.m0 0) 520 q → scratchRet X.m0 X.D.S q := fun q hq => frame_in h0 hN hq
  have hb0 : (envHW X.y X.m0 st.data).regions[0]? = some (fr X.m0 0, 520) := rfl
  have hwf : (envHW X.y X.m0 st.data).WFRo := by
    refine Env.wf_of_ro ⟨⟨fun i hi => A.mem.stk_map (hfs _ (ProverAsm.Runtime.inRange_ofLt hi)), frame_nw h0 hN⟩,
      E.pass, E.recd, E.base, trivial⟩ fun r r' x x' n n' hr hne h1 h2 => ?_
    have h3 : r < 4 := (List.getElem?_eq_some_iff.mp h1).1
    have h4 : r' < 4 := (List.getElem?_eq_some_iff.mp h2).1
    have hr : r ∉ [1, 2, 3] := hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain rfl : r = 0 := by omega
    cases h1
    rcases (show r' = 1 ∨ r' = 2 ∨ r' = 3 by omega) with rfl | rfl | rfl
    · cases h2
      exact frame_apart h0 hN (by decide) fun q hq => (E.off q (.inl hq)).1
    · cases h2
      exact frame_apart h0 hN (by decide) fun q hq => (E.off q (.inr (.inl hq))).1
    · cases h2
      exact frame_apart h0 hN (by decide) fun q hq => (E.off q (.inr (.inr (.inl hq)))).1
  have word : ∀ w ∈ winWords X.y X.m0 (cellOf X.D X.c) X.line, (envHW X.y X.m0 st.data).load 0 w.1 8 = w.2 :=
    fun w hw => (frame_load (m0 := X.m0) hb0 (A.loop.words w hw)).trans (ProverX64V3Clmul.Trace.ofNat_toNat' _)
  have hm0 : Match (envHW X.y X.m0 st.data) sLoop st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial ⟨?_, ?_, trivial⟩
    · show reg st.data .rsp = fr X.m0 0 + BitVec.ofInt 64 8
      rw [show reg st.data .rsp = _ from A.rsp]
      exact (fr_add X.m0 0 8).symm
    · show reg st.data .r15 = X.y.pass + BitVec.ofInt 64 0
      rw [B.r15, ProverX64V3Clmul.Trace.add_ofInt_zero]
    · show (envHW X.y X.m0 st.data).load 0 224 8 = X.y.win + BitVec.ofInt 64 0
      rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
      exact word (224, X.y.win) (by simp [winWords, keptWords])
    · show (envHW X.y X.m0 st.data).load 0 200 8 = X.y.basep + BitVec.ofInt 64 0
      rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
      exact word (200, X.y.basep) (by simp [winWords, keptWords])
  -- the next task, and the claim's stop
  have v64 : (envHW X.y X.m0 st.data).load 0 64 8 = BitVec.ofNat 64 t := frame_load (m0 := X.m0) hb0 A.loop.task
  have vn : nextW.eval (envHW X.y X.m0 st.data) = BitVec.ofNat 64 (t + 1) := by
    show BinOp.apply .add .W64 ((envHW X.y X.m0 st.data).load 0 64 8) (BitVec.ofNat 64 1) = _
    rw [v64, ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add]
  have hstop : (reg X.m0 .rdx).toNat = X.c.stop := A.mem.pre.2.2.1
  have hsl := (reg X.m0 .rdx).isLt
  rw [hstop] at hsl
  have v216 : (envHW X.y X.m0 st.data).load 0 216 8 = BitVec.ofNat 64 X.c.stop := by
    rw [word (216, reg X.m0 .rdx) (by simp [winWords, keptWords]), ← hstop]
    exact (ProverX64V3Clmul.Trace.ofNat_toNat' _).symm
  have hcond : cStopW.eval (envHW X.y X.m0 st.data) = true ↔ t + 1 = X.c.stop := by
    show (low .W64 (nextW.eval (envHW X.y X.m0 st.data)) == low .W64 ((envHW X.y X.m0 st.data).load 0 216 8)) = true ↔ _
    rw [vn, v216, low_W64, low_W64, beq_iff_eq]
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have h := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsl, Nat.mod_eq_of_lt (by omega)] at h
  -- a leaf
  have fin : ∀ (s : MachineState) (i : Nat), Match (envHW X.y X.m0 st.data) S1 s.data → s.pc = Host.addrOf (k + i) →
      AtBorder X k i (t + 1) X.top s := fun s i hm hpc' => by
    have hF : FrameOnly X.m0 st.data.dmem s.data.dmem := frame_only hm hwf hb0 hs
    have hkeep : ∀ o, o < 520 → ¬ (64 ≤ o ∧ o < 72) → s.data.dmem.get? (fr X.m0 o) = st.data.dmem.get? (fr X.m0 o) :=
      fun o ho ho' => frame_kept hm hb0 hs ho (by
        simp only [List.map_cons, List.map_nil, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
        rintro ab rfl
        exact ho')
    have slot : ∀ {o v : Nat}, o + 8 ≤ 520 → (o + 8 ≤ 64 ∨ 72 ≤ o) → WordAt st.data.dmem (fr X.m0 o) 8 v →
        WordAt s.data.dmem (fr X.m0 o) 8 v := fun {o v} h8 ho h => h.of_agree fun i hi => by
      rw [fr_add]
      exact hkeep _ (by omega) (by omega)
    have hsp : rspOf s.data = fr X.m0 8 := (hm.regs .rsp _ r1).trans (fr_add X.m0 0 8)
    have hmem : SrcIn X s.data.dmem :=
      A.mem.move T hF.kept (hF.same.mono fun q hq => .inr (.inr (hfs q hq)))
    refine ⟨hpc', ⟨hsp, hm.df.trans A.df, ⟨fun w hw => ?_, ?_, (hkeep 23 (by decide) (by decide)).trans A.loop.strm,
      fun hy => slot (by decide) (.inr (by decide)) (A.loop.scrAl hy),
      fun hy => slot (by decide) (.inr (by decide)) (A.loop.stageAl hy), fun j hj => ?_⟩, hmem, ?_⟩,
      (hm.regs .r15 _ r2).trans (ProverX64V3Clmul.Trace.add_ofInt_zero _), fun h => (hm.regs .r12 _ r3).trans (B.r12 h)⟩
    · exact slot (Nat.le_trans (winWords_at hw).2 (by decide)) (winWords_task hw) (A.loop.words w hw)
    · have h := frame_word hm hb0 hs (o := 64) (e := nextW) List.mem_cons_self (by decide) vn
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
    · have e := hkeep (512 + j) (by omega) (by omega)
      rw [← fr_add, fr_top] at e
      exact e.trans (A.loop.ret j hj)
    · exact (A.win.move fun q hq => hF.same q fun h => A.mem.off T (.inl hq) (hfs q h)).task T.site.gpOk
  refine toRun (walk_thenAcc hk hw hwf ⟨trivial, trivial, trivial⟩ (fun r a n hb i hi => ?_)
    (fun r a n hb hr i hi => ?_) B.pc hm0 ⟨?_, ?_, trivial⟩)
  · rcases r with _ | _ | _ | _ | r
    · cases hb
      exact (SrcCx.stk_acc (hfs _ (ProverAsm.Runtime.inRange_ofLt hi))).1
    · cases hb
      exact (E.off _ (.inl (ProverAsm.Runtime.inRange_ofLt hi))).2
    · cases hb
      exact (E.off _ (.inr (.inl (ProverAsm.Runtime.inRange_ofLt hi)))).2
    · cases hb
      exact (E.off _ (.inr (.inr (.inl (ProverAsm.Runtime.inRange_ofLt hi))))).2
    · simp [envHW, Env.ofMachine] at hb
  · have hr : r ∉ [1, 2, 3] := hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rcases r with _ | r
    · cases hb
      exact (SrcCx.stk_acc (hfs _ (ProverAsm.Runtime.inRange_ofLt hi))).2
    · have h3 : r + 1 < 4 := (List.getElem?_eq_some_iff.mp hb).1
      omega
  · rintro s ⟨hm, hcs, hpc'⟩
    have h := hcond.mp hcs.1
    exact .done _ ⟨fun h' => absurd h h', fun _ => fin s 1516 hm hpc'⟩
  · rintro s ⟨hm, hcs, hpc'⟩
    have hcs' : cStopW.eval (envHW X.y X.m0 st.data) = false := hcs.1
    have h : t + 1 ≠ X.c.stop := fun h => Bool.false_ne_true (hcs'.symm.trans (hcond.mpr h))
    exact .done _ ⟨fun _ => fin s 166 hm hpc', fun h' => absurd h' h⟩

/-- **The claim's tasks**, from the task `t` to the end of the loop (1516). -/
theorem src_tasks_run [κ.Win] (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (hT : TaskRun X k) (T : SrcOk X N0) : ∀ (n t : Nat) (st : MachineState), t + n + 1 = X.c.stop → X.c.start ≤ t →
      AtBorder X k 166 t X.top st → X.Run (fun s => X.D.stop s ∨ AtBorder X k 1516 X.c.stop X.top s) st := by
  intro n
  induction n with
  | zero =>
    intro t st hn h1 B
    refine (hT t st h1 (by omega) B).bindR fun s h => ?_
    rcases h with h | B'
    · exact .done _ (.inl h)
    · refine Eventually.monoR (src_task_next hk T (by omega) B') fun s' h => .inr ?_
      have h := h.2 (by omega)
      rwa [show t + 1 = X.c.stop by omega] at h
  | succ n ih =>
    intro t st hn h1 B
    refine (hT t st h1 (by omega) B).bindR fun s h => ?_
    rcases h with h | B'
    · exact .done _ (.inl h)
    · exact (src_task_next hk T (by omega) B').bindR fun s' h =>
        ih (t + 1) s' (by omega) (by omega) (h.1 (by omega))

/-! ## The return -/

/-- **From the end of the loop to the claim's return.** -/
theorem src_tail_run {u : Nat} (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (T : SrcOk X N0)
    (B : AtBorder X k 1516 t u st) : X.Run (SrcRet X st.data.dmem) st := by
  have A := B.at'
  obtain ⟨h0, h560⟩ := A.mem.stack T
  have hN : 512 ≤ X.D.S := by omega
  have hF := A.mem.scr
  have hcm := hF.2.2.2.2.2.2.2.2.1
  have hcn := hF.2.2.2.2.2.2.2.2.2
  have hfs : ∀ q, InRange (fr X.m0 0) 520 q → scratchRet X.m0 X.D.S q := fun q hq => frame_in h0 hN hq
  have hfm : Mapped st.data.dmem (fr X.m0 0) 520 := fun i hi =>
    A.mem.stk_map (hfs _ (ProverAsm.Runtime.inRange_ofLt hi))
  have hac := frame_apart h0 hN (b := cellOf X.D X.c) (n := scratchCellBytes) (by decide) fun q hq h =>
    A.mem.cell T hq (.inr (.inr h))
  have hwf : (envT X.m0 (cellOf X.D X.c) st.data).WFRo := by
    refine Env.wf_of_ro ⟨⟨hfm, frame_nw h0 hN⟩, ⟨hcm, hcn⟩, trivial⟩ fun r r' b b' n n' hr hne h1 h2 => ?_
    have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    have hr2' : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    rcases (show r = 0 ∨ (r = 1 ∧ r' = 0) by omega) with rfl | ⟨rfl, rfl⟩
    · exact absurd List.mem_cons_self hr
    · cases h1
      cases h2
      unfold Apart at hac ⊢
      omega
  have hb0 : (envT X.m0 (cellOf X.D X.c) st.data).regions[0]? = some (fr X.m0 0, 520) := rfl
  have hb1 : (envT X.m0 (cellOf X.D X.c) st.data).regions[1]? = some (cellOf X.D X.c, scratchCellBytes) := rfl
  have word : ∀ w ∈ keptWords X.y X.m0 (cellOf X.D X.c), (envT X.m0 (cellOf X.D X.c) st.data).load 0 w.1 8 = w.2 :=
    fun w hw => (frame_load (m0 := X.m0) hb0 (A.loop.words w (by
      simp only [winWords, List.mem_cons]
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr hw))))))))).trans (ProverX64V3Clmul.Trace.ofNat_toNat' _)
  have hm0 : Match (envT X.m0 (cellOf X.D X.c) st.data) sT st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = fr X.m0 0 + BitVec.ofInt 64 8
      rw [show reg st.data .rsp = _ from A.rsp]
      exact (fr_add X.m0 0 8).symm
    · show (envT X.m0 (cellOf X.D X.c) st.data).load 0 152 8 = cellOf X.D X.c + BitVec.ofInt 64 0
      rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
      exact word (152, cellOf X.D X.c) (by simp [keptWords])
  -- the return address
  have hret : Int64.ofBitVec ((envT X.m0 (cellOf X.D X.c) st.data).load 0 512 8) = retOf X.m0 := by
    have hm : Mapped X.m0.dmem (rspOf X.m0) 8 := fun j hj => by
      rw [← A.loop.ret j hj, ← fr_top, fr_add]
      have h := hfm (512 + j) (by omega)
      rwa [fr_add, Nat.zero_add] at h
    have e : (envT X.m0 (cellOf X.D X.c) st.data).load 0 512 8 = (retOf X.m0).toBitVec :=
      ReservePcsSeg.load_w8 hb0 (by
        rw [fr_add, Nat.zero_add, fr_top]
        exact (ReservePcsSeg.W8.of_ret hm).move fun j hj => A.loop.ret j hj)
    rw [e]
    exact Int64.ofBitVec_toBitVec _
  have hflag : backS.eval (envT X.m0 (cellOf X.D X.c) st.data) = 0#64 := by
    have e : (envT X.m0 (cellOf X.D X.c) st.data).load 1 0 8 = BitVec.ofNat 64 (2 ^ 64 - 1) :=
      ProverX64V3Clmul.Trace.eval_load (by
        show WordAt st.data.dmem (cellOf X.D X.c + BitVec.ofNat 64 0) 8 _
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact hF.1)
    show BinOp.apply .add .W64 ((envT X.m0 (cellOf X.D X.c) st.data).load 1 0 8) (BitVec.ofNat 64 1) = _
    rw [ProverX64V3Clmul.Trace.add_apply, e]
    decide
  -- a leaf
  have fin : ∀ (S : SState) (s : MachineState), Match (envT X.m0 (cellOf X.D X.c) st.data) S s.data →
      backOk S = true → s.pc = Int64.ofBitVec ((envT X.m0 (cellOf X.D X.c) st.data).load 0 512 8) →
      SrcRet X st.data.dmem s := by
    intro S s hm hok hpc
    simp only [backOk, Bool.and_eq_true] at hok
    obtain ⟨⟨⟨hpop, hwi⟩, hkeep⟩, hwr⟩ := hok
    have pop : ∀ (g : Reg64) (e : Sym), (g, e) ∈ popSyms →
        reg s.data g = e.eval (envT X.m0 (cellOf X.D X.c) st.data) := fun g e hmem =>
      hm.regs g e (of_decide_eq_true (List.all_eq_true.mp hpop (g, e) hmem))
    have hkept : Kept st.data.dmem s.data.dmem := hm.kept_ro hwf
    have hsame : SameOutside st.data.dmem s.data.dmem (InRange (cellOf X.D X.c) scratchCellBytes) := fun q hq => by
      refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf hwi fun r hr b sz hb hin => hq ?_
      obtain rfl := List.mem_singleton.mp hr
      rw [hb1] at hb
      cases hb
      exact hin
    have hw0 : WordAt s.data.dmem (cellOf X.D X.c) 8 0 := by
      have h := wrote_word hm hb1 (o := 0) (by decide) hwr hflag
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    have hF' : ScratchF s.data.dmem (cellOf X.D X.c) X.line 0 X.len :=
      hF.setFlag hkept (R := fun q => s.data.dmem.get? q ≠ st.data.dmem.get? q) (fun q hq => Classical.not_not.mp hq)
        (fun i h8 hi hne => hne (keep_byte hm hb1 hkeep hi (by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro ab rfl
          simp only
          omega))) hw0
    refine ⟨hpc.trans hret, ?_, fun g hg => ?_, hm.df.trans A.df, hF'.scratchAt, hkept, hsame⟩
    · refine (pop .rsp (.ptr 0 520) (by simp [popSyms])).trans ?_
      show fr X.m0 0 + BitVec.ofInt 64 520 = _
      rw [← fr_top, fr_add]
      exact fr_add X.m0 0 520
    · have back : ∀ (o : Nat) (r : Reg64), (r, Sym.load 0 o 8) ∈ popSyms →
          (o, reg X.m0 r) ∈ keptWords X.y X.m0 (cellOf X.D X.c) → reg s.data r = reg X.m0 r := fun o r h1 h2 =>
        (pop r _ h1).trans (word (o, reg X.m0 r) h2)
      have b1 := back 464 .rbx (by simp [popSyms]) (by simp [keptWords])
      have b2 := back 472 .r12 (by simp [popSyms]) (by simp [keptWords])
      have b3 := back 480 .r13 (by simp [popSyms]) (by simp [keptWords])
      have b4 := back 488 .r14 (by simp [popSyms]) (by simp [keptWords])
      have b5 := back 496 .r15 (by simp [popSyms]) (by simp [keptWords])
      have b6 := back 504 .rbp (by simp [popSyms]) (by simp [keptWords])
      cases g <;> first
        | assumption
        | exact absurd hg (by decide)
  have hcell : ∀ q, InRange (cellOf X.D X.c) scratchCellBytes q → X.Wr q := fun q hq =>
    .inr (.inr (.inl ⟨trivial, hq⟩))
  refine toRun (walk_thenAcc hk wTail hwf ⟨trivial, trivial, trivial⟩ (fun r b n hb i hi => ?_)
    (fun r b n hb hr i hi => ?_) B.pc hm0 ⟨?_, ?_, trivial⟩)
  · rcases r with _ | _ | r
    · cases hb
      exact (SrcCx.stk_acc (hfs _ (ProverAsm.Runtime.inRange_ofLt hi))).1
    · cases hb
      exact .inr (.inr (hcell _ (ProverAsm.Runtime.inRange_ofLt hi)))
    · simp [envT, Env.ofMachine] at hb
  · rcases r with _ | _ | r
    · exact absurd List.mem_cons_self hr
    · cases hb
      exact hcell _ (ProverAsm.Runtime.inRange_ofLt hi)
    · simp [envT, Env.ofMachine] at hb
  · rintro s ⟨hm, -, hpc⟩
    exact .done _ (fin _ s hm wTail_ok hpc)
  · rintro s ⟨hm, -, hpc⟩
    exact .done _ (fin _ s hm wTail_ok hpc)

end

#guard_axioms src_task_run
#guard_axioms src_tasks_run
#guard_axioms src_tail_run

end ProverX64V3Clmul.Ntt.GatheredRun
