module

public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Cut
public import ProverAsm.Commit.X64.Merkle.Eval
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.FailDrop
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.FailDrop

/-!
# `segments::run`'s tail (x86-64): the two ways to it

- **The failed dispatch** (`fail_to_tail`): from `Fail` (4355) RBP and RBX are cleared, to 4693.
- **The merged dispatch** (`fin_to_tail`): from 4679, `finish` done, the outputs are dropped
  (`drop_glue::<Out>` of each, the count in the frame's word `16`), BPL and BL are set, to 4693.

Both end at the tail's cut `TailAt`. The function's blocks are the named ones (`OwnHeld`) there, none an
output's (`DropPost`), so `Carry` follows (`DropPost.carry`); `StatOff` is part of `Sofar`
(`StatOff.of_sofar`).

Open hypothesis: `drop_glue::<Out>`'s contract (`OutDropSpec`), of `fin_to_tail`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Leave

open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut Dispatch RunSegs SegsCountRows reach
  segmentCount execDriver segMachine)
open ProverX64V3Clmul.Hints (GPowHdr GPowAt TableMem)
open ProverX64V3Clmul.Execute.SegmentsRun (code jumpTargets)
open ProverX64V3Clmul.Execute.Ends (LSpec LeafIs meets walk_meets leaf_pc)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.SegRun (slot outBytes OutDropSpec)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge
open ProverX64V3Clmul.KeccakGkr (apart_of_pairwise)
open ProverX64V3Clmul.Trace (ofNat_toNat')

@[expose] public section

/-- 4355's shape: RBP cleared. -/
def failSp : List LSpec := [⟨[], .at 4693, [], [(.rsp, .ptr 0 8), (.rbp, .lit 0)]⟩]

/-- No output: the outputs' base is their end. -/
def cNoOuts : SBool := .cmp .eq .W64 (.load 0 32 8) (.load 0 112 8)

/-- 4679's shapes: no output; the loop. -/
def finSp : List LSpec :=
  [⟨[(cNoOuts, true)], .at 4690, [], [(.rsp, .ptr 0 8)]⟩,
    ⟨[(cNoOuts, false)], .at 4684, [], [(.rsp, .ptr 0 8), (.rbx, .load 0 32 8)]⟩]

/-- The outputs left, one fewer, in the frame's word `16`. -/
def lessM : Sym := .bin .sub .W64 (.load 0 24 8) (.lit 1)

/-- That was the last. -/
def cLastM : SBool := .cmp .eq .W64 lessM (.lit 0)

/-- After the loop's call: the next output; the end. -/
def finRetSp : List LSpec :=
  [⟨[(cLastM.not, true)], .at 4684, [⟨0, 24, 8, lessM⟩], [(.rsp, .ptr 0 8), (.rbx, nextS .rbx)]⟩,
    ⟨[(cLastM.not, false)], .at 4690, [⟨0, 24, 8, lessM⟩], [(.rsp, .ptr 0 8)]⟩]

/-- 4690's shape: BPL set. -/
def setSp : List LSpec :=
  [⟨[], .at 4693, [], [(.rsp, .ptr 0 8), (.rbp, .bin .merge .W8 (.reg .rbp) (.lit 1))]⟩]

/-- The frame's word the loop writes. -/
def finW : List (Nat × Nat) := [(16, 8)]

/-- **`finish` is done** (4679, `.LBB485_752`), the outputs not yet dropped: the objects hold `w`, the
dispatch's result, with the segments' steps `es''`, the emits of their rows; every output is `Some`
(`SomeAt`), its blocks the function's (`OutsHeld`); the frame's words: `24` the outputs' base, `104`
their end, `16` their count. -/
structure FinDone [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState)
    (tb : Option GPowHdr) (st : MachineState) : Prop where
  base : Base c 4679 σ (bl ++ own) tb st
  pass : ∃ v, Pass c s t p n v ∧ yp = (execDriver c.plan).prepare v (reach p n)
  passE : PassE c p n yp es'
  slots : ∃ it, HeadSlots c it st.data.dmem
  env : RunEnv c σ tb st.data.dmem
  model : ∃ w es'', Dispatch (segMachine c.plan) p (Pass.bs n c.threads) yp (some w) ∧
    ObjsHeld c σ tb st.data.dmem w (c.es0 ++ es' ++ es'') bl ∧
    ∃ s' gs rows, RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) ∧
      SegsCountRows c.plan c.prog p (Pass.bs n c.threads) (segmentCount n c.threads) 0 yp s'
        (fun _ ↦ 0) rows ∧ es'' = rows.map (·.emit)
  outs : ∃ (ob : BitVec 64) (obl : Nat → List Region),
    (ob, outBytes * segmentCount n c.threads) ∈ own ∧
    OutsHeld c yp own ob obl (segmentCount n c.threads) st.data.dmem ∧
    (∀ j < segmentCount n c.threads, SomeAt c ob obl st.data.dmem j) ∧
    WordAt st.data.dmem (c.R + 24#64) 8 ob.toNat ∧
    WordAt st.data.dmem (c.R + 104#64) 8 (slot ob (segmentCount n c.threads)).toNat ∧
    WordAt st.data.dmem (c.R + 16#64) 8 (segmentCount n c.threads)
  ownLive : ∀ b ∈ own, b ∈ σ.live ∧ 0 < b.2
  disj : Disjoint (bl ++ own)

end

section
set_option Elab.async false

sym_walk wFail := run code jumpTargets [4693] 4355 frS
sym_walk wFin := run code jumpTargets [4684, 4690] 4679 frS
sym_walk wFinLoop := run code jumpTargets [4684, 4690] 4684 frS
sym_walk wFinRet := run code jumpTargets [4684, 4690] 4687 frS
sym_walk wSet := run code jumpTargets [4693] 4690 frS

theorem fail_meets : ∃ lv, run code jumpTargets [4693] 4355 frS = some lv ∧
    meets lv failSp = true := ⟨_, wFail, by decide⟩

theorem fin_meets : ∃ lv, run code jumpTargets [4684, 4690] 4679 frS = some lv ∧
    meets lv finSp = true := ⟨_, wFin, by decide⟩

theorem finLoop_meets : ∃ lv, run code jumpTargets [4684, 4690] 4684 frS = some lv ∧
    meets lv (firstSp 4687) = true := ⟨_, wFinLoop, by decide +kernel⟩

theorem finRet_meets : ∃ lv, run code jumpTargets [4684, 4690] 4687 frS = some lv ∧
    meets lv finRetSp = true := ⟨_, wFinRet, by decide⟩

theorem set_meets : ∃ lv, run code jumpTargets [4693] 4690 frS = some lv ∧
    meets lv setSp = true := ⟨_, wSet, by decide⟩

end

public section

variable [Host] {c : Ctx} {s t yp w : WalkState GPow} {p : Prediction Arg} {n i : Nat}
  {es es' : List ProverAsm.Model.Trace.Emit} {bl own lv : List Region} {σ : RtState}
  {tb : Option GPowHdr} {d : DataMem} {st st' : MachineState}

/-! ## The cut's facts -/

/-- **`StatOff` is part of `Sofar`.** -/
theorem StatOff.of_sofar (h : Sofar c σ lv tb d) : StatOff c tb d :=
  ⟨fun q hq ↦ (h.image q hq).2, h.dispOff.1, h.dispOff.2⟩

/-- **`Carry` where the outputs are dropped** (`DropPost`). -/
theorem DropPost.carry (h : DropPost c yp n i w es bl own σ tb st) (hgo : GoOk c yp (c.es0 ++ es'))
    (hn : segmentCount n c.threads ≠ 0) :
    ∃ buf, Carry c yp (c.es0 ++ es') bl own buf [] σ tb st.data.dmem := by
  obtain ⟨hh, buf, hH, h24, h192, ecap⟩ := h.held
  have hla := h.base.sofar.apart
  have hsub : ∀ b ∈ hh.all yp.1.g buf, b ∈ own := fun b hb ↦ (hH.mem b).mpr (.inl hb)
  obtain ⟨hdb, -, hdx⟩ := LoopEntry.disjoint_append_iff.mp h.disj
  have hall : Disjoint (hh.all yp.1.g buf) :=
    ⟨fun b hb ↦ (hla.2.2 b (h.ownLive b (hsub b hb)).1).2.1, hH.nodup.imp_of_mem fun ha hb hne ↦
      apart_of_pairwise hla.2.1 (h.ownLive _ (hsub _ ha)).1 (h.ownLive _ (hsub _ hb)).1 hne⟩
  refine ⟨buf, h.env, .of_sofar h.base.sofar, hgo, hH.len, hH.flag, hh, ⟨hH.table, hH.pages, hH.cursors,
    hH.steps, hH.args, ⟨h192, ecap ▸ hn⟩, h24, hH.bounds⟩, fun b ↦ ?_, ?_⟩
  · rw [hH.mem b, or_false]
    simp only [Hdrs.all, List.mem_append, List.not_mem_nil, or_false]
  · rw [List.append_nil]
    exact LoopEntry.disjoint_append_iff.mpr ⟨hdb, hall, fun a ha b hb ↦ hdx a ha b (hsub b hb)⟩

/-- `DropPost` at another directive, memory the same. -/
theorem DropPost.move (h : DropPost c yp n i w es bl own σ tb st) {i' : Nat} (hat : c.At i' st')
    (hdf : st'.data.df = false) (hd : st'.data.dmem = st.data.dmem) :
    DropPost c yp n i' w es bl own σ tb st' := by
  obtain ⟨⟨-, -, h1, h2⟩, h3, h4, h5, h6, h7, h8⟩ := h
  rw [← hd] at h1 h2 h3 h4 h5 h8
  exact ⟨⟨hat, hdf, h1, h2⟩, h3, h4, h5, h6, h7, h8⟩

/-- The frame's environment at a cut. -/
theorem base_wf {st : MachineState} (h : Base c i σ lv tb st) (r : Nat) :
    (frEnv c st.data r).WFRo := by
  have hso := h.sofar
  refine frEnv_wf ⟨fun j hj ↦ hso.stack_mapped (hso.frame_stack
    (ProverAsm.Commit.X64.inRange_add _ hj)), ?_⟩
  obtain ⟨-, hR8, -, h1, h2⟩ := hso.toNats
  have hn := segRunFrame_eq
  unfold NoWrap at h2 ⊢
  rw [hR8]
  omega

/-- A pass dispatches to some segment. -/
theorem segs_ne (h : ∃ v, Pass c s t p n v ∧ yp = (execDriver c.plan).prepare v (reach p n)) :
    segmentCount n c.threads ≠ 0 := by
  obtain ⟨v, hv, -⟩ := h
  have := (ProverAsm.Model.Segments.prep_segs hv.prep).1
  omega

/-! ## The failed dispatch -/

/-- **The failed dispatch's way to the tail** (4355 to 4693): `TailAt` with BPL `0`. -/
theorem fail_to_tail (hp : Placed code c.k) (h : Fail c s t yp p n es' bl own σ tb st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ buf, TailAt c s t yp p n es' bl own buf σ tb st') st := by
  obtain ⟨w, es'', hobj⟩ := h.objs
  have hP : DropPost c yp n 4355 w (c.es0 ++ es'') bl own σ tb st :=
    ⟨h.base, h.slots, h.env, hobj, h.ownLive, h.disj, h.held⟩
  have hwf := base_wf h.base 0
  refine walk_meets hp fail_meets hwf (r := 0) rfl rfl h.base.at'.1 (frEnv_match h.base.at'.2)
    fun sp hsp lf st1 his hl ↦ ?_
  obtain ⟨hM, -, hpc1⟩ := hl
  simp only [failSp, List.mem_cons, List.not_mem_nil, or_false] at hsp
  subst hsp
  have hP1 : DropPost c yp n 4693 w (c.es0 ++ es'') bl own σ tb st1 :=
    DropPost.move hP ⟨leaf_pc his rfl hpc1,
      (his.reg hM (r := .rsp) (v := .ptr 0 8) (by simp)).trans (frEnv_rsp _ _)⟩
      (hM.df.trans h.base.df) (hM.dmem_eq_ro hwf his.2.2.1)
  obtain ⟨buf, hT⟩ := DropPost.carry hP1 h.passE.1 (segs_ne h.pass)
  refine .done _ ⟨buf, hP1.base, h.pass, h.passE, hP1.slots, hT,
    .inl ⟨?_, h.failed, w, es'', hP1.objs⟩⟩
  rw [his.reg hM (r := .rbp) (v := .lit 0) (by simp)]
  rfl

/-! ## The merged dispatch -/

variable {L : Nat} {ob : BitVec 64} {obl : Nat → List Region}

/-- **The loop** (4684): outputs `i` to `L - 1` dropped, those below `i` before, the count left in the
frame's word `16`; to 4690. -/
theorem fin_loop (hp : Placed code c.k) (hX : DropSite c L ob obl [] lv σ tb d)
    (hdrop : OutDropSpec c.KS c.rt (c.S + WalkMem.walkFrame)) (hsome : ∀ j < L, SomeAt c ob obl d j) :
    ∀ (n i : Nat) (st : MachineState), i + (n + 1) = L → st.pc = Host.addrOf (c.k + 4684) →
      reg st.data .rbx = slot ob i → WordAt st.data.dmem (c.R + 16#64) 8 (n + 1) →
      Dropped c finW L ob obl [] σ d (fun t ↦ t < i) st.data →
      Eventually (step1 Host.exe) (fun st' ↦ AtAllocFailure st' ∨ (st'.pc = Host.addrOf (c.k + 4690) ∧
        Dropped c finW L ob obl [] σ d (fun t ↦ t < L) st'.data)) st := by
  have hL64 := hX.lt64
  have hW : Below finW := by decide
  have hwB : ∀ w ∈ finW, 0 < w.2 ∧ w.1 + w.2 ≤ 2448 := by decide
  intro n
  induction n with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    intro i st hin hpc hbx h16 hD
    have hi : i < L := by omega
    have hnext : ∀ b, (∃ t < L, (t < i ∨ t = i) ∧ b ∈ obl t) ↔ ∃ t < L, t < i + 1 ∧ b ∈ obl t :=
      fun b ↦ ⟨fun ⟨t, ht, h1, hb⟩ ↦ ⟨t, ht, by omega, hb⟩, fun ⟨t, ht, h1, hb⟩ ↦
        ⟨t, ht, by omega, hb⟩⟩
    have hF := hD.frame_mapped hX
    have hwf : (frEnv c st.data 4687).WFRo := frEnv_wf hF
    refine walk_meets hp finLoop_meets hwf (r := 4687) rfl (by simp [Ends.callsTo, firstSp]) hpc
      (frEnv_match hD.rsp) fun sp hsp lf st1 his hl ↦ ?_
    obtain ⟨hM, -, hpc1⟩ := hl
    simp only [firstSp, List.mem_cons, List.not_mem_nil, or_false] at hsp
    subst hsp
    obtain ⟨hr1, hk1, hs1⟩ := call_leaf (m := st.data) hwf rfl rfl hF.2 his hM rfl (by simp)
    rw [his.2.1] at hpc1
    refine (hD.dropW hX hW hdrop hi (Nat.lt_irrefl i) (hsome i hi) hpc1.1 hpc1.2 hr1
      (hM.df.trans hD.df) ((his.reg hM (r := .rdi) (v := .reg .rbx) (by simp)).trans hbx) hk1
      hs1).bind fun st2 h2 ↦ ?_
    rcases h2 with h2 | ⟨hpc2, hsv, hD2, hkw⟩
    · exact .done _ (.inl h2)
    have hF2 := hD2.frame_mapped hX
    have hwf2 : (frEnv c st2.data 0).WFRo := frEnv_wf hF2
    have hbx2 : reg st2.data .rbx = slot ob i :=
      (hsv .rbx rfl).trans ((his.reg hM (r := .rbx) (v := .reg .rbx) (by simp)).trans hbx)
    have h162 := frame_load (frEnv_base st2.data 0) (o := 16) (hkw 16 _ (by decide) h16)
    have evL := (congrArg (BinOp.apply .sub .W64 · (BitVec.ofNat 64 1)) h162).trans (less_apply _)
    refine walk_meets hp finRet_meets hwf2 (r := 0) rfl rfl hpc2
      (frEnv_match hD2.rsp) fun sp hsp lf st3 his3 hl3 ↦ ?_
    obtain ⟨hM3, hc3, hpc3⟩ := hl3
    have hc3' := his3.conds hc3
    -- the leaf's write: the count
    have hkeep : sp.mem = [⟨0, 24, 8, lessM⟩] → (.rsp, .ptr 0 8) ∈ sp.regs →
        Dropped c finW L ob obl [] σ d (fun t ↦ t < i + 1) st3.data := fun hmem hrsp ↦ by
      have hs3 : SameOutside st2.data.dmem st3.data.dmem (InWords c finW) :=
        within_words hM3 hwf2 rfl hF2.2 hwB (by unfold writesWithin; rw [his3.2.2.1, hmem]; decide)
      have hk3 : Kept st2.data.dmem st3.data.dmem := hM3.kept_ro hwf2
      obtain ⟨bs, σ', hbs, D⟩ := hD2.run
      have kw : ∀ {o v : Nat}, o + 8 ≤ 2448 → OffW finW o 8 →
          WordAt st2.data.dmem (c.R + BitVec.ofNat 64 o) 8 v →
          WordAt st3.data.dmem (c.R + BitVec.ofNat 64 o) 8 v := fun ho hav hw ↦
        WordAt.of_agree hw fun _ hj ↦ hs3 _ (frameW_off hX.sofar hW ho hav hj)
      exact ⟨(his3.reg hM3 hrsp).trans (frEnv_rsp _ _), hM3.df.trans hD2.df, ⟨bs, σ', fun b ↦
        (hbs b).trans (or_congr_right (hnext b)), D.write hX hW (hX.bs_lv hbs) hk3 hs3 fun _ hp ↦ .inr hp⟩,
        kw (o := 24) (by decide) (by decide) hD2.base, kw (o := 104) (by decide) (by decide) hD2.stop,
        kw (o := 192) (by decide) (by decide) hD2.cap⟩
    simp only [finRetSp, List.mem_cons, List.not_mem_nil, or_false] at hsp
  · -- the last one
    have ev : cLastM.eval (frEnv c st2.data 0) = true := by
      show CmpOp.apply .eq .W64 (lessM.eval (frEnv c st2.data 0)) (BitVec.ofNat 64 0) = true
      rw [show lessM.eval (frEnv c st2.data 0) = BitVec.ofNat 64 0 from evL]
      rfl
    rcases hsp with rfl | rfl
    · have h : (!cLastM.eval (frEnv c st2.data 0)) = true := hc3'.1
      rw [ev] at h
      cases h
    · have hD3 := hkeep rfl (by simp)
      rw [show i + 1 = L by omega] at hD3
      exact .done _ (.inr ⟨leaf_pc his3 rfl hpc3, hD3⟩)
  · -- more follow
    have ev : cLastM.eval (frEnv c st2.data 0) = false := by
      show CmpOp.apply .eq .W64 (lessM.eval (frEnv c st2.data 0)) (BitVec.ofNat 64 0) = false
      rw [show lessM.eval (frEnv c st2.data 0) = BitVec.ofNat 64 (n + 1) from evL,
        ProverX64V3Clmul.Trace.eq_apply (by omega) (by decide)]
      exact decide_eq_false (Nat.succ_ne_zero n)
    rcases hsp with rfl | rfl
    · refine ih (i + 1) st3 (by omega) (leaf_pc his3 rfl hpc3) ?_ ?_ (hkeep rfl (by simp))
      · refine (his3.reg hM3 (r := .rbx) (v := nextS .rbx) (by simp)).trans ?_
        show BinOp.apply .add .W64 (BitVec.ofNat 64 584) (reg st2.data .rbx) = _
        rw [hbx2, ProverX64V3Clmul.Trace.add_apply, BitVec.add_comm, slot_succ]
      · exact frame_written (o := 16) (k := 8) hM3 rfl his3.2.2.1 (by decide) List.mem_cons_self
          (by decide) evL (by omega) (by omega)
    · have h : (!cLastM.eval (frEnv c st2.data 0)) = false := hc3'.1
      rw [ev] at h
      cases h

/-- **The merged dispatch's way to the tail** (4679 to 4693), `finish` done (`FinDone`): the outputs are
dropped; `TailAt` with BPL `1`; or the machine stops. -/
theorem fin_to_tail (hp : Placed code c.k) (hL : Layout c)
    (hdrop : OutDropSpec c.KS c.rt (c.S + WalkMem.walkFrame))
    (h : FinDone c s t yp p n es' bl own σ tb st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtAllocFailure st' ∨
      ∃ own' buf σ', TailAt c s t yp p n es' bl own' buf σ' tb st') st := by
  obtain ⟨hbase, hpass, hpassE, hslots, henv, ⟨w, es'', hdisp, hobj, hrows⟩,
    ⟨ob, obl, hob, hO, hsome, h24, h104, h16⟩, hown, hdisj⟩ := h
  have hso := hbase.sofar
  have hn := segs_ne hpass
  have hX : DropSite c (segmentCount n c.threads) ob obl [] (bl ++ own) σ tb st.data.dmem :=
    .of_held hso henv (fun _ h ↦ List.mem_append_right _ h) hob hO (fun _ h ↦ (List.not_mem_nil h).elim)
      (fun _ h ↦ (List.not_mem_nil h).elim) fun _ _ ⟨_, h, _⟩ ↦ List.not_mem_nil h
  have hwf := base_wf hbase 0
  have e24 : (Sym.load 0 32 8).eval (frEnv c st.data 0) = slot ob 0 :=
    ((frame_load (frEnv_base st.data 0) (o := 24) h24).trans (ofNat_toNat' _)).trans (slot_zero ob).symm
  have evN : cNoOuts.eval (frEnv c st.data 0) = false := by
    show CmpOp.apply .eq .W64 ((Sym.load 0 32 8).eval (frEnv c st.data 0))
      ((Sym.load 0 112 8).eval (frEnv c st.data 0)) = _
    rw [e24, show (Sym.load 0 112 8).eval (frEnv c st.data 0) = slot ob (segmentCount n c.threads) from
      (frame_load (frEnv_base st.data 0) (o := 104) h104).trans (ofNat_toNat' _), eq64_apply]
    exact decide_eq_false fun e ↦ hn (slot_inj hX.low (Nat.zero_le _) (Nat.le_refl _) e).symm
  refine walk_meets hp fin_meets hwf (r := 0) rfl rfl hbase.at'.1 (frEnv_match hbase.at'.2)
    fun sp hsp lf st1 his hl ↦ ?_
  obtain ⟨hM, hc, hpc1⟩ := hl
  have hc' := his.conds hc
  simp only [finSp, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl
  · exact absurd (evN.symm.trans hc'.1) (by decide)
  have hd1 : st1.data.dmem = st.data.dmem := hM.dmem_eq_ro hwf his.2.2.1
  obtain ⟨m, hm⟩ : ∃ m, 0 + (m + 1) = segmentCount n c.threads :=
    ⟨segmentCount n c.threads - 1, by omega⟩
  have hD : Dropped c finW (segmentCount n c.threads) ob obl [] σ st.data.dmem (fun t ↦ t < 0) st1.data := by
    refine ⟨(his.reg hM (r := .rsp) (v := .ptr 0 8) (by simp)).trans (frEnv_rsp _ _),
      hM.df.trans hbase.df, ⟨[], σ, fun b ↦ by simp, ?_⟩, ?_, ?_, ?_⟩ <;> rw [hd1]
    · exact Drops.start hX
    · exact h24
    · exact h104
    · exact hO.cap
  refine (fin_loop hp hX hdrop hsome m 0 st1 hm (leaf_pc his rfl hpc1)
    ((his.reg hM (r := .rbx) (v := .load 0 32 8) (by simp)).trans e24)
    (by rw [hd1, ← Nat.zero_add (m + 1), hm]; exact h16) hD).bind fun st2 h2 ↦ ?_
  rcases h2 with h2 | ⟨hpc2, hD2⟩
  · exact .done _ (.inl h2)
  obtain ⟨own', σ', -, hP⟩ := hD2.post hL (by decide) (by decide) (by decide) hX
    (fun x ↦ by simp) hbase.saved hslots hO.sub
    (fun y hy z hz ↦ (List.pairwise_append.mp hdisj.2).2.2 y hy z (hz.resolve_right List.not_mem_nil))
    (fun _ h ↦ (List.not_mem_nil h).elim) hown hdisj hO.held hobj (fun i hi ↦ .inl hi) hpc2
  -- BPL
  have hwf2 := base_wf hP.base 0
  refine walk_meets hp set_meets hwf2 (r := 0) rfl rfl hP.base.at'.1 (frEnv_match hP.base.at'.2)
    fun sp hsp lf st3 his3 hl3 ↦ ?_
  obtain ⟨hM3, -, hpc3⟩ := hl3
  simp only [setSp, List.mem_cons, List.not_mem_nil, or_false] at hsp
  subst hsp
  have hP3 : DropPost c yp n 4693 w (c.es0 ++ es' ++ es'') bl own' σ' tb st3 :=
    DropPost.move hP ⟨leaf_pc his3 rfl hpc3,
      (his3.reg hM3 (r := .rsp) (v := .ptr 0 8) (by simp)).trans (frEnv_rsp _ _)⟩
      (hM3.df.trans hP.base.df) (hM3.dmem_eq_ro hwf2 his3.2.2.1)
  obtain ⟨buf, hT⟩ := DropPost.carry hP3 hpassE.1 hn
  refine .done _ (.inr ⟨own', buf, σ', hP3.base, hpass, hpassE, hP3.slots, hT,
    .inr ⟨?_, w, es'', hdisp, hP3.objs, hrows⟩⟩)
  rw [his3.reg hM3 (r := .rbp) (v := .bin .merge .W8 (.reg .rbp) (.lit 1)) (by simp)]
  show ((reg st2.data .rbp).replaceLow (low .W8 (BitVec.ofNat 64 1))).setWidth 8 = 1#8
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, ProverAsm.Commit.X64.Merkle.toNat_replaceLow8, toNat_low]
  simp only [Width.bits, BitVec.toNat_ofNat]
  omega

end

#guard_axioms fail_to_tail
#guard_axioms fin_to_tail

end ProverX64V3Clmul.Execute.SegRun.Top.Leave
