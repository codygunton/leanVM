module

public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.Task
import ProverX64V3Clmul.KeccakGkr.Skip.EffectWrite
import ProverAsm.Heavy
public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.Pay
public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.RowStage
public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.Sums

/-!
# The claim's tasks on the machine (x86-64)

- `lay_call` (`123 → 124`): the call of `Witness::layer`. `slt_step` (`124 → 128`): the slot's payloads. `fin_step` (`1863 → 84`, `1869`): the next task, or the claim's end.
- `rowsOf_congr`: the rows read only the payloads of positions below `1600`, which each task writes; so a task's effect is `partTask`, whatever the payloads' block held.
- `task_step`: a task. `task_loop` (`84 → 1869`): the claim's tasks.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Buckets

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr.ProverPartClosure1
open ProverAsm.Runtime hiding Conf Placed
open ProverAsm.Runtime.X64 (Conf)
open ProverX64V3Clmul.KeccakGkr.Skip (wordAt)
open ProverAsm.Model.KeccakGkr.Callees
open ProverAsm.FieldE (F192 F192Unreduced)

public section

/-! ## The model -/

theorem foldl_congr_mem {α β : Type} {f g : β → α → β} : ∀ (l : List α) (b : β), (∀ x ∈ l, ∀ b, f b x = g b x) → l.foldl f b = l.foldl g b
  | [], _, _ => rfl
  | a :: l, b, h => by
    rw [List.foldl_cons, List.foldl_cons, h a List.mem_cons_self b]
    exact foldl_congr_mem l _ fun x hx ↦ h x (List.mem_cons_of_mem _ hx)

/-- **The rows read the payloads below `1600`.** -/
theorem rowsOf_congr {ord st : ℕ → ℕ → ℕ} (h : ∀ dg < 24, (∀ v < 256, st dg v ≤ st dg (v + 1)) ∧ st dg 256 ≤ 1600 ∧ ∀ p < 1600, ord dg p < 1600) {pl pl' : ℕ → Part}
    (hp : ∀ j < 1600, pl j = pl' j) {r : ℕ} (hr : r < 192) : rowsOf ord st pl r = rowsOf ord st pl' r := by
  obtain ⟨h1, h2, h3⟩ := h (r / 8) (by omega)
  have hle : ∀ n v, v + n = 256 → st (r / 8) v ≤ 1600 := by
    intro n
    induction n with
    | zero => intro v hv; obtain rfl : v = 256 := by omega
              exact h2
    | succ n ih => intro v hv; exact Nat.le_trans (h1 v (by omega)) (ih (v + 1) (by omega))
  have hb : ∀ v < 256, bucketW pl (ord (r / 8)) (st (r / 8)) v = bucketW pl' (ord (r / 8)) (st (r / 8)) v := fun v hv ↦ by
    refine foldl_congr_mem _ _ fun i hi b ↦ ?_
    have hi := List.mem_range.1 hi
    have := hle (256 - (v + 1)) (v + 1) (by omega)
    rw [hp _ (h3 _ (by omega))]
  have hl : lowHighW pl (ord (r / 8)) (st (r / 8)) = lowHighW pl' (ord (r / 8)) (st (r / 8)) := by
    refine foldl_congr_mem _ _ fun hh hi b ↦ ?_
    have hi := List.mem_range.1 hi
    have e : (List.range 16).foldl (lowStep pl (ord (r / 8)) (st (r / 8)) hh) (b.1, partZero) = (List.range 16).foldl (lowStep pl' (ord (r / 8)) (st (r / 8)) hh) (b.1, partZero) :=
      foldl_congr_mem _ _ fun l hl b ↦ by
        have hl := List.mem_range.1 hl
        unfold lowStep
        rw [hb _ (by omega)]
    unfold highStep
    rw [e]
  unfold rowsOf
  rw [hl]

/-- A task's rows, whatever the payloads' block held. -/
theorem rowsOf_task {ord st : ℕ → ℕ → ℕ} (h : ∀ dg < 24, (∀ v < 256, st dg v ≤ st dg (v + 1)) ∧ st dg 256 ≤ 1600 ∧ ∀ p < 1600, ord dg p < 1600) (Bw : ℕ → BitVec 64)
    (Pl : ℕ → Part) {r : ℕ} (hr : r < 192) : rowsOf ord st (payloadsLoop Bw Pl) r = rowsOf ord st (payloadsLoop Bw fun _ ↦ partZero) r :=
  rowsOf_congr h (fun _ hj ↦ (payloadsLoop_eq _ _ hj).trans (payloadsLoop_eq _ _ hj).symm) hr

section
variable [Host] {L : Lay} {S' k : Nat} {C : Conf} {d0 : DataMem} {E : PartEnv} {M : PartModel} {sl rb stp : BitVec 64}

theorem SumsAt.keep (hg : Geo L S' C) {s : ℕ → F192Unreduced} {d d' : DataMem} (h : SumsAt L s d) {lim : List (Nat × Nat × Nat)} (hc : Chg L S' lim d d')
    (hl : ∀ p ∈ lim, p.1 < 4 ∧ p.2.2 ≤ sz p.1 ∧ p.1 ≠ 3) : SumsAt L s d' := fun n hn j hj ↦
  (hg.w hc (i := 3) (by decide) (show 48 * n + 8 * j + 8 ≤ 73728 by omega) fun p hp ↦ ⟨(hl p hp).1, (hl p hp).2.1, fun e ↦ absurd e (hl p hp).2.2⟩).trans (h n hn j hj)

omit [Host] in
theorem wordAt_of {d : DataMem} {a v : BitVec 64} (h : WordAt d a 8 v.toNat) : wordAt d a = v := by
  unfold wordAt
  rw [h.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The call of `Witness::layer`** (`123 → 124`): the task's block. -/
theorem lay_call (B : Body L S' C k d0) (J : Jb L S' C d0 E M sl) {kL : Nat} (hpL : Placed WitnessLayer.code kL) (h16 : 16 ≤ S') {t : Nat} (ht : t < M.tasks) {s0 : MachineState}
    (h0 : At L S' k d0 123 s0) (di : reg s0.data .rdi = E.wit) (si : reg s0.data .rsi = BitVec.ofNat 64 (M.rounds.getD (t / M.held) 0))
    (dx : reg s0.data .rdx = BitVec.ofNat 64 (t % M.held)) {P : MachineState → Prop}
    (cont : ∀ s1, At L S' k d0 124 s1 → (∀ r, calleeSaved r = true → reg s1.data r = reg s0.data r) → Chg L S' [] s0.data.dmem s1.data.dmem →
      BlkAt L S' C d0 (reg s1.data .rax) (M.block t) → Eventually C.tr P s1) : Eventually C.tr P s0 := by
  refine B.callD wLay lay_ok h0 fun s1 pc1 ret1 rsp1 reg1 df1 live1 chg1 ↦ ?_
  obtain ⟨hst, -, hlow, hlow'⟩ := B.callee rsp1 df1 live1
  have e1 : reg s1.data .rdi = E.wit := (reg1 _ (by decide)).trans di
  have e2 : (reg s1.data .rsi).toNat = M.rounds.getD (t / M.held) 0 := by
    rw [reg1 _ (by decide), si, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (J.rRo _ (M.div_lt ht)).2.2
  have e3 : (reg s1.data .rdx).toNat = t % M.held := by
    rw [reg1 _ (by decide), dx, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (M.held_pos ht)) J.held_lt)
  have hmem : ∀ q, WitLayer.WitFp E.wit M.V q → s1.data.dmem.get? q = d0.get? q := fun q hq ↦ live1.fix q (J.witFp q hq).2.1
  have run := WitLayer.layer_hasR hpL h16 ⟨C.lift, fun q hq ↦ (J.witFp q hq).1, fun q hq ↦ B.geo.acc q (.inl (hlow q hq))⟩ hst e1 (by rw [e2, e3]; exact J.blk t ht)
    (WitLayer.witFrame _ _ _ _ J.wit hmem) (fun q hq hf ↦ (J.witFp q hf).2.1 (.inl (hlow q hq))) df1
  obtain ⟨m1, p1⟩ := s1
  obtain rfl : p1 = _ := pc1
  refine eventually_trans _ _ _ _ run fun s2 ⟨pc2, rsp2, w2, nw2, in2, ⟨hso, hsv⟩, df2⟩ ↦ ?_
  have hc : Chg L S' [] m1.dmem s2.data.dmem := fun q hq _ ↦ hso q fun h ↦ hq (hlow' q h)
  have hl2 := live1.step hsv.2 hc limNil_ok
  refine cont s2 ⟨pc2.trans ret1, ?_, df2, hl2⟩ (fun r hr ↦ (hsv.1 r hr).trans (reg1 r fun e ↦ by rw [e] at hr; cases hr)) (chg1.join hc) ⟨⟨by decide, nw2, fun i hi ↦ ?_⟩, fun j hj ↦ ?_⟩
  · rw [rsp2, rsp1, BitVec.sub_add_cancel]
  · exact J.witFp _ (in2 i hi)
  · have hw := w2 j hj
    rw [e2, e3] at hw
    have := wordAt_of hw
    refine Eq.trans ?_ this
    unfold wordAt
    refine congrArg _ (wordOf_congr fun u hu ↦ ?_)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (hl2.fix _ (J.witFp _ (in2 (8 * j + u) (show _ < 8 * 12800 by omega))).2.1).symm

/-- **The slot's payloads** (`124 → 128`). -/
theorem slt_step (B : Body L S' C k d0) (J : Jb L S' C d0 E M sl) {s0 : MachineState} (h0 : At L S' k d0 124 s0) (rbx : reg s0.data .rbx = sl) (rbp : reg s0.data .rbp = rb)
    {P : MachineState → Prop} (cont : ∀ s1, At L S' k d0 128 s1 → PayR L (reg s0.data .rax) rb s1.data → reg s1.data .rax = BitVec.ofNat 64 0 →
      Chg L S' [] s0.data.dmem s1.data.dmem → Eventually C.tr P s1) : Eventually C.tr P s0 := by
  let rs : List Rk := [.fx sl 72]
  have hT : sltT.Ok L S' C d0 rs := by
    refine ⟨fun q hq ↦ ?_, rfl, ?_, fun i a n h ↦ ?_, by decide⟩
    · obtain rfl := List.mem_singleton.1 hq
      exact J.ptr.rSl
    · simp [rs, Rk.Off]
    · rcases i with _ | i <;> simp [rs, sltT] at h ⊢
  refine sltT.go B.geo B.cs B.code h0.live hT (by decide) h0.rsp (fun _ h ↦ (nomatch h)) (fun q hq ↦ ?_) (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h)) (ret := 0) wSlt (fun lf hlf ↦ ?_) h0.pc
    fun lf hlf s1 hL ↦ ?_
  · obtain rfl := List.mem_singleton.1 hq
    rw [env_base (x := .fx sl 72) rfl]
    exact rbx.trans (BitVec.add_zero _).symm
  · obtain rfl := List.mem_singleton.1 hlf
    trivial
  obtain rfl := List.mem_singleton.1 hlf
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := slt_regs
  have hc := hL.same (S' := S') g2
  refine cont s1 (hL.at' rfl g1 h0.df h0.live hc limNil_ok) ⟨((hL.kr g1) .rbp (by decide) rfl).trans rbp, ?_, hL.reg g5, ?_⟩ (hL.reg g3) hc
  · exact (hL.reg g4).trans (J.ptr.rSl.ld rfl h0.live (by decide) J.slP)
  · exact (hL.reg g6).trans (J.ptr.rSl.ld rfl h0.live (by decide) J.slL)

/-- **The end of a task** (`1863 → 84`, `1869`). -/
theorem fin_step (B : Body L S' C k d0) {t e : Nat} (ht : t + 1 < 2 ^ 64) (he : e < 2 ^ 64) {s0 : MachineState} (h0 : At L S' k d0 1863 s0)
    (r12 : reg s0.data .r12 = BitVec.ofNat 64 e) (w16 : L.w s0.data.dmem 0 16 = sl) (w304 : L.w s0.data.dmem 0 304 = BitVec.ofNat 64 (t + 1)) {P : MachineState → Prop}
    (cont : ∀ s1, At L S' k d0 (if t + 1 = e then 1869 else 84) s1 → Kr [.rax, .rbx, .rdx, .r14] s0.data s1.data → reg s1.data .rbx = sl → reg s1.data .rdx = BitVec.ofNat 64 1 →
      reg s1.data .r14 = BitVec.ofNat 64 (t + 1) → Chg L S' [] s0.data.dmem s1.data.dmem → Eventually C.tr P s1) : Eventually C.tr P s0 := by
  have hT : smT2.Ok L S' C d0 [] := ⟨fun _ h ↦ (nomatch h), rfl, List.pairwise_singleton _ _, fun _ _ _ h ↦ (nomatch h), by decide⟩
  refine smT2.go B.geo B.cs B.code h0.live hT (by decide) h0.rsp (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h)) (ret := 0) wFin (fun lf hlf ↦ ?_)
    h0.pc fun lf hlf s1 hL ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> trivial
  obtain ⟨g1, g2, g3, g4, g5⟩ := fin_regs
  have l304 : Ev (smT2.env L [] s0.data 0) (.load 0 304 8) (t + 1) := (env_w (i := 0) (o := 0) (n := 320) rfl).trans w304
  have l16 : (Sym.load 0 16 8).eval (smT2.env L [] s0.data 0) = sl := (env_w (i := 0) (o := 0) (n := 320) rfl).trans w16
  have e12 : Ev (smT2.env L [] s0.data 0) (.reg .r12) e := r12
  have hS : lf.S = wFin.S0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> rfl
  rw [← hS] at g1 g2 g3 g4 g5
  have hc := hL.same (S' := S') g2
  refine cont s1 (hL.at' (i := if t + 1 = e then 1869 else 84) ?_ g1 h0.df h0.live hc limNil_ok) (hL.kr g1) ((hL.reg g3).trans l16) (hL.reg g4) ((hL.reg g5).trans l304) hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  have q := l304.eq e12 ht he
  rcases hlf with rfl | rfl
  · have := (eval_not q).symm.trans (cond1 hL.conds)
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
    rw [ite_eq_right this]
  · have := (eval_not q).symm.trans (cond1 hL.conds)
    simp only [Bool.not_eq_false', decide_eq_true_eq] at this
    rw [ite_eq_left this]

/-- The frame's words in a task. -/
@[expose] def tskF (L : Lay) (fo sl stp : BitVec 64) (t : Nat) : List (Nat × BitVec 64) :=
  (0, L.sums) :: (24, 1536#64) :: (304, BitVec.ofNat 64 (t + 1)) :: (312, BitVec.ofNat 64 t) :: tskW fo sl stp

omit [Host] in
theorem tskF_avoids {fo : BitVec 64} {t : Nat} {fl : List (Nat × Nat)}
    (h : avoids fl ([0, 24, 304, 312, 8, 16, 296] ++ (List.range 4).flatMap fun j ↦ [7584 + 8 * j, 7616 + 8 * j]) = true) : avoids fl ((tskF L fo sl stp t).map Prod.fst) = true := h

omit [Host] in
theorem tskF_mem {fo : BitVec 64} {t : Nat} : (8, fo) ∈ tskF L fo sl stp t ∧ (16, sl) ∈ tskF L fo sl stp t ∧ (296, stp) ∈ tskF L fo sl stp t ∧
    (304, BitVec.ofNat 64 (t + 1)) ∈ tskF L fo sl stp t ∧ (312, BitVec.ofNat 64 t) ∈ tskF L fo sl stp t ∧ (0, L.sums) ∈ tskF L fo sl stp t ∧ (24, 1536#64) ∈ tskF L fo sl stp t := by
  simp [tskF, tskW]

omit [Host] in
theorem tskF_masks {fo : BitVec 64} {t : Nat} {p : Nat × BitVec 64} (h : p ∈ masks) : p ∈ tskF L fo sl stp t := by simp [tskF, tskW, h]

omit [Host] in
theorem tskF_tail {fo : BitVec 64} {t : Nat} {p : Nat × BitVec 64} (h : p ∈ (304, BitVec.ofNat 64 (t + 1)) :: tskW fo sl stp) : p ∈ tskF L fo sl stp t := by
  rcases List.mem_cons.1 h with rfl | h <;> simp [tskF, *]

/-- **A task's payloads** (`84 → 493`), from whatever the payloads' block held. -/
theorem task_pay (B : Body L S' C k d0) (J : Jb L S' C d0 E M sl) {kL : Nat} (hpL : Placed WitnessLayer.code kL) (h16 : 16 ≤ S') {acc : ℕ → F192Unreduced} {t : Nat}
    (ht : t < M.tasks) {s0 : MachineState} (h : TskI L S' k d0 E.fold sl rb stp acc t s0) {P : MachineState → Prop}
    (cont : ∀ s1 bk Pl, At L S' k d0 493 s1 → PayR L bk rb s1.data → Fw L (tskF L E.fold sl stp t) s1.data.dmem → SumsAt L acc s1.data.dmem →
      PayAt L (payloadsLoop (M.block t) Pl) s1.data.dmem → Eventually C.tr P s1) : Eventually C.tr P s0 := by
  have hg := B.geo
  refine head_step B J ht h fun s1 h1 di1 si1 dx1 bx1 bp1 c1 f1 ↦ ?_
  refine lay_call B J hpL h16 ht h1 di1 si1 dx1 fun s2 h2 k2 c2 hB ↦ ?_
  refine slt_step B J h2 ((k2 .rbx rfl).trans bx1) ((k2 .rbp rfl).trans bp1) fun s3 h3 pr3 ax3 c3 ↦ ?_
  replace c3 := c2.join c3
  have f3 : Fw L (tskF L E.fold sl stp t) s3.data.dmem := hg.fw (fl := []) (ol := []) f1 c3 (tskF_avoids (by decide)) rfl fun _ h ↦ (nomatch h)
  have S3 := (h.sums.keep hg c1 (by decide)).keep hg c3 (by decide)
  have hP : PayAt L (fun p i ↦ (L.w s3.data.dmem 1 (192 * p + 8 * i)).toNat) s3.data.dmem := fun p _ i _ ↦ by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine pay_stage B hB h3 pr3 ax3 (f3.sub fun p hp ↦ tskF_masks hp) hP fun s4 h4 pr4 c4 P4 ↦ ?_
  have f4 := hg.fw (fl := (64, 72) :: flPay) (ol := [(1, 0, plBytes)]) f3 c4 (tskF_avoids (by decide)) (by decide) (by decide)
  have S4 := S3.keep hg c4 (by decide)
  exact cont s4 _ _ h4 pr4 f4 S4 P4

/-- **A task's rows** (`493 → 1327`): those of the model. -/
theorem task_rows (B : Body L S' C k d0) (J : Jb L S' C d0 E M sl) {acc : ℕ → F192Unreduced} {t : Nat} {bk : BitVec 64} {Pl : ℕ → Part} {s4 : MachineState}
    (h4 : At L S' k d0 493 s4) (pr4 : PayR L bk rb s4.data) (f4 : Fw L (tskF L E.fold sl stp t) s4.data.dmem) (S4 : SumsAt L acc s4.data.dmem)
    (P4 : PayAt L (payloadsLoop (M.block t) Pl) s4.data.dmem) {P : MachineState → Prop}
    (cont : ∀ s1, At L S' k d0 1327 s1 → reg s1.data .r13 = E.fold → reg s1.data .rbp = rb → reg s1.data .rbx = 1#64 → L.w s1.data.dmem 0 672 = L.rows →
      Fw L (tskF L E.fold sl stp t) s1.data.dmem → SumsAt L acc s1.data.dmem →
      RowsAt L (rowsOf M.ord M.st (payloadsLoop (M.block t) fun _ ↦ partZero)) 192 s1.data.dmem → Eventually C.tr P s1) : Eventually C.tr P s4 := by
  have hg := B.geo
  refine rows_stage B J.grp J.ptr h4 pr4 (f4 (8, E.fold) tskF_mem.1) (f4 (16, sl) tskF_mem.2.1) P4 fun s5 h5 r13 rbp rbx w672 c5 R5 ↦ ?_
  have f5 := hg.fw (fl := flRows) (ol := [(2, 0, rowsBytes)]) f4 c5 (tskF_avoids (by decide)) (by decide) (by decide)
  have S5 := S4.keep hg c5 (by decide)
  exact cont s5 h5 r13 rbp rbx w672 f5 S5 fun r hr i hi ↦ (R5 r hr i hi).trans (congrArg (fun p : Part ↦ BitVec.ofNat 64 (p i)) (rowsOf_task J.grp.ok _ _ hr))

/-- **A task's sums** (`1327 → 1863`). -/
theorem task_sums (B : Body L S' C k d0) (J : Jb L S' C d0 E M sl) {acc : ℕ → F192Unreduced} {t : Nat} (ht : t < M.tasks) {R : ℕ → Part} {s5 : MachineState}
    (h5 : At L S' k d0 1327 s5) (r13 : reg s5.data .r13 = E.fold) (rbp : reg s5.data .rbp = rb) (rbx : reg s5.data .rbx = 1#64) (w672 : L.w s5.data.dmem 0 672 = L.rows)
    (f5 : Fw L (tskF L E.fold sl stp t) s5.data.dmem) (S5 : SumsAt L acc s5.data.dmem) (R5' : RowsAt L R 192 s5.data.dmem) {P : MachineState → Prop}
    (cont : ∀ s1, At L S' k d0 1863 s1 → WrdR L rb E.weightsV stp E.fold t s1.data → Fw L ((304, BitVec.ofNat 64 (t + 1)) :: tskW E.fold sl stp) s1.data.dmem →
      SumsAt L (sumsLoop acc (M.wt t).toE R) s1.data.dmem → Eventually C.tr P s1) : Eventually C.tr P s5 := by
  have hg := B.geo
  refine sums_stage B (wE := (M.wt t).toE) (stp := stp) (J.wgt t ht) h5 r13 rbp rbx (fun p hp ↦ ?_) R5' S5 fun s6 h6 w6 c6 S6 ↦ ?_
  · simp only [sumW0, List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain ⟨-, -, m3, -, m5, m6, m7⟩ := tskF_mem (L := L) (fo := E.fold) (sl := sl) (stp := stp) (t := t)
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact f5 _ m6
    · exact f5 _ m7
    · exact f5 _ m3
    · exact f5 _ m5
    · exact w672
  have f6 : Fw L ((304, BitVec.ofNat 64 (t + 1)) :: tskW E.fold sl stp) s6.data.dmem :=
    hg.fw (fl := (0, 8) :: flCol) (ol := [(3, 0, sumsBytes)]) (f5.sub (l' := (304, BitVec.ofNat 64 (t + 1)) :: tskW E.fold sl stp) fun p hp ↦ tskF_tail hp) c6
      (show avoids _ ([304, 8, 16, 296] ++ (List.range 4).flatMap fun j ↦ [7584 + 8 * j, 7616 + 8 * j]) = true by decide) (by decide) (by decide)
  exact cont s6 h6 w6 f6 S6

/-- **A task** (`84 → 84`, `1869`): `partTask` on the sums. -/
theorem task_step (B : Body L S' C k d0) (J : Jb L S' C d0 E M sl) {kL : Nat} (hpL : Placed WitnessLayer.code kL) (h16 : 16 ≤ S') {acc : ℕ → F192Unreduced} {t e : Nat}
    (ht : t < M.tasks) (he : e < 2 ^ 64) {s0 : MachineState} (h : TskI L S' k d0 E.fold sl rb (BitVec.ofNat 64 e) acc t s0) {P : MachineState → Prop}
    (cont : ∀ s1, (t + 1 ≠ e → TskI L S' k d0 E.fold sl rb (BitVec.ofNat 64 e) (partTask M acc t) (t + 1) s1) →
      (t + 1 = e → At L S' k d0 1869 s1 ∧ reg s1.data .rbp = rb ∧ SumsAt L (partTask M acc t) s1.data.dmem) → Eventually C.tr P s1) : Eventually C.tr P s0 := by
  have hg := B.geo
  have t64 := J.fit.1
  refine task_pay B J hpL h16 ht h fun s4 bk Pl h4 pr4 f4 S4 P4 ↦ ?_
  refine task_rows B J h4 pr4 f4 S4 P4 fun s5 h5 r13 rbp rbx w672 f5 S5 R5 ↦ ?_
  refine task_sums B J ht h5 r13 rbp rbx w672 f5 S5 R5 fun s6 h6 w6 f6 S6 ↦ ?_
  refine fin_step B (t := t) (by omega) he h6 w6.r12 (f6 (16, sl) (by simp [tskW])) (f6 (304, _) List.mem_cons_self) fun s7 h7 k7 bx7 dx7 r7 c7 ↦ ?_
  have f7 : Fw L (tskW E.fold sl (BitVec.ofNat 64 e)) s7.data.dmem :=
    hg.fw (fl := []) (ol := []) (f6.sub fun p hp ↦ List.mem_cons_of_mem _ hp) c7 (tskW_avoids (by decide)) rfl fun _ h ↦ (nomatch h)
  have S7 := S6.keep hg c7 (by decide)
  have bp7 := (k7 .rbp (by decide) rfl).trans w6.rbp
  exact cont s7 (fun hne ↦ ⟨by rwa [ite_eq_right hne] at h7, dx7, (k7 .r13 (by decide) rfl).trans w6.r13, bx7, r7, (k7 .r12 (by decide) rfl).trans w6.r12, bp7, f7, S7⟩)
    fun e ↦ ⟨by rwa [ite_eq_left e] at h7, bp7, S7⟩

/-- **The claim's tasks** (`84 → 1869`). -/
theorem task_loop (B : Body L S' C k d0) (J : Jb L S' C d0 E M sl) {kL : Nat} (hpL : Placed WitnessLayer.code kL) (h16 : 16 ≤ S') {e : Nat} (he : e ≤ M.tasks)
    {P : MachineState → Prop} : ∀ (n t : Nat) (acc : ℕ → F192Unreduced), t + (n + 1) = e → ∀ s0, TskI L S' k d0 E.fold sl rb (BitVec.ofNat 64 e) acc t s0 →
      (∀ s1, At L S' k d0 1869 s1 → reg s1.data .rbp = rb → SumsAt L ((List.range' t (n + 1)).foldl (partTask M) acc) s1.data.dmem → Eventually C.tr P s1) → Eventually C.tr P s0
  | 0, t, acc, hn, s0, h, cont => task_step B J hpL h16 (by omega) (Nat.lt_of_le_of_lt he J.fit.1) h fun s1 _ h1 ↦ by
      obtain ⟨a, b, c⟩ := h1 hn
      exact cont s1 a b (by rw [List.range'_succ, List.range'_zero, List.foldl_cons, List.foldl_nil]; exact c)
  | n + 1, t, acc, hn, s0, h, cont => task_step B J hpL h16 (by omega) (Nat.lt_of_le_of_lt he J.fit.1) h fun s1 h1 _ ↦
      task_loop B J hpL h16 he n (t + 1) _ (by omega) s1 (h1 (by omega)) fun s2 a b c ↦ cont s2 a b (by rwa [List.range'_succ, List.foldl_cons])

end

end

end ProverX64V3Clmul.KeccakGkr.Layer.Buckets
