module

public import ProverAsm.Bus.X64.Table.Jobs.EntRun
import ProverAsm.Heavy

/-!
# `entries` of `table_sumcheck::expand`: its groups

`ctl_step`: from the linear form's value to the first group. `lift_step`: a group's left column, written as elements. `grp_turn`: a group, whole.
-/

namespace ProverAsm.Bus.X64.Table.Ent

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.FieldE ProverAsm.Runtime
open ProverAsm.Statement.Commit (off)
open ProverAsm.Model.Table
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (Term den addT prodT limb limbN coef half)
open ProverAsm.Bus.X64.Table.Fold
open ProverX64V3Clmul.Bus.ExpandClosure2 (code)

public section

theorem offs (a : BitVec 64) (o p : Nat) : off (off a o) p = off a (o + p) := by simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem off_neg8 (a : BitVec 64) (o : Nat) : off a o = off a (o + 8) + BitVec.ofInt 64 (-8) := by
  rw [← offs]
  show off a o = off a o + 8#64 + BitVec.ofInt 64 (-8)
  rw [BitVec.add_assoc]
  exact (BitVec.add_zero _).symm

variable [Host] {x : Cx} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {st : MachineState} {y : EntG}

/-- **The way to the groups.** -/
theorem ctl_step (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed code k) (M : EntMem x y) (A : AtE x k 149 st) (hR : ∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a)
    (hdi : reg st.data .rdi = y.ent) (h8 : reg st.data .r8 = BitVec.ofNat 64 y.s.width) (hw : y.s.width < 2 ^ 64) (cs : Cst vT st.data) {R : MachineState → Prop}
    (cont : ∀ st', Did x (Host.addrOf (k + if y.s.groups.length = 0 then 341 else 255)) [.rax, .rbx, .rdi, .r9, .r10, .r11, .r12, .r14, .r15] [] (fun _ ↦ False) st st' → Cst vT st'.data →
      (y.s.groups.length ≠ 0 → reg st'.data .r10 = BitVec.ofNat 64 y.s.groups.length ∧ reg st'.data .r11 = y.groupsP ∧ reg st'.data .rbx = y.rightsP ∧
        reg st'.data .r14 = BitVec.ofNat 64 y.s.groups.length ∧ reg st'.data .r15 = BitVec.ofNat 64 y.s.groups.length ∧ reg st'.data .r12 = 0) → Eventually tr R st') : Eventually tr R st := by
  obtain ⟨hg, hf, hkp, hpc, hsp⟩ := A
  let bs : List (BitVec 64 × Nat) := [(rspOf x.m0 - 40#64, 48), (off y.ent 8, 24), (off y.form 32, 16), (off y.rightsV 8, 16)]
  have hr : Rgs x pc bs := by
    refine rgs_of (F := 40) hf (by decide) (fun r a' n' hb ↦ ?_) fun r hr r' hr' h h' ↦ ?_
    · have hi : r < 3 := (List.getElem?_eq_some_iff.1 hb).1
      refine ⟨fun _ ↦ ?_, fun h ↦ absurd (show r + 1 ∈ [1, 2, 3] by simp; omega) h⟩
      interval_cases r <;> cases hb
      exacts [M.oE, M.oF, M.oR]
    · have hr : r < 3 := hr
      exact absurd (show r + 1 ∈ [1, 2, 3] by simp; omega) h
  have hwf := hr.wf hg hkp
  let env := pc.env bs st.data
  have l1 : (Sym.load 1 8 8).eval env = y.form := rd_load hwf (r := 1) (n := 24) rfl M.oE hR M.e8 (by decide)
  have l2 : (Sym.load 1 16 8).eval env = y.rightsV := rd_load hwf (r := 1) (n := 24) rfl M.oE hR M.e16 (by decide)
  have l3 : (Sym.load 2 0 8).eval env = y.groupsP := rd_load hwf (r := 2) (n := 16) rfl M.oF hR M.f0 (by decide)
  have l4 : (Sym.load 2 8 8).eval env = BitVec.ofNat 64 y.s.groups.length := rd_load hwf (r := 2) (n := 16) rfl M.oF hR M.f8 (by decide)
  have l5 : (Sym.load 3 0 8).eval env = y.rightsP := rd_load hwf (r := 3) (n := 16) rfl M.oR hR M.r0 (by decide)
  have l6 : (Sym.load 3 8 8).eval env = BitVec.ofNat 64 y.s.groups.length := rd_load hwf (r := 3) (n := 16) rfl M.oR hR M.r8 (by decide)
  have b8 : ∀ a : BitVec 64, a = off a 8 + BitVec.ofInt 64 (-8) := fun a ↦ by have := off_neg8 a 0; rwa [show off a 0 = a from BitVec.add_zero a] at this
  have b32 : ∀ a : BitVec 64, a = off a 32 + BitVec.ofInt 64 (-32) := fun a ↦ by
    show a = a + 32#64 + BitVec.ofInt 64 (-32)
    rw [BitVec.add_assoc]
    exact (BitVec.add_zero _).symm
  have s0 : PSt pc bs k 149 st.data [] (fun _ ↦ 0) [] st := by
    refine hr.start hg hkp hpc ⟨rfl, rfl, rfl, rfl, trivial⟩ (fun _ hm ↦ by cases hm) ?_ (fun _ hm ↦ by cases hm) ?_ (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm)
    · simp only [pc, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hsp.trans (BitVec.add_zero _).symm, hdi.trans (b8 _)⟩
    · simp only [pc, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨l1.trans (b32 _), l2.trans (b8 _)⟩
  have hwm : y.s.width = 1 + 2 * y.s.groups.length := rfl
  have hm : y.s.groups.length < 2 ^ 64 := by omega
  have em : minS.eval env = BitVec.ofNat 64 y.s.groups.length := by
    rw [minS, ev_ite, eval_ult l6 l4 hm hm, decide_eq_false (Nat.lt_irrefl _)]
    exact l4
  have ez : (zeroB minS).eval env = decide (y.s.groups.length = 0) := by
    by_cases h : y.s.groups.length = 0
    · rw [zeroB, eval_test, em, h]; rfl
    · rw [ev_zero em (by omega) hm, decide_eq_false h]
  have e8 : (Sym.reg .r8).eval env = BitVec.ofNat 64 y.s.width := h8
  have e14 : (Sym.bin .shr .W64 (.reg .r8) (.lit 1)).eval env = BitVec.ofNat 64 y.s.groups.length := (ev_shr (j := 1) e8 hw (by decide)).trans (by congr 1; omega)
  have e15 : y.s.groups.length ≠ 0 → lastS.eval env = BitVec.ofNat 64 y.s.groups.length := fun h ↦ by
    have e1 : (Sym.ite (.not (.cmp .ult .W64 (.reg .r8) (.lit 3))) (.reg .r8) (.lit 2)).eval env = BitVec.ofNat 64 y.s.width := by
      rw [ev_ite, ev_not, eval_ult e8 (ev_lit 3) hw (by decide), decide_eq_false (by omega)]
      exact e8
    exact (ev_shr (j := 1) (ev_sub e1 (ev_lit 1) (by omega)) (by omega) (by decide)).trans (by congr 1; omega)
  have ok : ctlOk (if y.s.groups.length = 0 then 341 else 255) (decide (y.s.groups.length = 0)) = true := by
    have := ctl_ok
    rw [Bool.and_eq_true] at this
    by_cases h : y.s.groups.length = 0
    · simp only [h, ite_true, decide_true]; exact this.2
    · simp only [h, ite_false, decide_false]; exact this.1
  refine PSt.toX (L := []) (W := fun _ ↦ False) hlift hpl hr hg s0 cs ok ?_ (by simp [pc]) (by simp [pc]) fun s1 d1 r1 m1 hi1 _ ↦ ?_
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    rw [ez]
    cases decide (y.s.groups.length = 0) <;> decide
  · refine cont s1 d1 (cst_of (env := env) (p := pc) (bs := bs) m1 hi1) fun h ↦ ?_
    rw [decide_eq_false h] at r1
    exact ⟨(r1 (.r10, minS) (by simp)).trans em, (r1 (.r11, .load 2 0 8) (by simp)).trans l3, (r1 (.rbx, .load 3 0 8) (by simp)).trans l5,
      (r1 (.r14, .bin .shr .W64 (.reg .r8) (.lit 1)) (by simp)).trans e14, (r1 (.r15, lastS) (by simp)).trans (e15 h), r1 (.r12, .lit 0) (by simp)⟩

/-- **A group's left column**, written as elements. -/
theorem lift_step (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed code k) (M : EntMem x y) {g : Nat} (G : GrSt x k y 255 g st) (hgm : g < y.s.groups.length) (hw : y.s.width < 2 ^ 64)
    {R : MachineState → Prop}
    (cont : ∀ st', Did x (Host.addrOf (k + if (y.group g).2.length = 0 then 182 else 300)) [.rax, .rdi, .r9, .r13] [] (InRange (off y.out (192 * (1 + 2 * g))) 192) st st' →
      reg st'.data .rdi = BitVec.ofNat 64 (2 + 2 * g) → reg st'.data .r9 = BitVec.ofNat 64 (y.group g).2.length → ((y.group g).2.length ≠ 0 → reg st'.data .r13 = off (y.rightP g) 224) →
      Cst vT st'.data → Hi st'.data v2 → SumF x st'.data loc2 zeroU → VecW st'.data.dmem (off y.out (192 * (1 + 2 * g))) (liftF (y.kw (y.group g).1)) → Eventually tr R st') : Eventually tr R st := by
  obtain ⟨hg, hf, hkp, hpc, hsp⟩ := G.at'
  obtain ⟨⟨oG, wG⟩, ⟨cl, V⟩, ⟨oRt, wp, wl⟩, ll, -⟩ := M.grp g hgm
  have hwm : y.s.width = 1 + 2 * y.s.groups.length := rfl
  have oO : WObj x (off y.out (192 * (1 + 2 * g))) 192 := M.oO.part (by decide) (by omega)
  have aO : (off y.out (192 * (1 + 2 * g))).toNat % 32 = 0 := off_al M.oO.1 (by omega) M.aO
  let bs : List (BitVec 64 × Nat) := [(rspOf x.m0 - 40#64, 48), (off y.groupsP (32 * g), 8), (off y.rightsP (24 * g + 8), 16), (off y.vals (64 * (y.group g).1), 64), (off y.out (192 * (1 + 2 * g)), 192)]
  have hr : Rgs x pl bs := by
    have h5 : ∀ r < 4, r + 1 ∉ pl.ro → r = 3 := by decide
    refine rgs_of (F := 40) hf (by decide) (fun r a' n' hb ↦ ?_) fun r hr r' hr' h h' ↦ (h5 r hr h).trans (h5 r' hr' h').symm
    have hi : r < 4 := (List.getElem?_eq_some_iff.1 hb).1
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · interval_cases r <;> cases hb
      exacts [oG, oRt, V.obj, absurd h (by decide)]
    · obtain rfl := h5 r hi h
      cases hb
      exact oO
  have hwf := hr.wf hg hkp
  let env := pl.env bs st.data
  have l1 : (Sym.load 1 0 8).eval env = BitVec.ofNat 64 (y.group g).1 := rd_load hwf (r := 1) (n := 8) rfl oG G.reads wG (by decide)
  have l2 : (Sym.load 2 0 8).eval env = y.rightP g := rd_load hwf (r := 2) (n := 16) rfl oRt G.reads wp (by decide)
  have l3 : (Sym.load 2 8 8).eval env = BitVec.ofNat 64 (y.group g).2.length := rd_load hwf (r := 2) (n := 16) rfl oRt G.reads wl (by decide)
  have e12 : (Sym.reg .r12).eval env = BitVec.ofNat 64 g := G.r12
  have eo : oddS.eval env = BitVec.ofNat 64 (1 + 2 * g) := (ev_add (ev_mul e12 (ev_lit 2)) (ev_lit 1)).trans (by congr 1; omega)
  have en : nextS.eval env = BitVec.ofNat 64 (2 + 2 * g) := (ev_add (ev_lit 2) (ev_add e12 e12)).trans (by congr 1; omega)
  have hnl := M.nLt
  have o0 : ∀ a : BitVec 64, off a 0 = a := fun a ↦ BitVec.add_zero a
  have ba : ∀ (a : BitVec 64) (s : Sym) (o : Nat), s.eval env = BitVec.ofNat 64 o → BinOp.apply .add .W64 a (s.eval env) = off a o := fun a s o h ↦ by
    rw [h]
    simp only [BinOp.apply, low_W64, ext_W64]
  let fs : List (Nat → F192) := [liftF (y.kw (y.group g).1), liftF (y.kw (y.group g).1)]
  have e1 : ∀ l < 8, elOf fs (8 + l) = liftF (y.kw (y.group g).1) l := fun l hl ↦ elOf_at fs 1 hl
  have lv : ∀ l < 8, limbN (elOf fs) (3 * (8 + l)) = y.kw (y.group g).1 l := fun l hl ↦ by
    unfold limbN
    rw [show 3 * (8 + l) / 3 = 8 + l by omega, show 3 * (8 + l) % 3 = 0 by omega, e1 l hl]
    rfl
  have s0 : PSt pl bs k 255 st.data [] (limbN (elOf fs)) (valTab 3 8) st := by
    refine hr.start hg hkp hpc ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ (fun _ hm ↦ by cases hm) ?_ ?_ ?_ (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) ?_
    · simp only [pl, List.mem_singleton, forall_eq]
      exact hsp.trans (BitVec.add_zero _).symm
    · simp only [pl, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨align32 rfl V.al, align32 rfl aO⟩
    · simp only [pl, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine (ba (reg st.data .r11) _ _ (ev_shl (j := 5) e12 (by decide))).trans ?_
        rw [G.r11, show g * 2 ^ 5 = 32 * g by omega]
        exact (BitVec.add_zero _).symm
      · refine (ba (reg st.data .rbx) _ _ (ev_mul (ev_add e12 (ev_mul e12 (ev_lit 2))) (ev_lit 8))).trans ?_
        rw [G.rbx, show (g + g * 2) * 8 = 24 * g by omega]
        exact off_neg8 _ _
      · refine (ba (reg st.data .rsi) _ _ (ev_shl (j := 6) l1 (by decide))).trans ?_
        rw [G.rsi, show (y.group g).1 * 2 ^ 6 = 64 * (y.group g).1 by omega]
        exact (BitVec.add_zero _).symm
      · exact (out_eval (env := env) (s := oddS) G.rcx eo).trans (BitVec.add_zero _).symm
    · intro e he
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 he
      have hl := List.mem_range.1 hl
      rw [den_nmT, lv l hl]
      have h1 : WAt st.data.dmem (off (off y.vals (64 * (y.group g).1)) 0) (8 * l) (y.kw (y.group g).1 l) := by
        rw [o0]
        exact (V.val l hl).of_agree fun t ht ↦ G.reads _ (V.obj.2.2 _ (by omega))
      have h2 := at_of_wAt hwf (r := 3) (o := 0) (n := 64) rfl h1 (by omega)
      rwa [Nat.zero_add] at h2
  have cc : (colB 1).eval env = false := by
    rw [colB, ev_not, eval_ult l1 (show (Sym.reg .rdx).eval env = _ from G.rdx) (by omega) hnl, decide_eq_true cl]
    rfl
  have c1 : ∀ r : Reg64, reg st.data r = BitVec.ofNat 64 y.s.groups.length → (SBool.cmp .eq .W64 (.reg .r12) (.reg r)).eval env = false := fun r h ↦ by
    rw [ev_eq e12 (show (Sym.reg r).eval env = _ from h) (by omega) (by omega), decide_eq_false (by omega)]
  have cz : (zeroB (.load 2 8 8)).eval env = decide ((y.group g).2.length = 0) := by
    by_cases h : (y.group g).2.length = 0
    · rw [zeroB, eval_test, l3, h]; rfl
    · rw [ev_zero l3 (by omega) ll, decide_eq_false h]
  have ok : liftOk (if (y.group g).2.length = 0 then 182 else 300) (decide ((y.group g).2.length = 0)) = true := by
    have := lift_ok
    rw [Bool.and_eq_true] at this
    by_cases h : (y.group g).2.length = 0
    · simp only [h, ite_true, decide_true]; exact this.2
    · simp only [h, ite_false, decide_false]; exact this.1
  refine PSt.toX (L := []) (W := InRange (off y.out (192 * (1 + 2 * g))) 192) hlift hpl hr hg s0 G.cst ok ?_ (by simp [pl]) ?_ fun s1 d1 r1 m1 hi1 t1 ↦ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [c1 _ G.r14]; decide
    · rw [cc]; decide
    · rw [c1 _ G.r15]; decide
    · rw [cz]; cases decide ((y.group g).2.length = 0) <;> decide
  · intro q hq h0 a n hb q' h1 h2
    simp only [pl, List.mem_singleton] at hq
    subst hq
    cases hb
    dsimp only at h1 h2
    exact (Sym.inRange_iff oO.1).2 (by omega)
  · have wf1 := hr.wf hg (hkp.trans d1.kept)
    refine cont s1 d1 ((r1 (.rdi, nextS) (by simp)).trans en) ((r1 (.r9, .load 2 8 8) (by simp)).trans l3) (fun h ↦ ?_) (cst_of (env := env) (p := pl) (bs := bs) m1 fun r hr' ↦ hi1 r (by
      simp only [List.mem_singleton] at hr'; subst hr'; exact List.mem_cons_self)) (fun r hr' ↦ hi1 r (List.mem_cons_of_mem _ hr'))
      (zero_sum hr wf1 (by rw [hf]; exact loc_ok.2) fun e he ↦ t1 e (List.mem_append_right _ he)) ?_
    · rw [decide_eq_false h] at r1
      refine (r1 (.r13, .bin .add .W64 (.lit 224) (.load 2 0 8)) (by simp)).trans ?_
      refine (congrArg (BinOp.apply .add .W64 224#64) l2).trans ?_
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm ..
    · have := vecW_of_tab wf1 (r := 4) (o := 0) (n := 192) (a := off y.out (192 * (1 + 2 * g))) rfl (by decide) (fun e he ↦ t1 e (List.mem_append_left _ he)) (f := liftF (y.kw (y.group g).1)) fun l hl c hc ↦ by
        interval_cases c
        · exact (den_nmT _ _).trans (lv l hl)
        · rfl
        · rfl
      rwa [o0] at this

/-- A vector of the output that a stretch does not write. -/
theorem out_keep (M : EntMem x y) (hg : Good x) {st st' : MachineState} {pc' : Int64} {ch : List Reg64} {j j' : Nat} {f : Nat → F192} (hj : j < y.s.width) (hj' : j' < y.s.width) (hne : j ≠ j')
    (d : Did x pc' ch [] (InRange (off y.out (192 * j')) 192) st st') (h : VecW st.data.dmem (off y.out (192 * j)) f) : VecW st'.data.dmem (off y.out (192 * j)) f := VecW.of_agree h fun i hi ↦ by
  have hn := M.oO.1
  have hp := (M.oO.part (o := 192 * j) (m := 192) (by decide) (by omega)).2.2 i hi
  have e1 : (off y.out (192 * j) + BitVec.ofNat 64 i).toNat = y.out.toNat + 192 * j + i := by
    have h1 : (off y.out (192 * j)).toNat = y.out.toNat + 192 * j := ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off hn (by omega)
    unfold NoWrap at hn
    rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega), h1]
  have e2 : (off y.out (192 * j')).toNat = y.out.toNat + 192 * j' := ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off hn (by omega)
  refine d.own hg (by simp) hp fun hq ↦ ?_
  have := (Sym.inRange_iff (M.oO.part (o := 192 * j') (m := 192) (by decide) (by omega)).1).1 hq
  rw [e1, e2] at this
  omega

omit [Host] in
theorem SavesE.did {st st' : MachineState} {pc' : Int64} {ch : List Reg64} {W : BitVec 64 → Prop} (h : SavesE x st.data) (d : Did x pc' ch [] W st st') (hg : Good x) (hf : x.fsz = 40) (hW : ∀ a, W a → x.O a) :
    SavesE x st'.data :=
  ⟨fun q hq ↦ (rdF_did d hg hW rfl (by rw [hf]; exact (show ∀ q ∈ savedE, q.2 + 8 ≤ 40 + 8 by decide) q hq)).trans (h.1 q hq), (rdF_did d hg hW rfl (by rw [hf])).trans h.2⟩

/-- **A group.** -/
theorem grp_turn (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed code k) (M : EntMem x y) {g : Nat} (G : GrSt x k y 255 g st) (hgm : g < y.s.groups.length) (hw : y.s.width < 2 ^ 64)
    {R : MachineState → Prop} (cont : ∀ st', GrSt x k y (if g + 1 = y.s.groups.length then 341 else 255) (g + 1) st' → Eventually tr R st') : Eventually tr R st := by
  have hg := G.at'.good
  have hf := G.at'.fsz
  have hwm : y.s.width = 1 + 2 * y.s.groups.length := rfl
  obtain ⟨-, -, -, ll, hF⟩ := M.grp g hgm
  have sub : ∀ j < y.s.width, ∀ a, InRange (off y.out (192 * j)) 192 a → InRange y.out (192 * y.s.width) a := fun j hj a ha ↦ in_sub M.oO.1 (by decide) (by omega) ha
  have wo : ∀ j < y.s.width, ∀ a, InRange (off y.out (192 * j)) 192 a → x.O a := fun j hj a ha ↦ obj_in M.oO (sub j hj a ha)
  refine lift_step hlift hpl M G hgm hw fun s1 d1 hdi h9 h13 c1 hi1 z1 v1 ↦ ?_
  have R1 : ∀ a, x.R a → s1.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (d1.read hg (by simp) (wo _ (by omega)) ha).trans (G.reads a ha)
  have fin : ∀ s2, AtE x k 182 s2 → Did x (Host.addrOf (k + 182)) [.rax, .r9, .r13] [] (fun _ ↦ False) s1 s2 → Hi s2.data v2 → Cst vT s2.data → SumF x s2.data loc2 (accU (y.sumU (y.group g).2 (y.rw g)) (y.group g).2.length) →
      Eventually tr R s2 := by
    intro s2 A2 d2 hi2 c2 sU
    have hF : ∀ a : BitVec 64, False → x.O a := fun _ h ↦ h.elim
    have R2 : ∀ a, x.R a → s2.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (d2.read hg (by simp) hF ha).trans (R1 a ha)
    have g2 : ∀ r, r ∉ [Reg64.rax, .rdi, .r9, .r13] → s2.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦ (d2.regs r fun h ↦ hr (by simp at h ⊢; tauto)).trans (d1.regs r hr)
    refine red2_step hlift hpl A2 R2 M.tbl (o := y.out) (j := 2 + 2 * g) (M.oO.part (by decide) (by omega)) (off_al M.oO.1 (by omega) M.aO) ((g2 _ (by simp)).trans G.rcx) ((d2.regs _ (by simp)).trans hdi)
      ((g2 _ (by simp)).trans G.r12) ((g2 _ (by simp)).trans G.r10) (by omega) hgm hi2 c2 sU fun s3 d3 h12 c3 v3 ↦ cont s3 ?_
    have g3 : ∀ r, r ∉ [Reg64.rax, .rdi, .r9, .r13, .r12] → s3.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦ (d3.regs r fun h ↦ hr (by simp at h ⊢; tauto)).trans (g2 r fun h ↦ hr (by simp at h ⊢; tauto))
    have W3 := wo (2 + 2 * g) (by omega)
    have odd2 : (1 + 2 * g - 1) / 2 = g ∧ (1 + 2 * g - 1) % 2 = 0 ∧ (2 + 2 * g - 1) / 2 = g ∧ (2 + 2 * g - 1) % 2 = 1 := by omega
    refine ⟨A2.next d3 (by simp), (d3.df.trans d2.df).trans (d1.df.trans G.df), (g3 _ (by simp)).trans G.rbp, (g3 _ (by simp)).trans G.rcx, (g3 _ (by simp)).trans G.rsi, (g3 _ (by simp)).trans G.rdx, (g3 _ (by simp)).trans G.rbx, (g3 _ (by simp)).trans G.r10,
      (g3 _ (by simp)).trans G.r11, h12, (g3 _ (by simp)).trans G.r14, (g3 _ (by simp)).trans G.r15, c3, ((G.saves.did d1 hg hf (wo _ (by omega))).did d2 hg hf hF).did d3 hg hf W3,
      fun a ha ↦ (d3.read hg (by simp) W3 ha).trans (R2 a ha), fun j hj ↦ ?_, ?_⟩
    · have k2 : ∀ {j : Nat} {f : Nat → F192}, j < y.s.width → VecW s1.data.dmem (off y.out (192 * j)) f → VecW s2.data.dmem (off y.out (192 * j)) f := fun hj h ↦
        VecW.of_agree h fun i hi ↦ d2.own hg (by simp) ((M.oO.part (by decide) (by omega)).2.2 i hi) fun h ↦ h
      rcases (show j < 1 + 2 * g ∨ j = 1 + 2 * g ∨ j = 2 + 2 * g by omega) with h | rfl | rfl
      · exact out_keep M hg (by omega) (by omega) (by omega) d3 (k2 (by omega) (out_keep M hg (by omega) (by omega) (by omega) d1 (G.outs j h)))
      · refine out_keep M hg (by omega) (by omega) (by omega) d3 (k2 (by omega) ?_)
        unfold EntG.entF
        rw [ite_eq_right (by omega), ite_eq_left odd2.2.1, odd2.1]
        exact v1
      · unfold EntG.entF
        rw [ite_eq_right (by omega), ite_eq_right (by omega), odd2.2.2.1]
        exact v3
    · have u : ∀ a, scratch x.m0 x.S a → InRange y.out (192 * y.s.width) a ∨ scratch x.m0 x.S a := fun _ h ↦ .inr h
      exact Did.outer d3 hg (by simp) (Did.outer d2 hg (by simp) (Did.outer d1 hg (by simp) G.same u fun a h ↦ .inl (sub _ (by omega) a h)) u fun _ h ↦ h.elim) u fun a h ↦ .inl (sub _ (by omega) a h)
  by_cases h0 : (y.group g).2.length = 0
  · rw [ite_eq_left h0] at d1
    have A1 := G.at'.next d1 (by simp)
    exact fin s1 A1 ⟨d1.pc, fun _ _ ↦ rfl, rfl, Kept.refl _, SameOutside.refl _ _⟩ hi1 c1 (by rw [h0]; exact z1)
  · rw [ite_eq_right h0] at d1
    have A1 := G.at'.next d1 (by simp)
    refine mix_loop hlift hpl mix2_ok loc_ok.2 (.inr rfl) (.inr rfl) hF ll M.nLt ((y.group g).2.length - 1) 0 s1 (by omega) A1 R1 ?_ (h9.trans (by congr 1; omega)) ((d1.regs _ (by simp)).trans G.rsi) ((d1.regs _ (by simp)).trans G.rdx) hi1 c1 z1
      fun s2 d2 hi2 c2 sU ↦ fin s2 (A1.next d2 (by simp)) d2 hi2 c2 sU
    exact (h13 h0).trans (by rw [offs])

end

end ProverAsm.Bus.X64.Table.Ent
