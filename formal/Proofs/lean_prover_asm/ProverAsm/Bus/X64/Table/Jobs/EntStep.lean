module

public import ProverAsm.Bus.X64.Table.Jobs.EntTabs
public import ProverAsm.Bus.X64.Table.Jobs.Turn
public import ProverAsm.Bus.X64.Table.Jobs.Value
import ProverAsm.Heavy

/-!
# `entries` of `table_sumcheck::expand`: the steps of its proof

`mix_step`: one term of a linear form; `red1_step`, `red2_step`: a sum reduced and stored; `ent_step`, `ctl_step`, `lift_step`: the entry, the way to the groups, a group's
left value. `TermAt` is a term in memory.
-/

namespace ProverAsm.Bus.X64.Table.Ent

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.FieldE ProverAsm.Runtime
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (Term den addT prodT limb limbN coef half den_addT den_prodT wd xorN half_xor half_clmul)
open ProverAsm.Bus.X64.Table.Fold
open ProverX64V3Clmul.Bus.ExpandClosure2 (code)

@[expose] public section

/-- At the directive `i`, the five registers pushed. -/
structure AtE [Host] (x : Cx) (k i : Nat) (st : MachineState) : Prop where
  good : Good x
  fsz : x.fsz = 40
  kept : Kept x.m0.dmem st.data.dmem
  pc : st.pc = Host.addrOf (k + i)
  rsp : rspOf st.data = rspOf x.m0 - 40#64

/-- The constants in registers. -/
def Cst (vc : List (RegMm × List Nat)) (d : MachineData) : Prop := ∀ q ∈ vc, ∀ j < 8, lane64 (d.zmms.get512 q.1) j = BitVec.ofNat 64 (q.2.getD j 0)

/-- **A term in memory**: its column, and its coefficient in eight lanes. -/
structure TermAt (x : Cx) (a : BitVec 64) (c : Nat) (w : Nat → F192) : Prop where
  obj : Obj x a 256
  al : a.toNat % 32 = 0
  col : WAt x.m0.dmem a 0 (BitVec.ofNat 64 c)
  coef : VecW x.m0.dmem (off a 64) w

/-- Eight values. -/
structure ValAt (x : Cx) (a : BitVec 64) (v : Nat → BitVec 64) : Prop where
  obj : Obj x a 64
  al : a.toNat % 32 = 0
  val : ∀ l < 8, WAt x.m0.dmem a (8 * l) (v l)

/-- A term's product with its column's values. -/
def mixU (w : Nat → F192) (v : Nat → BitVec 64) (l : Nat) : F192Unreduced := mulBaseUnreduced (w l) (v l)

/-- Eight base elements. -/
def liftF (v : Nat → BitVec 64) (l : Nat) : F192 := ⟨v l, 0, 0⟩

end

public section

/-- The regions of a stretch: the frame, and the objects `rest`, of which one at most is written. -/
theorem rgs_of {x : Cx} {F : Nat} (hf : x.fsz = F) {p : Ph} {rest : List (BitVec 64 × Nat)} (h0 : 0 ∉ p.ro)
    (ho : ∀ r a n, rest[r]? = some (a, n) → (r + 1 ∈ p.ro → Obj x a n) ∧ (r + 1 ∉ p.ro → WObj x a n))
    (h1 : ∀ r < rest.length, ∀ r' < rest.length, r + 1 ∉ p.ro → r' + 1 ∉ p.ro → r = r') : Rgs x p ((rspOf x.m0 - BitVec.ofNat 64 F, F + 8) :: rest) := by
  refine ⟨by rw [hf]; rfl, h0, fun i a n hi hb hro ↦ ?_, fun i a n hi hb hro ↦ ?_, fun i a n i' a' n' hi hi' hne hb hb' hro hro' ↦ ?_⟩
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show i ≠ 0 by omega)
    exact (ho r a n hb).1 hro
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show i ≠ 0 by omega)
    exact (ho r a n hb).2 hro
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show i ≠ 0 by omega)
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show i' ≠ 0 by omega)
    have e1 := (List.getElem?_eq_some_iff.1 hb).1
    have e2 := (List.getElem?_eq_some_iff.1 hb').1
    rw [List.length_cons] at e1 e2
    exact absurd (congrArg (· + 1) (h1 r (by omega) r' (by omega) hro hro')) hne

theorem loc_ok : (∀ l < 8, ∀ c < 3, ∀ g, frOk 40 (loc1 l c g) = true) ∧ (∀ l < 8, ∀ c < 3, ∀ g, frOk 40 (loc2 l c g) = true) := by decide +kernel

/-- The table's four lanes, and zeros above. -/
theorem cst_of {d : MachineData} [Kraken.Labels] {p : Ph} {bs : List (BitVec 64 × Nat)} {env : Env} (h : ∀ q ∈ keepT, p.at bs d q.1 = q.2.eval env) (hi : Hi d [.mm0]) : Cst vT d := by
  intro q hq j hj
  simp only [vT, List.mem_singleton] at hq
  subst hq
  by_cases h4 : j < 4
  · exact h (.vr .mm0 j, .lit (tab4.getD j 0)) (List.mem_map.2 ⟨j, List.mem_range.2 h4, rfl⟩)
  · rw [hi .mm0 (by simp) j (by omega) hj]
    have : tab4.getD j 0 = 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by show 4 ≤ j; omega)]; rfl
    rw [this]
    rfl

theorem zero_sum [Host] {x : Cx} {p : Ph} {bs : List (BitVec 64 × Nat)} (hr : Rgs x p bs) {d : MachineData} (hwf : (p.env bs d).WFRo) {b : Nat → BitVec 64} {loc : Nat → Nat → Bool → Loc}
    (hloc : ∀ l < 8, ∀ c < 3, ∀ g, frOk x.fsz (loc l c g) = true) (h : ∀ e ∈ zeroT loc, p.at bs d e.1 = den b e.2) : SumF x d loc zeroU :=
  .of_tab hr hwf hloc h fun _ _ _ _ _ ↦ (zeroU_half _ _ _).symm

variable [Host] {x : Cx} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {st : MachineState}

theorem AtE.next {st' : MachineState} {i j : Nat} {ch : List Reg64} {L : List (Nat × Nat)} {W : BitVec 64 → Prop} (h : AtE x k i st) (hD : Did x (Host.addrOf (k + j)) ch L W st st') (hr : Reg64.rsp ∉ ch) : AtE x k j st' :=
  ⟨h.good, h.fsz, h.kept.trans hD.kept, hD.pc, (hD.regs _ hr).trans h.rsp⟩

theorem decS_eval {env : Env} {q : Nat} (h9 : env.regs .r9 = BitVec.ofNat 64 (q + 1)) : decS.eval env = BitVec.ofNat 64 q := by
  simp only [decS, Sym.eval, BinOp.apply, low_W64, ext_W64, h9]
  rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

/-- **One term of a linear form.** -/
theorem mix_step (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed code k) {rp : Reg64} {vc : List (RegMm × List Nat)} {vl : List RegMm} {loc : Nat → Nat → Bool → Loc} {i e : Nat}
    (hk : (mixOk rp vc vl loc i e i false && mixOk rp vc vl loc i e e true) = true) (hloc : ∀ l < 8, ∀ c < 3, ∀ g, frOk 40 (loc l c g) = true) (hvc : vc = [] ∨ vc = vT)
    (A : AtE x k i st) (hR : ∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a) {a vals : BitVec 64} {c n q : Nat} {w : Nat → F192} {v : Nat → BitVec 64} (T : TermAt x a c w)
    (V : ValAt x (off vals (64 * c)) v) (hc : c < n) (hn : n < 2 ^ 64) (h0 : reg st.data rp = off a 224) (h9 : reg st.data .r9 = BitVec.ofNat 64 (q + 1)) (hq : q + 1 < 2 ^ 64)
    (hsi : reg st.data .rsi = vals) (hdx : reg st.data .rdx = BitVec.ofNat 64 n) (hi : Hi st.data vl) (cs : Cst vc st.data) {u : Nat → F192Unreduced} (sU : SumF x st.data loc u) {R : MachineState → Prop}
    (cont : ∀ st', Did x (Host.addrOf (k + if q = 0 then e else i)) [.rax, .r9, rp] [] (fun _ ↦ False) st st' → reg st'.data rp = off (off a 256) 224 → reg st'.data .r9 = BitVec.ofNat 64 q →
      Hi st'.data vl → Cst vc st'.data → SumF x st'.data loc (fun l ↦ (u l).xor (mixU w v l)) → Eventually tr R st') : Eventually tr R st := by
  obtain ⟨hg, hf, hkp, hpc, hsp⟩ := A
  let bs : List (BitVec 64 × Nat) := [(rspOf x.m0 - 40#64, 48), (a, 256), (off vals (64 * c), 64)]
  have hr : Rgs x (pm rp) bs := by
    refine rgs_of (F := 40) hf (show 0 ∉ [1, 2] by decide) (fun r a' n' hb ↦ ?_) fun r hr r' hr' h h' ↦ ?_
    · have hi : r < 2 := (List.getElem?_eq_some_iff.1 hb).1
      refine ⟨fun _ ↦ ?_, fun h ↦ absurd (show r + 1 ∈ [1, 2] by simp; omega) h⟩
      interval_cases r <;> cases hb
      exacts [T.obj, V.obj]
    · have hr : r < 2 := hr
      exact absurd (show r + 1 ∈ [1, 2] by simp; omega) h
  have hwf := hr.wf hg hkp
  have o0 : ∀ a : BitVec 64, off a 0 = a := fun a ↦ BitVec.add_zero a
  let fs : List (Nat → F192) := [w, liftF v, fun l ↦ wE false (u l), fun l ↦ wE true (u l)]
  have e0 : ∀ l < 8, elOf fs l = w l := fun l hl ↦ by have := elOf_at fs 0 hl; rwa [Nat.mul_zero, Nat.zero_add] at this
  have e1 : ∀ l < 8, elOf fs (8 + l) = liftF v l := fun l hl ↦ elOf_at fs 1 hl
  have dA : ∀ l < 8, ∀ c < 3, ∀ h, den (limbN (elOf fs)) (prodN 16 l c h) = half h (coef (u l) c) := fun l hl c hc h ↦ den_prodN (a := 2) rfl rfl hl hc h
  have lA : ∀ l < 8, ∀ c < 3, ∀ h, frOk x.fsz (loc l c h) = true := by rw [hf]; exact hloc
  have lc : (Sym.load 1 0 8).eval ((pm rp).env bs st.data) = BitVec.ofNat 64 c := rd_load hwf (r := 1) (n := 256) rfl T.obj hR T.col (by decide)
  have vO := V.obj.1
  have hcv : 64 * c < 2 ^ 64 ∨ True := .inr trivial
  have hS : PSt (pm rp) bs k i st.data vl (limbN (elOf fs)) (mixT0 loc) st := by
    refine hr.start hg hkp hpc ⟨rfl, rfl, rfl, trivial⟩ (fun _ hm ↦ by cases hm) ?_ ?_ ?_ (fun _ hm ↦ by cases hm) hi ?_
    · simp only [pm, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hsp.trans (BitVec.add_zero _).symm, h0⟩
    · simp only [pm, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨align32 rfl T.al, align32 rfl V.al⟩
    · simp only [pm, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
      have e2 := ev_shl (j := 6) lc (by decide)
      refine (congrArg (BinOp.apply .add .W64 (reg st.data .rsi)) e2).trans ?_
      rw [hsi]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [Nat.mul_comm c]
      exact (BitVec.add_zero _).symm
    · intro e he
      simp only [mixT0, List.mem_append] at he
      rcases he with (he | he) | he
      · exact vec_tab hwf (r := 1) (n := 256) rfl (by decide) (VecW.of_agree T.coef fun j hj ↦ hR _ (by
          have := T.obj.2.2 (64 + j) (by omega)
          rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this)) e0 e he
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 he
        have hl := List.mem_range.1 hl
        rw [den_nmT]
        have h1 : WAt st.data.dmem (off (off vals (64 * c)) 0) (8 * l) (v l) := by
          rw [o0]
          exact (V.val l hl).of_agree fun t ht ↦ hR _ (V.obj.2.2 _ (by omega))
        have h2 := at_of_wAt hwf (r := 2) (o := 0) (n := 64) rfl h1 (by omega)
        rw [Nat.zero_add] at h2
        refine h2.trans ?_
        unfold limbN
        rw [show 3 * (8 + l) / 3 = 8 + l by omega, show 3 * (8 + l) % 3 = 0 by omega, e1 l hl]
        rfl
      · exact sU.tab hr hwf lA dA e he
  have cz : (SBool.not (.cmp .eq .W64 decS (.lit 0))).eval ((pm rp).env bs st.data) = decide (q ≠ 0) := by
    rw [ev_not, ev_eq (b := 0) (decS_eval h9) rfl (by omega) (by decide), decide_not]
  have cc : (colB 1).eval ((pm rp).env bs st.data) = false := by
    rw [colB, ev_not, eval_ult lc (show (Sym.reg .rdx).eval _ = _ from hdx) (by omega) hn, decide_eq_true hc]
    rfl
  rw [Bool.and_eq_true] at hk
  have ok : mixOk rp vc vl loc i e (if q = 0 then e else i) (decide (q = 0)) = true := by
    by_cases h : q = 0
    · simp only [h, ite_true, decide_true]; exact hk.2
    · simp only [h, ite_false, decide_false]; exact hk.1
  refine PSt.toX (L := []) (W := fun _ ↦ False) hlift hpl hr hg hS cs ok ?_ (by simp [pm]) (by simp [pm]) fun s1 d1 r1 m1 hi1 t1 ↦ ?_
  · intro q' hq'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl
    · rw [cc]; decide
    · rw [cz]; by_cases h : q = 0 <;> simp [h]
  · have wf1 := hr.wf hg (hkp.trans d1.kept)
    have hi' : Hi s1.data vl := fun r hr' ↦ hi1 r (List.mem_append_left _ hr')
    refine cont s1 d1 ((r1 (rp, .ptr 1 480) (by simp)).trans ?_) ((r1 (.r9, decS) (by simp)).trans (decS_eval h9)) hi' ?_ (.of_tab hr wf1 lA t1 fun l hl c' hc' h ↦ ?_)
    · show a + 480#64 = _
      simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    · rcases hvc with rfl | rfl
      · exact fun _ h ↦ by cases h
      · exact cst_of (env := (pm rp).env bs st.data) (p := pm rp) (bs := bs) m1 fun r hr' ↦ hi1 r (List.mem_append_right _ hr')
    · rw [den_addT, dA l hl c' hc' h, coef_xor, half_xor, den_prodT, mixU, mulBaseUnreduced_eq]
      congr 1
      have h1 : xorN (limbN (elOf fs)) [3 * l + c'] = limb (w l) c' := by
        show limbN _ _ ^^^ 0#64 = _
        rw [BitVec.xor_zero]
        unfold limbN
        rw [show (3 * l + c') / 3 = l by omega, show (3 * l + c') % 3 = c' by omega, e0 l hl]
      have h2 : xorN (limbN (elOf fs)) [3 * (8 + l)] = v l := by
        show limbN _ _ ^^^ 0#64 = _
        rw [BitVec.xor_zero]
        unfold limbN
        rw [show 3 * (8 + l) / 3 = 8 + l by omega, show 3 * (8 + l) % 3 = 0 by omega, e1 l hl]
        rfl
      rw [h1, h2]
      rw [← half_clmul]
      congr 1
      interval_cases c' <;> simp [limb, coef]

/-- **The linear form's value is reduced and stored.** -/
theorem red1_step (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed code k) (A : AtE x k 81 st) (hR : ∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a) (tb : TblAt tblE x)
    {o : BitVec 64} (oO : WObj x o 192) (aO : o.toNat % 32 = 0) (hcx : reg st.data .rcx = o) (hi : Hi st.data v1) {u : Nat → F192Unreduced} (sU : SumF x st.data loc1 u) {R : MachineState → Prop}
    (cont : ∀ st', Did x (Host.addrOf (k + 149)) [] [] (InRange o 192) st st' → Cst vT st'.data → VecW st'.data.dmem o (fun l ↦ (u l).reduce) → Eventually tr R st') : Eventually tr R st := by
  obtain ⟨hg, hf, hkp, hpc, hsp⟩ := A
  let bs : List (BitVec 64 × Nat) := [(rspOf x.m0 - 40#64, 48), ((Kraken.label! tblE).toBitVec, 32), (o, 192)]
  have hr : Rgs x pr1 bs := by
    refine rgs_of (F := 40) hf (by decide) (fun r a' n' hb ↦ ?_) fun r hr r' hr' h h' ↦ ?_
    · have hi : r < 2 := (List.getElem?_eq_some_iff.1 hb).1
      interval_cases r <;> cases hb
      exacts [⟨fun _ ↦ tb.obj, fun h ↦ absurd (by decide) h⟩, ⟨fun h ↦ absurd h (by decide), fun _ ↦ oO⟩]
    · have hr : r < 2 := hr
      have hr' : r' < 2 := hr'
      have : ∀ r < 2, r + 1 ∉ pr1.ro → r = 1 := by decide
      exact (this r hr h).trans (this r' hr' h').symm
  have hwf := hr.wf hg hkp
  let fs : List (Nat → F192) := [fun l ↦ wE false (u l), fun l ↦ wE true (u l)]
  have dA : ∀ l < 8, ∀ c < 3, ∀ h, den (limbN (elOf fs)) (prodN 0 l c h) = half h (coef (u l) c) := fun l hl c hc h ↦ den_prodN (a := 0) rfl rfl hl hc h
  have lA : ∀ l < 8, ∀ c < 3, ∀ h, frOk x.fsz (loc1 l c h) = true := by rw [hf]; exact loc_ok.1
  have hS : PSt pr1 bs k 81 st.data v1 (limbN (elOf fs)) (sumTab loc1 (prodN 0)) st := by
    refine hr.start hg hkp hpc ⟨rfl, rfl, rfl, trivial⟩ ?_ ?_ ?_ (fun _ hm ↦ by cases hm) (tb.words rfl hR) hi (sU.tab hr hwf lA dA)
    · simp only [pr1, List.mem_singleton, forall_eq]; rfl
    · simp only [pr1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hsp.trans (BitVec.add_zero _).symm, hcx.trans (BitVec.add_zero _).symm⟩
    · simp only [pr1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨align32 rfl tb.al, align32 rfl aO⟩
  refine PSt.toX (vc := []) (L := []) (W := InRange o 192) hlift hpl hr hg hS (by simp) red1_ok (by simp) (by simp [pr1]) ?_ fun s1 d1 _ m1 hi1 t1 ↦ ?_
  · intro q hq h0 a n hb q' h1 h2
    simp only [pr1, List.mem_singleton] at hq
    subst hq
    cases hb
    dsimp only at h1 h2
    exact (Sym.inRange_iff oO.1).2 (by omega)
  · have wf1 := hr.wf hg (hkp.trans d1.kept)
    refine cont s1 d1 (cst_of (env := pr1.env bs st.data) (p := pr1) (bs := bs) m1 hi1) ?_
    have := vecW_of_tab wf1 (r := 2) (o := 0) (n := 192) (a := o) rfl (by decide) t1 (f := fun l ↦ (u l).reduce) fun l hl c hc ↦ by
      rw [den_redW (b := limbN (elOf fs)) (t := prodN 0 l c) rfl, dA l hl c hc, dA l hl c hc, ← limb_reduce _ hc]
    rwa [show off o 0 = o from BitVec.add_zero _] at this

theorem out_eval {env : Env} {s : Sym} {o : BitVec 64} {j : Nat} (hc : env.regs .rcx = o) (hs : s.eval env = BitVec.ofNat 64 j) : (outS s).eval env = off o (192 * j) := by
  have e1 := ev_mul hs (ev_lit 2)
  have e2 := ev_add hs e1
  have e3 := ev_shl (j := 6) e2 (by decide)
  show BinOp.apply .add .W64 (env.regs .rcx) ((Sym.bin .shl .W64 (.bin .add .W64 s (.bin .mul .W64 s (.lit 2))) (.lit 6)).eval env) = _
  rw [e3, hc]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show (j + j * 2) * 2 ^ 6 = 192 * j by omega]

/-- **A right form's value is reduced and stored**, and the next group. -/
theorem red2_step (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed code k) (A : AtE x k 182 st) (hR : ∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a) (tb : TblAt tblE x)
    {o : BitVec 64} {j g m : Nat} (oO : WObj x (off o (192 * j)) 192) (aO : (off o (192 * j)).toNat % 32 = 0) (hcx : reg st.data .rcx = o) (hdi : reg st.data .rdi = BitVec.ofNat 64 j)
    (h12 : reg st.data .r12 = BitVec.ofNat 64 g) (h10 : reg st.data .r10 = BitVec.ofNat 64 m) (hm : m < 2 ^ 64) (hgm : g < m) (hi : Hi st.data v2) (cs : Cst vT st.data) {u : Nat → F192Unreduced}
    (sU : SumF x st.data loc2 u) {R : MachineState → Prop}
    (cont : ∀ st', Did x (Host.addrOf (k + if g + 1 = m then 341 else 255)) [.rax, .r12] [] (InRange (off o (192 * j)) 192) st st' → reg st'.data .r12 = BitVec.ofNat 64 (g + 1) → Cst vT st'.data →
      VecW st'.data.dmem (off o (192 * j)) (fun l ↦ (u l).reduce) → Eventually tr R st') : Eventually tr R st := by
  obtain ⟨hg, hf, hkp, hpc, hsp⟩ := A
  let bs : List (BitVec 64 × Nat) := [(rspOf x.m0 - 40#64, 48), ((Kraken.label! tblE).toBitVec, 32), (off o (192 * j), 192)]
  have hr : Rgs x pr2 bs := by
    refine rgs_of (F := 40) hf (by decide) (fun r a' n' hb ↦ ?_) fun r hr r' hr' h h' ↦ ?_
    · have hi : r < 2 := (List.getElem?_eq_some_iff.1 hb).1
      interval_cases r <;> cases hb
      exacts [⟨fun _ ↦ tb.obj, fun h ↦ absurd (by decide) h⟩, ⟨fun h ↦ absurd h (by decide), fun _ ↦ oO⟩]
    · have hr : r < 2 := hr
      have hr' : r' < 2 := hr'
      have : ∀ r < 2, r + 1 ∉ pr2.ro → r = 1 := by decide
      exact (this r hr h).trans (this r' hr' h').symm
  have hwf := hr.wf hg hkp
  let fs : List (Nat → F192) := [fun l ↦ wE false (u l), fun l ↦ wE true (u l)]
  have dA : ∀ l < 8, ∀ c < 3, ∀ h, den (limbN (elOf fs)) (prodN 0 l c h) = half h (coef (u l) c) := fun l hl c hc h ↦ den_prodN (a := 0) rfl rfl hl hc h
  have lA : ∀ l < 8, ∀ c < 3, ∀ h, frOk x.fsz (loc2 l c h) = true := by rw [hf]; exact loc_ok.2
  have hS : PSt pr2 bs k 182 st.data v2 (limbN (elOf fs)) (sumTab loc2 (prodN 0)) st := by
    refine hr.start hg hkp hpc ⟨rfl, rfl, rfl, trivial⟩ ?_ ?_ ?_ ?_ (tb.words rfl hR) hi (sU.tab hr hwf lA dA)
    · simp only [pr2, pr1, List.mem_singleton, forall_eq]; rfl
    · simp only [pr2, List.mem_singleton, forall_eq]
      exact hsp.trans (BitVec.add_zero _).symm
    · simp only [pr2, pr1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨align32 rfl tb.al, align32 rfl aO⟩
    · simp only [pr2, List.mem_singleton, forall_eq]
      exact (out_eval (env := pr2.env bs st.data) (s := .reg .rdi) hcx hdi).trans (BitVec.add_zero _).symm
  have ei : incS.eval (pr2.env bs st.data) = BitVec.ofNat 64 (g + 1) := ev_add (show (Sym.reg .r12).eval _ = _ from h12) (ev_lit 1)
  have cz : (SBool.cmp .eq .W64 incS (.reg .r10)).eval (pr2.env bs st.data) = decide (g + 1 = m) := ev_eq ei h10 (by omega) hm
  have ok : red2Ok (if g + 1 = m then 341 else 255) (!decide (g + 1 = m)) = true := by
    have := red2_ok
    rw [Bool.and_eq_true] at this
    by_cases h : g + 1 = m
    · simp only [h, ite_true, decide_true]; exact this.2
    · simp only [h, ite_false, decide_false]; exact this.1
  refine PSt.toX (L := []) (W := InRange (off o (192 * j)) 192) hlift hpl hr hg hS cs ok ?_ (by simp [pr2, pr1]) ?_ fun s1 d1 r1 m1 hi1 t1 ↦ ?_
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    rw [cz]
    cases decide (g + 1 = m) <;> decide
  · intro q hq h0 a n hb q' h1 h2
    simp only [pr2, pr1, List.mem_singleton] at hq
    subst hq
    cases hb
    dsimp only at h1 h2
    exact (Sym.inRange_iff oO.1).2 (by omega)
  · have wf1 := hr.wf hg (hkp.trans d1.kept)
    refine cont s1 d1 ((r1 (.r12, incS) (by simp)).trans ei) (cst_of (env := pr2.env bs st.data) (p := pr2) (bs := bs) m1 hi1) ?_
    have := vecW_of_tab wf1 (r := 2) (o := 0) (n := 192) (a := off o (192 * j)) rfl (by decide) t1 (f := fun l ↦ (u l).reduce) fun l hl c hc ↦ by
      rw [den_redW (b := limbN (elOf fs)) (t := prodN 0 l c) rfl, dA l hl c hc, dA l hl c hc, ← limb_reduce _ hc]
    rwa [show off (off o (192 * j)) 0 = off o (192 * j) from BitVec.add_zero _] at this

end

end ProverAsm.Bus.X64.Table.Ent
