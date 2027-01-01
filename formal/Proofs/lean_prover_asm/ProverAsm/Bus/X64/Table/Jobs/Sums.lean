module

public import ProverAsm.Bus.X64.Table.Jobs.TailTabs

/-!
# The job of `table_sumcheck::fold_and_message`: one group, and the block's tail

A block's two sums of products and the worker's two accumulators are eight unreduced elements each, whose words are in vector registers and in the frame
(`SumF`). `grp_step`: one group's stretch adds its two products. `tail_step`: the tail reduces the sums and multiplies them into the accumulators.
-/

namespace ProverAsm.Bus.X64.Table.Fold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.FieldE
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (Term den addT redT coefT limb limbN sumE coef half den_addT den_append den_coefT den_map_op add_self_shl opV half_xor limb_add)
open ProverX64V3Clmul.Bus.FoldAndMessageClosure0Closure1 (code)
open ProverAsm.Field.Lanes (red red_asm)

@[expose] public section

/-- What a place of the code's own holds: a lane of a vector register, or a word of the frame. -/
def rdF (x : Cx) (d : MachineData) : Loc → BitVec 64
  | .vr r j => lane64 (d.zmms.get512 r) j
  | .mem _ o => word d.dmem (rspOf x.m0 - BitVec.ofNat 64 x.fsz + BitVec.ofNat 64 o)

def frOk (fsz : Nat) : Loc → Bool
  | .vr _ _ => true
  | .mem r o => r == 0 && decide (o + 8 ≤ fsz + 8)

/-- The words of the unreduced elements `u` are at the places `loc`. -/
def SumF (x : Cx) (d : MachineData) (loc : Nat → Nat → Bool → Loc) (u : Nat → F192Unreduced) : Prop :=
  ∀ l < 8, ∀ c < 3, ∀ h, rdF x d (loc l c h) = half h (coef (u l) c)

/-- `eqr`'s eight elements are in the frame as the code loads them. -/
def EqF (x : Cx) (d : MachineData) (f : Nat → F192) : Prop := ∀ e ∈ eqFr, ∀ j < 4, rdF x d (fL e.1 j) = limb (f ((e.2 + j) / 3)) ((e.2 + j) % 3)

/-- The vector registers `vl` are zero above their four lanes. -/
def Hi (d : MachineData) (vl : List RegMm) : Prop := ∀ r ∈ vl, ∀ j, 4 ≤ j → j < 8 → lane64 (d.zmms.get512 r) j = 0

/-- The low words, or the high ones, of an unreduced element. -/
def wE (h : Bool) (u : F192Unreduced) : F192 := ⟨half h u.d0, half h u.d1, half h u.d2⟩

/-- Names for groups of eight elements. -/
def elOf (fs : List (Nat → F192)) (i : Nat) : F192 := fs.getD (i / 8) (fun _ ↦ ⟨0, 0, 0⟩) (i % 8)

end

public section

theorem elOf_at (fs : List (Nat → F192)) (a : Nat) {l : Nat} (hl : l < 8) : elOf fs (8 * a + l) = fs.getD a (fun _ ↦ ⟨0, 0, 0⟩) l := by
  unfold elOf
  rw [show (8 * a + l) / 8 = a by omega, show (8 * a + l) % 8 = l by omega]

theorem limb_wE (h : Bool) (u : F192Unreduced) (c : Nat) : limb (wE h u) c = half h (coef u c) := by
  unfold limb coef wE
  split
  · rfl
  · split <;> rfl

theorem den_nm (el : Nat → F192) (i : Nat) {c : Nat} (hc : c < 3) : den (limbN el) (nmT (3 * i + c)) = limb (el i) c := by
  rw [den_nmT]
  unfold limbN
  rw [show (3 * i + c) / 3 = i by omega, show (3 * i + c) % 3 = c by omega]

/-- The names of a sum's words. -/
theorem den_prodN {fs : List (Nat → F192)} {a : Nat} {u : Nat → F192Unreduced} (h0 : fs.getD a (fun _ ↦ ⟨0, 0, 0⟩) = fun l ↦ wE false (u l))
    (h1 : fs.getD (a + 1) (fun _ ↦ ⟨0, 0, 0⟩) = fun l ↦ wE true (u l)) {l c : Nat} (hl : l < 8) (hc : c < 3) (h : Bool) :
    den (limbN (elOf fs)) (prodN (8 * a) l c h) = half h (coef (u l) c) := by
  unfold prodN
  rw [den_nm _ _ hc, ← limb_wE]
  cases h
  · rw [Bool.toNat_false, Nat.mul_zero, Nat.add_zero, elOf_at _ _ hl, h0]
  · rw [Bool.toNat_true, show 8 * a + 8 * 1 + l = 8 * (a + 1) + l by omega, elOf_at _ _ hl, h1]

theorem coef_xor (u v : F192Unreduced) (c : Nat) : coef (u.xor v) c = coef u c ^^^ coef v c := by
  unfold coef F192Unreduced.xor
  split
  · rfl
  · split <;> rfl

theorem limb_reduce (u : F192Unreduced) {c : Nat} (hc : c < 3) : limb u.reduce c = red (half false (coef u c)) (half true (coef u c)) := by
  have e : ∀ p : BitVec 128, ProverAsm.Field.reduce p = red (half false p) (half true p) := ProverAsm.Field.reduce_eq
  rw [F192Unreduced.reduce_eq]
  interval_cases c <;> exact e _

theorem den_redW {b : Nat → BitVec 64} {t : Bool → List Term} (hp : (t true).all (fun t ↦ t.1 = 0) = true) : den b (redW t) = red (den b (t false)) (den b (t true)) := by
  have e4 : ∀ x : BitVec 64, opV 4 x = x <<< 1 <<< 3 := fun x ↦ by rw [← BitVec.shiftLeft_add]; rfl
  have e65 : ∀ x : BitVec 64, opV 65 x = ProverAsm.Field.Lanes.spill (x >>> 60) := fun x ↦ rfl
  simp only [redW, den_append, den_map_op _ _ hp, red_asm, add_self_shl]
  rw [e4, e65, show ∀ x : BitVec 64, opV 1 x = x <<< 1 from fun _ ↦ rfl, show ∀ x : BitVec 64, opV 3 x = x <<< 3 from fun _ ↦ rfl,
    BitVec.shiftLeft_xor_distrib]
  ac_rfl

theorem sumTab_mem {loc : Nat → Nat → Bool → Loc} {t : Nat → Nat → Bool → List Term} {l c : Nat} (hl : l < 8) (hc : c < 3) (h : Bool) :
    (loc l c h, t l c h) ∈ sumTab loc t :=
  List.mem_flatMap.2 ⟨l, List.mem_range.2 hl, List.mem_flatMap.2 ⟨c, List.mem_range.2 hc, List.mem_map.2 ⟨h, by cases h <;> simp, rfl⟩⟩⟩

variable [Host] {x : Cx} {p : Ph} {bs : List (BitVec 64 × Nat)}

theorem at_rdF (hr : Rgs x p bs) {d : MachineData} (hwf : (p.env bs d).WFRo) {l : Loc} (h : frOk x.fsz l = true) : p.at bs d l = rdF x d l := by
  cases l with
  | vr r j => rfl
  | mem r o =>
    simp only [frOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    exact Ph.at_mem hwf hr.fr h

/-- A sum as a table. -/
theorem SumF.tab (hr : Rgs x p bs) {d : MachineData} (hwf : (p.env bs d).WFRo) {loc : Nat → Nat → Bool → Loc} (hloc : ∀ l < 8, ∀ c < 3, ∀ h, frOk x.fsz (loc l c h) = true)
    {u : Nat → F192Unreduced} (h : SumF x d loc u) {t : Nat → Nat → Bool → List Term} {b : Nat → BitVec 64} (ht : ∀ l < 8, ∀ c < 3, ∀ h, den b (t l c h) = half h (coef (u l) c)) :
    ∀ e ∈ sumTab loc t, p.at bs d e.1 = den b e.2 := by
  intro e he
  obtain ⟨l, hl, he⟩ := List.mem_flatMap.1 he
  obtain ⟨c, hc, he⟩ := List.mem_flatMap.1 he
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 he
  have hl := List.mem_range.1 hl
  have hc := List.mem_range.1 hc
  rw [at_rdF hr hwf (hloc l hl c hc g), ht l hl c hc g]
  exact h l hl c hc g

theorem SumF.of_tab (hr : Rgs x p bs) {d : MachineData} (hwf : (p.env bs d).WFRo) {loc : Nat → Nat → Bool → Loc} (hloc : ∀ l < 8, ∀ c < 3, ∀ h, frOk x.fsz (loc l c h) = true)
    {t : Nat → Nat → Bool → List Term} {b : Nat → BitVec 64} (h : ∀ e ∈ sumTab loc t, p.at bs d e.1 = den b e.2) {u : Nat → F192Unreduced}
    (ht : ∀ l < 8, ∀ c < 3, ∀ h, den b (t l c h) = half h (coef (u l) c)) : SumF x d loc u := fun l hl c hc g ↦ by
  rw [← at_rdF hr hwf (hloc l hl c hc g), ← ht l hl c hc g]
  exact h _ (sumTab_mem hl hc g)

variable {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {st : MachineState}

/-- The machine at the start of a stretch of `fold_and_message`'s job, at the directive `i`. -/
structure AtF (x : Cx) (k i : Nat) (st : MachineState) : Prop where
  good : Good x
  fsz : x.fsz = 2080
  kept : Kept x.m0.dmem st.data.dmem
  pc : st.pc = Host.addrOf (k + i)
  rsp : rspOf st.data = rspOf x.m0 - 2072#64

omit [Host] in
theorem rsp_ptr (x : Cx) : rspOf x.m0 - 2072#64 = rspOf x.m0 - 2080#64 + 8#64 := by bv_omega

/-- **One group's stretch**: the windows `L` and `H` hold the group's two columns of the folded block below and above. -/
theorem grp_step (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hp : Placed code k) (h : AtF x k 1121 st) {one : Bool} {L H : BitVec 64}
    (oL : WObj x L 384) (oH : WObj x H 384) (hLH : Apart L 384 H 384) (aL : L.toNat % 32 = 0) (aH : H.toNat % 32 = 0)
    (hc : reg st.data .rcx + reg st.data .r14 = (if one then H else L) - 192#64) (h10 : reg st.data .r10 + reg st.data .r14 = L + 352#64)
    (h13 : reg st.data .r13 + reg st.data .r14 = H + 352#64) {fa fb ga gb : Nat → F192} (va : VecW st.data.dmem L fa) (vb : VecW st.data.dmem (off L 192) fb)
    (wa : VecW st.data.dmem H ga) (wb : VecW st.data.dmem (off H 192) gb) {uA uB : Nat → F192Unreduced} (sA : SumF x st.data locA uA) (sB : SumF x st.data locB uB)
    (hi : Hi st.data grpV) {R : MachineState → Prop}
    (cont : ∀ st', Did x (Host.addrOf (k + 1324)) [] [(56, 216), (296, 680), (1384, 1544)] (fun _ ↦ False) st st' → Hi st'.data grpV →
      SumF x st'.data locA (fun l ↦ (uA l).xor (mulUnreduced (if one then ga l else fa l) (if one then gb l else fb l))) →
      SumF x st'.data locB (fun l ↦ (uB l).xor (mulUnreduced ((fa l).add (ga l)) ((fb l).add (gb l)))) → Eventually tr R st') : Eventually tr R st := by
  obtain ⟨hg, hf, hk, hpc, hsp⟩ := h
  let bs : List (BitVec 64 × Nat) := [(rspOf x.m0 - 2080#64, 2088), (L, 384), (H, 384)]
  have hr : Rgs x (gp one) bs := by
    refine ⟨by rw [hf]; rfl, by simp [gp], fun i a n h0 hb hro ↦ ?_, fun i a n h0 hb hro ↦ ?_, fun i a n i' a' n' h0 h0' hne hb hb' _ _ ↦ ?_⟩
    · simp [gp] at hro
    · have hi : i < 3 := (List.getElem?_eq_some_iff.1 hb).1
      interval_cases i <;> cases hb <;> assumption
    · have hi : i < 3 := (List.getElem?_eq_some_iff.1 hb).1
      have hi' : i' < 3 := (List.getElem?_eq_some_iff.1 hb').1
      interval_cases i <;> interval_cases i' <;> first | exact absurd rfl hne | (cases hb; cases hb'; first | exact hLH | exact hLH.symm)
  have hwf := hr.wf hg hk
  have o0 : ∀ a : BitVec 64, off a 0 = a := fun a ↦ by simp [off]
  let fs : List (Nat → F192) := [fa, fb, ga, gb, fun l ↦ wE false (uA l), fun l ↦ wE true (uA l), fun l ↦ wE false (uB l), fun l ↦ wE true (uB l)]
  have e0 : ∀ l < 8, elOf fs l = fa l := fun l hl ↦ by have := elOf_at fs 0 hl; rwa [Nat.mul_zero, Nat.zero_add] at this
  have e1 : ∀ l < 8, elOf fs (8 + l) = fb l := fun l hl ↦ elOf_at fs 1 hl
  have e2 : ∀ l < 8, elOf fs (16 + l) = ga l := fun l hl ↦ elOf_at fs 2 hl
  have e3 : ∀ l < 8, elOf fs (24 + l) = gb l := fun l hl ↦ elOf_at fs 3 hl
  have dA : ∀ l < 8, ∀ c < 3, ∀ h, den (limbN (elOf fs)) (prodN 32 l c h) = half h (coef (uA l) c) := fun l hl c hc h ↦ den_prodN (a := 4) rfl rfl hl hc h
  have dB : ∀ l < 8, ∀ c < 3, ∀ h, den (limbN (elOf fs)) (prodN 48 l c h) = half h (coef (uB l) c) := fun l hl c hc h ↦ den_prodN (a := 6) rfl rfl hl hc h
  have lA : ∀ l < 8, ∀ c < 3, ∀ h, frOk x.fsz (locA l c h) = true := by rw [hf]; decide
  have lB : ∀ l < 8, ∀ c < 3, ∀ h, frOk x.fsz (locB l c h) = true := by rw [hf]; decide
  have hS : PSt (gp one) bs k 1121 st.data grpV (limbN (elOf fs)) grpT0 st := by
    refine hr.start hg hk hpc ⟨rfl, rfl, rfl, trivial⟩ (fun _ hm ↦ by cases hm) ?_ ?_ ?_ (fun _ hm ↦ by cases hm) hi ?_
    · simp only [gp, List.mem_singleton, forall_eq]
      exact hsp.trans (rsp_ptr x)
    · simp only [gp, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨align32 rfl aL, align32 rfl aH⟩
    · simp only [gp, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      have ev : ∀ (e : Env) (r r' : Reg64), (Sym.bin .add .W64 (.reg r) (.reg r')).eval e = e.regs r + e.regs r' := fun e r r' ↦ by
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [ev, ev, ev]
      refine ⟨hc.trans ?_, h10, h13⟩
      cases one
      · show L - 192#64 = L + BitVec.ofInt 64 (-192)
        rw [show BitVec.ofInt 64 (-192) = -192#64 from rfl, BitVec.sub_eq_add_neg]
      · show H - 192#64 = H + BitVec.ofInt 64 (-192)
        rw [show BitVec.ofInt 64 (-192) = -192#64 from rfl, BitVec.sub_eq_add_neg]
    · intro e he
      simp only [grpT0, List.mem_append] at he
      rcases he with ((((he | he) | he) | he) | he) | he
      · exact vec_tab hwf (r := 1) (n := 384) rfl (by decide) ((o0 L).symm ▸ va) e0 e he
      · exact vec_tab hwf (r := 1) (n := 384) rfl (by decide) vb e1 e he
      · exact vec_tab hwf (r := 2) (n := 384) rfl (by decide) ((o0 H).symm ▸ wa) e2 e he
      · exact vec_tab hwf (r := 2) (n := 384) rfl (by decide) wb e3 e he
      · exact sA.tab hr hwf lA dA e he
      · exact sB.tab hr hwf lB dB e he
  obtain ⟨t, h1, hs⟩ := any_some (grpChain_ok one)
  refine hS.seg hlift hp (hr.inB hg) h1 fun st1 s1 ↦ ?_
  have hT := (s1.toKept0.same_tab hs).tab
  have z : ∀ a : F192, a.add ⟨0, 0, 0⟩ = a := fun a ↦ by simp [F192.add]
  refine cont st1 (hr.did hg hS s1 (by cases one <;> decide) (by simp [gp]) ?_) (fun r hr' j h4 h8 ↦ s1.hi ?_ h4 h8)
    (.of_tab hr s1.wf lA (fun e he ↦ hT e (List.mem_append_left _ he)) fun l hl c hc h ↦ ?_)
    (.of_tab hr s1.wf lB (fun e he ↦ hT e (List.mem_append_right _ he)) fun l hl c hc h ↦ ?_)
  · simp only [gp, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Nat.lt_irrefl, false_implies, true_and]
  · simp only [grpV, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [den_addT, dA l hl c hc h, den_coefT h _ _ hc, coef_xor, half_xor]
    cases one <;> simp only [sumE, List.foldr, z, Bool.false_eq_true, ite_true, ite_false, Nat.zero_add, Nat.reduceAdd, e0 l hl, e1 l hl, e2 l hl, e3 l hl]
  · rw [den_addT, dB l hl c hc h, den_coefT h _ _ hc, coef_xor, half_xor]
    simp only [sumE, List.foldr, z, e0 l hl, e1 l hl, e2 l hl, e3 l hl]

omit [Host] in
private theorem tailD_ok {f0 : Nat → F192} {uA uB : Nat → F192Unreduced} {fs : List (Nat → F192)}
    (h0 : fs.getD 0 (fun _ ↦ ⟨0, 0, 0⟩) = f0) (h1 : fs.getD 1 (fun _ ↦ ⟨0, 0, 0⟩) = fun l ↦ wE false (uA l)) (h2 : fs.getD 2 (fun _ ↦ ⟨0, 0, 0⟩) = fun l ↦ wE true (uA l))
    (h3 : fs.getD 3 (fun _ ↦ ⟨0, 0, 0⟩) = fun l ↦ wE false (uB l)) (h4 : fs.getD 4 (fun _ ↦ ⟨0, 0, 0⟩) = fun l ↦ wE true (uB l))
    (h6 : fs.getD 6 (fun _ ↦ ⟨0, 0, 0⟩) = fun l ↦ (f0 l).add (uA l).reduce) (h7 : fs.getD 7 (fun _ ↦ ⟨0, 0, 0⟩) = fun l ↦ (uB l).reduce) (i : Nat) :
    den (limbN (elOf fs)) (tailD i) = limbN (elOf fs) i := by
  have hl : i / 3 % 8 < 8 := by omega
  have hc : i % 3 < 3 := by omega
  have pl : ∀ q l c, (prodN q l c true).all (fun t ↦ t.1 = 0) = true := fun _ _ _ ↦ rfl
  unfold tailD
  simp only
  split
  · rename_i h
    have e : limbN (elOf fs) i = limb ((f0 (i / 3 % 8)).add (uA (i / 3 % 8)).reduce) (i % 3) := by
      unfold limbN
      rw [show i / 3 = 8 * 6 + i / 3 % 8 by omega, elOf_at _ _ hl, h6, show (8 * 6 + i / 3 % 8) % 8 = i / 3 % 8 by omega]
    rw [e, den_append, den_redW (pl _ _ _), den_nm _ _ hc, den_prodN (a := 1) h1 h2 hl hc, den_prodN (a := 1) h1 h2 hl hc, ← limb_reduce _ hc, limb_add]
    have := elOf_at fs 0 hl
    rw [Nat.mul_zero, Nat.zero_add] at this
    rw [this, h0]
  · split
    · rename_i h
      have e : limbN (elOf fs) i = limb (uB (i / 3 % 8)).reduce (i % 3) := by
        unfold limbN
        rw [show i / 3 = 8 * 7 + i / 3 % 8 by omega, elOf_at _ _ hl, h7, show (8 * 7 + i / 3 % 8) % 8 = i / 3 % 8 by omega]
      rw [e, den_redW (pl _ _ _), den_prodN (a := 3) h3 h4 hl hc, den_prodN (a := 3) h3 h4 hl hc, ← limb_reduce _ hc]
    · exact den_nmT _ i

/-- **The block's tail**: the first sum, reduced, with the constant column at `E` added, and the second one, reduced, are multiplied by `eqr`'s elements into the
accumulators. -/
theorem tail_step (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hp : Placed code k) (h : AtF x k 400 st) (htb : TblIn x)
    (hR : ∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a) {E : BitVec 64} (oE : WObj x E 192) (aE : E.toNat % 32 = 0) (hc : reg st.data .rcx = E)
    {f0 fq : Nat → F192} (v0 : VecW st.data.dmem E f0) (hq : EqF x st.data fq) {uA uB aA aB : Nat → F192Unreduced} (sA : SumF x st.data locA uA)
    (sB : SumF x st.data locB uB) (cA : SumF x st.data accA aA) (cB : SumF x st.data accB aB) (hi : Hi st.data grpV) {R : MachineState → Prop}
    (cont : ∀ st', Did x (Host.addrOf (k + 781)) [] [(56, 216), (296, 2008)] (fun _ ↦ False) st st' → Hi st'.data tailV →
      SumF x st'.data accA (fun l ↦ (aA l).xor (mulUnreduced ((f0 l).add (uA l).reduce) (fq l))) →
      SumF x st'.data accB' (fun l ↦ (aB l).xor (mulUnreduced (uB l).reduce (fq l))) → Eventually tr R st') : Eventually tr R st := by
  obtain ⟨hg, hf, hk, hpc, hsp⟩ := h
  let bs : List (BitVec 64 × Nat) := [(rspOf x.m0 - 2080#64, 2088), ((Kraken.label! tblL).toBitVec, 32), (E, 192)]
  have hr : Rgs x tp bs := by
    refine ⟨by rw [hf]; rfl, by decide, fun i a n h0 hb hro ↦ ?_, fun i a n h0 hb hro ↦ ?_, fun i a n i' a' n' h0 h0' hne hb hb' hro hro' ↦ ?_⟩
    · have hi : i < 3 := (List.getElem?_eq_some_iff.1 hb).1
      interval_cases i <;> first | (cases hb; exact htb.obj) | exact absurd hro (by decide)
    · have hi : i < 3 := (List.getElem?_eq_some_iff.1 hb).1
      interval_cases i <;> first | (cases hb; exact oE) | exact absurd (by decide) hro
    · have hi : i < 3 := (List.getElem?_eq_some_iff.1 hb).1
      have hi' : i' < 3 := (List.getElem?_eq_some_iff.1 hb').1
      have e : ∀ j, j < 3 → 0 < j → j ∉ tp.ro → j = 2 := fun j _ _ hn ↦ by interval_cases j <;> first | rfl | exact absurd (by decide) hn
      exact absurd ((e i hi h0 hro).trans (e i' hi' h0' hro').symm) hne
  have hwf := hr.wf hg hk
  have o0 : ∀ a : BitVec 64, off a 0 = a := fun a ↦ by simp [off]
  let fs : List (Nat → F192) := [f0, fun l ↦ wE false (uA l), fun l ↦ wE true (uA l), fun l ↦ wE false (uB l), fun l ↦ wE true (uB l), fq,
    fun l ↦ (f0 l).add (uA l).reduce, fun l ↦ (uB l).reduce, fun l ↦ wE false (aA l), fun l ↦ wE true (aA l), fun l ↦ wE false (aB l), fun l ↦ wE true (aB l)]
  have e0 : ∀ l < 8, elOf fs l = f0 l := fun l hl ↦ by have := elOf_at fs 0 hl; rwa [Nat.mul_zero, Nat.zero_add] at this
  have e5 : ∀ l < 8, elOf fs (40 + l) = fq l := fun l hl ↦ elOf_at fs 5 hl
  have e6 : ∀ l < 8, elOf fs (48 + l) = (f0 l).add (uA l).reduce := fun l hl ↦ elOf_at fs 6 hl
  have e7 : ∀ l < 8, elOf fs (56 + l) = (uB l).reduce := fun l hl ↦ elOf_at fs 7 hl
  have dA : ∀ l < 8, ∀ c < 3, ∀ h, den (limbN (elOf fs)) (prodN 8 l c h) = half h (coef (uA l) c) := fun l hl c hc h ↦ den_prodN (a := 1) rfl rfl hl hc h
  have dB : ∀ l < 8, ∀ c < 3, ∀ h, den (limbN (elOf fs)) (prodN 24 l c h) = half h (coef (uB l) c) := fun l hl c hc h ↦ den_prodN (a := 3) rfl rfl hl hc h
  have dC : ∀ l < 8, ∀ c < 3, ∀ h, den (limbN (elOf fs)) (prodN 64 l c h) = half h (coef (aA l) c) := fun l hl c hc h ↦ den_prodN (a := 8) rfl rfl hl hc h
  have dD : ∀ l < 8, ∀ c < 3, ∀ h, den (limbN (elOf fs)) (prodN 80 l c h) = half h (coef (aB l) c) := fun l hl c hc h ↦ den_prodN (a := 10) rfl rfl hl hc h
  have lA : ∀ l < 8, ∀ c < 3, ∀ h, frOk x.fsz (locA l c h) = true := by rw [hf]; decide
  have lB : ∀ l < 8, ∀ c < 3, ∀ h, frOk x.fsz (locB l c h) = true := by rw [hf]; decide
  have lC : ∀ l < 8, ∀ c < 3, ∀ h, frOk x.fsz (accA l c h) = true := by rw [hf]; decide
  have lD : ∀ l < 8, ∀ c < 3, ∀ h, frOk x.fsz (accB l c h) = true := by rw [hf]; decide
  have lD' : ∀ l < 8, ∀ c < 3, ∀ h, frOk x.fsz (accB' l c h) = true := by rw [hf]; decide
  have hS : PSt tp bs k 400 st.data grpV (limbN (elOf fs)) tailT0 st := by
    refine hr.start hg hk hpc ⟨rfl, rfl, rfl, trivial⟩ ?_ ?_ ?_ (fun _ hm ↦ by cases hm) (htb.words rfl hR) hi ?_
    · simp only [tp, List.mem_singleton, forall_eq]; rfl
    · simp only [tp, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hsp.trans (rsp_ptr x), hc.trans (BitVec.add_zero _).symm⟩
    · simp only [tp, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨align32 rfl htb.al, align32 rfl aE⟩
    · intro e he
      simp only [tailT0, List.mem_append] at he
      rcases he with ((((he | he) | he) | he) | he) | he
      · exact vec_tab hwf (r := 2) (n := 192) rfl (by decide) ((o0 E).symm ▸ v0) e0 e he
      · exact sA.tab hr hwf lA dA e he
      · exact sB.tab hr hwf lB dB e he
      · obtain ⟨q, hq', he⟩ := List.mem_flatMap.1 he
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
        have hj := List.mem_range.1 hj
        have hw : q.2 + j < 24 := by
          have : ∀ q ∈ eqFr, q.2 ≤ 20 := by decide
          have := this q hq'
          omega
        have ho : ∀ q ∈ eqFr, ∀ j < 4, frOk x.fsz (fL q.1 j) = true := by rw [hf]; decide
        rw [at_rdF hr hwf (ho q hq' j hj), hq q hq' j hj, den_nmT]
        unfold limbN
        rw [show (3 * 40 + (q.2 + j)) / 3 = 40 + (q.2 + j) / 3 by omega, show (3 * 40 + (q.2 + j)) % 3 = (q.2 + j) % 3 by omega, e5 _ (by omega)]
      · exact cA.tab hr hwf lC dC e he
      · exact cB.tab hr hwf lD dD e he
  have hD := tailD_ok (fs := fs) (f0 := f0) (uA := uA) (uB := uB) rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨t5, h1, hs⟩ := any_some tailChain_ok
  obtain ⟨t4, h1, h5⟩ := Option.bind_eq_some_iff.1 h1
  obtain ⟨t3, h1, h4⟩ := Option.bind_eq_some_iff.1 h1
  obtain ⟨t2, h1, h3⟩ := Option.bind_eq_some_iff.1 h1
  obtain ⟨t1, h1, h2⟩ := Option.bind_eq_some_iff.1 h1
  obtain ⟨r1, h1, n1⟩ := Option.bind_eq_some_iff.1 h1
  obtain ⟨r2, h2, n2⟩ := Option.bind_eq_some_iff.1 h2
  obtain ⟨r3, h3, n3⟩ := Option.bind_eq_some_iff.1 h3
  obtain ⟨r4, h4, n4⟩ := Option.bind_eq_some_iff.1 h4
  have hin := hr.inB hg
  refine hS.segA hlift hp hin h1 fun st1 s1 ↦ (s1.name hD n1).segA hlift hp hin h2 fun st2 s2 ↦ (s2.name hD n2).segA hlift hp hin h3 fun st3 s3 ↦
    (s3.name hD n3).segA hlift hp hin h4 fun st4 s4 ↦ (s4.name hD n4).segA hlift hp hin h5 fun st5 s5 ↦ ?_
  have hT := (s5.toKept0.same_tab hs).tab
  have z : ∀ a : F192, a.add ⟨0, 0, 0⟩ = a := fun a ↦ by simp [F192.add]
  refine cont st5 (hr.did hg hS s5 (by decide) (by decide) ?_) (fun r hr' j h4 h8 ↦ s5.hi ?_ h4 h8)
    (.of_tab hr s5.wf lC (fun e he ↦ hT e (List.mem_append_left _ he)) fun l hl c hc h ↦ ?_)
    (.of_tab hr s5.wf lD' (fun e he ↦ hT e (List.mem_append_right _ he)) fun l hl c hc h ↦ ?_)
  · simp only [tp, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Nat.lt_irrefl, false_implies, true_and]
  · simp only [tailV, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [den_addT, dC l hl c hc h, den_coefT h _ _ hc, coef_xor, half_xor]
    simp only [sumE, List.foldr, z, e5 l hl, e6 l hl]
  · rw [den_addT, dD l hl c hc h, den_coefT h _ _ hc, coef_xor, half_xor]
    simp only [sumE, List.foldr, z, e5 l hl, e7 l hl]

end

end ProverAsm.Bus.X64.Table.Fold
