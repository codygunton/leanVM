module

public import ProverAsm.Bus.X64.Table.Small.GrpTabs
public import ProverAsm.Bus.X64.Table.Jobs.Value
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckMessageSmall
public meta import ProverAsm.Bus.X64.Table.Small.GrpTabs
public meta import ProverAsm.Bus.X64.Table.Jobs.FoldLoop
import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# `table_sumcheck::message_small`: the loop over the groups

`grp_loop`: the loop from `.LBB357_5` adds each group's two products to the two sums, and ends at `.LBB357_40`.
-/

namespace ProverAsm.Bus.X64.Table.Small

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.FieldE ProverAsm.Runtime
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr (StepSums.toNat_off)
open ProverX64V3Clmul.KeccakGkr.RowsSums (den addT limb limbN sumE coef half den_addT den_coefT half_xor)
open ProverAsm.Bus.X64.Table.Fold
open ProverX64V3Clmul.Bus.TableSumcheckMessageSmall (code)

@[expose] public section

/-- The control code: only the frame is a region. -/
def ct : Ph where
  sizes := [1448]
  ro := []
  regs := [(.rsp, .ptr 0 8)]
  lim := []

/-- The machine at the directive `i`, `x` a stretch of `message_small` with its frame of 1440 bytes. -/
structure AtS [Host] (x : Cx) (k i : Nat) (st : MachineState) : Prop where
  good : Good x
  fsz : x.fsz = 1440
  kept : Kept x.m0.dmem st.data.dmem
  pc : st.pc = Host.addrOf (k + i)
  rsp : rspOf st.data = rspOf x.m0 - 1432#64

/-- The ranges of the frame that the loop writes. -/
def grpL : List (Nat × Nat) := [(8, 40), (88, 248), (440, 760), (936, 968), (1000, 1032), (1128, 1288)]
def grpCh : List Reg64 := [.rax, .rdx, .rsi, .rdi]

/-- The regions of a group's stretch. -/
abbrev bsG (x : Cx) (L H : BitVec 64) : List (BitVec 64 × Nat) := [(rspOf x.m0 - 1440#64, 1448), (L, 384), (H, 384)]

/-- **The groups' loop** with `n` groups added: the two blocks `lo` and `hi`, of `w = 1 + 2 m` vectors. -/
structure GrpSt [Host] (x : Cx) (k w m n : Nat) (one : Bool) (lo hi : BitVec 64) (fa fb : Nat → Nat → F192) (st : MachineState) : Prop where
  at' : AtS x k 337 st
  r14 : reg st.data .r14 = BitVec.ofNat 64 w
  rdi : reg st.data .rdi = BitVec.ofNat 64 (1 + 2 * n)
  rsi : reg st.data .rsi = BitVec.ofNat 64 (272 + 192 * n)
  rdx : reg st.data .rdx = BitVec.ofNat 64 (2 ^ 64 - (m - n))
  rcx : reg st.data .rcx = if one then hi else lo
  r13 : reg st.data .r13 = lo
  rbp : reg st.data .rbp = hi
  hi' : Hi st.data grpV
  sA : SumF x st.data locA (accU (endT one fa fb) n)
  sB : SumF x st.data locB (accU (slopeT fa fb) n)
  vA : Vs st.data.dmem lo w fa
  vB : Vs st.data.dmem hi w fb

end

sym_walk wG0 := run code (jumpTable code) cuts 337 ((gp false).S grpV)
sym_walk wG1 := run code (jumpTable code) cuts 337 ((gp true).S grpV)
sym_walk w545 := run code (jumpTable code) cuts 545 (ct.S grpV)

theorem grp0_ok : (tabAt grpT0 wG0.S2 ((grpT1 false).map (·.1))).any (sameT · (grpT1 false)) = true ∧ (gp false).keeps wG0.S2 = true ∧ (gp false).ok wG0.S2 grpV = true := by
  decide +kernel
theorem grp1_ok : (tabAt grpT0 wG1.S2 ((grpT1 true).map (·.1))).any (sameT · (grpT1 true)) = true ∧ (gp true).keeps wG1.S2 = true ∧ (gp true).ok wG1.S2 grpV = true := by
  decide +kernel

public section

variable [Host] {x : Cx} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {st : MachineState}

/-- The next point of a stretch. -/
theorem AtS.next {i j : Nat} (h : AtS x k i st) {st' : MachineState} {ch : List Reg64} {L : List (Nat × Nat)} {W : BitVec 64 → Prop}
    (hD : Did x (Host.addrOf (k + j)) ch L W st st') (hc : .rsp ∉ ch) : AtS x k j st' :=
  ⟨h.good, h.fsz, h.kept.trans hD.kept, hD.pc, (hD.regs .rsp hc).trans h.rsp⟩

/-- The control code's start. -/
theorem AtS.ctl {i : Nat} (h : AtS x k i st) {vl : List RegMm} (hi : Hi st.data vl) :
    Rgs x ct [(rspOf x.m0 - 1440#64, 1448)] ∧ PSt ct [(rspOf x.m0 - 1440#64, 1448)] k i st.data vl (fun _ ↦ 0) [] st := by
  have hr : Rgs x ct [(rspOf x.m0 - 1440#64, 1448)] := by
    refine ⟨by rw [h.fsz]; rfl, by decide, fun i a n h0 hb hro ↦ ?_, fun i a n h0 hb hro ↦ ?_, fun i a n i' a' n' h0 h0' hne hb hb' _ _ ↦ ?_⟩
    · cases hro
    all_goals
      have := (List.getElem?_eq_some_iff.1 hb).1
      simp only [List.length_singleton] at this
      omega
  refine ⟨hr, hr.start h.good h.kept h.pc ⟨rfl, trivial⟩ (fun _ hm ↦ by cases hm) ?_ (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) hi
    (fun _ hm ↦ by cases hm)⟩
  simp only [ct, List.mem_singleton, forall_eq]
  refine h.rsp.trans ?_
  show _ = rspOf x.m0 - 1440#64 + 8#64
  bv_omega

theorem ne_eval {env : Env} {s : Sym} {a : Nat} (hs : s.eval env = BitVec.ofNat 64 a) (ha : a < 2 ^ 64) : (SBool.cmp .eq .W64 s (.lit 0)).eval env = decide (a = 0) := by
  simp only [SBool.eval, CmpOp.apply, low_W64, hs]
  by_cases h0 : a = 0
  · subst h0; rfl
  · simp only [h0, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he
    have := congrArg BitVec.toNat he
    simp only [Sym.eval, BitVec.toNat_ofNat] at this
    omega

section
variable {w m : Nat} {one : Bool} {lo hi : BitVec 64} {fa fb : Nat → Nat → F192}

/-- **One group**, to the loop's counters. -/
theorem grp_mid (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hp : Placed code k) (hw : w = 1 + 2 * m) (oL : WObj x lo (192 * w)) (oH : WObj x hi (192 * w))
    (ap : Apart lo (192 * w) hi (192 * w)) (aL : lo.toNat % 32 = 0) (aH : hi.toNat % 32 = 0) {n : Nat} (hn : n < m) (h : GrpSt x k w m n one lo hi fa fb st) {R : MachineState → Prop}
    (cont : ∀ st', Did x (Host.addrOf (k + 545)) [.rax] grpL (fun _ ↦ False) st st' → Hi st'.data grpV → SumF x st'.data locA (accU (endT one fa fb) (n + 1)) →
      SumF x st'.data locB (accU (slopeT fa fb) (n + 1)) → Eventually tr R st') : Eventually tr R st := by
  have hg := h.at'.good
  have hf := h.at'.fsz
  have hwl : 192 * w ≤ 2 ^ 64 := by have := oL.1; unfold NoWrap at this; omega
  set L := off lo (192 * (1 + 2 * n)) with hL
  set H := off hi (192 * (1 + 2 * n)) with hH
  have oL' : WObj x L 384 := oL.part (by decide) (by omega)
  have oH' : WObj x H 384 := oH.part (by decide) (by omega)
  have hLH : Apart L 384 H 384 := apart_part ap oL.1 oH.1 (by decide) (by omega)
  have hr : Rgs x (gp one) (bsG x L H) := by
    refine ⟨by rw [hf]; rfl, by simp [gp], fun i a n h0 hb hro ↦ ?_, fun i a n h0 hb hro ↦ ?_, fun i a n i' a' n' h0 h0' hne hb hb' _ _ ↦ ?_⟩
    · simp [gp] at hro
    · have hi : i < 3 := (List.getElem?_eq_some_iff.1 hb).1
      interval_cases i <;> cases hb <;> assumption
    · have hi : i < 3 := (List.getElem?_eq_some_iff.1 hb).1
      have hi' : i' < 3 := (List.getElem?_eq_some_iff.1 hb').1
      interval_cases i <;> interval_cases i' <;> first | exact absurd rfl hne | (cases hb; cases hb'; first | exact hLH | exact hLH.symm)
  have hwf := hr.wf hg h.at'.kept
  have wn : ∀ a : BitVec 64, off (off a (192 * (1 + 2 * n))) 192 = off a (192 * (2 + 2 * n)) := fun a ↦ by
    unfold off
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  have o0 : ∀ a : BitVec 64, off a 0 = a := fun a ↦ by simp [off]
  let uA := accU (endT one fa fb) n
  let uB := accU (slopeT fa fb) n
  let a1 := 1 + 2 * n
  let a2 := 2 + 2 * n
  let fs : List (Nat → F192) := [fa a1, fa a2, fb a1, fb a2, fun l ↦ wE false (uA l), fun l ↦ wE true (uA l), fun l ↦ wE false (uB l), fun l ↦ wE true (uB l)]
  have e0 : ∀ l < 8, elOf fs l = fa a1 l := fun l hl ↦ by have := elOf_at fs 0 hl; rwa [Nat.mul_zero, Nat.zero_add] at this
  have e1 : ∀ l < 8, elOf fs (8 + l) = fa a2 l := fun l hl ↦ elOf_at fs 1 hl
  have e2 : ∀ l < 8, elOf fs (16 + l) = fb a1 l := fun l hl ↦ elOf_at fs 2 hl
  have e3 : ∀ l < 8, elOf fs (24 + l) = fb a2 l := fun l hl ↦ elOf_at fs 3 hl
  have dA : ∀ l < 8, ∀ c < 3, ∀ h, den (limbN (elOf fs)) (prodN 32 l c h) = half h (coef (uA l) c) := fun l hl c hc h ↦ den_prodN (a := 4) rfl rfl hl hc h
  have dB : ∀ l < 8, ∀ c < 3, ∀ h, den (limbN (elOf fs)) (prodN 48 l c h) = half h (coef (uB l) c) := fun l hl c hc h ↦ den_prodN (a := 6) rfl rfl hl hc h
  have lA : ∀ l < 8, ∀ c < 3, ∀ h, frOk x.fsz (locA l c h) = true := by rw [hf]; decide
  have lB : ∀ l < 8, ∀ c < 3, ∀ h, frOk x.fsz (locB l c h) = true := by rw [hf]; decide
  have v1 := h.vA a1 (by omega)
  have v2 := h.vA a2 (by omega)
  have v3 := h.vB a1 (by omega)
  have v4 := h.vB a2 (by omega)
  have ad : ∀ a : BitVec 64, a + BitVec.ofNat 64 (272 + 192 * n) * 2#64 = off a (192 * (1 + 2 * n)) + BitVec.ofInt 64 352 := fun a ↦ by
    unfold off
    rw [show BitVec.ofInt 64 352 = BitVec.ofNat 64 352 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
    congr 2
    omega
  have hS : PSt (gp one) (bsG x L H) k 337 st.data grpV (limbN (elOf fs)) grpT0 st := by
    refine hr.start hg h.at'.kept h.at'.pc ⟨rfl, rfl, rfl, trivial⟩ (fun _ hm ↦ by cases hm) ?_ ?_ ?_ (fun _ hm ↦ by cases hm) h.hi' ?_
    · simp only [gp, List.mem_singleton, forall_eq]
      refine h.at'.rsp.trans ?_
      show _ = rspOf x.m0 - 1440#64 + 8#64
      bv_omega
    · simp only [gp, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨align32 rfl (off_al oL.1 (by omega) aL), align32 rfl (off_al oH.1 (by omega) aH)⟩
    · simp only [gp, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      have ev : ∀ r : Reg64, (idx2 r).eval ((gp one).env (bsG x L H) st.data) = reg st.data r + reg st.data .rsi * 2#64 := fun r ↦ by
        simp only [idx2, Sym.eval, BinOp.apply, low_W64, ext_W64]
        rfl
      have e1 := ev .rcx; have e2 := ev .r13; have e3 := ev .rbp
      rw [h.rsi] at e1 e2 e3
      rw [h.rcx] at e1; rw [h.r13] at e2; rw [h.rbp] at e3
      refine ⟨e1.trans ((ad _).trans ?_), e2.trans (ad _), e3.trans (ad _)⟩
      cases one <;> rfl
    · intro e he
      simp only [grpT0, List.mem_append] at he
      rcases he with ((((he | he) | he) | he) | he) | he
      · exact vec_tab hwf (r := 1) (n := 384) rfl (by decide) ((o0 L).symm ▸ v1) e0 e he
      · exact vec_tab hwf (r := 1) (n := 384) rfl (by decide) ((wn lo).symm ▸ v2) e1 e he
      · exact vec_tab hwf (r := 2) (n := 384) rfl (by decide) ((o0 H).symm ▸ v3) e2 e he
      · exact vec_tab hwf (r := 2) (n := 384) rfl (by decide) ((wn hi).symm ▸ v4) e3 e he
      · exact h.sA.tab hr hwf lA dA e he
      · exact h.sB.tab hr hwf lB dB e he
  -- the bounds checks
  let env := (gp one).env (bsG x L H) st.data
  have ei : (Sym.reg .rdi).eval env = BitVec.ofNat 64 (1 + 2 * n) := h.rdi
  have ei1 : (Sym.bin .add .W64 (.reg .rdi) (.lit 1)).eval env = BitVec.ofNat 64 (1 + 2 * n + 1) := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at ei ⊢
    rw [ei, BitVec.ofNat_add (1 + 2 * n) 1]
  have es : (Sym.reg .r14).eval env = BitVec.ofNat 64 w := h.r14
  have c1 : (SBool.not (.cmp .ult .W64 (.reg .rdi) (.reg .r14))).eval env = false := by
    have := eval_ult ei es (by omega) (by omega)
    simp only [SBool.eval] at this ⊢
    rw [this]
    simp; omega
  have c2 : (SBool.not (.cmp .ult .W64 (.bin .add .W64 (.reg .rdi) (.lit 1)) (.reg .r14))).eval env = false := by
    have := eval_ult ei1 es (by omega) (by omega)
    simp only [SBool.eval] at this ⊢
    rw [this]
    simp; omega
  have fin : ∀ {S : SState} {st1 : MachineState}, Match env S st1.data → st1.pc = Host.addrOf (k + 545) →
      ((tabAt grpT0 S ((grpT1 one).map (·.1))).any (sameT · (grpT1 one)) = true ∧ (gp one).keeps S = true ∧ (gp one).ok S grpV = true) → Eventually tr R st1 := by
    rintro S st1 hm hpc ⟨h1, h2, h3⟩
    obtain ⟨t, h1, hs⟩ := any_some h1
    have s1 := hS.next hm hpc h2 h3 h1
    have hT := (s1.toKept0.same_tab hs).tab
    have z : ∀ a : F192, a.add ⟨0, 0, 0⟩ = a := fun a ↦ by simp [F192.add]
    refine cont st1 (hr.did hg hS s1 (by cases one <;> decide) (by simp [gp, grpL]) ?_) (fun r hr' j h4 h8 ↦ s1.hi (vreg_own _ hr') h4 h8)
      (.of_tab hr s1.wf lA (fun e he ↦ hT e (List.mem_append_left _ he)) fun l hl c hc h ↦ ?_)
      (.of_tab hr s1.wf lB (fun e he ↦ hT e (List.mem_append_right _ he)) fun l hl c hc h ↦ ?_)
    · simp only [gp, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Nat.lt_irrefl, false_implies, true_and]
    · show _ = half h (coef ((uA l).xor (endT one fa fb n l)) c)
      rw [den_addT, dA l hl c hc h, den_coefT h _ _ hc, coef_xor, half_xor]
      unfold endT
      cases one <;> simp only [sumE, List.foldr, z, Bool.false_eq_true, ite_true, ite_false, Nat.zero_add, Nat.reduceAdd, e0 l hl, e1 l hl, e2 l hl, e3 l hl] <;> rfl
    · show _ = half h (coef ((uB l).xor (slopeT fa fb n l)) c)
      rw [den_addT, dB l hl c hc h, den_coefT h _ _ hc, coef_xor, half_xor]
      unfold slopeT
      simp only [sumE, List.foldr, z, e0 l hl, e1 l hl, e2 l hl, e3 l hl]
      rfl
  cases one
  · exact hS.segIf (S := wG0.S2) (j := 545) hlift hp (hr.inB hg) wG0 ⟨trivial, trivial, trivial, trivial⟩
      ⟨fun hcs ↦ absurd (c1.symm.trans hcs.1) (by decide), fun hcs ↦ absurd (c2.symm.trans hcs.1) (by decide), fun _ ↦ ⟨rfl, rfl⟩, trivial⟩ fun s1 hm hpc ↦ fin hm hpc grp0_ok
  · exact hS.segIf (S := wG1.S2) (j := 545) hlift hp (hr.inB hg) wG1 ⟨trivial, trivial, trivial, trivial⟩
      ⟨fun hcs ↦ absurd (c1.symm.trans hcs.1) (by decide), fun hcs ↦ absurd (c2.symm.trans hcs.1) (by decide), fun _ ↦ ⟨rfl, rfl⟩, trivial⟩ fun s1 hm hpc ↦ fin hm hpc grp1_ok

theorem grp_turn (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hp : Placed code k) (hw : w = 1 + 2 * m) (oL : WObj x lo (192 * w)) (oH : WObj x hi (192 * w))
    (ap : Apart lo (192 * w) hi (192 * w)) (aL : lo.toNat % 32 = 0) (aH : hi.toNat % 32 = 0) {n : Nat} (hn : n < m) (h : GrpSt x k w m n one lo hi fa fb st) {R : MachineState → Prop}
    (next : ∀ st', n + 1 < m → Did x (Host.addrOf (k + 337)) grpCh grpL (fun _ ↦ False) st st' → GrpSt x k w m (n + 1) one lo hi fa fb st' → Eventually tr R st')
    (last : ∀ st', n + 1 = m → Did x (Host.addrOf (k + 578)) grpCh grpL (fun _ ↦ False) st st' → Hi st'.data grpV → SumF x st'.data locA (accU (endT one fa fb) m) →
      SumF x st'.data locB (accU (slopeT fa fb) m) → Eventually tr R st') : Eventually tr R st := by
  have hg := h.at'.good
  have hwl : 192 * w ≤ 2 ^ 64 := by have := oL.1; unfold NoWrap at this; omega
  refine grp_mid hlift hp hw oL oH ap aL aH hn h fun s2 d2 hi2 sA2 sB2 ↦ ?_
  have hL : ∀ q ∈ grpL, q.2 ≤ x.fsz + 8 := by rw [h.at'.fsz]; decide
  have h2 := h.at'.next d2 (by simp)
  have g2 : ∀ {r}, r ≠ .rax → s2.data.regs.get64 r = st.data.regs.get64 r := fun hr ↦ d2.regs _ (by simpa using hr)
  obtain ⟨hrg2, t0⟩ := h2.ctl hi2
  let env2 := ct.env [(rspOf x.m0 - 1440#64, 1448)] s2.data
  have edx : reg s2.data .rdx + 1#64 = BitVec.ofNat 64 (2 ^ 64 - (m - (n + 1))) := by
    rw [show reg s2.data .rdx = _ from (g2 (by decide)).trans h.rdx, ← BitVec.ofNat_add]
    congr 1
    omega
  have c3 : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.reg .rdx) (.lit 1)) (.lit 0))).eval env2 = decide (n + 1 < m) := by
    have : (Sym.bin .add .W64 (.reg .rdx) (.lit 1)).eval env2 = BitVec.ofNat 64 (2 ^ 64 - (m - (n + 1))) := by
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      exact edx
    simp only [SBool.eval, CmpOp.apply, low_W64, this]
    by_cases hl : n + 1 < m
    · simp only [hl, decide_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
      intro he
      have := congrArg BitVec.toNat he
      simp only [Sym.eval, BitVec.toNat_ofNat] at this
      omega
    · have : m - (n + 1) = 0 := by omega
      simp only [hl, this, decide_false, Bool.not_eq_false', beq_iff_eq]
      rfl
  by_cases hl : n + 1 < m
  · refine t0.segIf (S := w545.S0) (j := 337) hlift hp (hrg2.inB hg) w545 ⟨trivial, trivial, trivial⟩ ⟨fun _ ↦ ⟨rfl, rfl⟩, fun hcs ↦ ?_, trivial⟩ fun s3 hm3 hpc3 ↦ ?_
    · exact absurd (c3.symm.trans hcs.1) (by simp [hl])
    have q3 := t0.quiet hm3 rfl (by decide)
    have g3 : ∀ {r}, r ∉ grpCh → s3.data.regs.get64 r = st.data.regs.get64 r := fun hr ↦ (t0.regs_same hm3 (by decide) hr).trans (g2 fun h ↦ hr (h ▸ by simp [grpCh]))
    have d3 : Did x (Host.addrOf (k + 337)) grpCh grpL (fun _ ↦ False) s2 s3 := q3.did hpc3 fun _ hn ↦ t0.regs_same hm3 (by decide) hn
    have d := (d2.trans d3 (W'' := fun _ ↦ False) fun _ h ↦ h.elim id id).mono (ch' := grpCh) (by simp [grpCh]) (fun q hq ↦ ⟨q, hq, Nat.le_refl _, Nat.le_refl _⟩) fun _ h ↦ h
    refine next s3 hl d ⟨h2.next d3 (by simp [grpCh]), (g3 (by simp [grpCh])).trans h.r14, ?_, ?_, ?_, (g3 (by simp [grpCh])).trans h.rcx, (g3 (by simp [grpCh])).trans h.r13, (g3 (by simp [grpCh])).trans h.rbp,
      hi2.quiet q3, sA2.quiet q3 (by decide), sB2.quiet q3 (by decide), h.vA.did oL d hg hL, h.vB.did oH d hg hL⟩
    · refine (hm3.regs .rdi _ rfl).trans ?_
      show BinOp.apply .add .W64 2#64 (reg s2.data .rdi) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show reg s2.data .rdi = _ from (g2 (by decide)).trans h.rdi, ← BitVec.ofNat_add]
      congr 1
      omega
    · refine (hm3.regs .rsi _ rfl).trans ?_
      show BinOp.apply .add .W64 192#64 (reg s2.data .rsi) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show reg s2.data .rsi = _ from (g2 (by decide)).trans h.rsi, ← BitVec.ofNat_add]
      congr 1
      omega
    · refine (hm3.regs .rdx _ rfl).trans ?_
      show BinOp.apply .add .W64 (reg s2.data .rdx) 1#64 = _
      simp only [BinOp.apply, low_W64, ext_W64]
      exact edx
  · obtain rfl : m = n + 1 := by omega
    refine t0.segIf (S := w545.S0) (j := 578) hlift hp (hrg2.inB hg) w545 ⟨trivial, trivial, trivial⟩ ⟨fun hcs ↦ ?_, fun _ ↦ ⟨rfl, rfl⟩, trivial⟩ fun s3 hm3 hpc3 ↦ ?_
    · exact absurd (c3.symm.trans hcs.1) (by simp)
    have q3 := t0.quiet hm3 rfl (by decide)
    have d3 : Did x (Host.addrOf (k + 578)) grpCh grpL (fun _ ↦ False) s2 s3 := q3.did hpc3 fun _ hn ↦ t0.regs_same hm3 (by decide) hn
    exact last s3 rfl ((d2.trans d3 (W'' := fun _ ↦ False) fun _ h ↦ h.elim id id).mono (ch' := grpCh) (by simp [grpCh]) (fun q hq ↦ ⟨q, hq, Nat.le_refl _, Nat.le_refl _⟩) fun _ h ↦ h)
      (hi2.quiet q3) (sA2.quiet q3 (by decide)) (sB2.quiet q3 (by decide))

/-- **The loop over the groups.** -/
theorem grp_loop (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → Eventually tr P s) (hp : Placed code k) (hw : w = 1 + 2 * m) (oL : WObj x lo (192 * w)) (oH : WObj x hi (192 * w))
    (ap : Apart lo (192 * w) hi (192 * w)) (aL : lo.toNat % 32 = 0) (aH : hi.toNat % 32 = 0) {R : MachineState → Prop} : ∀ q n st, n + q + 1 = m → GrpSt x k w m n one lo hi fa fb st →
    (∀ st', Did x (Host.addrOf (k + 578)) grpCh grpL (fun _ ↦ False) st st' → Hi st'.data grpV → SumF x st'.data locA (accU (endT one fa fb) m) →
      SumF x st'.data locB (accU (slopeT fa fb) m) → Eventually tr R st') → Eventually tr R st := by
  intro q
  induction q with
  | zero => exact fun n st hq h cont ↦ grp_turn hlift hp hw oL oH ap aL aH (by omega) h (fun _ hl ↦ by omega) fun s _ ↦ cont s
  | succ q ih =>
    exact fun n st hq h cont ↦ grp_turn hlift hp hw oL oH ap aL aH (by omega) h (fun s1 _ d1 h1 ↦ ih (n + 1) s1 (by omega) h1 fun s2 d2 ↦
      cont s2 ((d1.trans d2 (W'' := fun _ ↦ False) fun _ h ↦ h.elim id id).mono (by simp) (fun q hq ↦ ⟨q, hq, Nat.le_refl _, Nat.le_refl _⟩) fun _ h ↦ h)) fun _ hl ↦ by omega

end

end

end ProverAsm.Bus.X64.Table.Small
