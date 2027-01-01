module

public import ProverAsm.Bus.X64.Balance.ShapeEntry

/-!
# `leaf::prove_balance`: `check_bus_shape` (84 to 432)

The steps between the loops: from `cL 2` (`stepL2`), `c93` (`step93`), `c107` (`step107`) and `c271` (`step271`),
and the whole run (`shape_run`): from `cL 2` with the three layouts, a panic or `c432` with every block of at most 16
coordinates (`ShQ`), which `samples_from432` takes.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64
open ProverX64V3Clmul.Bus ProverX64V3Clmul.Bus.LeafProveBalance
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

/-- `(x + a) - (x + b) = a - b`. -/
theorem add_sub_add (x a b : BitVec 64) : x + a - (x + b) = a - b := by
  exact add_sub_add_left_eq_sub a b x

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {n : Nat}

/-- **The layouts' shapes**: the two tests whose panics the code has at 1288 and 1305. -/
theorem shapes_ok [Kraken.Labels] {A : Cut2} {d : MachineData} {g : Nat → BitVec 64} (h : PLy rt σ0 m0 a n 3 g d) (hb : LayoutBounded a.L) :
    (SBool.not (.cmp .eq .W64 (.var 45) (.var 49))).eval (A.envAt k g d) = false ∧
      (SBool.and (.not (.cmp .ult .W64 (.var 53) (.var 45))) (.not (.cmp .eq .W64 (.var 53) (.var 45)))).eval (A.envAt k g d) = false := by
  obtain ⟨σ, ⟨-, -, -, -, -, -, -, -, -, -, hl⟩, -⟩ := h
  have e0 : (g 45).toNat = _ := (hl 0 (by decide)).2.2.1
  have e1 : (g 49).toNat = _ := (hl 1 (by decide)).2.2.1
  have e2 : (g 53).toNat = _ := (hl 2 (by decide)).2.2.1
  obtain ⟨-, -, -, -, -, -, h1, h2, -⟩ := hb
  have h45 : g 45 = g 49 := BitVec.eq_of_toNat_eq (e0.trans (h1.symm.trans e1.symm))
  have h53 : (g 53).toNat ≤ (g 45).toNat := by rw [e2, e0]; exact h2
  simp only [SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, Sym.eval]
  show (!g 45 == g 49) = false ∧ (!(g 53).ult (g 45) && !g 53 == g 45) = false
  refine ⟨by simp [h45], ?_⟩
  rcases Nat.lt_or_eq_of_le h53 with h | h
  · simp [BitVec.ult, h]
  · simp [BitVec.eq_of_toNat_eq h]
/-- **From the layouts** (`cL 2`): `c432` with no blocks, `c107` or `c93`. The shapes' panics are not reached. -/
theorem stepL2 (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cL 2) (PLy rt σ0 m0 a n 3) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c432 (P432 rt σ0 m0 a (ShQ a) n) g' st' (rtRel σ0.own)) ∨
      (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c107 (PSh rt σ0 m0 a n (E107 a)) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c93 (PSh rt σ0 m0 a n (E93 a)) g' st' (rtRel σ0.own)) st := by
  have hw := wL2_ok
  rw [wL2] at hw
  simp only [Option.all] at hw
  obtain ⟨s0, hw⟩ := walkSh_none hw
  obtain ⟨s1, hw⟩ := walkSh_none hw
  obtain ⟨e2, hw⟩ := walkSh_some hw
  obtain ⟨e3, hw⟩ := walkSh_some hw
  obtain ⟨e4, -⟩ := walkSh_some hw
  obtain ⟨g4, g3⟩ := push_ghosts h hA
  obtain ⟨g2, -, hend⟩ := pull_end h hA
  have hN0 := fits h (l := 0) (by decide)
  have hN1 := fits h (l := 1) (by decide)
  refine At2.walk hp hA (cuts := cutsSh) (jt := jumpTargets) wL2 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_, fun st' hl => ?_, fun st' hl => ?_, fun st' hl => ?_,
      trivial⟩
  · exact absurd ((shapes_ok (k := k) (A := cL 2) hA.p h.bounded).1.symm.trans hc.1) (by decide)
  · exact absurd ((shapes_ok (k := k) (A := cL 2) hA.p h.bounded).2.symm.trans hc.1) (by decide)
  · have hA' : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cL 2) (PSh rt σ0 m0 a n fun _ => True) g st (rtRel σ0.own) :=
      { hA with p := ⟨hA.p, shapeQ_of hl.2.1.2.2.2.1 hl.2.1.2.2.1, trivial⟩ }
    have z8 : g 8 = 0#64 := by simpa using zero_cond hl.2.1.1
    have z3 : g 3 = 0#64 := by simpa using zero_cond hl.2.1.2.1
    have n0 : (sideBs a 0).length = 0 := ofNat_inj (hN0 _ (le_refl _)) (by decide) (g3.symm.trans z3)
    have n1 : (sideBs a 1).length = 0 := hend.mp (by rw [z8]; simp)
    refine .done _ (.inl (to432 h hS hA' (rest := []) (by simp [cL]) rfl e2 hl fun l hl b hb => ?_))
    rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl
    · rw [List.length_eq_zero_iff.mp n0] at hb; cases hb
    · rw [List.length_eq_zero_iff.mp n1] at hb; cases hb
  · have hA' : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cL 2) (PSh rt σ0 m0 a n fun _ => True) g st (rtRel σ0.own) :=
      { hA with p := ⟨hA.p, shapeQ_of hl.2.1.2.2.2.1 hl.2.1.2.2.1, trivial⟩ }
    have z8 : g 8 ≠ 0#64 := by simpa using zero_cond hl.2.1.1
    have z3 : g 3 = 0#64 := by simpa using zero_cond hl.2.1.2.1
    have n0 : (sideBs a 0).length = 0 := ofNat_inj (hN0 _ (le_refl _)) (by decide) (g3.symm.trans z3)
    have n1 : 0 < (sideBs a 1).length := Nat.pos_of_ne_zero fun h0 => z8 (by
      have := (pull_end h hA).1
      obtain ⟨-, -, -, h8, -⟩ := h.inputsAt
      apply BitVec.eq_of_toNat_eq
      rw [show (8 : Nat) = Reg64.r8.idx from rfl, hA.fixed.regs .r8]
      exact h8.trans h0)
    obtain ⟨hrsB, halB, -, -, hbB, hroB, hbornB, -, -, htB⟩ := c107_facts
    have g2' : gOf (sigmaOf (cL 2) c107 _) ((cL 2).envAt k g st.data) 2 = sideP m0 1 + BitVec.ofNat 64 0 :=
      (gOf_78 (edgeSh_78 e3) _ (by decide)).trans (by show g 2 = _; rw [g2]; exact (BitVec.add_zero _).symm)
    exact .done _ (.inr (.inl ⟨_, sh_edge h hS hA' (fun h => absurd h (by decide)) e3 hl (by decide) htB hrsB
      halB hbB hroB hbornB (.inr ⟨2, 40, 1, 0, rfl, by decide, by decide, g2', by omega,
        fun q hq => .inr (List.mem_singleton.mp hq)⟩) ⟨n0, n1⟩⟩))
  · have hA' : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cL 2) (PSh rt σ0 m0 a n fun _ => True) g st (rtRel σ0.own) :=
      { hA with p := ⟨hA.p, shapeQ_of hl.2.1.2.2.1 hl.2.1.2.1, trivial⟩ }
    have z3 : g 3 ≠ 0#64 := by simpa using zero_cond hl.2.1.1
    have n0 : 0 < (sideBs a 0).length := Nat.pos_of_ne_zero fun h0 => z3 (by rw [g3, h0])
    obtain ⟨hrsB, halB, -, -, hbB, hroB, hbornB, -, -, htB⟩ := c93_facts
    set g' := gOf (sigmaOf (cL 2) c93 _) ((cL 2).envAt k g st.data)
    have g4' : g' 4 = sideP m0 0 + BitVec.ofNat 64 0 :=
      (gOf_78 (edgeSh_78 e4) _ (by decide)).trans (by show g 4 = _; rw [g4]; exact (BitVec.add_zero _).symm)
    have g78 : g' 78 = BitVec.ofNat 64 (40 * (sideBs a 0).length) := by
      rw [show g' 78 = _ from edgeSh_g (v := r9S) e4 (List.mem_singleton_self _) _]
      simp only [r9S, addS, mulS, Sym.eval, add_apply, mul_apply]
      rw [show ((cL 2).envAt k g st.data).vars 3 = g 3 from rfl, g3, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul,
        ← BitVec.ofNat_add]
      congr 1
      omega
    exact .done _ (.inr (.inr ⟨_, sh_edge h hS hA' (fun h => absurd h (by decide)) e4 hl (by decide) htB hrsB
      halB hbB hroB hbornB (.inr ⟨4, 40, 0, 0, rfl, by decide, by decide, g4', by omega,
        fun q hq => .inr (List.mem_singleton.mp hq)⟩) ⟨n0, g78⟩⟩))

omit [Host] in
/-- `R9 - 40`, the push side's blocks after its first: `40 (n - 1)`. -/
theorem r9m40_eval [Kraken.Labels] {env : Env} {N : Nat} (h78 : env.vars 78 = BitVec.ofNat 64 (40 * N)) (hN : 0 < N) :
    (addS (.var 78) (.lit 18446744073709551576)).eval env = BitVec.ofNat 64 (40 * (N - 1)) := by
  simp only [addS, Sym.eval, add_apply]
  rw [h78, BitVec.add_comm, show (18446744073709551576 : Nat) = 2 ^ 64 - 40 from rfl, lit_sub (by omega) (by decide)]
  congr 1
  omega

/-- **From the push blocks** (`c93`): one block, to the pull side or the check; more, into the push side's loops
at block 1. -/
theorem step93 (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c93 (PSh rt σ0 m0 a n (E93 a)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c429 (PSh rt σ0 m0 a n (E429 a)) g' st' (rtRel σ0.own)) ∨
      (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c271 (PSh rt σ0 m0 a n (E271 m0 a)) g' st' (rtRel σ0.own)) ∨
      (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cV 0) (PSh rt σ0 m0 a n (EV m0 a 0)) g' st' (rtRel σ0.own)) ∨
      (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cF 0) (PSh rt σ0 m0 a n (EF m0 a 0)) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cS1 0) (PSh rt σ0 m0 a n (ES m0 a 0)) g' st' (rtRel σ0.own)) st
          := by
  have hw := w93_ok
  rw [w93] at hw
  simp only [Option.all] at hw
  obtain ⟨e0, hw⟩ := walkSh_some hw
  obtain ⟨e1, hw⟩ := walkSh_some hw
  obtain ⟨e2, hw⟩ := walkSh_some hw
  obtain ⟨e3, hw⟩ := walkSh_some hw
  obtain ⟨e4, -⟩ := walkSh_some hw
  obtain ⟨-, -, hpos, h78⟩ := hA.p
  obtain ⟨g4, g3⟩ := push_ghosts h hA
  obtain ⟨g2, gend, hend⟩ := pull_end h hA
  obtain ⟨hrs, hal, hlab, hd, -, -, -, -, hflA, -⟩ := c93_facts
  have hN := fits h (l := 0) (by decide)
  set N := (sideBs a 0).length
  set env := c93.envAt k g st.data
  have h9 : (c93.regions g)[9]? = some (sideP m0 0 + BitVec.ofNat 64 0, 40) := by
    rw [Cut.regions_get, hrs]
    simp [rsL, rsF_eq, g4]
  -- block 0, folded into the widest
  have W1 : ∀ {B : Cut2} {σ : List (Nat × Sym)}, maxOk c93 B σ [16] = true → (jOf B.i).isEmpty = false →
      Wide a (jOf B.i) 1 0 (gOf σ env) := fun hok hB =>
    wide_take h hS (l := 0) (by decide) hA (rest := [(131, 8), (132, 16), (4, 40)]) (by rw [hrs]; rfl) hlab hd
      (b9 := 0) (w := 40) h9 (i0 := 0) (c := 1) (by omega) (fun m hm => ⟨16, List.mem_singleton_self _, by omega⟩)
      (fun o ho => by obtain rfl := List.mem_singleton.mp ho; exact ⟨0, by omega, by omega⟩)
      hok hB (fun h => by rw [hflA] at h; cases h) (by simp only [doneP, ite_true]; exact wide_nil)
  have h40 := len40 h (l := 0) (by decide)
  have hks : (kS 0).eval env = BitVec.ofNat 64 (N - 1) := div40S_eval (r9m40_eval h78 hpos) (by omega)
  have hx := r9m40_eval (env := env) h78 hpos
  refine At2.walk hp hA (cuts := cutsSh) (jt := jumpTargets) w93 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' hl => ?_, fun st' hl => ?_, fun st' hl => ?_, fun st' hl => ?_, fun st' hl => ?_, trivial⟩
  · have he : (sideBs a 1).length = 0 := hend.mp (by simpa using end_cond hl.2.1.1)
    have h1 : g 3 = BitVec.ofNat 64 1 := by simpa using lit_cond hl.2.1.2.1
    have n1 : N = 1 := ofNat_inj (hN _ (le_refl _)) (by decide) (g3.symm.trans h1)
    refine .done _ (.inl ⟨_, shape_edge hA e0 hl (fresh2_none (by decide)) (fun q hq => by cases hq)
      (fun q hq => by cases hq) ?_⟩)
    show Wide a [138] _ _ _
    rw [show (sideBs a 0).length = 1 from n1, he]
    exact W1 (edgeSh_max e0) (by decide)
  · have he : (sideBs a 1).length ≠ 0 := fun he => by simpa [hend.mpr he] using end_cond hl.2.1.1
    have h1 : g 3 = BitVec.ofNat 64 1 := by simpa using lit_cond hl.2.1.2.1
    have n1 : N = 1 := ofNat_inj (hN _ (le_refl _)) (by decide) (g3.symm.trans h1)
    set g' := gOf (sigmaOf c93 c271 _) env
    have g139 : g' 139 = sideP m0 1 + BitVec.ofNat 64 (40 * 0) := by
      rw [show g' 139 = _ from edgeSh_g (v := .var 2) e1 (by simp [gsP]) _]
      show g 2 = _
      rw [g2]
      exact (BitVec.add_zero _).symm
    have g135 : g' 135 = sideP m0 1 + BitVec.ofNat 64 (40 * (sideBs a 1).length) := by
      rw [show g' 135 = _ from edgeSh_g (v := endS) e1 (by simp [gsP]) _, endS_eval]
      exact gend
    obtain ⟨hrsB, halB, -, -, hbB, hroB, hbornB, -, -, htB⟩ := c271_facts
    refine .done _ (.inr (.inl ⟨_, sh_edge h hS hA (fun _ => lab_ghosts hA.m hrs hal rfl) e1 hl (le_refl _)
      htB hrsB halB hbB hroB hbornB (.inl ⟨rfl, rfl⟩) ⟨0, by omega, g139, g135, ?_⟩⟩))
    show Wide a [138] _ _ _
    rw [show (sideBs a 0).length = 1 from n1]
    exact W1 (edgeSh_max e1) (by decide)
  · have c680 := nult_cond hl.2.1.1 hx (by omega) (by decide)
    simp only [eq_iff_iff, iff_true] at c680
    exact .done _ (.inr (.inr (.inl ⟨_, into_V h hS (l := 0) (by decide) hA hrs hal hlab hd hflA e2 (fun _ h => h)
      (fun h => absurd h (by decide)) hl (s := 1) (.inl ⟨rfl, rfl⟩) (by omega) hks
      (W1 (edgeSh_max e2) (by decide))⟩)))
  · have c680 := nult_cond hl.2.1.1 hx (by omega) (by decide)
    have c200 := nult_cond hl.2.1.2.1 hx (by omega) (by decide)
    simp only [eq_iff_iff, iff_true, iff_false, Bool.false_eq_true] at c680 c200
    exact .done _ (.inr (.inr (.inr (.inl ⟨_, into_F h hS (l := 0) (by decide) hA hrs hal hlab hd hflA e3
      (fun _ h => h) (fun h => absurd h (by decide)) hl (s := 1) (.inl ⟨rfl, rfl⟩) (by omega) hks
      (W1 (edgeSh_max e3) (by decide))⟩))))
  · have c200 := nult_cond hl.2.1.1 hx (by omega) (by decide)
    have h1 : g 3 ≠ BitVec.ofNat 64 1 := by simpa using lit_cond hl.2.1.2.1
    have n1 : N ≠ 1 := fun he => h1 (by rw [g3, he])
    simp only [eq_iff_iff, iff_false, Bool.false_eq_true] at c200
    exact .done _ (.inr (.inr (.inr (.inr ⟨_, into_S h hS (l := 0) (by decide) hA hrs hal e4 (fun _ h => h) hl
      (s := 1) (.inl ⟨rfl, rfl⟩) (by omega) hks (W1 (edgeSh_max e4) (by decide))⟩))))

/-- **From no push blocks** (`c107`): the pull side's block 0 folded, to the rest of it or the check. -/
theorem step107 (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c107 (PSh rt σ0 m0 a n (E107 a)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c429 (PSh rt σ0 m0 a n (E429 a)) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c271 (PSh rt σ0 m0 a n (E271 m0 a)) g' st' (rtRel σ0.own)) st :=
          by
  have hw := w107_ok
  rw [w107] at hw
  simp only [Option.all] at hw
  obtain ⟨e0, hw⟩ := walkSh_some hw
  obtain ⟨e1, -⟩ := walkSh_some hw
  obtain ⟨-, -, n0, n1⟩ := hA.p
  obtain ⟨g2, gend, -⟩ := pull_end h hA
  obtain ⟨hrs, hal, hlab, hd, -, -, -, -, hflA, -⟩ := c107_facts
  set env := c107.envAt k g st.data
  have h9 : (c107.regions g)[9]? = some (sideP m0 1 + BitVec.ofNat 64 0, 40) := by
    rw [Cut.regions_get, hrs]
    simp [rsL, rsF_eq, g2]
  have W1 : ∀ {B : Cut2} {σ : List (Nat × Sym)}, maxOk c107 B σ [16] = true → (jOf B.i).isEmpty = false →
      Wide a (jOf B.i) 0 1 (gOf σ env) := fun hok hB => by
    have := wide_take h hS (l := 1) (by decide) hA (rest := [(131, 8), (132, 16), (2, 40)]) (by rw [hrs]; rfl) hlab
      hd (b9 := 0) (w := 40) h9 (i0 := 0) (c := 1) (by omega) (fun m hm => ⟨16, List.mem_singleton_self _, by omega⟩)
      (fun o ho => by obtain rfl := List.mem_singleton.mp ho; exact ⟨0, by omega, by omega⟩)
      hok hB (fun h => by rw [hflA] at h; cases h)
          (by simp only [doneP, Nat.one_ne_zero, ite_false, n0]; exact wide_nil)
    simpa only [doneP, Nat.one_ne_zero, ite_false, n0] using this
  refine At2.walk hp hA (cuts := cutsSh) (jt := jumpTargets) w107 ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl => ?_, fun st' hl => ?_, trivial⟩
  · have hne := end40_cond hl.2.1.1
    simp only [Bool.true_eq_false, eq_iff_iff, iff_false] at hne
    have n2 : (sideBs a 1).length ≠ 1 := fun h1 => hne (by show g 2 + _ = g 2 + (g 8 + g 8 * _) * _; rw [gend, g2, h1])
    set g' := gOf (sigmaOf c107 c271 _) env
    have g139 : g' 139 = sideP m0 1 + BitVec.ofNat 64 (40 * 1) := by
      rw [show g' 139 = _ from edgeSh_g (v := addS (.var 2) (.lit 40)) e0 (by simp [gsP]) _]
      simp only [addS, Sym.eval, add_apply]
      rw [show env.vars 2 = g 2 from rfl, g2]
    have g135 : g' 135 = sideP m0 1 + BitVec.ofNat 64 (40 * (sideBs a 1).length) := by
      rw [show g' 135 = _ from edgeSh_g (v := endS) e0 (by simp [gsP]) _, endS_eval]
      exact gend
    obtain ⟨hrsB, halB, -, -, hbB, hroB, hbornB, -, -, htB⟩ := c271_facts
    refine .done _ (.inr ⟨_, sh_edge h hS hA (fun _ => lab_ghosts hA.m hrs hal rfl) e0 hl (le_refl _)
      htB hrsB halB hbB hroB hbornB (.inl ⟨rfl, rfl⟩) ⟨1, by omega, g139, g135, ?_⟩⟩)
    show Wide a [138] _ _ _
    rw [n0]
    exact W1 (edgeSh_max e0) (by decide)
  · have he := end40_cond hl.2.1.1
    simp only [eq_iff_iff, iff_true] at he
    have n2 : (sideBs a 1).length = 1 := pull_len h hA (j := 1) (by decide) he
    refine .done _ (.inl ⟨_, shape_edge hA e1 hl (fresh2_none (by decide)) (fun q hq => by cases hq)
      (fun q hq => by cases hq) ?_⟩)
    show Wide a [138] _ _ _
    rw [n0, n2]
    exact W1 (edgeSh_max e1) (by decide)

/-- **Into the pull side's loops** (`c271`), at its block `j0`. -/
theorem step271 (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c271 (PSh rt σ0 m0 a n (E271 m0 a)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cV 1) (PSh rt σ0 m0 a n (EV m0 a 1)) g' st' (rtRel σ0.own)) ∨
      (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cF 1) (PSh rt σ0 m0 a n (EF m0 a 1)) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cS1 1) (PSh rt σ0 m0 a n (ES m0 a 1)) g' st' (rtRel σ0.own)) st
          := by
  have hw := w271_ok
  rw [w271] at hw
  simp only [Option.all] at hw
  obtain ⟨e0, hw⟩ := walkSh_some hw
  obtain ⟨e1, hw⟩ := walkSh_some hw
  obtain ⟨e2, -⟩ := walkSh_some hw
  obtain ⟨-, -, j0, hj0, h139, h135, hW⟩ := hA.p
  obtain ⟨hrs, hal, hlab, hd, -, -, -, hjA, hflA, -⟩ := c271_facts
  have hN := fits h (l := 1) (by decide)
  have h40 := len40 h (l := 1) (by decide)
  set N := (sideBs a 1).length
  set env := c271.envAt k g st.data
  have hx : (subS (.var 135) (.var 139)).eval env = BitVec.ofNat 64 (40 * (N - j0)) := by
    simp only [subS, Sym.eval, sub_apply]
    rw [show env.vars 135 = g 135 from rfl, show env.vars 139 = g 139 from rfl, h135, h139, add_sub_add,
      ofNat_sub (by omega)]
    congr 1
    rw [Nat.mul_sub]
  have hks : (kS 1).eval env = BitVec.ofNat 64 (N - j0) := div40S_eval hx (by omega)
  have W : ∀ {B : Cut2} {σ : List (Nat × Sym)}, maxOk c271 B σ [] = true → (jOf B.i).isEmpty = false →
      Wide a (jOf B.i) (doneP a 1 j0).1 (doneP a 1 j0).2 (gOf σ env) := fun hok hB =>
    wide_step hok hB (fun h => by rw [hflA] at h; cases h) (by rw [hjA]; exact hW)
      (fun l i hi => .inl (by simpa only [doneP, Nat.one_ne_zero, ite_false] using hi)) fun _ ho => absurd ho List.not_mem_nil
  have hst : Start m0 1 j0 g := .inr ⟨rfl, h139⟩
  have hk : ∀ {gs : List (Nat × Sym)}, 1 = 1 → (139, Sym.var 139) ∈ gs ++ k139 := fun _ =>
    List.mem_append_right _ List.mem_cons_self
  refine At2.walk hp hA (cuts := cutsSh) (jt := jumpTargets) w271 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' hl => ?_, fun st' hl => ?_, fun st' hl => ?_, trivial⟩
  · have c680 := nult_cond hl.2.1.1 hx (by omega) (by decide)
    simp only [eq_iff_iff, iff_true] at c680
    exact .done _ (.inl ⟨_, into_V h hS (l := 1) (by decide) hA hrs hal hlab hd hflA e0
      (fun _ h => List.mem_append_left _ h) hk hl hst (by omega) hks (W (edgeSh_max e0) (by decide))⟩)
  · have c680 := nult_cond hl.2.1.1 hx (by omega) (by decide)
    have c200 := nult_cond hl.2.1.2.1 hx (by omega) (by decide)
    simp only [eq_iff_iff, iff_true, iff_false, Bool.false_eq_true] at c680 c200
    exact .done _ (.inr (.inl ⟨_, into_F h hS (l := 1) (by decide) hA hrs hal hlab hd hflA e1
      (fun _ h => List.mem_append_left _ h) hk hl hst (by omega) hks (W (edgeSh_max e1) (by decide))⟩))
  · have c200 := nult_cond hl.2.1.1 hx (by omega) (by decide)
    simp only [eq_iff_iff, iff_false, Bool.false_eq_true] at c200
    exact .done _ (.inr (.inr ⟨_, into_S h hS (l := 1) (by decide) hA hrs hal e2
      (fun _ h => List.mem_append_left _ h) hl hst (by omega) hks (W (edgeSh_max e2) (by decide))⟩))

/-! ## The run -/

/-- The check (429) to `c432`, or a panic. -/
abbrev To432 (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (a : BalanceArgs) (m0 : MachineData)
    (n : Nat) (st' : MachineState) : Prop :=
  ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c432 (P432 rt σ0 m0 a (ShQ a) n) g' st' (rtRel σ0.own)

/-- **From the pull side's loops** (`c271`) to `c432`. -/
theorem from271 (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c271 (PSh rt σ0 m0 a n (E271 m0 a)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (To432 k rt S σ0 a m0 n) st := by
  have hS1 : ∀ st1 g1, At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cS1 1) (PSh rt σ0 m0 a n (ES m0 a 1))
      g1 st1 (rtRel σ0.own) → Eventually (step1 Host.exe) (To432 k rt S σ0 a m0 n) st1 := fun st1 g1 hA1 =>
    Eventually.bind (sc_loop1 hp h hS _ g1 st1 rfl hA1) fun _ ⟨_, h2⟩ => step429 hp h hS h2
  refine Eventually.bind (step271 hp h hS hA) fun st1 h1 => ?_
  rcases h1 with ⟨g1, h1⟩ | ⟨g1, h1⟩ | ⟨g1, h1⟩
  · exact Eventually.bind (v_loop hp h hS (by decide) _ g1 st1 rfl h1) fun _ ⟨_, h2⟩ => hS1 _ _ h2
  · exact Eventually.bind (f_loop hp h hS (by decide) _ g1 st1 rfl h1) fun _ ⟨_, h2⟩ => hS1 _ _ h2
  · exact hS1 _ _ h1

/-- **`check_bus_shape`** (84 to 432): from the three layouts at `cL 2`, a panic, or `c432` with the shapes it
asserts and every push and pull block of at most 16 coordinates. -/
theorem shape_run (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cL 2) (PLy rt σ0 m0 a n 3) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (To432 k rt S σ0 a m0 n) st := by
  have h429 : ∀ st1 g1, At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c429 (PSh rt σ0 m0 a n (E429 a))
      g1 st1 (rtRel σ0.own) → Eventually (step1 Host.exe) (To432 k rt S σ0 a m0 n) st1 := fun _ _ h1 =>
    step429 hp h hS h1
  have hS0 : ∀ st1 g1, At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cS1 0) (PSh rt σ0 m0 a n (ES m0 a 0))
      g1 st1 (rtRel σ0.own) → Eventually (step1 Host.exe) (To432 k rt S σ0 a m0 n) st1 := fun st1 g1 hA1 =>
    Eventually.bind (sc_loop0 hp h hS _ g1 st1 rfl hA1) fun _ h2 => match h2 with
      | .inl ⟨_, h2⟩ => h429 _ _ h2
      | .inr ⟨_, h2⟩ => from271 hp h hS h2
  refine Eventually.bind (stepL2 hp h hS hA) fun st1 h1 => ?_
  rcases h1 with h1 | ⟨g1, h1⟩ | ⟨g1, h1⟩
  · exact .done _ h1
  · refine Eventually.bind (step107 hp h hS h1) fun st2 h2 => ?_
    rcases h2 with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h429 _ _ h2
    · exact from271 hp h hS h2
  · refine Eventually.bind (step93 hp h hS h1) fun st2 h2 => ?_
    rcases h2 with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h429 _ _ h2
    · exact from271 hp h hS h2
    · exact Eventually.bind (v_loop hp h hS (by decide) _ _ st2 rfl h2) fun _ ⟨_, h3⟩ => hS0 _ _ h3
    · exact Eventually.bind (f_loop hp h hS (by decide) _ _ st2 rfl h2) fun _ ⟨_, h3⟩ => hS0 _ _ h3
    · exact hS0 _ _ h2

end

end

end ProverAsm.Bus.X64.Balance
