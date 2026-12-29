module

public import ProverAsm.Bus.X64.Balance.Build.Sides
public import ProverAsm.Bus.X64.Balance.Build.BlockWalks

/-!
# `prove_balance`'s sides' sizes (915 to 1065): the steps

At side `s`'s head (`c915 s`) the code sums its blocks' sizes `2^κ` in three loops, 16 (955), 4 (1026) and 1 (1052)
blocks at a time, then starts its blocks' loop at block 0 (`c1065 s`); a side with no blocks goes on to the next
side's head, or after the last to the levels' cut `c1195`.

- `e915_955`, `e915_1026`, `e915_1052`, `e915_next`, `e915_1195`: a side's head's leaves;
- `e955_955`, `e955_1052`, `e955_1026`, `e1026_1026`, `e1026_1052`, `e1052_1052`, `e1052_1065`: the loops' leaves;
- `step_c915`, `step_c955`, `step_c1026`, `step_c1052`: each cut's walk;
- `loop955`, `loop1026`, `loop1052`: the loops, by strong induction on the blocks each has left (R8, `-RDX`, RDX);
- `sizes_run`: from a side's head to its blocks' loop, or to the next head.
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Bus.X64.LayoutOf.DyingNext (cmp_eq cmp_ult add_eq sub_eq mul_eq)
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

@[expose] public section

/-! ## Arithmetic -/

theorem m16_facts {n : Nat} (h : 1 ≤ n) : 1 ≤ m16 n ∧ m16 n ≤ 16 ∧ m16 n ≤ n ∧ (n - m16 n) % 16 = 0 := by
  unfold m16; split <;> omega

theorem m4_facts {n : Nat} (h : 1 ≤ n) : 1 ≤ m4 n ∧ m4 n ≤ 4 ∧ m4 n ≤ n ∧ (n - m4 n) % 4 = 0 := by
  unfold m4; split <;> omega

/-- Past the 16-wide loop with at least 5 left: the 4-wide loop's blocks, a positive multiple of 4. -/
theorem m16_m4 {n : Nat} (h5 : 5 ≤ m16 n) : 4 ≤ m16 n - m4 n ∧ (m16 n - m4 n) % 4 = 0 ∧ m4 n ≤ m16 n := by
  unfold m16 m4 at *
  have hmod : n % 16 % 4 = n % 4 := Nat.mod_mod_of_dvd n (by decide)
  by_cases h1 : n % 16 = 0
  · have h2 : n % 4 = 0 := by omega
    rw [ite_eq_left h1, ite_eq_left h2]
    omega
  · rw [ite_eq_right h1] at h5 ⊢
    by_cases h2 : n % 4 = 0
    · rw [ite_eq_left h2]; omega
    · rw [ite_eq_right h2]; omega

theorem toNat_m16 (x : BitVec 64) (h : 16 ≤ x.toNat) :
    (BitVec.ofNat 64 18446744073709551600 + x).toNat = x.toNat - 16 := by
  have := x.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- `x - y`, `x` at most `y`: `0 - (y - x)`. -/
theorem sub_eq_neg (x y : BitVec 64) (h : x.toNat ≤ y.toNat) : x - y = 0 - BitVec.ofNat 64 (y.toNat - x.toNat) := by
  have := y.isLt
  have h0 : (0 : BitVec 64).toNat = 0 := rfl
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h0]
  omega

theorem four_add_neg {k : Nat} (hk : 4 ≤ k) (hk' : k < 2 ^ 64) :
    BitVec.ofNat 64 4 + (0 - BitVec.ofNat 64 k) = 0 - BitVec.ofNat 64 (k - 4) := by
  have h0 : (0 : BitVec 64).toNat = 0 := rfl
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, h0]
  omega

theorem neg_neg_toNat {k : Nat} (hk : k < 2 ^ 64) : (0 - (0 - BitVec.ofNat 64 k)).toNat = k := by
  have h0 : (0 : BitVec 64).toNat = 0 := rfl
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h0]
  omega

theorem toNat_add_lt (x y : BitVec 64) (h : x.toNat + y.toNat < 2 ^ 64) : (x + y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

theorem ofNat_toNat64 (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])

/-- `x < c` at 32 bits, of values below `2^32`. -/
theorem ult32_eq (x : BitVec 64) (hx : x.toNat < 2 ^ 32) (c : Nat) (hc : c < 2 ^ 32) :
    CmpOp.apply .ult .W32 x (BitVec.ofNat 64 c) = decide (x.toNat < c) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64), Nat.mod_eq_of_lt hc]

/-! ## Regions, aliases, leaves -/

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {k : Nat} {V : BlkV}

/-- Region 7's base at a cut whose region 7 is ghost `j`'s. -/
theorem base7 {B : Cut2} {j n : Nat} (hrs : B.rs = rsF ++ [(j, n)]) (g : Nat → BitVec 64) (d : MachineData) :
    (B.envAt k g d).base 7 = g j :=
  Env.base_eq (show (B.regions g)[7]? = some (g j, n) by rw [Cut.regions_get, hrs, rsF_eq]; rfl)

/-- A cut's one alias `RSI = region 7 + o`. -/
theorem alias1420 {B : Cut2} {n o : Nat} (hrs : B.rs = rsF ++ [(1410, n)])
    (hal : B.aliases = [(.var 1420, 7, ((o : Nat) : Int))]) {g : Nat → BitVec 64} (d : MachineData)
    (h : g 1420 = g 1410 + BitVec.ofNat 64 o) :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rw [hal, List.mem_singleton] at hq
  subst hq
  show g 1420 = (B.envAt k g d).base 7 + BitVec.ofInt 64 ((o : Nat) : Int)
  rw [base7 hrs, BitVec.ofInt_natCast]
  exact h

/-- An edge leaf stops at a cut. -/
theorem ret_edge {A B : Cut2} {lf : Leaf} {p : Nat} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk A (.edge B p σo wo) lf = true) (env : Env) (k : Nat) : lf.stop.RetOk env k := by
  simp only [leafOk, Bool.and_eq_true, beq_iff_eq] at hok
  rw [hok.1.1.1]
  trivial

omit [Host] in
theorem keepS_mem {s : Nat} (hs : s < 3) :
    ptrG s ∈ keepS ∧ cntG s ∈ keepS ∧ 1239 + 8 * s ∈ keepS ∧ 1240 + 8 * s ∈ keepS ∧ 1163 + 4 * s ∈ keepS ∧
      1002 ∈ keepS ∧ 1082 ∈ keepS := by
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl <;> decide

omit [Host] in
/-- A byte in a block of `L` is mapped. -/
theorem inBlk_mapped {σ : RtState} {d : MachineData} {L : List (BitVec 64 × Nat)} (hB : Blocks σ0 m0 σ d L) :
    ∀ q, InBlk L q → (d.dmem.get? q).isSome := by
  rintro q ⟨x, hx, h1, h2⟩
  obtain ⟨-, ⟨hmap, hnw, -⟩, -⟩ := hB.2 x hx
  obtain ⟨he, hj⟩ := sub_addr hnw h1 (show q.toNat + 1 ≤ x.1.toNat + x.2 by omega) (i := 0) (by decide)
  have := hmap _ hj
  rwa [← he, BitVec.add_zero] at this

/-- `BaseE []` is `BaseB`. -/
theorem At2.baseB {B : Cut2} {Q : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) B (BaseE rt S σ0 m0 a [] B Q) g st (rtRel σ0.own)) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) B (BaseB rt S σ0 m0 a B Q) g st (rtRel σ0.own) := by
  obtain ⟨a1, a2, σ, L, a3, a4, a5⟩ := hA.p
  exact { hA with p := ⟨a1, a2, σ, L, a3, by rwa [List.append_nil] at a4, a5⟩ }

/-! ## A side's head (915) -/

/-- The facts of `Q915`'s side: its slice and count. -/
theorem side915 (h : BalanceInputs rt S σ0 a m0) {A : Cut2} {XA : List Nat} {s : Nat} (hs : s < 3)
    {Q : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A (BaseE rt S σ0 m0 a XA A Q) g st (rtRel σ0.own))
    {L : List (BitVec 64 × Nat)} (hPA : PA a L g) :
    g (ptrG s) = sideP m0 s ∧ (g (cntG s)).toNat = len a s :=
  side_at h hA hA.p.2.1 hPA hs

/-- **Side `s`'s head to the 16-wide loop** (17 blocks or more). -/
theorem e915_955 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c915 s)
      (BaseE rt S σ0 m0 a [] (c915 s) (Q915 a V s)) g st (rtRel σ0.own))
    {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk (c915 s) (.edge (c955 s) 7 σo wo) lf = true)
    (hc1 : condIn (.not (.cmp .ult .W64 (.var (cntG s)) (.lit 17))) true lf = true)
    (hg : hasG (c915 s) (c955 s) [] (w915vs1 s) lf = true) {st' : MachineState}
    (hl : lf.Holds ((c915 s).envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c955 s) (BaseE rt S σ0 m0 a [7] (c955 s) (Q955 a V s))
      (gOf (sigmaOf (c915 s) (c955 s) lf.S) ((c915 s).envAt k g st.data)) st' (rtRel σ0.own) := by
  set env := (c915 s).envAt k g st.data
  have hv : ∀ j v, (j, v) ∈ w915vs1 s → gOf (sigmaOf (c915 s) (c955 s) lf.S) env j = v.eval env :=
    fun j v hj => gS hg env hj
  have hk : ∀ j ∈ keepS, gOf (sigmaOf (c915 s) (c955 s) lf.S) env j = g j := gS_keep hg env
  have hlow : ∀ j < 31, gOf (sigmaOf (c915 s) (c955 s) lf.S) env j = g j :=
    fun j hj => gOf_low (leafOk_edge_low hok).2 _ hj
  have h17 := nult_eval env _ 17 true (cond_of hl.2.1 hc1)
  have hlt := len_lt h s
  have hkm := keepS_mem hs
  refine edge_in7 h hS hA (List.append_nil _).symm rfl rfl (by decide) rfl
      (by show ∀ r ∈ [2, 3, 4, 5, 6, 7], r ∈ roF ++ [7]; decide) rfl hok
    (List.all_eq_true.mpr fun _ _ => rfl) hl hs fun σ L _ _ hq => ?_
  obtain ⟨hSQ, -, -, h32⟩ := hq
  obtain ⟨hp, hc⟩ := side915 h hs hA hSQ.1
  have hn : 17 ≤ len a s := by
    simp only [Bool.not_true, decide_eq_false_iff_not, BitVec.toNat_ofNat] at h17
    change ¬(g (cntG s)).toNat < 17 % 2 ^ 64 at h17
    omega
  obtain ⟨hm1, hm2, hm3, hm4⟩ := m16_facts (n := len a s) (by omega)
  have e31 : gOf (sigmaOf (c915 s) (c955 s) lf.S) env 31 = g (cntG s) := hv 31 (.var (cntG s)) (by simp [w915vs1])
  have e32 : gOf (sigmaOf (c915 s) (c955 s) lf.S) env 32 = g (ptrG s) := hv 32 (.var (ptrG s)) (by simp [w915vs1])
  have e34 : (gOf (sigmaOf (c915 s) (c955 s) lf.S) env 34).toNat = m16 (len a s) := by
    rw [hv 34 (rem16 (.var (cntG s))) (by simp [w915vs1]), rem16_eval env _
        (by show (g (cntG s)).toNat < 2 ^ 32; omega)]
    show m16 (g (cntG s)).toNat = _
    rw [hc]
  have e33 : (gOf (sigmaOf (c915 s) (c955 s) lf.S) env 33).toNat = len a s - m16 (len a s) := by
    rw [hv 33 (.bin .sub .W64 (.var (cntG s)) (rem16 (.var (cntG s)))) (by simp [w915vs1])]
    show (g (cntG s) - (rem16 (.var (cntG s))).eval env).toNat = _
    have hr := rem16_eval env (.var (cntG s)) (by show (g (cntG s)).toNat < 2 ^ 32; omega)
    change ((rem16 (.var (cntG s))).eval env).toNat = m16 (g (cntG s)).toNat at hr
    rw [hc] at hr
    rw [sub_toNat _ _ (by rw [hr]; omega), hr]
    change (g (cntG s)).toNat - _ = _
    rw [hc]
  have e35 : (gOf (sigmaOf (c915 s) (c955 s) lf.S) env 35).toNat = len a s := by
    rw [hv 35 (.var (cntG s)) (by simp [w915vs1])]; exact hc
  have e1420 : gOf (sigmaOf (c915 s) (c955 s) lf.S) env 1420 = g (ptrG s) + BitVec.ofNat 64 624 := by
    rw [hv 1420 (.bin .add .W64 (.var (ptrG s)) (.lit 624)) (by simp [w915vs1])]; simp only [Sym.eval, add_eq]; rfl
  have e1410 : gOf (sigmaOf (c915 s) (c955 s) lf.S) env 1410 = g (ptrG s) + BitVec.ofNat 64 24 := by
    rw [hv 1410 (.bin .sub .W64 (.bin .add .W64 (.var (ptrG s)) (.lit 624)) (.lit 600)) (by simp [w915vs1])]
    simp only [Sym.eval, add_eq, sub_eq]
    exact add_sub_lit _ (by decide)
  refine ⟨⟨24, by omega, by rw [e1410, hp]⟩, alias1420 rfl rfl _ (by rw [e1420, e1410, add_lit_add]), ?_⟩
  refine ⟨⟨hSQ.keep hk hlow, by rw [e31]; exact hc, by rw [e32, hk _ hkm.1],
      by rw [hv 36 (.var 32) (by simp [w915vs1])]; exact h32,
    by rw [hv 38 (.var (1240 + 8 * s)) (by simp [w915vs1]), hk _ hkm.2.2.2.1]; rfl,
    by rw [hv 1013 (.var (1239 + 8 * s)) (by simp [w915vs1]), hk _ hkm.2.2.1]; rfl⟩, e34, e33, by rw [e35]; omega,
        by rw [e35], by rw [e35]; omega, ?_, ?_⟩
  · rw [e1410, e32, e35, Nat.sub_self]
  · rw [e1420, e1410, add_lit_add]

/-- **Side `s`'s head to the 4-wide loop** (5 to 16 blocks). -/
theorem e915_1026 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c915 s)
      (BaseE rt S σ0 m0 a [] (c915 s) (Q915 a V s)) g st (rtRel σ0.own))
    {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk (c915 s) (.edge (c1026 s) 7 σo wo) lf = true)
    (hc1 : condIn (.not (.cmp .ult .W64 (.var (cntG s)) (.lit 5))) true lf = true)
    (hg : hasG (c915 s) (c1026 s) [] (w915vs2 s) lf = true) {st' : MachineState}
    (hl : lf.Holds ((c915 s).envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1026 s) (BaseE rt S σ0 m0 a [7] (c1026 s) (Q1026 a V s))
      (gOf (sigmaOf (c915 s) (c1026 s) lf.S) ((c915 s).envAt k g st.data)) st' (rtRel σ0.own) := by
  set env := (c915 s).envAt k g st.data
  have hv : ∀ j v, (j, v) ∈ w915vs2 s → gOf (sigmaOf (c915 s) (c1026 s) lf.S) env j = v.eval env :=
    fun j v hj => gS hg env hj
  have hk : ∀ j ∈ keepS, gOf (sigmaOf (c915 s) (c1026 s) lf.S) env j = g j := gS_keep hg env
  have hlow : ∀ j < 31, gOf (sigmaOf (c915 s) (c1026 s) lf.S) env j = g j :=
    fun j hj => gOf_low (leafOk_edge_low hok).2 _ hj
  have h5 := nult_eval env _ 5 true (cond_of hl.2.1 hc1)
  have hlt := len_lt h s
  have hkm := keepS_mem hs
  refine edge_in7 h hS hA (List.append_nil _).symm rfl rfl (by decide) rfl
      (by show ∀ r ∈ [2, 3, 4, 5, 6, 7], r ∈ roF ++ [7]; decide) rfl hok
    (List.all_eq_true.mpr fun _ _ => rfl) hl hs fun σ L _ _ hq => ?_
  obtain ⟨hSQ, -, -, h32⟩ := hq
  obtain ⟨hp, hc⟩ := side915 h hs hA hSQ.1
  have hn : 5 ≤ len a s := by
    simp only [Bool.not_true, decide_eq_false_iff_not, BitVec.toNat_ofNat] at h5
    change ¬(g (cntG s)).toNat < 5 % 2 ^ 64 at h5
    omega
  obtain ⟨hm1, hm2, hm3, hm4⟩ := m4_facts (n := len a s) (by omega)
  have hr4 : ((rem4 (.var (cntG s))).eval env).toNat = m4 (len a s) := by
    rw [rem4_eval env _ (by show (g (cntG s)).toNat < 2 ^ 32; omega)]
    show m4 (g (cntG s)).toNat = _
    rw [hc]
  have e31 : gOf (sigmaOf (c915 s) (c1026 s) lf.S) env 31 = g (cntG s) := hv 31 (.var (cntG s)) (by simp [w915vs2])
  have e32 : gOf (sigmaOf (c915 s) (c1026 s) lf.S) env 32 = g (ptrG s) := hv 32 (.var (ptrG s)) (by simp [w915vs2])
  have e33 : (gOf (sigmaOf (c915 s) (c1026 s) lf.S) env 33).toNat = len a s - m4 (len a s) := by
    rw [hv 33 (.bin .sub .W64 (.var (cntG s)) (rem4 (.var (cntG s)))) (by simp [w915vs2])]
    show (g (cntG s) - (rem4 (.var (cntG s))).eval env).toNat = _
    rw [sub_toNat _ _ (by rw [hr4, hc]; exact hm3), hr4, hc]
  have e34 : gOf (sigmaOf (c915 s) (c1026 s) lf.S) env 34 = 0 - BitVec.ofNat 64 (len a s - m4 (len a s)) := by
    rw [hv 34 (.bin .sub .W64 (rem4 (.var (cntG s))) (.var (cntG s))) (by simp [w915vs2])]
    show (rem4 (.var (cntG s))).eval env - g (cntG s) = _
    rw [sub_eq_neg _ _ (by rw [hr4, hc]; exact hm3), hr4, hc]
  have e1420 : gOf (sigmaOf (c915 s) (c1026 s) lf.S) env 1420 = BitVec.ofNat 64 144 + g (ptrG s) := by
    rw [hv 1420 (.bin .add .W64 (.lit 144) (.var (ptrG s))) (by simp [w915vs2])]; simp only [Sym.eval, add_eq]; rfl
  have e1410 : gOf (sigmaOf (c915 s) (c1026 s) lf.S) env 1410 = g (ptrG s) + BitVec.ofNat 64 24 := by
    rw [hv 1410 (.bin .sub .W64 (.bin .add .W64 (.lit 144) (.var (ptrG s))) (.lit 120)) (by simp [w915vs2])]
    simp only [Sym.eval, add_eq, sub_eq]
    exact lit_add_sub _ (by decide)
  refine ⟨⟨24, by omega, by rw [e1410, hp]⟩,
    alias1420 rfl rfl _ (by rw [e1420, e1410, add_lit_add, BitVec.add_comm]), ?_⟩
  refine ⟨⟨hSQ.keep hk hlow, by rw [e31]; exact hc, by rw [e32, hk _ hkm.1],
      by rw [hv 35 (.var 32) (by simp [w915vs2])]; exact h32,
    by rw [hv 37 (.var (1240 + 8 * s)) (by simp [w915vs2]), hk _ hkm.2.2.2.1]; rfl,
    by rw [hv 1013 (.var (1239 + 8 * s)) (by simp [w915vs2]), hk _ hkm.2.2.1]; rfl⟩, e33, len a s - m4 (len a s),
        by omega, hm4,
    le_refl _, e34, ?_, ?_⟩
  · rw [e1410, e32, Nat.sub_self, Nat.mul_zero]
  · rw [e1420, e1410, add_lit_add, BitVec.add_comm]

/-- **Side `s`'s head to the scalar loop** (1 to 4 blocks). -/
theorem e915_1052 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c915 s)
      (BaseE rt S σ0 m0 a [] (c915 s) (Q915 a V s)) g st (rtRel σ0.own))
    {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk (c915 s) (.edge (c1052 s) 7 σo wo) lf = true)
    (hc0 : condIn (isZ (.var (cntG s))) false lf = true)
    (hg : hasG (c915 s) (c1052 s) [] (w915vs3 s) lf = true) {st' : MachineState}
    (hl : lf.Holds ((c915 s).envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1052 s) (BaseE rt S σ0 m0 a [7] (c1052 s) (Q1052 a V s))
      (gOf (sigmaOf (c915 s) (c1052 s) lf.S) ((c915 s).envAt k g st.data)) st' (rtRel σ0.own) := by
  set env := (c915 s).envAt k g st.data
  have hv : ∀ j v, (j, v) ∈ w915vs3 s → gOf (sigmaOf (c915 s) (c1052 s) lf.S) env j = v.eval env :=
    fun j v hj => gS hg env hj
  have hk : ∀ j ∈ keepS, gOf (sigmaOf (c915 s) (c1052 s) lf.S) env j = g j := gS_keep hg env
  have hlow : ∀ j < 31, gOf (sigmaOf (c915 s) (c1052 s) lf.S) env j = g j :=
    fun j hj => gOf_low (leafOk_edge_low hok).2 _ hj
  have h0 := isZ_eval env _ false (cond_of hl.2.1 hc0)
  have hkm := keepS_mem hs
  refine edge_in7 h hS hA (List.append_nil _).symm rfl rfl (by decide) rfl
      (by show ∀ r ∈ [2, 3, 4, 5, 6, 7], r ∈ roF ++ [7]; decide) rfl hok
    (List.all_eq_true.mpr fun _ _ => rfl) hl hs fun σ L _ _ hq => ?_
  obtain ⟨hSQ, -, -, h32⟩ := hq
  obtain ⟨hp, hc⟩ := side915 h hs hA hSQ.1
  have hn : 1 ≤ len a s := by
    have hne : g (cntG s) ≠ 0 := by
      intro he
      change (g (cntG s) == 0) = false at h0
      rw [he] at h0
      exact absurd h0 (by decide)
    rw [← hc]
    exact Nat.pos_of_ne_zero fun h0' => hne (BitVec.eq_of_toNat_eq h0')
  have e1410 : gOf (sigmaOf (c915 s) (c1052 s) lf.S) env 1410 = g (ptrG s) + BitVec.ofNat 64 24 := by
    rw [hv 1410 (.bin .add .W64 (.lit 24) (.var (ptrG s))) (by simp [w915vs3])]
    simp only [Sym.eval, add_eq]
    exact BitVec.add_comm _ _
  have e32 : gOf (sigmaOf (c915 s) (c1052 s) lf.S) env 32 = g (ptrG s) := hv 32 (.var (ptrG s)) (by simp [w915vs3])
  have e33 : (gOf (sigmaOf (c915 s) (c1052 s) lf.S) env 33).toNat = len a s := by
    rw [hv 33 (.var (cntG s)) (by simp [w915vs3])]; exact hc
  refine ⟨⟨24, by omega, by rw [e1410, hp]⟩, fun _ hq => absurd (show _ ∈ ([] : List (Sym × Nat × Int)) from hq)
      List.not_mem_nil, ?_⟩
  refine ⟨⟨hSQ.keep hk hlow, by rw [hv 31 (.var (cntG s)) (by simp [w915vs3])]; exact hc, by rw [e32, hk _ hkm.1],
    by rw [hv 35 (.var 32) (by simp [w915vs3])]; exact h32,
        by rw [hv 37 (.var (1240 + 8 * s)) (by simp [w915vs3]), hk _ hkm.2.2.2.1]; rfl,
    by rw [hv 1013 (.var (1239 + 8 * s)) (by simp [w915vs3]), hk _ hkm.2.2.1]; rfl⟩, by rw [e33]; omega, by rw [e33],
        ?_⟩
  rw [e1410, e32, e33, Nat.sub_self]

/-- **Side `s`'s head to the next side's** (no blocks): side 0 has blocks. -/
theorem e915_next (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat} (hs : s < 2)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c915 s)
      (BaseE rt S σ0 m0 a [] (c915 s) (Q915 a V s)) g st (rtRel σ0.own))
    {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk (c915 s) (.edge (c915 (s + 1)) 7 σo wo) lf = true)
    (hc0 : condIn (isZ (.var (cntG s))) true lf = true)
    (hg : hasG (c915 s) (c915 (s + 1)) [] w915vs0 lf = true) {st' : MachineState}
    (hl : lf.Holds ((c915 s).envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c915 (s + 1))
      (BaseE rt S σ0 m0 a [] (c915 (s + 1)) (Q915 a V (s + 1)))
      (gOf (sigmaOf (c915 s) (c915 (s + 1)) lf.S) ((c915 s).envAt k g st.data)) st' (rtRel σ0.own) := by
  set env := (c915 s).envAt k g st.data
  have hv : ∀ j v, (j, v) ∈ w915vs0 → gOf (sigmaOf (c915 s) (c915 (s + 1)) lf.S) env j = v.eval env :=
    fun j v hj => gS hg env hj
  have hk : ∀ j ∈ keepS, gOf (sigmaOf (c915 s) (c915 (s + 1)) lf.S) env j = g j := fun j hj =>
    gS hg env (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (keepSV_mem j hj)))
  have hlow : ∀ j < 31, gOf (sigmaOf (c915 s) (c915 (s + 1)) lf.S) env j = g j :=
    fun j hj => gOf_low (leafOk_edge_low hok).2 _ hj
  have h0 := isZ_eval env _ true (cond_of hl.2.1 hc0)
  have hkm := keepS_mem (s := s) (by omega)
  refine edge_plain h hS hA (show (c915 s).rs = rsF ++ [] from (List.append_nil _).symm) rfl
    (show (c915 (s + 1)).rs = rsF ++ [] from (List.append_nil _).symm) rfl rfl hok
    (List.all_eq_true.mpr fun _ _ => rfl) hl fun σ L _ _ hq => ?_
  obtain ⟨hSQ, h1083, h0s, h32⟩ := hq
  have hz : len a s = 0 := by
    obtain ⟨-, hc⟩ := side915 h (by omega : s < 3) hA hSQ.1
    rw [← hc]
    simp only [beq_iff_eq] at h0
    change g (cntG s) = 0 at h0
    rw [h0]; rfl
  refine ⟨hSQ.keep hk hlow, by rw [hv 1083 (.var 1083) (by simp [w915vs0]), hk _ hkm.2.2.2.2.2.1]; exact h1083, .inr ?_,
    by rw [hv 32 (.var 32) (by simp [w915vs0])]; exact h32⟩
  rw [hk _ hkm.2.2.2.2.2.1]
  rcases h0s with rfl | h1
  · exact absurd hz (by have := len0 a; omega)
  · exact h1

/-- **The last side's head to the levels' cut** (no blocks): the blocks' `Vec` nonempty, its
`LeafBlock`s for part B (`blkM`). -/
theorem e915_1195 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) (hlb : LbsOk V.lbs) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c915 2)
      (BaseE rt S σ0 m0 a [] (c915 2) (WQ a V (Q915 a V 2))) g st (rtRel σ0.own))
    {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk (c915 2) (.edge c1195 7 σo wo) lf = true)
    (hg : hasG (c915 2) c1195 [] w915vs0 lf = true) (hfo : frameOnly lf = true) {st' : MachineState}
    (hl : lf.Holds ((c915 2).envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1195 (BaseB rt S σ0 m0 a c1195 (QL (blkM V.lbs) none))
      (gOf (sigmaOf (c915 2) c1195 lf.S) ((c915 2).envAt k g st.data)) st' (rtRel σ0.own) := by
  set env := (c915 2).envAt k g st.data
  have hv : ∀ j v, (j, v) ∈ w915vs0 → gOf (sigmaOf (c915 2) c1195 lf.S) env j = v.eval env :=
    fun j v hj => gS hg env hj
  have hk : ∀ j ∈ keepS, gOf (sigmaOf (c915 2) c1195 lf.S) env j = g j := fun j hj =>
    gS hg env (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (keepSV_mem j hj)))
  have hkm := keepS_mem (s := 2) (by decide)
  have hl7 : c1195.rs.length = 7 := by rw [show c1195.rs = rsF from rfl, rsF_eq]; rfl
  refine At2.baseB (edge_stepE (XA := []) (XB := []) (ext := []) (bx := []) h hS hA
    (show (c915 2).rs = rsF ++ [] from (List.append_nil _).symm) rfl
    (show c1195.rs = rsF ++ [] from (List.append_nil _).symm)
    (by rw [show c1195.rs = rsF from rfl, rsF_eq]; decide) (by rw [hl7]; decide)
    (show c1195.bounds = alignF ++ [] from (List.append_nil _).symm) hok
    (List.all_eq_true.mpr fun _ _ => rfl) hl fun σ L hs' hreg hq => ⟨fun r b n h7 hb => (no_new hl7 h7 hb).elim,
      fun r hr => absurd hr List.not_mem_nil, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new hl7 h7 hb).elim,
      fun _ hq => absurd (show _ ∈ ([] : List (Sym × Nat × Int)) from hq) List.not_mem_nil, fun q hq => (by cases hq),
        ?_⟩)
  obtain ⟨⟨hSQ, h1083, h0s, -⟩, hwv⟩ := hq
  obtain ⟨-, -, -, h82, hlen, -⟩ := id hSQ
  have h1 : 1 ≤ (g 1002).toNat := h0s.resolve_left (by decide)
  have hne : V.lbs ≠ [] := fun h0 => by rw [h0] at hlen; simp at hlen; omega
  have hW := hSQ.wts
  have hnw : ∀ x ∈ L, NoWrap x.1 x.2 := fun x hx => (hs'.2.2.1.2 x hx).2.1.2.1
  have hkeep := leaf_keepB h hS hA hreg hs'.2.2.1 hl.1 (leafOk_edge_within hok)
    (limOkE_of (leafOk_edge_low hok).1 (List.all_eq_true.mpr fun _ _ => rfl)) hfo
  have e1002 : g 1002 = BitVec.ofNat 64 V.lbs.length := by rw [← hlen, ofNat_toNat64]
  refine ⟨⟨V.p, _, blkM_of hlb hW hnw (hwv.2.2.keepL hnw hW.2.2.1 hW.2.2.2 hkeep) hne,
    by rw [List.length_map]; exact hW.2.2.1.resolve_left hne, (hk _ hkm.2.2.2.2.2.2).trans h82, ?_, ?_⟩,
    fun j hj => by cases hj⟩
  · rw [hv 1083 (.var 1083) (by simp [w915vs0]), List.length_map, ← e1002]
    exact h1083
  · rw [hk _ hkm.2.2.2.2.2.1, List.length_map, ← e1002]

/-! ## The 16-wide loop (955) -/

/-- **The 16-wide loop's back edge**: 16 blocks fewer left. -/
theorem e955_955 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c955 s)
      (BaseE rt S σ0 m0 a [7] (c955 s) (Q955 a V s)) g st (rtRel σ0.own))
    {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk (c955 s) (.edge (c955 s) 7 σo wo) lf = true) (hmiss : missesR [7] lf = true)
    (hc1 : condIn end16 true lf = true) (hg : hasG (c955 s) (c955 s) [] w955vs0 lf = true) {st' : MachineState}
    (hl : lf.Holds ((c955 s).envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c955 s) (BaseE rt S σ0 m0 a [7] (c955 s) (Q955 a V s))
      (gOf (sigmaOf (c955 s) (c955 s) lf.S) ((c955 s).envAt k g st.data)) st' (rtRel σ0.own) ∧
      (gOf (sigmaOf (c955 s) (c955 s) lf.S) ((c955 s).envAt k g st.data) 35).toNat < (g 35).toNat := by
  set env := (c955 s).envAt k g st.data
  have hv : ∀ j v, (j, v) ∈ w955vs0 → gOf (sigmaOf (c955 s) (c955 s) lf.S) env j = v.eval env :=
    fun j v hj => gS hg env hj
  have hk : ∀ j ∈ keepS, gOf (sigmaOf (c955 s) (c955 s) lf.S) env j = g j := gS_keep hg env
  have hlow : ∀ j < 31, gOf (sigmaOf (c955 s) (c955 s) lf.S) env j = g j :=
    fun j hj => gOf_low (leafOk_edge_low hok).2 _ hj
  have hc := cond_of hl.2.1 hc1
  simp only [end16, SBool.eval, Sym.eval, cmp_eq, add_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hc
  change g 34 ≠ BitVec.ofNat 64 18446744073709551600 + g 35 at hc
  have hkm := keepS_mem hs
  obtain ⟨-, -, -, -, -, -, ⟨⟨-, -, -, -, -, -⟩, h34, -, h35a, h35b, h35c, -, -⟩⟩ := hA.p
  obtain ⟨hm1, hm2, hm3, hm4⟩ := m16_facts (n := len a s) (by omega)
  have h16 : 16 ≤ (g 35).toNat := by omega
  have e35 : (gOf (sigmaOf (c955 s) (c955 s) lf.S) env 35).toNat = (g 35).toNat - 16 := by
    rw [hv 35 (.bin .add .W64 (.lit 18446744073709551600) (.var 35)) (by simp [w955vs0])]; exact toNat_m16 _ h16
  have hne : (g 35).toNat - 16 ≠ m16 (len a s) := fun he => hc (BitVec.eq_of_toNat_eq (by
    rw [h34, toNat_m16 _ h16, he]))
  refine ⟨?_, by omega⟩
  have e1420 : gOf (sigmaOf (c955 s) (c955 s) lf.S) env 1420 = BitVec.ofNat 64 640 + g 1420 := by
    rw [hv 1420 (.bin .add .W64 (.lit 640) (.var 1420)) (by simp [w955vs0])]; simp only [Sym.eval, add_eq]; rfl
  have e1410 : gOf (sigmaOf (c955 s) (c955 s) lf.S) env 1410 = g 1420 + BitVec.ofNat 64 40 := by
    rw [hv 1410 (.bin .sub .W64 (.bin .add .W64 (.lit 640) (.var 1420)) (.lit 600)) (by simp [w955vs0])]
    simp only [Sym.eval, add_eq, sub_eq]
    exact lit_add_sub _ (by decide)
  have e32 : gOf (sigmaOf (c955 s) (c955 s) lf.S) env 32 = g 32 := hv 32 (.var 32) (by simp [w955vs0])
  have e1420' : gOf (sigmaOf (c955 s) (c955 s) lf.S) env 1420 =
      gOf (sigmaOf (c955 s) (c955 s) lf.S) env 1410 + BitVec.ofNat 64 600 := by
    rw [e1420, e1410, add_lit_add, BitVec.add_comm]
  refine edge_in7 h hS hA rfl rfl rfl (by decide) rfl (by show ∀ r ∈ [2, 3, 4, 5, 6, 7], r ∈ roF ++ [7]; decide) rfl
      hok hmiss hl hs fun σ L _ _ hq => ?_
  obtain ⟨⟨hSQ, q31, q32, q36, q38, q1013⟩, q34, q33, -, -, -, q1410, q1420⟩ := hq
  obtain ⟨hp, -⟩ := side915 h hs hA hSQ.1
  have h1410 : gOf (sigmaOf (c955 s) (c955 s) lf.S) env 1410 =
      g 32 + BitVec.ofNat 64 (24 + 40 * (len a s - ((g 35).toNat - 16))) := by
    rw [e1410, q1420, q1410, add_lit_add, add_lit_add]
    congr 2
    omega
  refine ⟨⟨24 + 40 * (len a s - ((g 35).toNat - 16)), by omega, by rw [h1410, q32, hp]⟩,
    alias1420 rfl rfl _ e1420', ?_⟩
  refine ⟨⟨hSQ.keep hk hlow, by rw [hv 31 (.var 31) (by simp [w955vs0])]; exact q31, by rw [e32, hk _ hkm.1]; exact q32,
    by rw [hv 36 (.var 36) (by simp [w955vs0])]; exact q36,
        by rw [hv 38 (.var 38) (by simp [w955vs0]), hk _ hkm.2.2.2.1]; exact q38,
    by rw [hv 1013 (.var 1013) (by simp [w955vs0]), hk _ hkm.2.2.1]; exact q1013⟩,
    by rw [hv 34 (.var 34) (by simp [w955vs0])]; exact q34, by rw [hv 33 (.var 33) (by simp [w955vs0])]; exact q33,
    by rw [e35]; omega, by rw [e35]; omega, by rw [e35]; omega, by rw [h1410, e32, e35], e1420'⟩

/-- **The 16-wide loop to the scalar loop**: the `m16 n` blocks left. -/
theorem e955_1052 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c955 s)
      (BaseE rt S σ0 m0 a [7] (c955 s) (Q955 a V s)) g st (rtRel σ0.own))
    {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk (c955 s) (.edge (c1052 s) 7 σo wo) lf = true) (hmiss : missesR [7] lf = true)
    (hg : hasG (c955 s) (c1052 s) [] w955vs1 lf = true) {st' : MachineState}
    (hl : lf.Holds ((c955 s).envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1052 s) (BaseE rt S σ0 m0 a [7] (c1052 s) (Q1052 a V s))
      (gOf (sigmaOf (c955 s) (c1052 s) lf.S) ((c955 s).envAt k g st.data)) st' (rtRel σ0.own) := by
  set env := (c955 s).envAt k g st.data
  have hv : ∀ j v, (j, v) ∈ w955vs1 → gOf (sigmaOf (c955 s) (c1052 s) lf.S) env j = v.eval env :=
    fun j v hj => gS hg env hj
  have hk : ∀ j ∈ keepS, gOf (sigmaOf (c955 s) (c1052 s) lf.S) env j = g j := gS_keep hg env
  have hlow : ∀ j < 31, gOf (sigmaOf (c955 s) (c1052 s) lf.S) env j = g j :=
    fun j hj => gOf_low (leafOk_edge_low hok).2 _ hj
  have hkm := keepS_mem hs
  refine edge_in7 h hS hA rfl rfl rfl (by decide) rfl (by show ∀ r ∈ [2, 3, 4, 5, 6, 7], r ∈ roF ++ [7]; decide) rfl
      hok hmiss hl hs fun σ L _ _ hq => ?_
  obtain ⟨⟨hSQ, q31, q32, q36, q38, q1013⟩, -, q33, hgt, hle, -, -, -⟩ := hq
  obtain ⟨hp, -⟩ := side915 h hs hA hSQ.1
  obtain ⟨hm1, -, hm3, -⟩ := m16_facts (n := len a s) (by omega)
  have e33 : (gOf (sigmaOf (c955 s) (c1052 s) lf.S) env 33).toNat = m16 (len a s) := by
    rw [hv 33 (.bin .sub .W64 (.var 31) (.var 33)) (by simp [w955vs1])]
    show (g 31 - g 33).toNat = _
    rw [sub_toNat _ _ (by omega)]
    omega
  have e1410 : gOf (sigmaOf (c955 s) (c1052 s) lf.S) env 1410 =
      g 32 + BitVec.ofNat 64 (24 + 40 * (len a s - m16 (len a s))) := by
    rw [hv 1410 (.bin .add .W64 (.lit 24) (at40 (.var 32) (.var 33))) (by simp [w955vs1])]
    simp only [Sym.eval, add_eq]
    rw [at40_eval, BitVec.add_comm, add_lit_add]
    show g 32 + BitVec.ofNat 64 (40 * (g 33).toNat + 24) = _
    congr 2
    omega
  have e32 : gOf (sigmaOf (c955 s) (c1052 s) lf.S) env 32 = g 32 := hv 32 (.var 32) (by simp [w955vs1])
  refine ⟨⟨24 + 40 * (len a s - m16 (len a s)), by omega, by rw [e1410, q32, hp]⟩, fun _ hq => absurd (show _ ∈ ([] :
      List (Sym × Nat × Int)) from hq) List.not_mem_nil, ?_⟩
  refine ⟨⟨hSQ.keep hk hlow, by rw [hv 31 (.var 31) (by simp [w955vs1])]; exact q31, by rw [e32, hk _ hkm.1]; exact q32,
    by rw [hv 35 (.var 36) (by simp [w955vs1])]; exact q36,
        by rw [hv 37 (.var 38) (by simp [w955vs1]), hk _ hkm.2.2.2.1]; exact q38,
    by rw [hv 1013 (.var 1013) (by simp [w955vs1]), hk _ hkm.2.2.1]; exact q1013⟩, by rw [e33]; omega,
        by rw [e33]; omega, ?_⟩
  rw [e1410, e32, e33]

/-- **The 16-wide loop to the 4-wide loop**: at least 5 blocks left. -/
theorem e955_1026 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c955 s)
      (BaseE rt S σ0 m0 a [7] (c955 s) (Q955 a V s)) g st (rtRel σ0.own))
    {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk (c955 s) (.edge (c1026 s) 7 σo wo) lf = true) (hmiss : missesR [7] lf = true)
    (hc1 : condIn (.cmp .ult .W32 (.var 34) (.lit 5)) false lf = true)
    (hg : hasG (c955 s) (c1026 s) [] w955vs2 lf = true) {st' : MachineState}
    (hl : lf.Holds ((c955 s).envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1026 s) (BaseE rt S σ0 m0 a [7] (c1026 s) (Q1026 a V s))
      (gOf (sigmaOf (c955 s) (c1026 s) lf.S) ((c955 s).envAt k g st.data)) st' (rtRel σ0.own) := by
  set env := (c955 s).envAt k g st.data
  have hv : ∀ j v, (j, v) ∈ w955vs2 → gOf (sigmaOf (c955 s) (c1026 s) lf.S) env j = v.eval env :=
    fun j v hj => gS hg env hj
  have hk : ∀ j ∈ keepS, gOf (sigmaOf (c955 s) (c1026 s) lf.S) env j = g j := gS_keep hg env
  have hlow : ∀ j < 31, gOf (sigmaOf (c955 s) (c1026 s) lf.S) env j = g j :=
    fun j hj => gOf_low (leafOk_edge_low hok).2 _ hj
  have hkm := keepS_mem hs
  have hlt := len_lt h s
  obtain ⟨-, -, -, -, -, -, ⟨⟨-, p31, -, -, -, -⟩, p34, -, -, -, -, -, -⟩⟩ := hA.p
  have hm5 : 5 ≤ m16 (len a s) := by
    have hc := cond_of hl.2.1 hc1
    simp only [SBool.eval, Sym.eval] at hc
    change CmpOp.apply .ult .W32 (g 34) (BitVec.ofNat 64 5) = false at hc
    have hm := m16_facts (n := len a s)
    rw [ult32_eq _ (by rw [p34]; unfold m16; split <;> omega) 5 (by decide), p34] at hc
    simpa using hc
  obtain ⟨hk4, hkm4, hmle⟩ := m16_m4 hm5
  have hr4 : ((rem4 (.var 31)).eval env).toNat = m4 (len a s) := by
    rw [rem4_eval env _ (by show (g 31).toNat < 2 ^ 32; omega)]
    show m4 (g 31).toNat = _
    rw [p31]
  refine edge_in7 h hS hA rfl rfl rfl (by decide) rfl (by show ∀ r ∈ [2, 3, 4, 5, 6, 7], r ∈ roF ++ [7]; decide) rfl
      hok hmiss hl hs fun σ L _ _ hq => ?_
  obtain ⟨⟨hSQ, q31, q32, q36, q38, q1013⟩, -, q33, hgt, hle, -, -, -⟩ := hq
  obtain ⟨hp, -⟩ := side915 h hs hA hSQ.1
  obtain ⟨hm1, -, hm3, -⟩ := m16_facts (n := len a s) (by omega)
  obtain ⟨-, -, h43, -⟩ := m4_facts (n := len a s) (by omega)
  have e33 : (gOf (sigmaOf (c955 s) (c1026 s) lf.S) env 33).toNat = len a s - m4 (len a s) := by
    rw [hv 33 (.bin .sub .W64 (.var 31) (rem4 (.var 31))) (by simp [w955vs2])]
    show (g 31 - (rem4 (.var 31)).eval env).toNat = _
    rw [sub_toNat _ _ (by omega), hr4, q31]
  have e34 : gOf (sigmaOf (c955 s) (c1026 s) lf.S) env 34 =
      0 - BitVec.ofNat 64 (m16 (len a s) - m4 (len a s)) := by
    rw [hv 34 (.bin .sub .W64 (.bin .add .W64 (.var 33) (rem4 (.var 31))) (.var 31)) (by simp [w955vs2])]
    show g 33 + (rem4 (.var 31)).eval env - g 31 = _
    have hsum : (g 33 + (rem4 (.var 31)).eval env).toNat = len a s - m16 (len a s) + m4 (len a s) := by
      rw [toNat_add_lt _ _ (by omega), hr4, q33]
    rw [sub_eq_neg _ _ (by omega), hsum, q31]
    congr 2
    omega
  have hx : (at40 (.var 32) (.var 33)).eval env = g 32 + BitVec.ofNat 64 (40 * (len a s - m16 (len a s))) := by
    rw [at40_eval]
    show g 32 + BitVec.ofNat 64 (40 * (g 33).toNat) = _
    rw [q33]
  have e1420 : gOf (sigmaOf (c955 s) (c1026 s) lf.S) env 1420 =
      BitVec.ofNat 64 144 + (g 32 + BitVec.ofNat 64 (40 * (len a s - m16 (len a s)))) := by
    rw [hv 1420 (.bin .add .W64 (.lit 144) (at40 (.var 32) (.var 33))) (by simp [w955vs2])]
    simp only [Sym.eval, add_eq]
    rw [hx]
  have e1410 : gOf (sigmaOf (c955 s) (c1026 s) lf.S) env 1410 =
      g 32 + BitVec.ofNat 64 (24 + 40 * (len a s - m16 (len a s))) := by
    rw [hv 1410 (.bin .sub .W64 (.bin .add .W64 (.lit 144) (at40 (.var 32) (.var 33))) (.lit 120)) (by simp [w955vs2])]
    simp only [Sym.eval, add_eq, sub_eq]
    rw [hx, lit_add_sub _ (by decide), add_lit_add]
    congr 2
    omega
  have e32 : gOf (sigmaOf (c955 s) (c1026 s) lf.S) env 32 = g 32 := hv 32 (.var 32) (by simp [w955vs2])
  have e1420' : gOf (sigmaOf (c955 s) (c1026 s) lf.S) env 1420 =
      gOf (sigmaOf (c955 s) (c1026 s) lf.S) env 1410 + BitVec.ofNat 64 120 := by
    rw [e1420, e1410, BitVec.add_comm, add_lit_add, add_lit_add]
    congr 2
    omega
  refine ⟨⟨24 + 40 * (len a s - m16 (len a s)), by omega, by rw [e1410, q32, hp]⟩, alias1420 rfl rfl _ e1420', ?_⟩
  refine ⟨⟨hSQ.keep hk hlow, by rw [hv 31 (.var 31) (by simp [w955vs2])]; exact q31, by rw [e32, hk _ hkm.1]; exact q32,
    by rw [hv 35 (.var 36) (by simp [w955vs2])]; exact q36,
        by rw [hv 37 (.var 38) (by simp [w955vs2]), hk _ hkm.2.2.2.1]; exact q38,
    by rw [hv 1013 (.var 1013) (by simp [w955vs2]), hk _ hkm.2.2.1]; exact q1013⟩, e33, m16 (len a s) - m4 (len a s),
        hk4,
    hkm4, by omega, e34, ?_, e1420'⟩
  rw [e1410, e32]
  congr 2
  omega

/-! ## The 4-wide loop (1026) -/

/-- **The 4-wide loop's back edge**: 4 blocks fewer left. -/
theorem e1026_1026 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1026 s)
      (BaseE rt S σ0 m0 a [7] (c1026 s) (Q1026 a V s)) g st (rtRel σ0.own))
    {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk (c1026 s) (.edge (c1026 s) 7 σo wo) lf = true) (hmiss : missesR [7] lf = true)
    (hc1 : condIn end4 true lf = true) (hg : hasG (c1026 s) (c1026 s) [] w1026vs0 lf = true) {st' : MachineState}
    (hl : lf.Holds ((c1026 s).envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1026 s) (BaseE rt S σ0 m0 a [7] (c1026 s) (Q1026 a V s))
      (gOf (sigmaOf (c1026 s) (c1026 s) lf.S) ((c1026 s).envAt k g st.data)) st' (rtRel σ0.own) ∧
      (0 - gOf (sigmaOf (c1026 s) (c1026 s) lf.S) ((c1026 s).envAt k g st.data) 34).toNat < (0 - g 34).toNat := by
  set env := (c1026 s).envAt k g st.data
  have hv : ∀ j v, (j, v) ∈ w1026vs0 → gOf (sigmaOf (c1026 s) (c1026 s) lf.S) env j = v.eval env :=
    fun j v hj => gS hg env hj
  have hk : ∀ j ∈ keepS, gOf (sigmaOf (c1026 s) (c1026 s) lf.S) env j = g j := gS_keep hg env
  have hlow : ∀ j < 31, gOf (sigmaOf (c1026 s) (c1026 s) lf.S) env j = g j :=
    fun j hj => gOf_low (leafOk_edge_low hok).2 _ hj
  have hkm := keepS_mem hs
  have hlt := len_lt h s
  have hc := cond_of hl.2.1 hc1
  simp only [end4, SBool.eval, Sym.eval, cmp_eq, add_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hc
  change BitVec.ofNat 64 4 + g 34 ≠ BitVec.ofNat 64 0 at hc
  obtain ⟨-, -, -, -, -, -, ⟨-, -, kk, hk4, hkmod, hkle, p34, -, -⟩⟩ := hA.p
  have hk8 : 8 ≤ kk := by
    rcases (by omega : kk = 4 ∨ 8 ≤ kk) with rfl | h8
    · exact absurd (by rw [p34]; decide) hc
    · exact h8
  have e34 : gOf (sigmaOf (c1026 s) (c1026 s) lf.S) env 34 = 0 - BitVec.ofNat 64 (kk - 4) := by
    rw [hv 34 (.bin .add .W64 (.lit 4) (.var 34)) (by simp [w1026vs0])]
    simp only [Sym.eval, add_eq]
    show BitVec.ofNat 64 4 + g 34 = _
    rw [p34, four_add_neg (by omega) (by omega)]
  refine ⟨?_, by rw [e34, p34, neg_neg_toNat (by omega), neg_neg_toNat (by omega)]; omega⟩
  have e1420 : gOf (sigmaOf (c1026 s) (c1026 s) lf.S) env 1420 = BitVec.ofNat 64 160 + g 1420 := by
    rw [hv 1420 (.bin .add .W64 (.lit 160) (.var 1420)) (by simp [w1026vs0])]; simp only [Sym.eval, add_eq]; rfl
  have e1410 : gOf (sigmaOf (c1026 s) (c1026 s) lf.S) env 1410 = g 1420 + BitVec.ofNat 64 40 := by
    rw [hv 1410 (.bin .sub .W64 (.bin .add .W64 (.lit 160) (.var 1420)) (.lit 120)) (by simp [w1026vs0])]
    simp only [Sym.eval, add_eq, sub_eq]
    exact lit_add_sub _ (by decide)
  have e32 : gOf (sigmaOf (c1026 s) (c1026 s) lf.S) env 32 = g 32 := hv 32 (.var 32) (by simp [w1026vs0])
  have e1420' : gOf (sigmaOf (c1026 s) (c1026 s) lf.S) env 1420 =
      gOf (sigmaOf (c1026 s) (c1026 s) lf.S) env 1410 + BitVec.ofNat 64 120 := by
    rw [e1420, e1410, add_lit_add, BitVec.add_comm]
  refine edge_in7 h hS hA rfl rfl rfl (by decide) rfl (by show ∀ r ∈ [2, 3, 4, 5, 6, 7], r ∈ roF ++ [7]; decide) rfl
      hok hmiss hl hs fun σ L _ _ hq => ?_
  obtain ⟨⟨hSQ, q31, q32, q35, q37, q1013⟩, q33, k', -, -, hkle', q34', q1410, q1420⟩ := hq
  obtain rfl : kk = k' := by
    have e := neg_neg_toNat (k := k') (by omega)
    rw [← q34', p34, neg_neg_toNat (by omega)] at e
    exact e
  obtain ⟨hp, -⟩ := side915 h hs hA hSQ.1
  obtain ⟨hm1, hm2, hm3, hm4⟩ := m4_facts (n := len a s) (by omega)
  have h1410 : gOf (sigmaOf (c1026 s) (c1026 s) lf.S) env 1410 =
      g 32 + BitVec.ofNat 64 (24 + 40 * (len a s - m4 (len a s) - (kk - 4))) := by
    rw [e1410, q1420, q1410, add_lit_add, add_lit_add]
    congr 2
    omega
  refine ⟨⟨24 + 40 * (len a s - m4 (len a s) - (kk - 4)), by omega, by rw [h1410, q32, hp]⟩,
    alias1420 rfl rfl _ e1420', ?_⟩
  refine ⟨⟨hSQ.keep hk hlow, by rw [hv 31 (.var 31) (by simp [w1026vs0])]; exact q31,
      by rw [e32, hk _ hkm.1]; exact q32,
    by rw [hv 35 (.var 35) (by simp [w1026vs0])]; exact q35,
        by rw [hv 37 (.var 37) (by simp [w1026vs0]), hk _ hkm.2.2.2.1]; exact q37,
    by rw [hv 1013 (.var 1013) (by simp [w1026vs0]), hk _ hkm.2.2.1]; exact q1013⟩,
    by rw [hv 33 (.var 33) (by simp [w1026vs0])]; exact q33, kk - 4, by omega, by omega, by omega, e34,
    by rw [h1410, e32], e1420'⟩

/-- **The 4-wide loop to the scalar loop**: the `m4 n` blocks left. -/
theorem e1026_1052 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1026 s)
      (BaseE rt S σ0 m0 a [7] (c1026 s) (Q1026 a V s)) g st (rtRel σ0.own))
    {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk (c1026 s) (.edge (c1052 s) 7 σo wo) lf = true) (hmiss : missesR [7] lf = true)
    (hg : hasG (c1026 s) (c1052 s) [] w1026vs1 lf = true) {st' : MachineState}
    (hl : lf.Holds ((c1026 s).envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1052 s) (BaseE rt S σ0 m0 a [7] (c1052 s) (Q1052 a V s))
      (gOf (sigmaOf (c1026 s) (c1052 s) lf.S) ((c1026 s).envAt k g st.data)) st' (rtRel σ0.own) := by
  set env := (c1026 s).envAt k g st.data
  have hv : ∀ j v, (j, v) ∈ w1026vs1 → gOf (sigmaOf (c1026 s) (c1052 s) lf.S) env j = v.eval env :=
    fun j v hj => gS hg env hj
  have hk : ∀ j ∈ keepS, gOf (sigmaOf (c1026 s) (c1052 s) lf.S) env j = g j := gS_keep hg env
  have hlow : ∀ j < 31, gOf (sigmaOf (c1026 s) (c1052 s) lf.S) env j = g j :=
    fun j hj => gOf_low (leafOk_edge_low hok).2 _ hj
  have hkm := keepS_mem hs
  refine edge_in7 h hS hA rfl rfl rfl (by decide) rfl (by show ∀ r ∈ [2, 3, 4, 5, 6, 7], r ∈ roF ++ [7]; decide) rfl
      hok hmiss hl hs fun σ L _ _ hq => ?_
  obtain ⟨⟨hSQ, q31, q32, q35, q37, q1013⟩, q33, kk, hk4, -, hkle, -, -, -⟩ := hq
  obtain ⟨hp, -⟩ := side915 h hs hA hSQ.1
  obtain ⟨hm1, -, hm3, -⟩ := m4_facts (n := len a s) (by omega)
  have e33 : (gOf (sigmaOf (c1026 s) (c1052 s) lf.S) env 33).toNat = m4 (len a s) := by
    rw [hv 33 (.bin .sub .W64 (.var 31) (.var 33)) (by simp [w1026vs1])]
    show (g 31 - g 33).toNat = _
    rw [sub_toNat _ _ (by omega)]
    omega
  have e1410 : gOf (sigmaOf (c1026 s) (c1052 s) lf.S) env 1410 =
      g 32 + BitVec.ofNat 64 (24 + 40 * (len a s - m4 (len a s))) := by
    rw [hv 1410 (.bin .add .W64 (.lit 24) (at40 (.var 32) (.var 33))) (by simp [w1026vs1])]
    simp only [Sym.eval, add_eq]
    rw [at40_eval, BitVec.add_comm, add_lit_add]
    show g 32 + BitVec.ofNat 64 (40 * (g 33).toNat + 24) = _
    congr 2
    omega
  have e32 : gOf (sigmaOf (c1026 s) (c1052 s) lf.S) env 32 = g 32 := hv 32 (.var 32) (by simp [w1026vs1])
  refine ⟨⟨24 + 40 * (len a s - m4 (len a s)), by omega, by rw [e1410, q32, hp]⟩, fun _ hq => absurd (show _ ∈ ([] :
      List (Sym × Nat × Int)) from hq) List.not_mem_nil, ?_⟩
  refine ⟨⟨hSQ.keep hk hlow, by rw [hv 31 (.var 31) (by simp [w1026vs1])]; exact q31,
      by rw [e32, hk _ hkm.1]; exact q32,
    by rw [hv 35 (.var 35) (by simp [w1026vs1])]; exact q35,
        by rw [hv 37 (.var 37) (by simp [w1026vs1]), hk _ hkm.2.2.2.1]; exact q37,
    by rw [hv 1013 (.var 1013) (by simp [w1026vs1]), hk _ hkm.2.2.1]; exact q1013⟩, by rw [e33]; omega,
        by rw [e33]; omega, ?_⟩
  rw [e1410, e32, e33]

/-! ## The scalar loop (1052) -/

/-- **The scalar loop's back edge**: a block fewer left. -/
theorem e1052_1052 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1052 s)
      (BaseE rt S σ0 m0 a [7] (c1052 s) (Q1052 a V s)) g st (rtRel σ0.own))
    {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk (c1052 s) (.edge (c1052 s) 7 σo wo) lf = true) (hmiss : missesR [7] lf = true)
    (hc1 : condIn end1 true lf = true) (hg : hasG (c1052 s) (c1052 s) [] w1052vs0 lf = true) {st' : MachineState}
    (hl : lf.Holds ((c1052 s).envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1052 s) (BaseE rt S σ0 m0 a [7] (c1052 s) (Q1052 a V s))
      (gOf (sigmaOf (c1052 s) (c1052 s) lf.S) ((c1052 s).envAt k g st.data)) st' (rtRel σ0.own) ∧
      (gOf (sigmaOf (c1052 s) (c1052 s) lf.S) ((c1052 s).envAt k g st.data) 33).toNat < (g 33).toNat := by
  set env := (c1052 s).envAt k g st.data
  have hv : ∀ j v, (j, v) ∈ w1052vs0 → gOf (sigmaOf (c1052 s) (c1052 s) lf.S) env j = v.eval env :=
    fun j v hj => gS hg env hj
  have hk : ∀ j ∈ keepS, gOf (sigmaOf (c1052 s) (c1052 s) lf.S) env j = g j := gS_keep hg env
  have hlow : ∀ j < 31, gOf (sigmaOf (c1052 s) (c1052 s) lf.S) env j = g j :=
    fun j hj => gOf_low (leafOk_edge_low hok).2 _ hj
  have hkm := keepS_mem hs
  have hc := cond_of hl.2.1 hc1
  simp only [end1, SBool.eval, Sym.eval, cmp_eq, sub_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hc
  change g 33 - BitVec.ofNat 64 1 ≠ BitVec.ofNat 64 0 at hc
  obtain ⟨-, -, -, -, -, -, ⟨-, p1, p2, -⟩⟩ := hA.p
  have h2 : 2 ≤ (g 33).toNat := by
    rcases (by omega : (g 33).toNat = 1 ∨ 2 ≤ (g 33).toNat) with h1 | h2
    · exact absurd (by rw [show g 33 = BitVec.ofNat 64 1 from BitVec.eq_of_toNat_eq h1]; decide) hc
    · exact h2
  have e33 : (gOf (sigmaOf (c1052 s) (c1052 s) lf.S) env 33).toNat = (g 33).toNat - 1 := by
    rw [hv 33 (.bin .sub .W64 (.var 33) (.lit 1)) (by simp [w1052vs0])]
    change (g 33 - BitVec.ofNat 64 1).toNat = _
    exact sub_toNat _ _ (by rw [BitVec.toNat_ofNat]; omega)
  refine ⟨?_, by omega⟩
  have e1410 : gOf (sigmaOf (c1052 s) (c1052 s) lf.S) env 1410 = g 1410 + BitVec.ofNat 64 40 := by
    rw [hv 1410 (.ptr 7 40) (by simp [w1052vs0])]
    show env.base 7 + BitVec.ofInt 64 40 = _
    rw [base7 rfl, BitVec.ofInt_ofNat]
  have e32 : gOf (sigmaOf (c1052 s) (c1052 s) lf.S) env 32 = g 32 := hv 32 (.var 32) (by simp [w1052vs0])
  refine edge_in7 h hS hA rfl rfl rfl (by decide) rfl (by show ∀ r ∈ [2, 3, 4, 5, 6, 7], r ∈ roF ++ [7]; decide) rfl
      hok hmiss hl hs fun σ L _ _ hq => ?_
  obtain ⟨⟨hSQ, q31, q32, q35, q37, q1013⟩, -, hle, q1410⟩ := hq
  obtain ⟨hp, -⟩ := side915 h hs hA hSQ.1
  have h1410 : gOf (sigmaOf (c1052 s) (c1052 s) lf.S) env 1410 =
      g 32 + BitVec.ofNat 64 (24 + 40 * (len a s - ((g 33).toNat - 1))) := by
    rw [e1410, q1410, add_lit_add]
    congr 2
    omega
  refine ⟨⟨24 + 40 * (len a s - ((g 33).toNat - 1)), by omega, by rw [h1410, q32, hp]⟩, fun _ hq => absurd
      (show _ ∈ ([] : List (Sym × Nat × Int)) from hq) List.not_mem_nil, ?_⟩
  refine ⟨⟨hSQ.keep hk hlow, by rw [hv 31 (.var 31) (by simp [w1052vs0])]; exact q31,
      by rw [e32, hk _ hkm.1]; exact q32,
    by rw [hv 35 (.var 35) (by simp [w1052vs0])]; exact q35,
        by rw [hv 37 (.var 37) (by simp [w1052vs0]), hk _ hkm.2.2.2.1]; exact q37,
    by rw [hv 1013 (.var 1013) (by simp [w1052vs0]), hk _ hkm.2.2.1]; exact q1013⟩, by rw [e33]; omega,
        by rw [e33]; omega, ?_⟩
  rw [h1410, e32, e33]

/-- **The scalar loop to the blocks' loop** at block 0: region 7 layout `s`'s first offset (a block of `L`), region
8 the side's first block (an entry region). -/
theorem e1052_1065 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat} (hs : s < 3)
    (hV : V.lbs = lbsUp a s 0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1052 s)
      (BaseE rt S σ0 m0 a [7] (c1052 s) (Q1052 a V s)) g st (rtRel σ0.own))
    {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk (c1052 s) (.edge (c1065 s) 7 σo wo) lf = true) (hmiss : missesR [7] lf = true)
    (hg : hasG (c1052 s) (c1065 s) [] (w1052vs1 s) lf = true) {st' : MachineState}
    (hl : lf.Holds ((c1052 s).envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1065 s) (BaseE rt S σ0 m0 a [8] (c1065 s) (Q1065 a V s))
      (gOf (sigmaOf (c1052 s) (c1065 s) lf.S) ((c1052 s).envAt k g st.data)) st' (rtRel σ0.own) := by
  set env := (c1052 s).envAt k g st.data
  set g' := gOf (sigmaOf (c1052 s) (c1065 s) lf.S) env with hg'
  have hv : ∀ j v, (j, v) ∈ w1052vs1 s → g' j = v.eval env := fun j v hj => gS hg env hj
  have hk : ∀ j ∈ keepS, g' j = g j := gS_keep hg env
  have hlow : ∀ j < 31, g' j = g j := fun j hj => gOf_low (leafOk_edge_low hok).2 _ hj
  have hkm := keepS_mem hs
  have hrs : (c1065 s).rs = rsF ++ [(1411, 8), (1412, 40)] := rfl
  have e31 : g' 31 = BitVec.ofNat 64 0 := hv 31 (.lit 0) (by simp [w1052vs1])
  have e1411 : g' 1411 = g (1163 + 4 * s) := by
    rw [hv 1411 (.bin .add .W64 (.var (1163 + 4 * s)) (.bin .mul .W64 (.lit 0) (.lit 8))) (by simp [w1052vs1])]
    simp only [Sym.eval, add_eq, mul_eq]
    show g (1163 + 4 * s) + BitVec.ofNat 64 0 * BitVec.ofNat 64 8 = _
    rw [BitVec.zero_mul, BitVec.add_zero]
  have e1412 : g' 1412 = g 32 := hv 1412 (.var 32) (by simp [w1052vs1])
  have hreg7 : ((c1065 s).regions g')[7]? = some (g (1163 + 4 * s), 8) := by
    rw [Cut.regions_get, hrs, rsF_eq, ← e1411]; rfl
  have hreg8 : ((c1065 s).regions g')[8]? = some (g 32, 40) := by
    rw [Cut.regions_get, hrs, rsF_eq, ← e1412]; rfl
  have hlen : ∀ {r b m}, ((c1065 s).regions g')[r]? = some (b, m) → r < 9 := fun {r b m} hb => by
    rw [Cut.regions_get] at hb
    exact Classical.byContradiction fun hc => by
      rw [List.getElem?_eq_none (by rw [hrs, rsF_eq]; simp; omega)] at hb
      cases hb
  have h0B : ((c1065 s).envAt k g' st'.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72) := by
    show ((c1065 s).regions _)[0]? = _
    rw [Cut.regions_get, hrs, rsF_eq]
    simp only [List.cons_append, List.getElem?_cons_zero, Option.map_some, hlow 17 (by decide), base17 hA]
  have hro : ∀ r ∈ [2, 3, 4, 5, 6], r ∈ (c1065 s).ro := by show ∀ r ∈ [2, 3, 4, 5, 6], r ∈ roF ++ [7, 8]; decide
  refine edge_stepE (XB := [8]) h hS hA rfl rfl hrs (by rw [hrs, rsF_eq]; rfl)
    (by rw [hrs, rsF_eq]; rfl) rfl hok hmiss hl
    fun σ L hs' _ hq => ?_
  obtain ⟨⟨hSQ, q31, q32, q35, q37, q1013⟩, q1, q2, -⟩ := hq
  obtain ⟨hp, -⟩ := side915 h hs hA hSQ.1
  have hne : sideBs a s ≠ [] := List.ne_nil_of_length_pos (show 0 < len a s by omega)
  have hTL := (hSQ.1.1.2 s hs hne).1
  obtain ⟨hnw, hin⟩ := side_range h hs (o := 0) (n := 40) (by decide) (by omega)
  have hb8 : g 32 = sideP m0 s + BitVec.ofNat 64 0 := by rw [q32, hp, BitVec.add_zero]
  rw [← hb8] at hnw hin
  refine ⟨fun r b n h7 hb => ?_, fun r hr => ?_, fun r r2 b n b2 n2 h7 hne hx hb hb2 hro2 => ?_, fun q hq => ?_,
    fun q hq => alignL_ok h hS h0B q (List.mem_append_right _ hq), ?_⟩
  · obtain rfl | rfl : r = 7 ∨ r = 8 := by have := hlen hb; omega
    · rw [hreg7, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inr ⟨by decide, _, hTL, le_refl _,
        by show (g (1163 + 4 * s)).toNat + 8 ≤ (g (1163 + 4 * s)).toNat + 8 * len a s; omega⟩
    · rw [hreg8, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inl ⟨List.mem_singleton_self _, fun i hi => by
        obtain ⟨h1, h2, h3⟩ := input_byte h (hin i hi)
        exact ⟨h1, h2, h3⟩⟩
  · rw [List.mem_singleton] at hr
    subst hr
    refine ⟨by decide, by show 8 ∉ [7]; decide, fun b n hb => ?_⟩
    rw [hreg8, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨fun i hi => hs'.2.1.getRt (input_byte h (hin i hi)).2.1 (input_byte h (hin i hi)).1, hnw,
      fun i hi => input_not_out h (hin i hi)⟩
  · have hr := hlen hb
    have hr2 := hlen hb2
    have hro78 : 7 ∈ (c1065 s).ro ∧ 8 ∈ (c1065 s).ro := by show 7 ∈ roF ++ [7, 8] ∧ 8 ∈ roF ++ [7, 8]; decide
    rcases hx with hx | ⟨h72, hx2⟩
    · rw [List.mem_singleton] at hx
      subst hx
      rw [hreg8, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have hro2' : r2 ∉ (c1065 s).ro := hro2.resolve_left fun hc => hc hro78.2
      have h27 : r2 < 7 := by
        rcases (by omega : r2 < 7 ∨ r2 = 7) with h | rfl
        · exact h
        · exact absurd hro78.1 hro2'
      exact in_low h hS hA rfl rfl hrs hlow hro (by decide) hnw hin h27 hb2 hro2'
    · rw [List.mem_singleton] at hx2
      obtain rfl : r2 = 7 := by omega
      obtain rfl : r = 8 := by omega
      exact absurd hro78 (by rintro ⟨h7', h8'⟩; rcases hro2 with h | h <;> contradiction)
  · simp only [c1065, List.mem_cons, List.not_mem_nil, or_false] at hq
    have hb7 : ((c1065 s).envAt k g' st'.data).base 7 = g (1163 + 4 * s) :=
      Env.base_eq (show ((c1065 s).regions g')[7]? = _ from hreg7)
    rcases hq with rfl | rfl
    · rw [eval_mkAdd64, eval_mkBin, hb7, BitVec.ofInt_ofNat, BitVec.add_zero, mul_eq]
      show g' (1163 + 4 * s) + g' 31 * BitVec.ofNat 64 8 = _
      rw [e31, BitVec.zero_mul, BitVec.add_zero, hk _ hkm.2.2.2.2.1]
    · rw [eval_mkAdd64, eval_mkBin, hb7, BitVec.ofInt_ofNat, BitVec.add_zero, mul_eq]
      show g' 31 * BitVec.ofNat 64 8 + g' (1163 + 4 * s) = _
      rw [e31, BitVec.zero_mul, BitVec.zero_add, hk _ hkm.2.2.2.2.1]
  · rw [← hg']
    have e0 : (g' 31).toNat = 0 := by rw [e31]; rfl
    refine ⟨hSQ.keep hk hlow, by rw [hv 32 (.var 35) (by simp [w1052vs1])]; exact q35,
      by rw [hv 34 (.var 37) (by simp [w1052vs1]), hk _ hkm.2.2.2.1]; exact q37,
      by rw [hv 1013 (.var 1013) (by simp [w1052vs1]), hk _ hkm.2.2.1]; exact q1013, by rw [e0]; omega, ?_, ?_, ?_,
      by rw [e0]; exact hV⟩
    · rw [e1412, e0, Nat.mul_zero, BitVec.add_zero, hk _ hkm.1]; exact q32
    · rw [e1411, e0, Nat.mul_zero, BitVec.add_zero, hk _ hkm.2.2.2.2.1]
    · rw [hv 1029 (at40 (.var 32) (.var 31)) (by simp [w1052vs1]), at40_eval, hk _ hkm.1]
      show g 32 + BitVec.ofNat 64 (40 * (g 31).toNat) = _
      rw [q32, q31]

/-! ## The walks -/

/-- After side `s`'s head with no blocks: the next side's head, or after the last the levels' cut. -/
def nxt : Nat → Cut2
  | 0 => c915 1
  | 1 => c915 2
  | _ => c1195

omit [Host] in
theorem walk915 : ∀ s < 3, ∃ l1 l2 l3 l4, run code jumpTargets cutsC (c915 s).i (c915 s).S = some [l1, l2, l3, l4] ∧
    walkB (c915 s) [.edge (nxt s) 7, .edge (c955 s) 7, .edge (c1026 s) 7, .edge (c1052 s) 7] [l1, l2, l3, l4] = true ∧
    leavesOk (w915chk s (nxt s)) [l1, l2, l3, l4] = true
  | 0, _ => by
    have h1 := w915_0_ok; have h2 := w915_chk0; rw [w915_0] at h1 h2; exact ⟨_, _, _, _, w915_0, h1, h2⟩
  | 1, _ => by
    have h1 := w915_1_ok; have h2 := w915_chk1; rw [w915_1] at h1 h2; exact ⟨_, _, _, _, w915_1, h1, h2⟩
  | 2, _ => by
    have h1 := w915_2_ok; have h2 := w915_chk2; rw [w915_2] at h1 h2; exact ⟨_, _, _, _, w915_2, h1, h2⟩
  | _ + 3, h => absurd h (by omega)

omit [Host] in
theorem walk955 : ∀ s < 3, ∃ l1 l2 l3, run code jumpTargets cutsC (c955 s).i (c955 s).S = some [l1, l2, l3] ∧
    walkB (c955 s) [.edge (c955 s) 7, .edge (c1052 s) 7, .edge (c1026 s) 7] [l1, l2, l3] = true ∧
    leavesOk (w955chk s) [l1, l2, l3] = true
  | 0, _ => by
    have h1 := w955_0_ok; have h2 := w955_chk0; rw [w955_0] at h1 h2; exact ⟨_, _, _, w955_0, h1, h2⟩
  | 1, _ => by
    have h1 := w955_1_ok; have h2 := w955_chk1; rw [w955_1] at h1 h2; exact ⟨_, _, _, w955_1, h1, h2⟩
  | 2, _ => by
    have h1 := w955_2_ok; have h2 := w955_chk2; rw [w955_2] at h1 h2; exact ⟨_, _, _, w955_2, h1, h2⟩
  | _ + 3, h => absurd h (by omega)

omit [Host] in
theorem walk1026 : ∀ s < 3, ∃ l1 l2, run code jumpTargets cutsC (c1026 s).i (c1026 s).S = some [l1, l2] ∧
    walkB (c1026 s) [.edge (c1026 s) 7, .edge (c1052 s) 7] [l1, l2] = true ∧
    leavesOk (w1026chk s) [l1, l2] = true
  | 0, _ => by
    have h1 := w1026_0_ok; have h2 := w1026_chk0; rw [w1026_0] at h1 h2; exact ⟨_, _, w1026_0, h1, h2⟩
  | 1, _ => by
    have h1 := w1026_1_ok; have h2 := w1026_chk1; rw [w1026_1] at h1 h2; exact ⟨_, _, w1026_1, h1, h2⟩
  | 2, _ => by
    have h1 := w1026_2_ok; have h2 := w1026_chk2; rw [w1026_2] at h1 h2; exact ⟨_, _, w1026_2, h1, h2⟩
  | _ + 3, h => absurd h (by omega)

omit [Host] in
theorem walk1052 : ∀ s < 3, ∃ l1 l2, run code jumpTargets cutsC (c1052 s).i (c1052 s).S = some [l1, l2] ∧
    walkB (c1052 s) [.edge (c1052 s) 7, .edge (c1065 s) 7] [l1, l2] = true ∧
    leavesOk (w1052chk s) [l1, l2] = true
  | 0, _ => by
    have h1 := w1052_0_ok; have h2 := w1052_chk0; rw [w1052_0] at h1 h2; exact ⟨_, _, w1052_0, h1, h2⟩
  | 1, _ => by
    have h1 := w1052_1_ok; have h2 := w1052_chk1; rw [w1052_1] at h1 h2; exact ⟨_, _, w1052_1, h1, h2⟩
  | 2, _ => by
    have h1 := w1052_2_ok; have h2 := w1052_chk2; rw [w1052_2] at h1 h2; exact ⟨_, _, w1052_2, h1, h2⟩
  | _ + 3, h => absurd h (by omega)

/-! ## The steps -/

/-- **Side `s`'s head**: the no-blocks leaf (`R`), or one of the three sizes' loops. -/
theorem step_c915 (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat}
    (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c915 s)
      (BaseE rt S σ0 m0 a [] (c915 s) (WQ a V (Q915 a V s))) g st (rtRel σ0.own)) {R : MachineState → Prop}
    (hnext : ∀ {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)},
      leafOk (c915 s) (.edge (nxt s) 7 σo wo) lf = true → condIn (isZ (.var (cntG s))) true lf = true →
      hasG (c915 s) (nxt s) [] w915vs0 lf = true → frameOnly lf = true → ∀ st',
      lf.Holds ((c915 s).envAt k g st.data) k st' → R st') :
    Eventually (step1 Host.exe) (fun st' => R st' ∨
      (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c955 s)
        (BaseE rt S σ0 m0 a [7] (c955 s) (WQB a V s (Q955 a V s))) g' st' (rtRel σ0.own)) ∨
      (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1026 s)
        (BaseE rt S σ0 m0 a [7] (c1026 s) (WQB a V s (Q1026 a V s))) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1052 s)
        (BaseE rt S σ0 m0 a [7] (c1052 s) (WQB a V s (Q1052 a V s))) g' st' (rtRel σ0.own)) st := by
  obtain ⟨l1, l2, l3, l4, hrun, hw, hc⟩ := walk915 s hs
  simp only [walkB, leavesOk, w915chk, List.length_cons, List.length_nil, beq_self_eq_true, Bool.true_and,
    List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hw hc
  obtain ⟨h1, h2, h3, h4⟩ := hw
  obtain ⟨⟨⟨c1, g1⟩, f1⟩, ⟨⟨⟨c2, -⟩, g2⟩, f2⟩, ⟨⟨⟨⟨-, c3⟩, -⟩, g3⟩, f3⟩, ⟨⟨⟨-, c4⟩, g4⟩, f4⟩⟩ := hc
  have h0 : ∀ lf : Leaf, (limOf lf.S).all (fun q => !([] : List Nat).contains q.1) = true :=
    fun _ => List.all_eq_true.mpr fun _ _ => rfl
  exact At2.walk hp hA hrun ⟨ret_edge h1 _ _, ret_edge h2 _ _, ret_edge h3 _ _, ret_edge h4 _ _, trivial⟩
    ⟨fun st' hl => .done _ (.inl (hnext h1 c1 g1 f1 st' hl)),
     fun st' hl => .done _ (.inr (.inl ⟨_, At2.wqb (At2.wqF h hS hA (fun hA0 => e915_955 h hS hs hA0 h2 c2 g2 hl) sq_wts
       h2 (h0 _) hl f2 (wv_keep g2 (fun j hj => List.mem_append_right _ (keepSV_mem _ (keepA_sub _ hj)))))
       (beta_in g2 (by simp [w915vs1]) (by simp [w915vs1]) (by simp [w915vs1])
         ((At2.unwq hA).2.1 s hs).2)⟩)),
     fun st' hl => .done _ (.inr (.inr (.inl ⟨_, At2.wqb (At2.wqF h hS hA (fun hA0 => e915_1026 h hS hs hA0 h3 c3 g3
       hl) sq_wts
       h3 (h0 _) hl f3 (wv_keep g3 (fun j hj => List.mem_append_right _ (keepSV_mem _ (keepA_sub _ hj)))))
       (beta_in g3 (by simp [w915vs2]) (by simp [w915vs2]) (by simp [w915vs2])
         ((At2.unwq hA).2.1 s hs).2)⟩))),
     fun st' hl => .done _ (.inr (.inr (.inr ⟨_, At2.wqb (At2.wqF h hS hA (fun hA0 => e915_1052 h hS hs hA0 h4 c4 g4
       hl) sq_wts
       h4 (h0 _) hl f4 (wv_keep g4 (fun j hj => List.mem_append_right _ (keepSV_mem _ (keepA_sub _ hj)))))
       (beta_in g4 (by simp [w915vs3]) (by simp [w915vs3]) (by simp [w915vs3])
         ((At2.unwq hA).2.1 s hs).2)⟩))),
     trivial⟩

/-- **The 16-wide loop, one step**: again with fewer blocks left, or out to the scalar or the 4-wide loop. -/
theorem step_c955 (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat}
    (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c955 s)
      (BaseE rt S σ0 m0 a [7] (c955 s) (WQB a V s (Q955 a V s))) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c955 s)
        (BaseE rt S σ0 m0 a [7] (c955 s) (WQB a V s (Q955 a V s))) g' st' (rtRel σ0.own) ∧
          (g' 35).toNat < (g 35).toNat) ∨
      (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1052 s)
        (BaseE rt S σ0 m0 a [7] (c1052 s) (WQB a V s (Q1052 a V s))) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1026 s)
        (BaseE rt S σ0 m0 a [7] (c1026 s) (WQB a V s (Q1026 a V s))) g' st' (rtRel σ0.own)) st := by
  obtain ⟨l1, l2, l3, hrun, hw, hc⟩ := walk955 s hs
  simp only [walkB, leavesOk, w955chk, List.length_cons, List.length_nil, beq_self_eq_true, Bool.true_and,
    List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hw hc
  obtain ⟨h1, h2, h3⟩ := hw
  obtain ⟨⟨⟨⟨m1, c1⟩, g1⟩, f1⟩, ⟨⟨⟨⟨m2, -⟩, -⟩, g2⟩, f2⟩, ⟨⟨⟨⟨m3, -⟩, c3⟩, g3⟩, f3⟩⟩ := hc
  obtain ⟨hAw, hβ⟩ := At2.unwqb hA
  have hA0 := (At2.unwq hAw).1
  exact At2.walk hp hA hrun ⟨ret_edge h1 _ _, ret_edge h2 _ _, ret_edge h3 _ _, trivial⟩
    ⟨fun st' hl => .done _ (.inl ⟨_, At2.wqb (At2.wqF h hS hAw (fun hA0 => (e955_955 h hS hs hA0 h1 m1 c1 g1 hl).1)
      (fun _ _ _ _ hq => hq.1.1.wts) h1
       m1 hl f1 (wv_keep g1 fun j hj => List.mem_append_right _ (keepSV_mem _ (keepA_sub _ hj)))) (beta_keep g1
           (by simp [w955vs0]) (by simp [w955vs0]) (by simp [w955vs0]) hβ),
       (e955_955 h hS hs hA0 h1 m1 c1 g1 hl).2⟩),
     fun st' hl => .done _ (.inr (.inl ⟨_, At2.wqb (At2.wqF h hS hAw (fun hA0 => e955_1052 h hS hs hA0 h2 m2 g2 hl)
       (fun _ _ _ _ hq => hq.1.1.wts) h2
       m2 hl f2 (wv_keep g2 fun j hj => List.mem_append_right _ (keepSV_mem _ (keepA_sub _ hj)))) (beta_keep g2
           (by simp [w955vs1]) (by simp [w955vs1]) (by simp [w955vs1]) hβ)⟩)),
     fun st' hl => .done _ (.inr (.inr ⟨_, At2.wqb (At2.wqF h hS hAw (fun hA0 => e955_1026 h hS hs hA0 h3 m3 c3 g3 hl)
       (fun _ _ _ _ hq => hq.1.1.wts)
       h3 m3 hl f3 (wv_keep g3 fun j hj => List.mem_append_right _ (keepSV_mem _ (keepA_sub _ hj)))) (beta_keep g3
           (by simp [w955vs2]) (by simp [w955vs2]) (by simp [w955vs2]) hβ)⟩)), trivial⟩

/-- **The 4-wide loop, one step**: again with fewer blocks left, or out to the scalar loop. -/
theorem step_c1026 (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat}
    (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1026 s)
      (BaseE rt S σ0 m0 a [7] (c1026 s) (WQB a V s (Q1026 a V s))) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1026 s)
        (BaseE rt S σ0 m0 a [7] (c1026 s) (WQB a V s (Q1026 a V s))) g' st' (rtRel σ0.own) ∧ (0 - g' 34).toNat <
          (0 - g 34).toNat) ∨
      ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1052 s)
        (BaseE rt S σ0 m0 a [7] (c1052 s) (WQB a V s (Q1052 a V s))) g' st' (rtRel σ0.own)) st := by
  obtain ⟨l1, l2, hrun, hw, hc⟩ := walk1026 s hs
  simp only [walkB, leavesOk, w1026chk, List.length_cons, List.length_nil, beq_self_eq_true, Bool.true_and,
    List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hw hc
  obtain ⟨h1, h2⟩ := hw
  obtain ⟨⟨⟨⟨m1, c1⟩, g1⟩, f1⟩, ⟨⟨⟨m2, -⟩, g2⟩, f2⟩⟩ := hc
  obtain ⟨hAw, hβ⟩ := At2.unwqb hA
  have hA0 := (At2.unwq hAw).1
  exact At2.walk hp hA hrun ⟨ret_edge h1 _ _, ret_edge h2 _ _, trivial⟩
    ⟨fun st' hl => .done _ (.inl ⟨_, At2.wqb (At2.wqF h hS hAw (fun hA0 => (e1026_1026 h hS hs hA0 h1 m1 c1 g1 hl).1)
      (fun _ _ _ _ hq => hq.1.1.wts)
       h1 m1 hl f1 (wv_keep g1 fun j hj => List.mem_append_right _ (keepSV_mem _ (keepA_sub _ hj)))) (beta_keep g1
           (by simp [w1026vs0]) (by simp [w1026vs0]) (by simp [w1026vs0]) hβ),
       (e1026_1026 h hS hs hA0 h1 m1 c1 g1 hl).2⟩),
     fun st' hl => .done _ (.inr ⟨_, At2.wqb (At2.wqF h hS hAw (fun hA0 => e1026_1052 h hS hs hA0 h2 m2 g2 hl)
       (fun _ _ _ _ hq => hq.1.1.wts) h2
       m2 hl f2 (wv_keep g2 fun j hj => List.mem_append_right _ (keepSV_mem _ (keepA_sub _ hj)))) (beta_keep g2
           (by simp [w1026vs1]) (by simp [w1026vs1]) (by simp [w1026vs1]) hβ)⟩), trivial⟩

/-- **The scalar loop, one step**: again with a block fewer left, or out to the blocks' loop. -/
theorem step_c1052 (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat}
    (hs : s < 3) (hV : V.lbs = lbsUp a s 0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1052 s)
      (BaseE rt S σ0 m0 a [7] (c1052 s) (WQB a V s (Q1052 a V s))) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1052 s)
        (BaseE rt S σ0 m0 a [7] (c1052 s) (WQB a V s (Q1052 a V s))) g' st' (rtRel σ0.own) ∧
          (g' 33).toNat < (g 33).toNat) ∨
      ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1065 s)
        (BaseE rt S σ0 m0 a [8] (c1065 s) (WQB a V s (Q1065 a V s))) g' st' (rtRel σ0.own)) st := by
  obtain ⟨l1, l2, hrun, hw, hc⟩ := walk1052 s hs
  simp only [walkB, leavesOk, w1052chk, List.length_cons, List.length_nil, beq_self_eq_true, Bool.true_and,
    List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hw hc
  obtain ⟨h1, h2⟩ := hw
  obtain ⟨⟨⟨⟨m1, c1⟩, g1⟩, f1⟩, ⟨⟨⟨m2, -⟩, g2⟩, f2⟩⟩ := hc
  obtain ⟨hAw, hβ⟩ := At2.unwqb hA
  have hA0 := (At2.unwq hAw).1
  exact At2.walk hp hA hrun ⟨ret_edge h1 _ _, ret_edge h2 _ _, trivial⟩
    ⟨fun st' hl => .done _ (.inl ⟨_, At2.wqb (At2.wqF h hS hAw (fun hA0 => (e1052_1052 h hS hs hA0 h1 m1 c1 g1 hl).1)
      (fun _ _ _ _ hq => hq.1.1.wts)
       h1 m1 hl f1 (wv_keep g1 fun j hj => List.mem_append_right _ (keepSV_mem _ (keepA_sub _ hj)))) (beta_keep g1
           (by simp [w1052vs0]) (by simp [w1052vs0]) (by simp [w1052vs0]) hβ),
       (e1052_1052 h hS hs hA0 h1 m1 c1 g1 hl).2⟩),
     fun st' hl => .done _ (.inr ⟨_, At2.wqb (At2.wqF h hS hAw (fun hA0 => e1052_1065 h hS hs hV hA0 h2 m2 g2 hl)
       (fun _ _ _ _ hq => hq.1.1.wts) h2
       m2 hl f2 (wv_keep g2 fun j hj => List.mem_append_right _ (keepSV_mem _ (keepA_sub _ hj)))) (beta_keep g2
           (by simp [w1052vs1]) (by simp [w1052vs1]) (by simp [w1052vs1]) hβ)⟩), trivial⟩

/-! ## The loops -/

/-- **The 16-wide loop**: from its head, out to the scalar or the 4-wide loop. -/
theorem loop955 (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat}
    (hs : s < 3) : ∀ j g st, (g 35).toNat = j →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c955 s) (BaseE rt S σ0 m0 a [7] (c955 s) (WQB a V s (Q955 a V s))) g st
          (rtRel σ0.own) →
      Eventually (step1 Host.exe) (fun st' =>
        (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1052 s)
          (BaseE rt S σ0 m0 a [7] (c1052 s) (WQB a V s (Q1052 a V s))) g' st' (rtRel σ0.own)) ∨
        ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1026 s)
          (BaseE rt S σ0 m0 a [7] (c1026 s) (WQB a V s (Q1026 a V s))) g' st' (rtRel σ0.own)) st := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro g st hj hA
    refine Eventually.bind (step_c955 hp h hS hs hA) fun st1 h1 => ?_
    rcases h1 with ⟨g1, hA1, hlt⟩ | h1
    · exact ih _ (hj ▸ hlt) g1 st1 rfl hA1
    · exact .done _ h1

/-- **The 4-wide loop**: from its head, out to the scalar loop. -/
theorem loop1026 (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat}
    (hs : s < 3) : ∀ j g st, (0 - g 34).toNat = j →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1026 s) (BaseE rt S σ0 m0 a [7] (c1026 s) (WQB a V s (Q1026 a V s))) g
          st (rtRel σ0.own) →
      Eventually (step1 Host.exe) (fun st' =>
        ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1052 s)
          (BaseE rt S σ0 m0 a [7] (c1052 s) (WQB a V s (Q1052 a V s))) g' st' (rtRel σ0.own)) st := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro g st hj hA
    refine Eventually.bind (step_c1026 hp h hS hs hA) fun st1 h1 => ?_
    rcases h1 with ⟨g1, hA1, hlt⟩ | h1
    · exact ih _ (hj ▸ hlt) g1 st1 rfl hA1
    · exact .done _ h1

/-- **The scalar loop**: from its head, out to the blocks' loop at block 0. -/
theorem loop1052 (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat}
    (hs : s < 3) (hV : V.lbs = lbsUp a s 0) : ∀ j g st, (g 33).toNat = j →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1052 s) (BaseE rt S σ0 m0 a [7] (c1052 s) (WQB a V s (Q1052 a V s))) g
          st (rtRel σ0.own) →
      Eventually (step1 Host.exe) (fun st' =>
        ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1065 s)
          (BaseE rt S σ0 m0 a [8] (c1065 s) (WQB a V s (Q1065 a V s))) g' st' (rtRel σ0.own)) st := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro g st hj hA
    refine Eventually.bind (step_c1052 hp h hS hs hV hA) fun st1 h1 => ?_
    rcases h1 with ⟨g1, hA1, hlt⟩ | h1
    · exact ih _ (hj ▸ hlt) g1 st1 rfl hA1
    · exact .done _ h1

/-- **A side's sizes**: from its head, its blocks' loop at block 0, or the no-blocks leaf's `R`. -/
theorem sizes_run (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat}
    (hs : s < 3) (hV : V.lbs = lbsUp a s 0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c915 s)
      (BaseE rt S σ0 m0 a [] (c915 s) (WQ a V (Q915 a V s))) g st (rtRel σ0.own)) {R : MachineState → Prop}
    (hnext : ∀ {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)},
      leafOk (c915 s) (.edge (nxt s) 7 σo wo) lf = true → condIn (isZ (.var (cntG s))) true lf = true →
      hasG (c915 s) (nxt s) [] w915vs0 lf = true → frameOnly lf = true → ∀ st',
      lf.Holds ((c915 s).envAt k g st.data) k st' → R st') :
    Eventually (step1 Host.exe) (fun st' => R st' ∨
      ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1065 s)
        (BaseE rt S σ0 m0 a [8] (c1065 s) (WQB a V s (Q1065 a V s))) g' st' (rtRel σ0.own)) st := by
  have l1052 : ∀ {g1 st1}, At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1052 s)
      (BaseE rt S σ0 m0 a [7] (c1052 s) (WQB a V s (Q1052 a V s))) g1 st1 (rtRel σ0.own) → Eventually (step1 Host.exe)
        (fun st' => R st' ∨
      ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1065 s)
        (BaseE rt S σ0 m0 a [8] (c1065 s) (WQB a V s (Q1065 a V s))) g' st' (rtRel σ0.own)) st1 := fun hA1 =>
    (loop1052 hp h hS hs hV _ _ _ rfl hA1).mono fun _ h => .inr h
  have l1026 : ∀ {g1 st1}, At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1026 s)
      (BaseE rt S σ0 m0 a [7] (c1026 s) (WQB a V s (Q1026 a V s))) g1 st1 (rtRel σ0.own) → Eventually (step1 Host.exe)
        (fun st' => R st' ∨
      ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1065 s)
        (BaseE rt S σ0 m0 a [8] (c1065 s) (WQB a V s (Q1065 a V s))) g' st' (rtRel σ0.own)) st1 := fun hA1 =>
    (loop1026 hp h hS hs _ _ _ rfl hA1).bind fun _ ⟨_, h2⟩ => l1052 h2
  refine (step_c915 hp h hS hs hA hnext).bind fun st1 h1 => ?_
  rcases h1 with h1 | ⟨g1, hA1⟩ | ⟨g1, hA1⟩ | ⟨g1, hA1⟩
  · exact .done _ (.inl h1)
  · exact (loop955 hp h hS hs _ _ _ rfl hA1).bind fun _ h2 =>
      h2.elim (fun ⟨_, h3⟩ => l1052 h3) fun ⟨_, h3⟩ => l1026 h3
  · exact l1026 hA1
  · exact l1052 hA1

end

end

end ProverAsm.Bus.X64.Balance.Steps
