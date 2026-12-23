module

public import ProverAsm.Bus.X64.Balance.ShapeVec

/-!
# `leaf::prove_balance`: `check_bus_shape`'s edges into its loops

From `cL 2` the layouts' shapes pass (`ShapeQ`, else the panics at 1288 and 1305), then `c93` with the push blocks
(`E93`: `40 n` in R9, ghost 78), `c107` with none and the pull blocks (`E107`), or `c432` with no blocks. `c93`
folds the push side's block 0 and enters its loops at block 1 (`into_V`, `into_F`, `into_S`), or, one block, goes
to the pull side (`c271`) or the check (`c429`); `c107` folds the pull side's block 0 and goes to `c271` or `c429`;
`c271` enters the pull side's loops at its block `j0`. `check_bus_shape` runs from `cL 2` to `c432`.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64
open ProverX64V3Clmul.Bus ProverX64V3Clmul.Bus.LeafProveBalance
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

/-! ## The tests -/

section
variable [Kraken.Labels] {env : Env}

/-- The layouts' shapes from the tests that pass at 84 to 88. -/
theorem shapeQ_of (h1 : (SBool.not (.cmp .eq .W64 (.var 45) (.var 49))).eval env = false)
    (h2 : (SBool.and (.not (.cmp .ult .W64 (.var 53) (.var 45))) (.not (.cmp .eq .W64 (.var 53) (.var 45)))).eval env =
      false) : ShapeQ env.vars := by
  simp only [SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, Sym.eval, beq_iff_eq,
    Bool.and_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false] at h1 h2
  refine ⟨h1.symm, ?_⟩
  rcases h2 with h2 | h2
  · simp only [BitVec.ult, decide_eq_true_eq] at h2; omega
  · rw [h2]

/-- `x & x = 0`, a side's count zero. -/
theorem zero_cond {j : Nat} {b : Bool} (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).eval env = b) :
    (env.vars j = 0#64) = (b = true) := by
  simp only [SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, Sym.eval, BinOp.apply, ext,
    BitVec.and_self] at h
  subst h
  simp

/-- `x = c`. -/
theorem lit_cond {j c : Nat} {b : Bool} (h : (SBool.cmp .eq .W64 (.var j) (.lit c)).eval env = b) :
    (env.vars j = BitVec.ofNat 64 c) = (b = true) := by
  simp only [SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, Sym.eval] at h
  subst h
  simp

/-- `¬(x < c)` of a word `v`. -/
theorem nult_cond {x : Sym} {v c : Nat} {b : Bool} (h : (SBool.not (.cmp .ult .W64 x (.lit c))).eval env = b)
    (hx : x.eval env = BitVec.ofNat 64 v) (hv : v < 2 ^ 64) (hc : c < 2 ^ 64) : (c ≤ v) = (b = true) := by
  simp only [SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, Sym.eval, hx, BitVec.ult,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hc] at h
  subst h
  simp

/-- The pull side's second block the end, `R15 + 40 = end`. -/
theorem end40_cond {b : Bool} (h : (SBool.not (.cmp .eq .W64 (addS (.var 2) (.lit 40)) endS)).eval env = b) :
    (env.vars 2 + BitVec.ofNat 64 40 = env.vars 2 + (env.vars 8 + env.vars 8 * BitVec.ofNat 64 4) * BitVec.ofNat 64 8) =
      (b = false) := by
  simp only [SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, endS_eval] at h
  subst h
  simp only [addS, Sym.eval, add_apply, Bool.not_eq_false', beq_iff_eq]

end

/-! ## The cuts' shapes -/

theorem c93_facts : c93.rs = rsL ++ [(4, 40)] ∧ c93.aliases = aliL ++ [(.var 4, 9, 0)] ∧ c93.labels = labsF ∧
    c93.dirty = dirtyF ∧ c93.bounds = [alignFact 8 16] ∧ c93.ro = roF ++ [7, 8, 9] ∧ c93.born = [] ∧
    jOf c93.i = [] ∧ flOf c93.i = false ∧ tabOf c93.i = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide⟩

theorem c107_facts : c107.rs = rsL ++ [(2, 40)] ∧ c107.aliases = aliL ++ [(.var 2, 9, 0)] ∧ c107.labels = labsF ∧
    c107.dirty = dirtyF ∧ c107.bounds = [alignFact 8 16] ∧ c107.ro = roF ++ [7, 8, 9] ∧ c107.born = [] ∧
    jOf c107.i = [] ∧ flOf c107.i = false ∧ tabOf c107.i = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide⟩

theorem c271_facts : c271.rs = rsL ++ [] ∧ c271.aliases = aliL ++ [] ∧ c271.labels = labsF ∧
    c271.dirty = dirtyF ∧ c271.bounds = [alignFact 8 16] ∧ c271.ro = roF ++ [7, 8, 9] ∧ c271.born = [] ∧
    jOf c271.i = [138] ∧ flOf c271.i = false ∧ tabOf c271.i = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide⟩

/-! ## The facts -/

/-- **The push blocks** (`c93`): at least one, R9 (ghost 78) `40 n`. -/
def E93 (a : BalanceArgs) (g : Nat → BitVec 64) : Prop :=
  0 < (sideBs a 0).length ∧ g 78 = BitVec.ofNat 64 (40 * (sideBs a 0).length)

/-- **No push blocks, the pull blocks** (`c107`): at least one. -/
def E107 (a : BalanceArgs) (_ : Nat → BitVec 64) : Prop := (sideBs a 0).length = 0 ∧ 0 < (sideBs a 1).length

/-- Nothing so far is wide. -/
theorem wide_nil {a : BalanceArgs} {J : List Nat} {g : Nat → BitVec 64} : Wide a J 0 0 g :=
  fun _ _ h => by omega

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {n : Nat}

/-- **The push side's ghosts** at any cut: R12 its blocks (ghost 4), RDX their count (3). -/
theorem push_ghosts (h : BalancePre rt S σ0 T pool wp cell sc a m0) {A : Cut2}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H A P g st) :
    g 4 = sideP m0 0 ∧ g 3 = BitVec.ofNat 64 (sideBs a 0).length := by
  have hin := pre_inputs h (d := m0.dmem) fun _ _ => rfl
  obtain ⟨-, h0, -⟩ := hin
  refine ⟨hA.fixed.regs .rsi, ?_⟩
  rw [show (3 : Nat) = Reg64.rdx.idx from rfl, hA.fixed.regs .rdx]
  show NativeRustcX64.reg m0 .rdx = _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, show (sideBs a 0).length = (sidesOf a.L).1.length from rfl, ← h0,
    Nat.mod_eq_of_lt (BitVec.isLt _)]

/-- The pull side's count from its end. -/
theorem pull_len (h : BalancePre rt S σ0 T pool wp cell sc a m0) {A : Cut2}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H A P g st) {j : Nat}
    (hj : 40 * j < 2 ^ 64)
    (he : g 2 + BitVec.ofNat 64 (40 * j) = g 2 + (g 8 + g 8 * BitVec.ofNat 64 4) * BitVec.ofNat 64 8) :
    (sideBs a 1).length = j := by
  obtain ⟨g2, gend, -⟩ := pull_end h hA
  rw [gend, g2] at he
  have := congrArg (· - sideP m0 1) he
  simp only [BitVec.add_comm (sideP m0 1), BitVec.add_sub_cancel] at this
  have := ofNat_inj hj (len40 h (show 1 < 2 by decide)) this
  omega

/-! ## Into a side's loops -/

omit [Host] in
/-- `rN m k + m ≤ k`, more than `m` blocks. -/
theorem rN16_add {k : Nat} (hk : 16 < k) : rN 16 k + 16 ≤ k ∧ (k - rN 16 k) % 16 = 0 := by
  have := rN_mod (m := 16) (k := k); have := rN_le (m := 16) (k := k) (by decide)
  have := rN_pos (m := 16) (k := k) (by decide); omega

omit [Host] in
theorem rN4_add {k : Nat} (hk : 4 < k) : rN 4 k + 4 ≤ k ∧ (k - rN 4 k) % 4 = 0 := by
  have := rN_mod (m := 4) (k := k); have := rN_le (m := 4) (k := k) (by decide)
  have := rN_pos (m := 4) (k := k) (by decide); omega

omit [Host] in
/-- The loops' start kept across an edge. -/
theorem start_kept [Kraken.Labels] {l s : Nat} {env : Env} {σ : List (Nat × Sym)} (hst : Start m0 l s env.vars)
    (hk : l = 1 → sv σ 139 = .var 139) : Start m0 l s (gOf σ env) := by
  rcases hst with ⟨h0, h1⟩ | ⟨h1, h139⟩
  · exact .inl ⟨h0, h1⟩
  · refine .inr ⟨h1, ?_⟩
    show (sv σ 139).eval env = _
    rw [hk h1]
    exact h139

omit [Host] in
/-- A ghost an edge leaf gives, as `sv`. -/
theorem edgeSh_sv {A B : Cut2} {p : Nat} {gs : List (Nat × Sym)} {os : List Nat} {lf : Leaf}
    (hok : edgeSh A B p gs os lf = true) {j : Nat} {v : Sym} (hq : (j, v) ∈ gs) : sv (sigmaOf A B lf.S) j = v := by
  unfold edgeSh at hok
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hok
  exact hok.1.1.1.2 _ hq

omit [Host] in
/-- `oS l` past the loops' start: block `s`'s count. -/
theorem st0_eval [Kraken.Labels] {env : Env} {l s : Nat} (hst : Start m0 l s env.vars)
    (h4 : env.vars 4 = sideP m0 0) :
    BitVec.ofNat 64 (oS l) + (stS l).eval env = sideP m0 l + BitVec.ofNat 64 (40 * s + 16) := by
  have := st_eval hst h4 0
  rwa [show (40 * 0 : Nat) = 0 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
    Nat.add_zero] at this

/-- **Into the sixteen lanes' loop** of side `l`, `k ≥ 17` blocks from block `s`. -/
theorem into_V (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {l : Nat} (hl : l < 2) {A : Cut2}
    {EA : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A (PSh rt σ0 m0 a n EA) g st)
    {wA : List (Nat × Nat)} {alA : List (Sym × Nat × Int)} (hrs : A.rs = rsL ++ wA) (hal : A.aliases = aliL ++ alA)
    (hlab : A.labels = labsF) (hd : A.dirty = dirtyF) (hflA : flOf A.i = false)
    {lf : Leaf} {gs : List (Nat × Sym)} {os : List Nat} (hok : edgeSh A (cV l) 9 gs os lf = true)
    (hg : ∀ q ∈ gsV l, q ∈ gs) (hk : l = 1 → (139, Sym.var 139) ∈ gs) (hl' : lf.Holds (A.envAt k g st.data) k st')
    {s : Nat} (hst : Start m0 l s g) (hk17 : 17 ≤ (sideBs a l).length - s)
    (hks : (kS l).eval (A.envAt k g st.data) = BitVec.ofNat 64 ((sideBs a l).length - s))
    (hW : Wide a (List.range' 140 16) (doneP a l s).1 (doneP a l s).2 (gOf (sigmaOf A (cV l) lf.S) (A.envAt k g st.data))) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cV l) (PSh rt σ0 m0 a n (EV m0 a l))
      (gOf (sigmaOf A (cV l) lf.S) (A.envAt k g st.data)) st' := by
  set env := A.envAt k g st.data
  set g' := gOf (sigmaOf A (cV l) lf.S) env
  set N := (sideBs a l).length
  obtain ⟨hrsB, halB, -, -, hbB, hroB, hbornB, -, hfB, htB⟩ := cV_facts hl
  have hN := fits h hl
  have gv : ∀ j v, (j, v) ∈ gs → g' j = v.eval env := fun j v hq => edgeSh_g hok hq env
  have hm : ∀ q ∈ gsV l, q ∈ gs := hg
  have hr := rN16_add (k := N - s) (by omega)
  have hrs16 : (remKS 16 (kS l)).eval env = BitVec.ofNat 64 (rN 16 (N - s)) :=
    remKS_eval (j := 4) hks (by decide)
  have e133 : g' 133 = sideP m0 l + BitVec.ofNat 64 (40 * s + 16) := by
    rw [gv 133 _ (hm _ List.mem_cons_self)]
    simp only [subS, addS, Sym.eval, add_apply, sub_apply]
    rw [add_lit_sub, BitVec.add_comm, st0_eval hst (hA.fixed.regs .rsi)]
  have e134 : g' 134 = BitVec.ofNat 64 (N - s) := by
    rw [gv 134 (kS l) (hm _ (List.mem_cons_of_mem _ List.mem_cons_self)), hks]
  have e135 : g' 135 = BitVec.ofNat 64 (rN 16 (N - s)) := by
    rw [gv 135 (remKS 16 (kS l)) (hm _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), hrs16]
  have e136 : g' 136 = BitVec.ofNat 64 (N - s - rN 16 (N - s)) := by
    rw [gv 136 (subS (kS l) (remKS 16 (kS l))) (hm _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))]
    simp only [subS, Sym.eval, sub_apply]
    rw [hks, hrs16, ofNat_sub (by omega)]
  have e137 : g' 137 = BitVec.ofNat 64 (N - s) := by
    rw [gv 137 (kS l) (hm _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self))))), hks]
  have hfl : Flips g' :=
    flips_step (edgeSh_max hok) hfB (fun h => by rw [hflA] at h; cases h) (lcpi_words h hS hA hrs hal hlab hd).1
  have hst' : Start m0 l s g' := start_kept hst fun h1 => edgeSh_sv hok (hk h1)
  refine sh_edge h hS hA (fun _ => lab_ghosts hA.m hrs hal rfl) hok hl' (by decide) htB hrsB halB hbB hroB hbornB
    (.inr ⟨133, 608, l, _, rfl, by decide, hl, e133, by omega, fun q hq => .inl ?_⟩)
    ⟨s, s, hst', le_refl _, hr.1, hr.2, e137, e135, e136, e134, e133, hfl, hW⟩
  simp only [List.mem_singleton] at hq
  subst hq
  exact ⟨rfl, rfl, by decide, rfl⟩

/-- **Into the four lanes' loop** of side `l`, `k ≥ 5` blocks from block `s`. -/
theorem into_F (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {l : Nat} (hl : l < 2) {A : Cut2}
    {EA : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A (PSh rt σ0 m0 a n EA) g st)
    {wA : List (Nat × Nat)} {alA : List (Sym × Nat × Int)} (hrs : A.rs = rsL ++ wA) (hal : A.aliases = aliL ++ alA)
    (hlab : A.labels = labsF) (hd : A.dirty = dirtyF) (hflA : flOf A.i = false)
    {lf : Leaf} {gs : List (Nat × Sym)} {os : List Nat} (hok : edgeSh A (cF l) 9 gs os lf = true)
    (hg : ∀ q ∈ gsF l, q ∈ gs) (hk : l = 1 → (139, Sym.var 139) ∈ gs) (hl' : lf.Holds (A.envAt k g st.data) k st')
    {s : Nat} (hst : Start m0 l s g) (hk5 : 5 ≤ (sideBs a l).length - s)
    (hks : (kS l).eval (A.envAt k g st.data) = BitVec.ofNat 64 ((sideBs a l).length - s))
    (hW : Wide a (List.range' 140 4) (doneP a l s).1 (doneP a l s).2 (gOf (sigmaOf A (cF l) lf.S) (A.envAt k g st.data))) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cF l) (PSh rt σ0 m0 a n (EF m0 a l))
      (gOf (sigmaOf A (cF l) lf.S) (A.envAt k g st.data)) st' := by
  set env := A.envAt k g st.data
  set g' := gOf (sigmaOf A (cF l) lf.S) env
  set N := (sideBs a l).length
  obtain ⟨hrsB, halB, -, -, hbB, hroB, hbornB, -, hfB, htB⟩ := cF_facts hl
  have hN := fits h hl
  have gv : ∀ j v, (j, v) ∈ gs → g' j = v.eval env := fun j v hq => edgeSh_g hok hq env
  have hm : ∀ q ∈ gsF l, q ∈ gs := hg
  have hr := rN4_add (k := N - s) (by omega)
  have hrs4 : (remKS 4 (kS l)).eval env = BitVec.ofNat 64 (rN 4 (N - s)) :=
    remKS_eval (j := 2) hks (by decide)
  have e133 : g' 133 = sideP m0 l + BitVec.ofNat 64 (40 * s + 16) := by
    rw [gv 133 _ (hm _ List.mem_cons_self)]
    simp only [subS, addS, Sym.eval, add_apply, sub_apply]
    rw [lit_add_sub, st0_eval hst (hA.fixed.regs .rsi)]
  have e134 : g' 134 + BitVec.ofNat 64 (N - s - rN 4 (N - s)) = 0#64 := by
    rw [gv 134 (subS (remKS 4 (kS l)) (kS l)) (hm _ (List.mem_cons_of_mem _ List.mem_cons_self))]
    simp only [subS, Sym.eval, sub_apply]
    rw [hks, hrs4]
    refine sub_add_zero ?_
    rw [← BitVec.ofNat_add]
    congr 1
    omega
  have e136 : g' 136 = BitVec.ofNat 64 (N - s - rN 4 (N - s)) := by
    rw [gv 136 (subS (kS l) (remKS 4 (kS l))) (hm _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))]
    simp only [subS, Sym.eval, sub_apply]
    rw [hks, hrs4, ofNat_sub (by omega)]
  have e137 : g' 137 = BitVec.ofNat 64 (N - s) := by
    rw [gv 137 (kS l) (hm _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))), hks]
  have hfl : Flips g' :=
    flips_step (edgeSh_max hok) hfB (fun h => by rw [hflA] at h; cases h) (lcpi_words h hS hA hrs hal hlab hd).1
  have hst' : Start m0 l s g' := start_kept hst fun h1 => edgeSh_sv hok (hk h1)
  refine sh_edge h hS hA (fun _ => lab_ghosts hA.m hrs hal rfl) hok hl' (by decide) htB hrsB halB hbB hroB hbornB
    (.inr ⟨133, 128, l, _, rfl, by decide, hl, e133, by omega, fun q hq => .inl ?_⟩)
    ⟨s, s, hst', le_refl _, hr.1, hr.2, e137, e136, e134, e133, hfl, hW⟩
  simp only [List.mem_singleton] at hq
  subst hq
  exact ⟨rfl, rfl, by decide, rfl⟩

/-- **Into the scalar loop** of side `l`, `k ≥ 1` blocks from block `s`. -/
theorem into_S (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {l : Nat} (hl : l < 2) {A : Cut2}
    {EA : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A (PSh rt σ0 m0 a n EA) g st)
    {wA : List (Nat × Nat)} {alA : List (Sym × Nat × Int)} (hrs : A.rs = rsL ++ wA) (hal : A.aliases = aliL ++ alA)
    {lf : Leaf} {gs : List (Nat × Sym)} {os : List Nat} (hok : edgeSh A (cS1 l) 9 gs os lf = true)
    (hg : ∀ q ∈ gsS l, q ∈ gs) (hl' : lf.Holds (A.envAt k g st.data) k st')
    {s : Nat} (hst : Start m0 l s g) (hk1 : 1 ≤ (sideBs a l).length - s)
    (hks : (kS l).eval (A.envAt k g st.data) = BitVec.ofNat 64 ((sideBs a l).length - s))
    (hW : Wide a [138] (doneP a l s).1 (doneP a l s).2 (gOf (sigmaOf A (cS1 l) lf.S) (A.envAt k g st.data))) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cS1 l) (PSh rt σ0 m0 a n (ES m0 a l))
      (gOf (sigmaOf A (cS1 l) lf.S) (A.envAt k g st.data)) st' := by
  set env := A.envAt k g st.data
  set g' := gOf (sigmaOf A (cS1 l) lf.S) env
  obtain ⟨hrsB, halB, -, -, hbB, hroB, hbornB⟩ := cS1_facts hl
  obtain ⟨-, -, htB⟩ := cS1_i hl
  have hN := fits h hl
  have gv : ∀ j v, (j, v) ∈ gs → g' j = v.eval env := fun j v hq => edgeSh_g hok hq env
  have e133 : g' 133 = sideP m0 l + BitVec.ofNat 64 (40 * s + 16) := by
    rw [gv 133 _ (hg _ List.mem_cons_self)]
    simp only [addS, Sym.eval, add_apply]
    rw [st0_eval hst (hA.fixed.regs .rsi)]
  have e134 : g' 134 = BitVec.ofNat 64 ((sideBs a l).length - s) := by
    rw [gv 134 (kS l) (hg _ (List.mem_cons_of_mem _ List.mem_cons_self)), hks]
  exact sh_edge h hS hA (fun _ => lab_ghosts hA.m hrs hal rfl) hok hl' (by decide) htB hrsB halB hbB hroB hbornB
    (.inr ⟨133, 8, l, _, rfl, by decide, hl, e133, by omega, fun q hq => by cases hq⟩)
    ⟨s, by omega, e133, (congrArg BitVec.toNat e134).trans (toNat_lt64 (hN _ (by omega))), hW⟩

end

end

end ProverAsm.Bus.X64.Balance
