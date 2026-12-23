module

public import ProverAsm.Bus.X64.Balance.Build.Sizes

/-!
# `prove_balance`'s blocks' loop (1065 to 1195): the store and the loop's edges

For each block `b` of side `s` the code builds its terms (1094 to 1123), then pushes its `LeafBlock` onto the
blocks' `Vec`: `grow_one` when full (1138, 1156), the 88 bytes stored at `buf + 88 len` (1159). It then goes on to
block `b + 1` (`c1065 s`), or after the side's last block to the next side's head (`c915 (s + 1)`), or after the
last side's to the levels' cut (`c1195`).

- `Q1159`: at the store, `SQ` with room in the `Vec` (its length below its capacity), the block's facts;
- `edge_blk`: an edge to a cut whose regions 7 and 8 are the block's offset in layout `s`'s offsets (a block of `L`)
  and the block (an entry region), as `c1065` and `c1138` have them;
- `e1159_1065`, `e1159_915`, `e1159_1195`: the store's leaves; `step_c1159`.
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Bus.X64.LayoutOf.DyingNext (cmp_eq cmp_ult add_eq sub_eq mul_eq)
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

@[expose] public section

/-- **The block's facts** with its index in ghost `b`: below the side's count, its address (`32(%rsp)`, 1004),
the weights' count in ghost `w`, the weights (1013), `r9max` (1020), past the side's blocks (1029). -/
def BF (a : BalanceArgs) (s b w : Nat) (g : Nat → BitVec 64) : Prop :=
  (g b).toNat < len a s ∧ g 1004 = g (ptrG s) + BitVec.ofNat 64 (40 * (g b).toNat) ∧ g w = g (1240 + 8 * s) ∧
    g 1013 = g (1239 + 8 * s) ∧ g 1020 = BitVec.ofNat 64 r9max ∧ g 1029 = g (ptrG s) + BitVec.ofNat 64 (40 * len a s)

/-- **At the store** (1159): `SQ`, the `Vec`'s length below its capacity, the block's facts (RBP, ghost 32, the
block; R12, 33, the weights' count). -/
def Q1159 (a : BalanceArgs) (s : Nat) : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop :=
  fun _ L g _ => SQ a L g ∧ (g 1002).toNat < (g 1081).toNat ∧ BF a s 32 33 g

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-! ## Ghosts -/

omit [Host] in
theorem keepS2V_mem : ∀ j ∈ keepA ++ [1001, 1081, 1082], (j, Sym.var j) ∈ keepS2V :=
  fun _ hj => List.mem_map_of_mem hj

omit [Host] in
theorem keepS2_mem {s : Nat} (hs : s < 3) :
    ptrG s ∈ keepA ++ [1001, 1081, 1082] ∧ 1239 + 8 * s ∈ keepA ++ [1001, 1081, 1082] ∧
      1240 + 8 * s ∈ keepA ++ [1001, 1081, 1082] ∧ 1163 + 4 * s ∈ keepA ++ [1001, 1081, 1082] ∧
      1001 ∈ keepA ++ [1001, 1081, 1082] ∧ 1081 ∈ keepA ++ [1001, 1081, 1082] ∧ 1082 ∈ keepA ++ [1001, 1081, 1082] := by
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl <;> decide

omit [Host] in
theorem keepA_mem {s : Nat} (hs : s < 3) :
    ptrG s ∈ keepA ∧ 1239 + 8 * s ∈ keepA ∧ 1163 + 4 * s ∈ keepA ∧ 1240 + 8 * s ∈ keepA := by
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl <;> decide

omit [Host] in
/-- **`SQ` with one more block in the `Vec`**: the length on by one, below the capacity before. -/
theorem SQ.inc {L : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64} (h : SQ a L g)
    (hlt : (g 1002).toNat < (g 1081).toNat) (hk : ∀ j ∈ keepA ++ [1001, 1081, 1082], g' j = g j)
    (hlo : ∀ j < 31, g' j = g j) (h1 : (g' 1002).toNat = (g 1002).toNat + 1) : SQ a L g' := by
  obtain ⟨hPA, ⟨-, h2, h3⟩, h4⟩ := h
  have hkA : ∀ j ∈ keepA, g' j = g j := fun j hj => hk j (List.mem_append_left _ hj)
  have e : ∀ j ∈ [1001, 1081, 1082], g' j = g j := fun j hj => hk j (List.mem_append_right _ hj)
  refine ⟨hPA.keep (fun x hx => hx) hkA hlo, ?_, ?_⟩
  · unfold VecI
    rw [e 1081 (by simp), e 1082 (by simp), h1]
    exact ⟨hlt, h2, h3.imp_right fun ⟨L1, L2, hL, hP⟩ => ⟨L1, L2, hL, hP.keep (fun x hx => hx) hkA hlo⟩⟩
  · rw [e 1001 (by simp), e 1082 (by simp)]
    exact h4

omit [Host] in
/-- `len + 1` below the capacity's `2^63 / 88`. -/
theorem len1_toNat {g : Nat → BitVec 64} (hlt : (g 1002).toNat < (g 1081).toNat) (hc : 88 * (g 1081).toNat < 2 ^ 63) :
    (g 1002 + BitVec.ofNat 64 1).toNat = (g 1002).toNat + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit [Host] in
theorem toNat_add_lt' (x : BitVec 64) {n : Nat} (h : x.toNat + n < 2 ^ 64) :
    (x + BitVec.ofNat 64 n).toNat = x.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-! ## An edge to a block's cut -/

/-- **An edge to a cut whose regions 7 and 8 are the block's offset in layout `s`'s offsets and the block** (its
regions `rsF` then those two, both read-only, 7 born, the block an entry region; bounds `alignL`): given, after the
leaf, a block `b` of side `s`, layout `s`'s offsets in `L`, the two regions' ghosts, `B`'s aliases and `Q'`. -/
theorem edge_blk (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {A B : Cut2} {XA : List Nat}
    {Q Q' : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A (BaseE rt S σ0 m0 a XA A Q) g st)
    {extA : List (Nat × Nat)} (hrsA : A.rs = rsF ++ extA) (hlabA : A.labels = labsF)
    (hrs : B.rs = rsF ++ [(1411, 8), (1412, 40)]) (hro : B.ro = roF ++ [7, 8]) (hborn : B.born = [7])
    (hbd : B.bounds = alignL) {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk A (.edge B 7 σo wo) lf = true) (hmiss : missesR XA lf = true) {st' : MachineState}
    (hl : lf.Holds (A.envAt k g st.data) k st') {s : Nat} (hs : s < 3)
    (hB : ∀ σ L, StateB rt σ0 m0 a σ L st'.data → RegOk σ0 S m0 A (entryB ++ XA) g L → Q σ L g st.data →
      ∃ b o, b < len a s ∧ (o, 8 * len a s) ∈ L ∧
        gOf (sigmaOf A B lf.S) (A.envAt k g st.data) 1411 = o + BitVec.ofNat 64 (8 * b) ∧
        gOf (sigmaOf A B lf.S) (A.envAt k g st.data) 1412 = sideP m0 s + BitVec.ofNat 64 (40 * b) ∧
        (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st'.data) =
          (B.envAt k (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
        Q' σ L (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st'.data) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) B (BaseE rt S σ0 m0 a [8] B Q')
      (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st' := by
  set g' := gOf (sigmaOf A B lf.S) (A.envAt k g st.data) with hg'
  have hlow : ∀ j < 31, g' j = g j := fun j hj => gOf_low (leafOk_edge_low hok).2 _ hj
  have hreg7 : (B.regions g')[7]? = some (g' 1411, 8) := by rw [Cut.regions_get, hrs, rsF_eq]; rfl
  have hreg8 : (B.regions g')[8]? = some (g' 1412, 40) := by rw [Cut.regions_get, hrs, rsF_eq]; rfl
  have hlen : ∀ {r b m}, (B.regions g')[r]? = some (b, m) → r < 9 := fun {r b m} hb => by
    rw [Cut.regions_get] at hb
    exact Classical.byContradiction fun hc => by
      rw [List.getElem?_eq_none (by rw [hrs, rsF_eq]; simp; omega)] at hb
      cases hb
  have h0B : (B.envAt k g' st'.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72) := by
    show (B.regions _)[0]? = _
    rw [Cut.regions_get, hrs, rsF_eq]
    simp only [List.cons_append, List.getElem?_cons_zero, Option.map_some, hlow 17 (by decide), base17 hA]
  have hlo5 : ∀ r ∈ [2, 3, 4, 5, 6], r ∈ B.ro := by rw [hro]; decide
  have hro78 : 7 ∈ B.ro ∧ 8 ∈ B.ro := by rw [hro]; decide
  refine edge_stepE (XB := [8]) h hS hA hrsA hlabA hrs (by rw [hrs, rsF_eq]; rfl)
    (by rw [hrs, rsF_eq, hborn]; rfl) (by rw [hbd]; rfl) hok hmiss hl fun σ L hs' _ hq => ?_
  obtain ⟨b, o, hb, ho, e1411, e1412, hal, hq'⟩ := hB σ L hs' ‹_› hq
  obtain ⟨hnw, hin⟩ := side_range h hs (o := 40 * b) (n := 40) (by decide) (by omega)
  rw [← e1412] at hnw hin
  have hon : NoWrap o (8 * len a s) := (hs'.2.2.1.2 _ ho).2.1.2.1
  unfold NoWrap at hon
  have e7 : (g' 1411).toNat = o.toNat + 8 * b := by rw [e1411]; exact toNat_add_lt' _ (by omega)
  refine ⟨fun r b' n h7 hb' => ?_, fun r hr => ?_, fun r r2 b' n b2 n2 h7 hne hx hb' hb2 hro2 => ?_,
    hal, fun q hq => alignL_ok h hS h0B q (List.mem_append_right _ hq), hq'⟩
  · obtain rfl | rfl : r = 7 ∨ r = 8 := by have := hlen hb'; omega
    · rw [hreg7, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact .inr ⟨by decide, (o, 8 * len a s), ho, show o.toNat ≤ _ by rw [e7]; omega,
        show _ ≤ o.toNat + 8 * len a s by rw [e7]; omega⟩
    · rw [hreg8, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact .inl ⟨List.mem_singleton_self _, fun i hi => by
        obtain ⟨h1, h2, h3⟩ := input_byte h (hin i hi)
        exact ⟨h1, h2, h3⟩⟩
  · rw [List.mem_singleton] at hr
    subst hr
    refine ⟨by decide, by rw [hborn]; decide, fun b' n hb' => ?_⟩
    rw [hreg8, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    exact ⟨fun i hi => hs'.2.1 _ (input_byte h (hin i hi)).1, hnw, fun i hi => input_not_out h (hin i hi)⟩
  · have hr2 := hlen hb2
    rcases hx with hx | ⟨h72, hx2⟩
    · rw [List.mem_singleton] at hx
      subst hx
      rw [hreg8, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      have hro2' : r2 ∉ B.ro := hro2.resolve_left fun hc => hc hro78.2
      have h27 : r2 < 7 := by
        rcases (by omega : r2 < 7 ∨ r2 = 7) with h | rfl
        · exact h
        · exact absurd hro78.1 hro2'
      exact in_low h hS hA hrsA hlabA hrs hlow hlo5 (by decide) hnw hin h27 hb2 hro2'
    · rw [List.mem_singleton] at hx2
      have hr := hlen hb'
      obtain rfl : r2 = 7 := by omega
      obtain rfl : r = 8 := by omega
      exact absurd hro78 (by rintro ⟨h7', h8'⟩; rcases hro2 with h | h <;> contradiction)

/-- **`c1065`'s aliases**: R11 and `8 b` past layout `s`'s offsets, region 7's base. -/
theorem al1065 {s : Nat} {g : Nat → BitVec 64} {d : MachineData}
    (h1411 : g 1411 = g (1163 + 4 * s) + g 31 * BitVec.ofNat 64 8) :
    ∀ q ∈ (c1065 s).aliases, q.1.eval ((c1065 s).envAt k g d) =
      ((c1065 s).envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have hb7 : ((c1065 s).envAt k g d).base 7 = g 1411 :=
    Env.base_eq (show ((c1065 s).regions g)[7]? = some (g 1411, 8) by rw [Cut.regions_get]; rfl)
  intro q hq
  simp only [c1065, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · rw [eval_mkAdd64, eval_mkBin, hb7, BitVec.ofInt_ofNat, BitVec.add_zero, mul_eq, h1411]; rfl
  · rw [eval_mkAdd64, eval_mkBin, hb7, BitVec.ofInt_ofNat, BitVec.add_zero, mul_eq, h1411, BitVec.add_comm]; rfl

omit [Host] in
theorem mul8_ofNat (x : BitVec 64) : x * BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  generalize x.toNat = n
  omega

/-! ## The store (1159) -/

/-- **The store to the next block's head**. -/
theorem e1159_1065 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (c1159 s)
      (BaseE rt S σ0 m0 a [] (c1159 s) (Q1159 a s)) g st)
    {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk (c1159 s) (.edge (c1065 s) 7 σo wo) lf = true) (hc1 : condIn end40 true lf = true)
    (hg : hasG (c1159 s) (c1065 s) [] (w1159vs0 s) lf = true) {st' : MachineState}
    (hl : lf.Holds ((c1159 s).envAt k g st.data) k st') :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (c1065 s) (BaseE rt S σ0 m0 a [8] (c1065 s) (Q1065 a s))
      (gOf (sigmaOf (c1159 s) (c1065 s) lf.S) ((c1159 s).envAt k g st.data)) st' := by
  set env := (c1159 s).envAt k g st.data
  set g' := gOf (sigmaOf (c1159 s) (c1065 s) lf.S) env with hg'
  have hv : ∀ j v, (j, v) ∈ w1159vs0 s → g' j = v.eval env := fun j v hj => gS hg env hj
  have hk : ∀ j ∈ keepA ++ [1001, 1081, 1082], g' j = g j := fun j hj =>
    hv j (.var j) (List.mem_append_right _ (keepS2V_mem j hj))
  have hlow : ∀ j < 31, g' j = g j := fun j hj => gOf_low (leafOk_edge_low hok).2 _ hj
  have hkm := keepS2_mem hs
  have hc := cond_of hl.2.1 hc1
  simp only [end40, SBool.eval, Sym.eval, cmp_eq, add_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hc
  change BitVec.ofNat 64 40 + g 1004 ≠ g 1029 at hc
  refine edge_blk h hS hA rfl rfl rfl rfl rfl rfl hok (List.all_eq_true.mpr fun _ _ => rfl) hl hs
    fun σ L _ _ hq => ?_
  rw [← hg']
  obtain ⟨hSQ, hlt, hb, h1004, h33, h1013, h1020, h1029⟩ := hq
  obtain ⟨hp, -⟩ := side915 h hs hA hSQ.1
  have hlen := len_lt h s
  have hb1 : (g 32).toNat + 1 < len a s := by
    rcases (by omega : (g 32).toNat + 1 < len a s ∨ (g 32).toNat + 1 = len a s) with h1 | h1
    · exact h1
    · refine absurd ?_ hc
      rw [h1004, h1029, ← h1, BitVec.add_comm, add_lit_add]
      congr 2
  have e31 : (g' 31).toNat = (g 32).toNat + 1 := by
    rw [hv 31 (.bin .add .W64 (.var 32) (.lit 1)) (by simp [w1159vs0])]
    show (g 32 + BitVec.ofNat 64 1).toNat = _
    exact toNat_add_lt' _ (by omega)
  have hne : sideBs a s ≠ [] := List.ne_nil_of_length_pos (show 0 < len a s by omega)
  have hTL := (hSQ.1.1.2 s hs hne).1
  have e1411 : g' 1411 = g' (1163 + 4 * s) + g' 31 * BitVec.ofNat 64 8 := by
    rw [hv 1411 (.bin .add .W64 (.var (1163 + 4 * s)) (.bin .mul .W64 (.bin .add .W64 (.var 32) (.lit 1)) (.lit 8)))
      (by simp [w1159vs0]), hk _ hkm.2.2.2.1, hv 31 (.bin .add .W64 (.var 32) (.lit 1)) (by simp [w1159vs0])]
    simp only [Sym.eval, add_eq, mul_eq]
    rfl
  have e1412 : g' 1412 = g' (ptrG s) + BitVec.ofNat 64 (40 * (g' 31).toNat) := by
    rw [hv 1412 (.bin .add .W64 (.lit 40) (.var 1004)) (by simp [w1159vs0]), hk _ hkm.1, e31]
    simp only [Sym.eval, add_eq]
    show BitVec.ofNat 64 40 + g 1004 = _
    rw [h1004, BitVec.add_comm, add_lit_add]
    congr 2
  have e1002 : (g' 1002).toNat = (g 1002).toNat + 1 := by
    rw [hv 1002 len1 (by simp [w1159vs0])]
    exact len1_toNat hlt hSQ.2.1.2.1
  refine ⟨(g' 31).toNat, g (1163 + 4 * s), by omega, hTL, by rw [e1411, hk _ hkm.2.2.2.1, mul8_ofNat],
    by rw [e1412, hk _ hkm.1, hp], al1065 e1411, ?_⟩
  refine ⟨hSQ.inc hlt hk hlow e1002, ?_, ?_, ?_, by omega, e1412, ?_, ?_⟩
  · rw [hv 32 (.var 1020) (by simp [w1159vs0])]; exact h1020
  · rw [hv 34 (.var 33) (by simp [w1159vs0]), hk _ hkm.2.2.1]; exact h33
  · rw [hv 1013 (.var 1013) (by simp [w1159vs0]), hk _ hkm.2.1]; exact h1013
  · rw [e1411, mul8_ofNat]
  · rw [hv 1029 (.var 1029) (by simp [w1159vs0]), hk _ hkm.1]; exact h1029

/-- **The store past a side's last block to the next side's head.** -/
theorem e1159_915 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (c1159 s)
      (BaseE rt S σ0 m0 a [] (c1159 s) (Q1159 a s)) g st)
    {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk (c1159 s) (.edge (c915 (s + 1)) 7 σo wo) lf = true)
    (hg : hasG (c1159 s) (c915 (s + 1)) [] w1159vs1 lf = true) {st' : MachineState}
    (hl : lf.Holds ((c1159 s).envAt k g st.data) k st') :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (c915 (s + 1))
      (BaseE rt S σ0 m0 a [] (c915 (s + 1)) (Q915 a (s + 1)))
      (gOf (sigmaOf (c1159 s) (c915 (s + 1)) lf.S) ((c1159 s).envAt k g st.data)) st' := by
  set env := (c1159 s).envAt k g st.data
  set g' := gOf (sigmaOf (c1159 s) (c915 (s + 1)) lf.S) env with hg'
  have hv : ∀ j v, (j, v) ∈ w1159vs1 → g' j = v.eval env := fun j v hj => gS hg env hj
  have hk : ∀ j ∈ keepA ++ [1001, 1081, 1082], g' j = g j := fun j hj =>
    hv j (.var j) (List.mem_append_right _ (keepS2V_mem j hj))
  have hlow : ∀ j < 31, g' j = g j := fun j hj => gOf_low (leafOk_edge_low hok).2 _ hj
  refine edge_plain h hS hA rfl rfl (by rw [List.append_nil]; rfl) rfl rfl hok
    (List.all_eq_true.mpr fun _ _ => rfl) hl fun σ L _ _ hq => ?_
  rw [← hg']
  obtain ⟨hSQ, hlt, -, -, -, -, h1020, -⟩ := hq
  have e1002 : (g' 1002).toNat = (g 1002).toNat + 1 := by
    rw [hv 1002 len1 (by simp [w1159vs1])]
    exact len1_toNat hlt hSQ.2.1.2.1
  refine ⟨hSQ.inc hlt hk hlow e1002, ?_, .inr (by omega), ?_⟩
  · rw [hv 1083 len1 (by simp [w1159vs1]), hv 1002 len1 (by simp [w1159vs1])]
  · rw [hv 32 (.var 1020) (by simp [w1159vs1])]; exact h1020

/-- **The store past the last side's last block to the levels' cut**: `scanM` on the blocks' buffer. -/
theorem e1159_1195 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (c1159 2)
      (BaseE rt S σ0 m0 a [] (c1159 2) (Q1159 a 2)) g st)
    {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk (c1159 2) (.edge c1195 7 σo wo) lf = true)
    (hg : hasG (c1159 2) c1195 [] w1159vs2 lf = true) {st' : MachineState}
    (hl : lf.Holds ((c1159 2).envAt k g st.data) k st') :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1195 (BaseB rt S σ0 m0 a c1195 (QL scanM none))
      (gOf (sigmaOf (c1159 2) c1195 lf.S) ((c1159 2).envAt k g st.data)) st' := by
  set env := (c1159 2).envAt k g st.data
  have hv : ∀ j v, (j, v) ∈ w1159vs2 → gOf (sigmaOf (c1159 2) c1195 lf.S) env j = v.eval env :=
    fun j v hj => gS hg env hj
  have hk : ∀ j ∈ keepA ++ [1001, 1081, 1082], gOf (sigmaOf (c1159 2) c1195 lf.S) env j = g j := fun j hj =>
    hv j (.var j) (List.mem_append_right _ (keepS2V_mem j hj))
  have hkm := keepS2_mem (s := 2) (by decide)
  have hl7 : c1195.rs.length = 7 := by rw [show c1195.rs = rsF from rfl, rsF_eq]; rfl
  refine At2.baseB (edge_stepE (XA := []) (XB := []) (ext := []) (bx := []) h hS hA
    (show (c1159 2).rs = rsF ++ [(1414, 88)] from rfl) rfl
    (show c1195.rs = rsF ++ [] from (List.append_nil _).symm)
    (by rw [show c1195.rs = rsF from rfl, rsF_eq]; decide) (by rw [hl7]; decide)
    (show c1195.bounds = alignF ++ [] from (List.append_nil _).symm) hok
    (List.all_eq_true.mpr fun _ _ => rfl) hl fun σ L hs' _ hq => ⟨fun r b n h7 hb => (no_new hl7 h7 hb).elim,
      fun r hr => absurd hr List.not_mem_nil, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new hl7 h7 hb).elim,
      fun _ hq => absurd (show _ ∈ ([] : List (Sym × Nat × Int)) from hq) List.not_mem_nil, fun q hq => (by cases hq), ?_⟩)
  obtain ⟨⟨-, hV, -⟩, hlt, -⟩ := hq
  have e1002 : (gOf (sigmaOf (c1159 2) c1195 lf.S) env 1002).toNat = (g 1002).toNat + 1 := by
    rw [hv 1002 len1 (by simp [w1159vs2])]
    exact len1_toNat hlt hV.2.1
  have hInL : InL L (g 1082) (88 * ((g 1002).toNat + 1)) := by
    rcases hV.mem with h0 | hx
    · omega
    · exact ⟨_, hx, le_refl _, by show (g 1082).toNat + _ ≤ (g 1082).toNat + 88 * (g 1081).toNat; omega⟩
  obtain ⟨ks, hlen, hscan⟩ := scanM_of (inBlk_mapped hs'.2.2.1) (fun x hx => (hs'.2.2.1.2 x hx).2.1.2.1) hInL
  refine ⟨⟨g 1082, ks, hscan, hlen ▸ hInL, hk _ hkm.2.2.2.2.2.2, ?_, ?_⟩, fun j hj => by cases hj⟩
  · apply BitVec.eq_of_toNat_eq
    rw [hv 1083 len1 (by simp [w1159vs2]), BitVec.toNat_ofNat, hlen, ← hv 1002 len1 (by simp [w1159vs2]), e1002]
    have := hV.2.1
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, hlen, e1002]
    have := hV.2.1
    omega


/-! ## The push (1138 to 1159) -/

omit [Host] in
theorem mul88_ofNat (x : BitVec 64) : x * BitVec.ofNat 64 88 = BitVec.ofNat 64 (88 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  generalize x.toNat = n
  omega

/-- **An edge to the store** (`c1159 s`, its region 7 the slot, born, a range of a block of `L`): given, after the
leaf, the slot within a block of `L`, its ghost `buf + 88 len` (1001, 1002) and `Q'`. -/
theorem edge_slot (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {A : Cut2} {XA : List Nat}
    {Q Q' : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A (BaseE rt S σ0 m0 a XA A Q) g st)
    {extA : List (Nat × Nat)} (hrsA : A.rs = rsF ++ extA) (hlabA : A.labels = labsF) {s : Nat} {lf : Leaf}
    {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk A (.edge (c1159 s) 7 σo wo) lf = true) (hmiss : missesR XA lf = true) {st' : MachineState}
    (hl : lf.Holds (A.envAt k g st.data) k st')
    (hB : ∀ σ L, StateB rt σ0 m0 a σ L st'.data → RegOk σ0 S m0 A (entryB ++ XA) g L → Q σ L g st.data →
      (∃ x ∈ L, x.1.toNat ≤ (gOf (sigmaOf A (c1159 s) lf.S) (A.envAt k g st.data) 1414).toNat ∧
        (gOf (sigmaOf A (c1159 s) lf.S) (A.envAt k g st.data) 1414).toNat + 88 ≤ x.1.toNat + x.2) ∧
      gOf (sigmaOf A (c1159 s) lf.S) (A.envAt k g st.data) 1414 =
        gOf (sigmaOf A (c1159 s) lf.S) (A.envAt k g st.data) 1001 +
          gOf (sigmaOf A (c1159 s) lf.S) (A.envAt k g st.data) 1002 * BitVec.ofNat 64 88 ∧
      Q' σ L (gOf (sigmaOf A (c1159 s) lf.S) (A.envAt k g st.data)) st'.data) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (c1159 s) (BaseE rt S σ0 m0 a [] (c1159 s) Q')
      (gOf (sigmaOf A (c1159 s) lf.S) (A.envAt k g st.data)) st' := by
  set g' := gOf (sigmaOf A (c1159 s) lf.S) (A.envAt k g st.data) with hg'
  have hlow : ∀ j < 31, g' j = g j := fun j hj => gOf_low (leafOk_edge_low hok).2 _ hj
  have hrs : (c1159 s).rs = rsF ++ [(1414, 88)] := rfl
  have hl8 : (c1159 s).rs.length = 8 := by rw [hrs, rsF_eq]; rfl
  have hreg7 : ((c1159 s).regions g')[7]? = some (g' 1414, 88) := by rw [Cut.regions_get, hrs, rsF_eq]; rfl
  have hlen : ∀ {r b m}, ((c1159 s).regions g')[r]? = some (b, m) → r < 8 := fun {r b m} hb => by
    rw [Cut.regions_get] at hb
    exact Classical.byContradiction fun hc => by
      rw [List.getElem?_eq_none (by rw [hl8]; omega)] at hb
      cases hb
  have h0B : ((c1159 s).envAt k g' st'.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72) := by
    show ((c1159 s).regions _)[0]? = _
    rw [Cut.regions_get, hrs, rsF_eq]
    simp only [List.cons_append, List.getElem?_cons_zero, Option.map_some, hlow 17 (by decide), base17 hA]
  refine edge_stepE (XB := []) (bx := [120, 1144, 1224, 2088].map fun o => alignFactAt 0 o 16) h hS hA hrsA hlabA hrs
    (by rw [hrs, rsF_eq]; rfl) (by rw [hl8]; rfl) rfl hok hmiss hl fun σ L hs' hreg hq => ?_
  obtain ⟨⟨x, hx, h1, h2⟩, hal, hq'⟩ := hB σ L hs' hreg hq
  have hb7 : ((c1159 s).envAt k g' st'.data).base 7 = g' 1414 := Env.base_eq hreg7
  refine ⟨fun r b n h7 hb => ?_, fun r hr => absurd hr List.not_mem_nil,
    fun r r2 b n b2 n2 h7 hne hx' hb hb2 _ => ?_, fun q hq => ?_, fun q hq => ?_, hq'⟩
  · obtain rfl : r = 7 := by have := hlen hb; omega
    rw [hreg7, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact .inr ⟨List.not_mem_nil, x, hx, h1, h2⟩
  · rcases hx' with hx' | ⟨h72, -⟩
    · exact absurd hx' List.not_mem_nil
    · have := hlen hb
      have := hlen hb2
      omega
  · simp only [c1159, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;>
      simp only [eval_mkAdd64, eval_mkBin, Sym.eval, mul_eq, BitVec.ofInt_ofNat, BitVec.add_zero,
        BitVec.mul_one]
    · exact hal.symm
    · exact hal.symm
    · rw [BitVec.add_comm]; exact hal.symm
  · simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hq
    obtain ⟨o, ho, rfl⟩ := hq
    exact alignFact_ok h hS h0B (by rcases ho with rfl | rfl | rfl | rfl <;> decide)
      (by rcases ho with rfl | rfl | rfl | rfl <;> decide)

/-- **At the push** (1138): `SQ`, the block's facts (RBP, ghost 31, the block; R12, 32, the weights' count). -/
def Q1138 (a : BalanceArgs) (s : Nat) : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop :=
  fun _ L g _ => SQ a L g ∧ BF a s 31 32 g

/-- **After `grow_one`** (1157): part A's facts and the blocks' `Vec` (`8(%rsp)` not yet its new buffer), its length
below its capacity, the block's facts. -/
def Q1157 (a : BalanceArgs) (s : Nat) : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop :=
  fun _ L g _ => PA a L g ∧ VecI a L g ∧ (g 1002).toNat < (g 1081).toNat ∧ BF a s 32 33 g

omit [Host] in
/-- The slot `buf + 88 len` of a `Vec` with room, its buffer `(buf, 88 cap)` a block of `L`, is within it. -/
theorem slot_in {σ : RtState} {d : MachineData} {L : List (BitVec 64 × Nat)} (hB : Blocks σ0 m0 σ d L)
    {buf len cap : BitVec 64} (hx : (buf, 88 * cap.toNat) ∈ L) (hlt : len.toNat < cap.toNat) :
    ∃ x ∈ L, x.1.toNat ≤ (buf + len * BitVec.ofNat 64 88).toNat ∧
      (buf + len * BitVec.ofNat 64 88).toNat + 88 ≤ x.1.toNat + x.2 := by
  have hnw := (hB.2 _ hx).2.1.2.1
  unfold NoWrap at hnw
  simp only at hnw
  have e : (buf + len * BitVec.ofNat 64 88).toNat = buf.toNat + 88 * len.toNat := by
    rw [mul88_ofNat]; exact toNat_add_lt' _ (by omega)
  exact ⟨_, hx, by rw [e]; simp only; omega, by rw [e]; simp only; omega⟩

omit [Host] in
theorem BF.shift {s : Nat} {g g' : Nat → BitVec 64} (h : BF a s 31 32 g) (h32 : g' 32 = g 31) (h33 : g' 33 = g 32)
    (hk : ∀ j ∈ keepB, g' j = g j) (hp : g' (ptrG s) = g (ptrG s)) (h1240 : g' (1240 + 8 * s) = g (1240 + 8 * s))
    (h1239 : g' (1239 + 8 * s) = g (1239 + 8 * s)) : BF a s 32 33 g' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨by rw [h32]; exact h1, by rw [hk 1004 (by decide), hp, h32]; exact h2, by rw [h33, h1240]; exact h3,
    by rw [hk 1013 (by decide), h1239]; exact h4, by rw [hk 1020 (by decide)]; exact h5,
    by rw [hk 1029 (by decide), hp]; exact h6⟩

/-- **The push with room to the store.** -/
theorem e1138_1159 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (c1138 s)
      (BaseE rt S σ0 m0 a [8] (c1138 s) (Q1138 a s)) g st)
    {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk (c1138 s) (.edge (c1159 s) 7 σo wo) lf = true) (hmiss : missesR [8] lf = true)
    (hc1 : condIn fullV true lf = true) (hg : hasG (c1138 s) (c1159 s) [] w1138vs0 lf = true) {st' : MachineState}
    (hl : lf.Holds ((c1138 s).envAt k g st.data) k st') :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (c1159 s) (BaseE rt S σ0 m0 a [] (c1159 s) (Q1159 a s))
      (gOf (sigmaOf (c1138 s) (c1159 s) lf.S) ((c1138 s).envAt k g st.data)) st' := by
  set env := (c1138 s).envAt k g st.data
  set g' := gOf (sigmaOf (c1138 s) (c1159 s) lf.S) env with hg'
  have hv : ∀ j v, (j, v) ∈ w1138vs0 → g' j = v.eval env := fun j v hj => gS hg env hj
  have hk : ∀ j ∈ keepS, g' j = g j := fun j hj => hv j (.var j) (by
    simp only [w1138vs0, List.mem_append, keepSV_mem j hj, or_true])
  have hkB : ∀ j ∈ keepB, g' j = g j := fun j hj => hv j (.var j) (by
    have := List.mem_map_of_mem (f := fun j => (j, Sym.var j)) hj
    simp only [w1138vs0, keepBV, List.mem_append, this, true_or, or_true])
  have hlow : ∀ j < 31, g' j = g j := fun j hj => gOf_low (leafOk_edge_low hok).2 _ hj
  have hkm := keepS_mem hs
  have hc := cond_of hl.2.1 hc1
  simp only [fullV, SBool.eval, Sym.eval, cmp_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hc
  change g 1002 ≠ g 1081 at hc
  refine edge_slot h hS hA rfl rfl hok hmiss hl fun σ L hs' _ hq => ?_
  rw [← hg']
  obtain ⟨hSQ, hBF⟩ := hq
  have hlt : (g 1002).toNat < (g 1081).toNat := by
    have := hSQ.2.1.1
    rcases Nat.lt_or_eq_of_le this with h1 | h1
    · exact h1
    · exact absurd (BitVec.eq_of_toNat_eq h1) hc
  have hx := hSQ.2.1.mem.resolve_left (by omega)
  have e1414 : g' 1414 = g 1082 + g 1002 * BitVec.ofNat 64 88 := by
    rw [hv 1414 (slot 1001) (by simp [w1138vs0])]
    show g 1001 + g 1002 * BitVec.ofNat 64 88 = _
    rw [hSQ.2.2]
  refine ⟨by rw [e1414]; exact slot_in hs'.2.2.1 hx hlt, ?_, hSQ.keep hk hlow, ?_,
    hBF.shift (hv 32 (.var 31) (by simp [w1138vs0])) (hv 33 (.var 32) (by simp [w1138vs0])) hkB (hk _ hkm.1)
      (hk _ hkm.2.2.2.1) (hk _ hkm.2.2.1)⟩
  · rw [e1414, hk 1001 (by simp [keepS]), hk 1002 (by simp [keepS]), hSQ.2.2]
  · rw [hk 1002 (by simp [keepS]), hk 1081 (by simp [keepS])]; exact hlt

/-- **After `grow_one` to the store**: `8(%rsp)` the new buffer. -/
theorem e1157_1159 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (c1157 s)
      (BaseE rt S σ0 m0 a [] (c1157 s) (Q1157 a s)) g st)
    {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk (c1157 s) (.edge (c1159 s) 7 σo wo) lf = true)
    (hg : hasG (c1157 s) (c1159 s) [] w1157vs lf = true) {st' : MachineState}
    (hl : lf.Holds ((c1157 s).envAt k g st.data) k st') :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (c1159 s) (BaseE rt S σ0 m0 a [] (c1159 s) (Q1159 a s))
      (gOf (sigmaOf (c1157 s) (c1159 s) lf.S) ((c1157 s).envAt k g st.data)) st' := by
  set env := (c1157 s).envAt k g st.data
  set g' := gOf (sigmaOf (c1157 s) (c1159 s) lf.S) env with hg'
  have hv : ∀ j v, (j, v) ∈ w1157vs → g' j = v.eval env := fun j v hj => gS hg env hj
  have hk : ∀ j ∈ keepA ++ [1002, 1081, 1082], g' j = g j := fun j hj => hv j (.var j) (by
    have := List.mem_map_of_mem (f := fun j => (j, Sym.var j)) hj
    simp only [w1157vs, List.mem_append, this, or_true])
  have hkB : ∀ j ∈ keepB, g' j = g j := fun j hj => hv j (.var j) (by
    have := List.mem_map_of_mem (f := fun j => (j, Sym.var j)) hj
    simp only [w1157vs, keepBV, List.mem_append, this, true_or, or_true])
  have hkA : ∀ j ∈ keepA, g' j = g j := fun j hj => hk j (List.mem_append_left _ hj)
  have hlow : ∀ j < 31, g' j = g j := fun j hj => gOf_low (leafOk_edge_low hok).2 _ hj
  have e : ∀ j ∈ [1002, 1081, 1082], g' j = g j := fun j hj => hk j (List.mem_append_right _ hj)
  have e1001 : g' 1001 = g 1082 := hv 1001 (.var 1082) (by simp [w1157vs])
  refine edge_slot h hS hA (List.append_nil _).symm rfl hok (List.all_eq_true.mpr fun _ _ => rfl) hl
    fun σ L hs' _ hq => ?_
  rw [← hg']
  obtain ⟨hPA, hV, hlt, hBF⟩ := hq
  have hx := hV.mem.resolve_left (by omega)
  have e1414 : g' 1414 = g 1082 + g 1002 * BitVec.ofNat 64 88 := hv 1414 (slot 1082) (by simp [w1157vs])
  obtain ⟨-, hc, h3⟩ := hV
  refine ⟨by rw [e1414]; exact slot_in hs'.2.2.1 hx hlt, by rw [e1414, e1001, e 1002 (by simp)],
    ⟨hPA.keep (fun x hx => hx) hkA hlow, ?_, by rw [e1001, e 1082 (by simp)]⟩, by rw [e 1002 (by simp), e 1081 (by simp)]; exact hlt, ?_⟩
  · unfold VecI
    rw [e 1002 (by simp), e 1081 (by simp), e 1082 (by simp)]
    exact ⟨hlt.le, hc, h3.imp_right fun ⟨L1, L2, hL, hP⟩ => ⟨L1, L2, hL, hP.keep (fun x hx => hx) hkA hlow⟩⟩
  · obtain ⟨hA1, hA2, -, hA4⟩ := keepA_mem hs
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hBF
    have e32 : g' 32 = g 32 := hv 32 (.var 32) (by simp [w1157vs])
    refine ⟨by rw [e32]; exact h1, by rw [hkB 1004 (by decide), hkA _ hA1, e32]; exact h2,
      by rw [hv 33 (.var 33) (by simp [w1157vs]), hkA _ hA4]; exact h3, by rw [hkB 1013 (by decide), hkA _ hA2]; exact h4,
      by rw [hkB 1020 (by decide)]; exact h5, by rw [hkB 1029 (by decide), hkA _ hA1]; exact h6⟩

/-! ## The walks -/

/-- `grow_one`'s call from `c1138 s`, back at `c1157 s`. -/
def call1138 (s : Nat) : CallB :=
  { B := c1157 s, p := 7, res := [], clim := [(0, 656, 680)], resM := [(0, 656, 1081), (0, 664, 1082)] }

/-- A call leaf returns at its cut's return cut. -/
theorem ret_call {A : Cut2} {c : CallB} {lf : Leaf} (hok : leafOk A (.callTo c) lf = true) (hr : A.ret = c.B.i)
    (g : Nat → BitVec 64) (d : MachineData) : lf.stop.RetOk (A.envAt k g d) k := by
  unfold leafOk at hok
  simp only [Bool.and_eq_true] at hok
  have h1 := hok.1.1.1.1
  cases hst : lf.stop <;> rw [hst] at h1 <;> simp only [beq_iff_eq, Bool.false_eq_true] at h1
  all_goals (show (Host.addrOf (k + A.ret)).toBitVec = _; rw [hr, h1])

omit [Host] in
theorem walk1138 : ∀ s < 3, ∃ l1 l2, run code jumpTargets cutsC (c1138 s).i (c1138 s).S = some [l1, l2] ∧
    walkB (c1138 s) [.edge (c1159 s) 7, .callTo (call1138 s)] [l1, l2] = true ∧
    leavesOk (w1138chk s) [l1, l2] = true
  | 0, _ => by
    have h1 := w1138_0_ok; have h2 := w1138_chk0; rw [w1138_0] at h1 h2; exact ⟨_, _, w1138_0, h1, h2⟩
  | 1, _ => by
    have h1 := w1138_1_ok; have h2 := w1138_chk1; rw [w1138_1] at h1 h2; exact ⟨_, _, w1138_1, h1, h2⟩
  | 2, _ => by
    have h1 := w1138_2_ok; have h2 := w1138_chk2; rw [w1138_2] at h1 h2; exact ⟨_, _, w1138_2, h1, h2⟩
  | _ + 3, h => absurd h (by omega)

omit [Host] in
theorem walk1157 : ∀ s < 3, ∃ l1, run code jumpTargets cutsC (c1157 s).i (c1157 s).S = some [l1] ∧
    walkB (c1157 s) [.edge (c1159 s) 7] [l1] = true ∧ leavesOk (w1157chk s) [l1] = true
  | 0, _ => by
    have h1 := w1157_0_ok; have h2 := w1157_chk0; rw [w1157_0] at h1 h2; exact ⟨_, w1157_0, h1, h2⟩
  | 1, _ => by
    have h1 := w1157_1_ok; have h2 := w1157_chk1; rw [w1157_1] at h1 h2; exact ⟨_, w1157_1, h1, h2⟩
  | 2, _ => by
    have h1 := w1157_2_ok; have h2 := w1157_chk2; rw [w1157_2] at h1 h2; exact ⟨_, w1157_2, h1, h2⟩
  | _ + 3, h => absurd h (by omega)

/-- The ghosts the store's last leaf gives the next side's head or the levels' cut. -/
def vsN (s : Nat) : List (Nat × Sym) := if s = 2 then w1159vs2 else w1159vs1

omit [Host] in
theorem walk1159 : ∀ s < 3, ∃ l1 l2, run code jumpTargets cutsC (c1159 s).i (c1159 s).S = some [l1, l2] ∧
    walkB (c1159 s) [.edge (c1065 s) 7, .edge (nxt s) 7] [l1, l2] = true ∧
    leavesOk (w1159chk s (nxt s) (vsN s)) [l1, l2] = true
  | 0, _ => by
    have h1 := w1159_0_ok; have h2 := w1159_chk0; rw [w1159_0] at h1 h2; exact ⟨_, _, w1159_0, h1, h2⟩
  | 1, _ => by
    have h1 := w1159_1_ok; have h2 := w1159_chk1; rw [w1159_1] at h1 h2; exact ⟨_, _, w1159_1, h1, h2⟩
  | 2, _ => by
    have h1 := w1159_2_ok; have h2 := w1159_chk2; rw [w1159_2] at h1 h2; exact ⟨_, _, w1159_2, h1, h2⟩
  | _ + 3, h => absurd h (by omega)

/-! ## The steps -/

/-- **The push**: with room, at the store; full, `grow_one`'s call leaf (`R`). -/
theorem step_c1138 (hp : Placed code k) (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s : Nat}
    (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (c1138 s)
      (BaseE rt S σ0 m0 a [8] (c1138 s) (Q1138 a s)) g st) {R : MachineState → Prop}
    (hgrow : ∀ {lf : Leaf}, leafOk (c1138 s) (.callTo (call1138 s)) lf = true → missesR [8] lf = true →
      condIn fullV false lf = true → hasG (c1138 s) (c1157 s) [1081, 1082] w1138vs1 lf = true →
      ∀ st1, lf.Holds ((c1138 s).envAt k g st.data) k st1 → Eventually (step1 Host.exe) R st1) :
    Eventually (step1 Host.exe) (fun st' => R st' ∨
      ∃ g', At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (c1159 s)
        (BaseE rt S σ0 m0 a [] (c1159 s) (Q1159 a s)) g' st') st := by
  obtain ⟨l1, l2, hrun, hw, hc⟩ := walk1138 s hs
  simp only [walkB, leavesOk, w1138chk, List.length_cons, List.length_nil, beq_self_eq_true, Bool.true_and,
    List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hw hc
  obtain ⟨h1, h2⟩ := hw
  obtain ⟨⟨⟨m1, c1⟩, g1⟩, ⟨⟨m2, c2⟩, g2⟩⟩ := hc
  exact At2.walk hp hA hrun ⟨ret_edge h1 _ _, ret_call h2 rfl _ _, trivial⟩
    ⟨fun st' hl => .done _ (.inr ⟨_, e1138_1159 h hS hs hA h1 m1 c1 g1 hl⟩),
     fun st1 hl => (hgrow h2 m2 c2 g2 st1 hl).mono fun _ h => .inl h, trivial⟩

/-- **After `grow_one`**: at the store. -/
theorem step_c1157 (hp : Placed code k) (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s : Nat}
    (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (c1157 s)
      (BaseE rt S σ0 m0 a [] (c1157 s) (Q1157 a s)) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (c1159 s)
        (BaseE rt S σ0 m0 a [] (c1159 s) (Q1159 a s)) g' st') st := by
  obtain ⟨l1, hrun, hw, hc⟩ := walk1157 s hs
  simp only [walkB, leavesOk, w1157chk, List.length_cons, List.length_nil, beq_self_eq_true, Bool.true_and,
    List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true] at hw hc
  exact At2.walk hp hA hrun ⟨ret_edge hw _ _, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, e1157_1159 h hS hs hA hw hc hl⟩, trivial⟩

/-- **The store**: the next block's head, or the last leaf (`R`: the next side's head or the levels' cut). -/
theorem step_c1159 (hp : Placed code k) (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s : Nat}
    (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (c1159 s)
      (BaseE rt S σ0 m0 a [] (c1159 s) (Q1159 a s)) g st) {R : MachineState → Prop}
    (hnext : ∀ {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)},
      leafOk (c1159 s) (.edge (nxt s) 7 σo wo) lf = true → hasG (c1159 s) (nxt s) [] (vsN s) lf = true →
      ∀ st', lf.Holds ((c1159 s).envAt k g st.data) k st' → R st') :
    Eventually (step1 Host.exe) (fun st' => R st' ∨
      ∃ g', At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (c1065 s)
        (BaseE rt S σ0 m0 a [8] (c1065 s) (Q1065 a s)) g' st') st := by
  obtain ⟨l1, l2, hrun, hw, hc⟩ := walk1159 s hs
  simp only [walkB, leavesOk, w1159chk, List.length_cons, List.length_nil, beq_self_eq_true, Bool.true_and,
    List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hw hc
  obtain ⟨h1, h2⟩ := hw
  obtain ⟨⟨c1, g1⟩, ⟨-, g2⟩⟩ := hc
  exact At2.walk hp hA hrun ⟨ret_edge h1 _ _, ret_edge h2 _ _, trivial⟩
    ⟨fun st' hl => .done _ (.inr ⟨_, e1159_1065 h hS hs hA h1 c1 g1 hl⟩),
     fun st' hl => .done _ (.inl (hnext h2 g2 st' hl)), trivial⟩

end

end

end ProverAsm.Bus.X64.Balance.Steps
