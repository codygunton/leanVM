module

public import ProverAsm.Bus.X64.Balance.Steps.Delta

/-!
# `prove_balance`'s groups: the delta's loop, its edges

- `e2023_2168`: `group[j + 1]` without terms, the delta's terms `group[j]`'s.
- `e2023_2034`: with terms, the loop's first (`t = 0`).
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Contract.Bus.Callees (TermAt TermsAt LeafBlockAt)
open ProverAsm.Model.Bus.Leaves (LeafBlock Term Source addTerm swapRemove)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq)

@[expose] public section

variable {bks : List LeafBlock} {i j t e n : Nat}

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-- **`group[j + 1]` without terms** (2023 to 2168): the delta's terms `group[j]`'s. -/
theorem e2023_2168 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2023
      (BaseB rt S σ0 m0 a c2023 (Q2023 bks i j)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c2023 l2023_2168 lf = true) {st' : MachineState}
    (hl : lf.Holds (c2023.envAt k g st.data) k st') (hz : (c2023.envAt k g st.data).load 7 16 8 = 0) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2168 (BaseB rt S σ0 m0 a c2168 (Q2168 bks i j))
      (gOf (sigmaOf c2023 c2168 lf.S) (c2023.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrsA : c2023.rs = rsF ++ [(116, 88)] := rfl
  have hrs : c2168.rs = rsF ++ [(120, 8)] := rfl
  have hpos : c2168.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c2168.rs.length - 7)).all c2168.born.contains = true := by decide
  have hbd : c2168.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA rfl hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, hL, hG, h12, hF, h62, hj, h13, h76, h29, h116, hD,
    h32, h31, h1034⟩ := hq
  set g' := gOf (sigmaOf c2023 c2168 lf.S) (c2023.envAt k g st.data) with hg'
  have gv : ∀ q, g' q = (sv [(120, .bin .add .W64 (.lit 8) (.var 1013)), (32, .ptr 7 0), (33, .var 32),
      (34, .var 32), (1013, .bin .add .W64 (.lit 8) (.var 1013))] q).eval (c2023.envAt k g st.data) :=
    fun q => by rw [hg', gOf_sv hσ]
  have hkp : ∀ q, q ≠ 120 → q ≠ 32 → q ≠ 33 → q ≠ 34 → q ≠ 1013 → g' q = g q := fun q h1 h2 h3 h4 h5 =>
    (gv q).trans (sv_eval_of (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega) _)
  have hup1 : ∀ q, InBlk L1 q → InBlk L q := fun q ⟨x, hx, h1, h2⟩ => ⟨x, by rw [hL]; simp [hx], h1, h2⟩
  have hupf : ∀ q, InBlk Lf q → InBlk L q := fun q ⟨x, hx, h1, h2⟩ => ⟨x, by rw [hL]; simp [hx], h1, h2⟩
  have hupd : ∀ q, InBlk Ld q → InBlk L q := fun q ⟨x, hx, h1, h2⟩ => ⟨x, by rw [hL]; simp [hx], h1, h2⟩
  have hnw : ∀ x ∈ L, NoWrap x.1 x.2 := fun x hx => (hs'.2.2.1.2 x hx).2.1.2.1
  have hxl : bs.length = xs.length := hG.2.1.1
  obtain ⟨hlb, -, -, -, -⟩ := hG.2.1.2 (j + 1) (by omega)
  have hb7 : (c2023.envAt k g st.data).base 7 = BitVec.ofNat 64 (xs.getD (j + 1) 0) := by
    rw [Env.base_eq (region7 hrsA g), h116]
  rw [← hb7] at hlb
  obtain ⟨-, l16, -⟩ := lb_loads (env := c2023.envAt k g st.data) hlb
  have hn0 : (bs.getD (j + 1) default).terms.size = 0 := by
    rw [l16] at hz
    obtain ⟨⟨⟨c, -, -, hn, -⟩, -⟩, -⟩ := hlb
    rw [getD_lt default (by omega : j + 1 < bs.length)]
    exact ofNat_inj hn.1 (by decide) hz
  have hdt : ((bs.getD j default).delta (bs.getD (j + 1) default)).terms = (bs.getD j default).terms := by
    rw [← dts_all, hn0, dts_zero]
  have g120 : g' 120 = off (g' 1020) (8 * (j + 1)) := by
    rw [gv, hkp 1020 (by decide) (by decide) (by decide) (by decide) (by decide)]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 1013) = _
    rw [h13, slot8]
  refine ⟨fun r b n h7 hb' => ?_, fun r r2 _ _ _ _ h7 h72 hne hb1 hb2 _ =>
      absurd ((only7 rfl h7 hb1).trans (only7 rfl h72 hb2).symm) hne, (fun _ hq => by cases hq),
    (fun _ hq => by cases hq), w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, hL,
    ⟨GS'.keep hG (fun q hq => hkp q (by simp [gsG', gctxG] at hq; omega) (by simp [gsG', gctxG] at hq; omega)
        (by simp [gsG', gctxG] at hq; omega) (by simp [gsG', gctxG] at hq; omega)
        (by simp [gsG', gctxG] at hq; omega)) (fun q hq => hk q (hup1 q hq)),
      (hkp 1012 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h12,
      by rw [hkp 1261 (by decide) (by decide) (by decide) (by decide) (by decide),
          hkp 1260 (by decide) (by decide) (by decide) (by decide) (by decide)]
         exact hF.keep (fun x hx => hnw x (by rw [hL]; simp [hx])) fun q hq => hk q (hupf q hq),
      (hkp 1262 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h62, hj,
      (hkp 1076 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h76,
      (hkp 1029 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h29⟩,
    ?_, ?_, ?_, g120, ?_⟩
  · obtain rfl := only7 rfl h7 hb'
    rw [region7 hrs, g120, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    obtain ⟨x, hx, h1, h2⟩ := WinC.slot ⟨hG, h12, hF, h62, hj, h76, h29⟩
    rw [← hkp 1020 (by decide) (by decide) (by decide) (by decide) (by decide)] at h1 h2
    exact ⟨x, by rw [hL]; simp [hx], h1, h2⟩
  · have g33 : g' 33 = g 1034 := by rw [gv 33, h1034]; rfl
    rw [hkp 31 (by decide) (by decide) (by decide) (by decide) (by decide), h31, g33, hdt]
    exact hD.keep (fun x hx => hnw x (by rw [hL]; simp [hx])) fun q hq => hk q (hupd q hq)
  · rw [gv 34, hdt]
    exact h32
  · rw [gv 32]
    show (c2023.envAt k g st.data).base 7 + BitVec.ofInt 64 0 = _
    rw [hb7]
    exact BitVec.add_zero _
  · rw [g120, gv 1013, hkp 1020 (by decide) (by decide) (by decide) (by decide) (by decide)]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 1013) = _
    rw [h13, slot8]

/-- **`group[j + 1]` with terms** (2023 to 2034): the loop's first, the delta's terms `group[j]`'s. -/
theorem e2023_2034 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2023
      (BaseB rt S σ0 m0 a c2023 (Q2023 bks i j)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c2023 l2023_2034 lf = true) {st' : MachineState}
    (hl : lf.Holds (c2023.envAt k g st.data) k st') (hnz : (c2023.envAt k g st.data).load 7 16 8 ≠ 0) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2034 (BaseB rt S σ0 m0 a c2034 (Q2034 bks i j 0))
      (gOf (sigmaOf c2023 c2034 lf.S) (c2023.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrsA : c2023.rs = rsF ++ [(116, 88)] := rfl
  have hrs : c2034.rs = rsF ++ [(117, 48)] := rfl
  have hpos : c2034.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c2034.rs.length - 7)).all c2034.born.contains = true := by decide
  have hbd : c2034.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA rfl hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, hL, hG, h12, hF, h62, hj, h13, h76, h29, h116, hD,
    h32, h31, -⟩ := hq
  set g' := gOf (sigmaOf c2023 c2034 lf.S) (c2023.envAt k g st.data) with hg'
  have gv : ∀ q, g' q = (sv [(117, .load 7 8 8), (1001, .bin .add .W64 (.load 7 8 8) (nbytes3 (.load 7 16 8))),
      (1024, .ptr 7 0), (1036, .var 32)] q).eval (c2023.envAt k g st.data) :=
    fun q => by rw [hg', gOf_sv hσ]
  have hkp : ∀ q, q ≠ 117 → q ≠ 1001 → q ≠ 1024 → q ≠ 1036 → g' q = g q := fun q h1 h2 h3 h4 =>
    (gv q).trans (sv_eval_of (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> dsimp only <;> omega) _)
  have hup1 : ∀ q, InBlk L1 q → InBlk L q := fun q ⟨x, hx, h1, h2⟩ => ⟨x, by rw [hL]; simp [hx], h1, h2⟩
  have hupf : ∀ q, InBlk Lf q → InBlk L q := fun q ⟨x, hx, h1, h2⟩ => ⟨x, by rw [hL]; simp [hx], h1, h2⟩
  have hupd : ∀ q, InBlk Ld q → InBlk L q := fun q ⟨x, hx, h1, h2⟩ => ⟨x, by rw [hL]; simp [hx], h1, h2⟩
  have hnw : ∀ x ∈ L, NoWrap x.1 x.2 := fun x hx => (hs'.2.2.1.2 x hx).2.1.2.1
  have hxl : bs.length = xs.length := hG.2.1.1
  have hj1 : j + 1 < bs.length := hj
  obtain ⟨hlb, -, -, hti, htw⟩ := hG.2.1.2 (j + 1) hj1
  have hb7 : (c2023.envAt k g st.data).base 7 = BitVec.ofNat 64 (xs.getD (j + 1) 0) := by
    rw [Env.base_eq (region7 hrsA g), h116]
  rw [← hb7] at hlb
  obtain ⟨l8, l16, -⟩ := lb_loads (env := c2023.envAt k g st.data) hlb
  rw [← getD_lt default hj1] at l16 hti htw
  have hn0 : 0 < (bs.getD (j + 1) default).terms.size := by
    rw [l16] at hnz
    exact Nat.pos_of_ne_zero fun h0 => hnz (by rw [h0]; rfl)
  have h48 : 48 * (bs.getD (j + 1) default).terms.size < 2 ^ 64 := by unfold NoWrap at htw; omega
  have g117 : g' 117 = tq (j + 1) := by rw [gv]; exact l8
  obtain ⟨x, hx, hx1, hx2⟩ := hti hn0
  refine ⟨fun r b n h7 hb' => ?_, fun r r2 _ _ _ _ h7 h72 hne hb1 hb2 _ =>
      absurd ((only7 rfl h7 hb1).trans (only7 rfl h72 hb2).symm) hne, (fun _ hq => by cases hq),
    (fun _ hq => by cases hq), w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, hL,
    ⟨⟨GS'.keep hG (fun q hq => hkp q (by simp [gsG', gctxG] at hq; omega) (by simp [gsG', gctxG] at hq; omega)
        (by simp [gsG', gctxG] at hq; omega) (by simp [gsG', gctxG] at hq; omega)) (fun q hq => hk q (hup1 q hq)),
      (hkp 1012 (by decide) (by decide) (by decide) (by decide)).trans h12,
      by rw [hkp 1261 (by decide) (by decide) (by decide) (by decide),
          hkp 1260 (by decide) (by decide) (by decide) (by decide)]
         exact hF.keep (fun x hx => hnw x (by rw [hL]; simp [hx])) fun q hq => hk q (hupf q hq),
      (hkp 1262 (by decide) (by decide) (by decide) (by decide)).trans h62, hj,
      (hkp 1076 (by decide) (by decide) (by decide) (by decide)).trans h76,
      (hkp 1029 (by decide) (by decide) (by decide) (by decide)).trans h29⟩,
      by rw [hkp 1013 (by decide) (by decide) (by decide) (by decide),
        hkp 1020 (by decide) (by decide) (by decide) (by decide), h13],
      by rw [gv 1024]
         show (c2023.envAt k g st.data).base 7 + BitVec.ofInt 64 0 = _
         rw [hb7]
         exact BitVec.add_zero _,
      hn0,
      by rw [gv 1001]
         show BinOp.apply .add .W64 ((c2023.envAt k g st.data).load 7 8 8) ((nbytes3 (.load 7 16 8)).eval _) = _
         rw [add_eq, l8, nbytes3_eval (x := .load 7 16 8) l16 h48]⟩,
    ⟨?_, ?_⟩, by rw [hkp 32 (by decide) (by decide) (by decide) (by decide)]; exact (gv 1036).symm,
    by rw [hkp 31 (by decide) (by decide) (by decide) (by decide), hkp 1035 (by decide) (by decide) (by decide)
      (by decide)]; exact h31,
    by rw [g117, Nat.mul_zero, off, BitVec.add_zero]⟩
  · obtain rfl := only7 rfl h7 hb'
    rw [region7 hrs, g117, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    exact ⟨x, by rw [hL]; simp [hx], hx1, by omega⟩
  · rw [hkp 1035 (by decide) (by decide) (by decide) (by decide), hkp 1034 (by decide) (by decide) (by decide)
      (by decide), dts_zero]
    exact hD.keep (fun x hx => hnw x (by rw [hL]; simp [hx])) fun q hq => hk q (hupd q hq)
  · rw [gv 1036, dts_zero]
    exact h32

/-- **Term `t` read** (2034): its words and its coefficient's limbs through region 7; the loop's facts. -/
theorem at2034 {g : Nat → BitVec 64} {st : MachineState} {σ : RtState} {L : List (BitVec 64 × Nat)}
    (hq : (Q2034 bks i j t) σ L g st.data) :
    ∃ w Ln ns p ks cap xs bs tq Ld Lf L1, L = Ld ++ Lf ++ L1 ∧
      DeltaC bks L1 Lf g st.data w i Ln ns p ks cap xs bs tq j t ∧ DeltaV Ld g st.data (dts bs j t) ∧ g 32 = g 1036 ∧
      g 31 = g 1035 ∧ InL L1 (off (tq (j + 1)) (48 * t)) 48 ∧
      (c2034.envAt k g st.data).base 7 = off (tq (j + 1)) (48 * t) ∧
      SrcW ((c2034.envAt k g st.data).load 7 0 8) ((c2034.envAt k g st.data).load 7 8 8)
        ((c2034.envAt k g st.data).load 7 16 8) (uT bs j t).1 ∧
      ∀ q < 3, (c2034.envAt k g st.data).load 7 (24 + 8 * q) 8 = BitVec.ofNat 64 (limbW (uT bs j t).2 q) := by
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, hL, hC, hV, h32, h31, h117⟩ := hq
  have hb7 : (c2034.envAt k g st.data).base 7 = off (tq (j + 1)) (48 * t) := by
    rw [Env.base_eq (region7 (show c2034.rs = rsF ++ [(117, 48)] from rfl) g), h117]
  obtain ⟨hT, hin⟩ := hC.term
  rw [← hb7] at hT
  obtain ⟨hs, -, hc⟩ := term_loads (env := c2034.envAt k g st.data) hT
  exact ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, hL, hC, hV, h32, h31, hin, hb7, hs, hc⟩

/-- **Term `t`'s source's tag not 0, 1 or 2** (2034 to 2064, its second leaf): no such term. -/
theorem no2034 {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2034
      (BaseB rt S σ0 m0 a c2034 (Q2034 bks i j t)) g st (rtRel σ0.own))
    (h0 : (c2034.envAt k g st.data).load 7 0 8 ≠ 0) (h1 : (c2034.envAt k g st.data).load 7 0 8 ≠ BitVec.ofNat 64 1)
    (h2 : (c2034.envAt k g st.data).load 7 0 8 ≠ BitVec.ofNat 64 2) : False := by
  obtain ⟨-, -, σ, L, -, -, hq⟩ := hA.p
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, hs, -⟩ := at2034 (k := k) hq
  rcases srcW_tag hs with e | e | e
  · exact h0 e
  · exact h1 e
  · exact h2 e

omit [Host] in
/-- The ghosts `srchσ` and `l2034_2064` keep: the loop's context and the delta's `Vec`. -/
theorem keep2034 : ((deltaCG ++ [1034, 1035, 1036]).all fun q => !(srchσ.map Prod.fst).contains q) = true ∧
    ((deltaCG ++ [1034, 1035, 1036]).all fun q => !([32, 33, 34, 35, 36, 1002, 1004, 1008]).contains q) = true := by
  decide

/-- **The search's first entry** (2034 to `B`: 2102 a column, 2118 a product, 2057 the index, `τ` the tag): term `t`
read, the delta's terms not empty. -/
theorem e2034_srch (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2034
      (BaseB rt S σ0 m0 a c2034 (Q2034 bks i j t)) g st (rtRel σ0.own))
    {B : Cut2} {Q' : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} {τ : Nat}
    (hτ : τ < 3) (hQ : ∀ σ L g d, SrchQ bks i j t 0 τ L g d → Q' σ L g d) (hrs : B.rs = rsF ++ [(118, 48)])
    (hpos : B.rs.all (0 < ·.2) = true) (hborn : (List.range' 7 (B.rs.length - 7)).all B.born.contains = true)
    (hbd : B.bounds = alignF ++ []) (hal : B.aliases = [(Sym.bin .add .W64 (.var 40) (.var 41), 7, 0)])
    {lf : Leaf} (hok : leafOk c2034 (.edge B 7 (some srchσ) (some coefW)) lf = true) {st' : MachineState}
    (hl : lf.Holds (c2034.envAt k g st.data) k st') (hn : g 32 ≠ 0)
    (htag : (c2034.envAt k g st.data).load 7 0 8 = BitVec.ofNat 64 τ) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) B (BaseB rt S σ0 m0 a B Q')
      (gOf (sigmaOf c2034 B lf.S) (c2034.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrsA : c2034.rs = rsF ++ [(117, 48)] := rfl
  refine edge_step h hS hA hrsA rfl hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, hL, hC, hV, h32, h31, -, hb7, hs, hc⟩ :=
    at2034 (k := k) hq
  subst hL
  have hnw : ∀ x ∈ Ld ++ Lf ++ L1, NoWrap x.1 x.2 := fun x hx => (hs'.2.2.1.2 x hx).2.1.2.1
  set g' := gOf (sigmaOf c2034 B lf.S) (c2034.envAt k g st.data) with hg'
  have gv : ∀ q, g' q = (sv srchσ q).eval (c2034.envAt k g st.data) := fun q => by rw [hg', gOf_sv hσ]
  have hkp : ∀ q ∈ deltaCG ++ [1034, 1035, 1036], g' q = g q := keepG hσ (c2034.envAt k g st.data) keep2034.1
  obtain ⟨hC', hV'⟩ := hC.keepV hV hkp hnw hk
  obtain ⟨⟨hDs, hD48, -, -⟩, h36⟩ := hV
  have hpos0 : 0 < (dts bs j t).size := Nat.pos_of_ne_zero fun h0 => hn (by rw [h32, h36, h0]; rfl)
  have g40 : g' 40 = g' 1035 := by rw [gv 40, hkp 1035 (by simp)]; exact h31
  have g118 : g' 118 = off (g' 1035) (48 * 0) := by
    rw [gv 118, hkp 1035 (by simp), ← h31]
    exact add_eq _ _
  have hent := hV'.1.entry (fun x hx => hnw x (by simp [hx])) (e := 0) (by rw [hkp 1034 (by simp)]; omega)
  rw [← g118] at hent
  refine ⟨(reg1 hrs (L := Ld ++ Lf ++ L1) (by
      obtain ⟨x, hx, h1, h2⟩ := hent
      exact ⟨x, by simp [hx], h1, h2⟩)).1, (reg1 hrs (L := Ld ++ Lf ++ L1) (by
      obtain ⟨x, hx, h1, h2⟩ := hent
      exact ⟨x, by simp [hx], h1, h2⟩)).2,
    alias_add hrs hal (by rw [g118, gv 40, gv 41, hkp 1035 (by simp), ← h31]; exact rfl), (fun _ hq => by cases hq),
    hQ _ _ _ _ ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, rfl, hC', hV',
      tag_of_srcW hs htag hτ, ⟨(gv 1004).trans (hc 0 (by decide)), (gv 1008).trans (hc 1 (by decide)),
        (gv 1002).trans (hc 2 (by decide))⟩, by rw [gv 34, gv 37, gv 33]; exact hs,
      by rw [gv 36]; show (c2034.envAt k g st.data).base 7 + BitVec.ofInt 64 0 = _; rw [hb7]; exact BitVec.add_zero _,
      g40, by rw [gv 35]; exact h32.trans h36,
      by rw [gv 31]; exact nbytes_eval (x := .var 32) (h32.trans h36) (by omega),
      hpos0, gv 32, gv 41, by rw [g118], fun _ _ hk0 => absurd hk0 (Nat.not_lt_zero _)⟩⟩

/-- **The delta's terms empty** (2034 to 2064): term `t` new. -/
theorem e2034_2064 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2034
      (BaseB rt S σ0 m0 a c2034 (Q2034 bks i j t)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c2034 l2034_2064 lf = true) {st' : MachineState}
    (hl : lf.Holds (c2034.envAt k g st.data) k st') (hn : g 32 = 0) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2064 (BaseB rt S σ0 m0 a c2064 (Q2064 bks i j t))
      (gOf (sigmaOf c2034 c2064 lf.S) (c2034.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrsA : c2034.rs = rsF ++ [(117, 48)] := rfl
  have hrs : c2064.rs = rsF ++ [] := (List.append_nil _).symm
  have hpos : c2064.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c2064.rs.length - 7)).all c2064.born.contains = true := by decide
  have hbd : c2064.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA rfl hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, hL, hC, hV, h32, h31, -, hb7, hs, hc⟩ :=
    at2034 (k := k) hq
  subst hL
  have hnw : ∀ x ∈ Ld ++ Lf ++ L1, NoWrap x.1 x.2 := fun x hx => (hs'.2.2.1.2 x hx).2.1.2.1
  set g' := gOf (sigmaOf c2034 c2064 lf.S) (c2034.envAt k g st.data) with hg'
  have gv : ∀ q, g' q = (sv [(32, .load 7 16 8), (33, .load 7 0 8), (34, .var 32), (35, .ptr 7 0),
      (36, .load 7 8 8), (1002, .load 7 40 8), (1004, .load 7 24 8), (1008, .load 7 32 8)] q).eval
      (c2034.envAt k g st.data) := fun q => by rw [hg', gOf_sv hσ]
  have hkp : ∀ q ∈ deltaCG ++ [1034, 1035, 1036], g' q = g q := keepG hσ (c2034.envAt k g st.data) keep2034.2
  obtain ⟨hC', hV'⟩ := hC.keepV hV hkp hnw hk
  obtain ⟨⟨hDs, hD48, -, -⟩, h36⟩ := hV
  have h0 : (dts bs j t).size = 0 := ofNat_inj (v := 0) (by omega) (by decide) (h36.symm.trans (h32.symm.trans hn))
  exact ⟨(reg0 (L := Ld ++ Lf ++ L1) hrs).1, (reg0 (L := Ld ++ Lf ++ L1) hrs).2, (fun _ hq => by cases hq),
    (fun _ hq => by cases hq), ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, rfl, hC', hV',
      ⟨(gv 1004).trans (hc 0 (by decide)), (gv 1008).trans (hc 1 (by decide)), (gv 1002).trans (hc 2 (by decide))⟩,
      by rw [gv 33, gv 36, gv 32]; exact hs,
      by rw [gv 35]; show (c2034.envAt k g st.data).base 7 + BitVec.ofInt 64 0 = _; rw [hb7]; exact BitVec.add_zero _,
      by rw [gv 34, h0]; exact hn, fun _ hk0 => absurd hk0 (by omega)⟩,
    by rw [gv 31, hkp 1035 (by simp)]; exact h31⟩

end

end

end ProverAsm.Bus.X64.Balance.Steps
