module

public import ProverX64V3Clmul.Whir.Project.Body.FinRange
public import ProverX64V3Clmul.Whir.AdjacentDots.State
public import ProverX64V3Clmul.Whir.LanesDot.State
import all ProverX64V3Clmul.Whir.Project.Body.FinWalks
import all ProverX64V3Clmul.Whir.Project.Body.FinChecks

/-!
# The closure of `Terms::project`: a claim's sum in the finish

- `eights`: the products of eight entries a turn, unreduced: `AtDn` after the eights.
- `reduce`: the reduction. `tail`: the products that are left, each reduced. Then `AtSu`: the sum is the model's.
- `row_add`: the sum goes to the claim's entry of the row. `claim`: one claim.
-/

namespace ProverX64V3Clmul.Whir.Project.Body.Fin

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk ProverX64V3Clmul.Whir.Kernels
open ProverX64V3Clmul.Whir.ChunkWalk
open ProverX64V3Clmul.Whir.LanesDot (dotU uW dotT endC6_sound den_dotT dotU_congr dotU_add cnt cnt_ev mn mn_ev pastB past_ev)
open ProverX64V3Clmul.Whir.Slots (lookN tabOf_sound tabsC_end isZero isZero_ev)
open ProverX64V3Clmul.Whir.AdjacentDots (limbN_g den1)
open ProverX64V3Clmul.KeccakGkr.RowsSums (limbN inG den)
open ProverAsm.Field.Lanes (red spill tabV)
open ProverAsm.Model.Whir.StackOpen (Projection)

@[expose] public section

section
variable [Kraken.Labels] (y : Project.Lay) (t : Nat) (o : BitVec 64) (b : Pt) (Q : Projection)

/-- The eight entries and the eight dots of turn `k` are known. -/
structure AtEiR (p i k : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  ei : AtEi y t o b Q p i k g d
  v166 : g 166 = y.gp + BitVec.ofNat 64 (24 * (gA y Q (clm y p i) + 8 * k))
  v167 : g 167 = b.q + BitVec.ofNat 64 (24 * (qA y t Q p (clm y p i) + 8 * k))
  nF : ∀ q < 8, ∀ l < 3, g (100 + 3 * q + l) = limb (cF y Q (clm y p i) (8 * k + q)) l
  nG : ∀ q < 8, ∀ l < 3, g (124 + 3 * q + l) = limb (cG y Q p (clm y p i) (8 * k + q)) l

/-- The sum of the first `n` products. -/
def part (p c n : Nat) : E := ∑ i ∈ Finset.range n, cF y Q c i * cG y Q p c i

/-- **The claim's reduced sum.** -/
structure AtSu (p i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  cl : AtCl y t o b Q p i (rowC y Q p i) g d
  v96 : g 96 = BitVec.ofNat 64 (clm y p i)
  lt : cLo y Q (clm y p i) < cHi y Q (clm y p i)
  sum : ∀ l < 3, g (174 + l) = limb (cSum y Q p (clm y p i)) l

/-- **Product `j` after the eights.** -/
structure AtTl (p i j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  cl : AtCl y t o b Q p i (rowC y Q p i) g d
  v96 : g 96 = BitVec.ofNat 64 (clm y p i)
  lt : cLo y Q (clm y p i) < cHi y Q (clm y p i)
  v168 : g 168 = y.gp + BitVec.ofNat 64 (24 * (gA y Q (clm y p i) + 8 * (nM y Q (clm y p i) / 8)))
  v169 : g 169 = b.q + BitVec.ofNat 64 (24 * (qA y t Q p (clm y p i) + 8 * (nM y Q (clm y p i) / 8)))
  hj : j < nM y Q (clm y p i) % 8
  v170 : (g 170).toNat = j
  v171 : (g 171).toNat = nM y Q (clm y p i) % 8 - j
  sum : ∀ l < 3, g (174 + l) = limb (part y Q p (clm y p i) (8 * (nM y Q (clm y p i) / 8) + j)) l

/-- Its entry and its dot are regions. -/
structure AtTlR (p i j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  tl : AtTl y t o b Q p i j g d
  v172 : g 172 = y.gp + BitVec.ofNat 64 (24 * (gA y Q (clm y p i) + 8 * (nM y Q (clm y p i) / 8) + j))
  v173 : g 173 = b.q + BitVec.ofNat 64 (24 * (qA y t Q p (clm y p i) + 8 * (nM y Q (clm y p i) / 8) + j))

end

end

public section

/-! ## The numbers of a claim -/

section
variable {y : Project.Lay} {t : Nat} {Q : Projection} {p c : Nat}

theorem nums_c (n : Nums y t) (S : Sh y t Q) (hp : p < y.P) (hc : c < y.T.ranges.length) (h : cLo y Q c < cHi y Q c) : gA y Q c + nM y Q c ≤ y.T.gamma.size ∧
    qA y t Q p c + nM y Q c ≤ y.P * len y t ∧ nM y Q c ≤ len y t ∧ len y t < 2 ^ 58 ∧ y.T.gamma.size < 2 ^ 61 ∧ y.P * len y t < 2 ^ 58 := by
  have n1 := n.lohi; have n2 := n.hiB; have n3 := n.gam; have n6 := S.gam; have n7 := n.PB
  have hlen : Body.hi y t = lo y t + Body.len y t := by unfold Body.len; omega
  have hcB : c * nB y + nB y ≤ y.T.gamma.size := by rw [n6, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc
  have hpl : p * Body.len y t + Body.len y t ≤ y.P * Body.len y t := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hp
  have hB : nB y ≤ nB y * y.P := Nat.le_mul_of_pos_right _ n.P0
  have hPl : y.P * len y t ≤ nB y * y.P := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
  have h1 : lo y t ≤ cLo y Q c := by unfold cLo; rw [S.start]; exact Nat.le_max_right _ _
  have h2 : cHi y Q c ≤ Body.hi y t := by unfold cHi; rw [S.start, S.len, ← hlen]; exact Nat.min_le_right _ _
  unfold gA qA nM
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem cF_get {i j : Nat} : y.T.gamma.getD (gA y Q c + i + j) 0 = cF y Q c (i + j) := by
  unfold gA cF nB; rw [Nat.add_assoc]
theorem cG_get (S : Sh y t Q) {i j : Nat} : Q.q.getD (qA y t Q p c + i + j) 0 = cG y Q p c (i + j) := by
  unfold qA cG; rw [S.len, S.start, Nat.add_assoc]

theorem part_all : part y Q p c (nM y Q c) = cSum y Q p c := rfl

end

variable [Host] {x : Fx} {k kf ka kd : Nat} {y : Project.Lay} {t : Nat} {o : BitVec 64} {b : Pt} {Q : Projection} {p i j : Nat} {R : Array E} {g : Nat → BitVec 64} {st : MachineState}

/-- **Dots of a pattern** in their block. -/
theorem dots (A : AtF y t o b Q R g st.data) {i n : Nat} (hi : i + n ≤ y.P * len y t) (hn : 0 < n) : Bl (six y t b) (b.q + BitVec.ofNat 64 (24 * i)) (24 * n) ∧
    ∀ j < n, ∀ l < 3, W8 st.data.dmem (b.q + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 (24 * j + 8 * l)) (limb (Q.q.getD (i + j) 0) l) := by
  refine ⟨Bl.part (five_six _ mem_q) (by show _ ≤ 24 * (y.P * len y t); omega) (by omega), fun j hj l hl ↦ ?_⟩
  have := A.pj.q (i + j) (by omega) l hl
  rwa [shift_add, show 24 * i + (24 * j + 8 * l) = 24 * (i + j) + 8 * l by omega]

theorem clm_lt (T : Tk x k kf ka kd y t o) (A : AtCl y t o b Q p i R g st.data) : clm y p i < y.T.ranges.length :=
  (Sh.of T A.f.pj).clm p A.hp _ (by unfold clm; rw [List.getD_eq_getElem _ _ A.hi]; exact List.getElem_mem A.hi)

/-! ## The eights -/

/-- The offset of a turn. -/
theorem off192 {E : Env} {n : Nat} (h : (E.vars 162).toNat = n) : o192.eval E = BitVec.ofNat 64 (192 * n) := by
  have e : nv E o192 = 192 * n := by unfold o192; num_simp; rw [h]; omega
  rw [nv_eval _ (by unfold o192; num_simp), e]

omit [Host] in
theorem w4249 : (c4249.words.all fun w ↦ !(Nat.ble 33 w.r) || eltW.contains w) = true ∧
    openOk c4249p c4249 (166 :: 167 :: List.range' 100 48) ((List.range 24).map (fun j ↦ (33, 8 * j)) ++ (List.range 24).map fun j ↦ (34, 8 * j)) = true := by decide +kernel

theorem ei_open (T : Tk x k kf ka kd y t o) (H : HAt x k c4249p (six y t b) (AtEi y t o b Q p i j) g st) : ∃ g', HAt x k c4249 (six y t b) (AtEiR y t o b Q p i j) g' st := by
  have A := H.p
  have D := A.dn
  have S := Sh.of T D.cl.f.pj
  have hk := A.hk
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := nums_c T.nums S D.cl.hp (clm_lt T D.cl) D.lt
  obtain ⟨i1, w1⟩ := Tk.gamW T (i := gA y Q (clm y p i) + 8 * j) (n := 8) (by omega) (by decide)
  obtain ⟨i2, w2⟩ := dots D.cl.f (i := qA y t Q p (clm y p i) + 8 * j) (n := 8) (by omega) (by decide)
  have w1 : ∀ q < 8, ∀ l < 3, W8 st.data.dmem (y.gp + BitVec.ofNat 64 (24 * (gA y Q (clm y p i) + 8 * j)) + BitVec.ofNat 64 (24 * q + 8 * l)) (limb (cF y Q (clm y p i) (8 * j + q)) l) := fun q hq l hl ↦ by
    have := w1 q hq l hl; rw [cF_get] at this; exact Hp.readW H.hp T.ok i1 (i := 24 * q + 8 * l) (by omega) this
  have w2 : ∀ q < 8, ∀ l < 3, W8 st.data.dmem (b.q + BitVec.ofNat 64 (24 * (qA y t Q p (clm y p i) + 8 * j)) + BitVec.ofNat 64 (24 * q + 8 * l)) (limb (cG y Q p (clm y p i) (8 * j + q)) l) := fun q hq l hl ↦ by
    have := w2 q hq l hl; rwa [cG_get S] at this
  refine H.opens T.ok (166 :: 167 :: List.range' 100 48) ((List.range 24).map (fun j ↦ (33, 8 * j)) ++ (List.range 24).map fun j ↦ (34, 8 * j))
    (fun v ↦ if v = 166 then y.gp + BitVec.ofNat 64 (24 * (gA y Q (clm y p i) + 8 * j)) else if v = 167 then b.q + BitVec.ofNat 64 (24 * (qA y t Q p (clm y p i) + 8 * j)) else
      if v < 124 then limb (cF y Q (clm y p i) (8 * j + (v - 100) / 3)) ((v - 100) % 3) else limb (cG y Q p (clm y p i) (8 * j + (v - 124) / 3)) ((v - 124) % 3)) w4249.2
    (T.good (W := []) (rd := [(166, 192)]) (ow := [(167, 192)]) (al := [(.bin .add .W64 (.var 160) o192, 33, 0), (.bin .add .W64 (.var 161) o192, 34, 0)]) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl
      fun g d _ A ↦ ⟨A.ei.dn.cl.f.gh, fun q hq ↦ ?_, fun q hq ↦ ?_, List.pairwise_singleton _ _, fun q hq ↦ ?_⟩) (fun g' hg ↦ ?_) fun g' hg w hw hx u hu ↦ ?_
  · obtain rfl := List.mem_singleton.mp hq; show In _ (g 166) 192; rw [A.v166]; exact i1
  · obtain rfl := List.mem_singleton.mp hq; show Bl _ (g 167) 192; rw [A.v167]; exact i2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · refine ⟨(166, 192), rfl, by decide, ?_⟩
      show BinOp.apply .add .W64 (g 160) (o192.eval _) = g 166 + 0#64
      rw [add64, off192 A.ei.v162, A.v166, A.ei.dn.v160, shift_add, BitVec.add_zero]; congr 2; omega
    · refine ⟨(167, 192), rfl, by decide, ?_⟩
      show BinOp.apply .add .W64 (g 161) (o192.eval _) = g 167 + 0#64
      rw [add64, off192 A.ei.v162, A.v167, A.ei.dn.v161, shift_add, BitVec.add_zero]; congr 2; omega
  · have hmem : ∀ v, v ∈ (166 :: 167 :: List.range' 100 48) ↔ v = 166 ∨ v = 167 ∨ 100 ≤ v ∧ v < 148 := fun v ↦ by simp [List.mem_range'_1]
    have k0 : ∀ v, ¬ (v = 166 ∨ v = 167 ∨ 100 ≤ v ∧ v < 148) → g' v = g v := fun v hv ↦ by rw [hg, ite_eq_right (by rw [hmem]; exact hv)]
    have k1 : ∀ v, (v = 166 ∨ v = 167 ∨ 100 ≤ v ∧ v < 148) → g' v = _ := fun v hv ↦ by rw [hg, ite_eq_left ((hmem v).2 hv)]
    have hkeep : ∀ v ∈ [93, 94, 195, 196, 201, 95, 200, 96, 160, 161, 164, 165], g' v = g v := fun v hv ↦ k0 v (by revert hv; simp; omega)
    have gq : ∀ q < 8, ∀ l < 3, g' (100 + 3 * q + l) = limb (cF y Q (clm y p i) (8 * j + q)) l := fun q hq l hl ↦ by
      rw [k1 _ (by omega)]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show (100 + 3 * q + l - 100) / 3 = q by omega, show (100 + 3 * q + l - 100) % 3 = l by omega]
    have gq' : ∀ q < 8, ∀ l < 3, g' (124 + 3 * q + l) = limb (cG y Q p (clm y p i) (8 * j + q)) l := fun q hq l hl ↦ by
      rw [k1 _ (by omega)]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), show (124 + 3 * q + l - 124) / 3 = q by omega, show (124 + 3 * q + l - 124) % 3 = l by omega]
    exact ⟨⟨D.to hkeep ⟨fun v h1 h2 ↦ (k0 v (by omega)).trans (D.cl.f.gh v h1 h2), D.cl.f.pj, D.cl.f.sz, D.cl.f.row⟩ fun v hv ↦ by rw [k0 _ (by omega)]; exact D.acc v hv,
      hk, by rw [k0 _ (by omega)]; exact A.v162, by rw [k0 _ (by omega)]; exact A.v163⟩, by rw [k1 _ (by omega)]; rfl, by rw [k1 _ (by omega)]; rfl, gq, gq'⟩
  · have hmem : ∀ v, v ∈ (166 :: 167 :: List.range' 100 48) ↔ v = 166 ∨ v = 167 ∨ 100 ≤ v ∧ v < 148 := fun v ↦ by simp [List.mem_range'_1]
    have k1 : ∀ v, (v = 166 ∨ v = 167 ∨ 100 ≤ v ∧ v < 148) → g' v = _ := fun v hv ↦ by rw [hg, ite_eq_left ((hmem v).2 hv)]
    have hw' := List.all_eq_true.mp w4249.1 w hw
    have h33 : Nat.ble 33 w.r = true := by
      simp only [List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq] at hx
      rw [Nat.ble_eq]; rcases hx with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> omega
    rw [h33] at hw'
    simp only [Bool.not_true, Bool.false_or, List.contains_eq_mem, decide_eq_true_eq, eltW, List.mem_append, List.mem_map, List.mem_range] at hw'
    have e1 : (c4249.envAt k g' st.data).base 33 = y.gp + BitVec.ofNat 64 (24 * (gA y Q (clm y p i) + 8 * j)) := (rs_base (p := (166, 192)) rfl).trans (by show g' 166 = _; rw [k1 _ (by omega)]; rfl)
    have e2 : (c4249.envAt k g' st.data).base 34 = b.q + BitVec.ofNat 64 (24 * (qA y t Q p (clm y p i) + 8 * j)) := (rs_base (p := (167, 192)) rfl).trans (by show g' 167 = _; rw [k1 _ (by omega)]; rfl)
    rcases hw' with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · show st.data.dmem.get? ((c4249.envAt k g' st.data).base 33 + BitVec.ofNat 64 (8 * v + u)) = some (NativeRustcX64.Sym.byteOf (g' (100 + v)) u)
      rw [e1, k1 _ (by omega)]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show 100 + v - 100 = v by omega, ← (w1 (v / 3) (by omega) (v % 3) (by omega)).get hu, show 24 * (v / 3) + 8 * (v % 3) = 8 * v by omega]
    · show st.data.dmem.get? ((c4249.envAt k g' st.data).base 34 + BitVec.ofNat 64 (8 * v + u)) = some (NativeRustcX64.Sym.byteOf (g' (124 + v)) u)
      rw [e2, k1 _ (by omega)]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), show 124 + v - 124 = v by omega, ← (w2 (v / 3) (by omega) (v % 3) (by omega)).get hu, show 24 * (v / 3) + 8 * (v % 3) = 8 * v by omega]

omit [Host] in
theorem look54 {g : Nat → BitVec 64} : ∀ j l, lookN 54 [] j = some l → g j = den (limbN (inG g)) l := fun j l hj ↦ by
  unfold lookN at hj
  split at hj
  · cases hj
    rw [den1, limbN_g]
    exact congrArg g (by omega)
  · cases hj

omit [Host] in
/-- **The sums with eight products more**, from the terms of the code's words. -/
theorem eight_acc [Kraken.Labels] {V : Env} {σ : List (Nat × Sym)} (hσ : Slots.tabsC 54 (LanesDot.endC6 148 fun i ↦ dotT 8 48 i 8) [(σ, List.range' 148 6)] [] = true) {F G : Nat → E} {n : Nat}
    (hF : ∀ q < 8, ∀ l < 3, V.vars (100 + 3 * q + l) = limb (F (n + q)) l) (hG : ∀ q < 8, ∀ l < 3, V.vars (124 + 3 * q + l) = limb (G (n + q)) l)
    (ha : ∀ j < 6, V.vars (148 + j) = acW F G n j) {j : Nat} (hj : j < 6) : gOf σ V (148 + j) = acW F G (n + 8) j := by
  obtain ⟨l, h1, h2⟩ := endC6_sound (tabsC_end hσ 1 rfl) hj
  rw [tabOf_sound (env := V) look54 h1, h2, den_dotT (u := dotU (fun j ↦ e3 (F j)) (fun j ↦ e3 (G j)) n) ((limbN_g V.vars _).trans ((congrArg V.vars (by omega)).trans (ha j hj))) hj 8]
  have e : ∀ {b : Nat} {f : Nat → E} (_ : ∀ q < 8, ∀ l < 3, V.vars (100 + 3 * (b + q) + l) = limb (f (n + q)) l), ∀ q < 8, inG V.vars (b + q) = e3 (f (n + q)) := fun h q hq ↦ by
    show (⟨_, _, _⟩ : ProverAsm.FieldE.F192) = ⟨_, _, _⟩
    have h0 := h q hq 0 (by decide); have h1 := h q hq 1 (by decide); have h2 := h q hq 2 (by decide)
    rw [← h0, ← h1, ← h2, Nat.add_right_comm 100 _ 1, Nat.add_right_comm 100 _ 2]; rfl
  rw [dotU_congr (F' := fun q ↦ e3 (F (n + q))) (G' := fun q ↦ e3 (G (n + q))) (fun q hq ↦ by have := e (b := 0) (fun q hq l hl ↦ by rw [Nat.zero_add]; exact hF q hq l hl) q hq; rwa [Nat.zero_add] at this)
    (fun q hq ↦ e (b := 8) (fun q hq l hl ↦ by rw [show 100 + 3 * (8 + q) + l = 124 + 3 * q + l by omega]; exact hG q hq l hl) q hq), dotU_add]
  rfl

omit [Host] in
theorem v4429 : rv E4429.S1 .r8 = .bin .add .W64 (.var 160) (pastB 164) ∧ rv E4429.S1 .r9 = .bin .add .W64 (.var 161) (pastB 165) ∧ rv E4429.S1 .rcx = mn (cnt 165) (cnt 164) ∧
    keepsG [93, 94, 195, 196, 201, 95, 200, 96, 160, 161, 164, 165] f4249 = true ∧ keepsG [93, 94, 195, 196, 201, 95, 200, 96, 160, 161, 164, 165] (sumsS E4249.S1) = true ∧
    keepsG [93, 94, 195, 196, 201, 95, 200, 96] (sumS E4429.S0) = true ∧ keepsG [93, 94, 195, 196, 201, 95, 200, 96] f4429c = true ∧
    keepsG [93, 94, 195, 196, 201, 95, 200, 96, 168, 169] f4468 = true ∧ keepsG [93, 94, 195, 196, 201, 95, 200, 96, 168, 169] (sumS E4468.S0) = true := by decide +kernel

omit [Host] in
theorem same4249 : ∀ j < 6, sv f4249 (148 + j) = sv (sumsS E4249.S0) (148 + j) := by decide +kernel

/-- **A turn of eight products.** -/
theorem ei_step (T : Tk x k kf ka kd y t o) (H : HAt x k c4249 (six y t b) (AtEiR y t o b Q p i j) g st) :
    Eventually (x.c.tr (six y t b ++ x.old)) (fun st' ↦ (∃ g', HAt x k c4249p (six y t b) (AtEi y t o b Q p i (j + 1)) g' st') ∨
      ∃ g', HAt x k c4429 (six y t b) (AtDn y t o b Q p i (8 * (nM y Q (clm y p i) / 8))) g' st') st := by
  have A := H.p
  have D := A.ei.dn
  have n := T.nums
  have hk := A.ei.hk
  have v163 := A.ei.v163
  have v162 := A.ei.v162
  have hc := clm_lt T D.cl
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := nums_c n (Sh.of T D.cl.f.pj) D.cl.hp hc D.lt
  have n5 := n.nT
  have n4 := n.rg
  have v53 := (D.cl.f.gh.nv n).v53
  have v96 : (g 96).toNat = clm y p i := by rw [D.v96]; exact ChunkWalk.toNat_ofNat_of (by omega)
  have hF : ∀ q < 8, ∀ l < 3, (c4249.envAt k g st.data).vars (100 + 3 * q + l) = limb (cF y Q (clm y p i) (8 * j + q)) l := A.nF
  have hG : ∀ q < 8, ∀ l < 3, (c4249.envAt k g st.data).vars (124 + 3 * q + l) = limb (cG y Q p (clm y p i) (8 * j + q)) l := A.nG
  have cnd : ∀ v, (SBool.not (.cmp .eq .W64 (.bin .sub .W64 (.var 163) (.lit 1)) (.lit 0))).eval (c4249.envAt k g st.data) = v → (v = false ↔ j + 1 = nM y Q (clm y p i) / 8) := fun v h ↦ by
    have hok : okB (c4249.envAt k g st.data) (.not (.cmp .eq .W64 (.bin .sub .W64 (.var 163) (.lit 1)) (.lit 0))) := by num_simp; omega
    cases v with
    | true => have c := condT h hok; num_at c; exact ⟨fun h ↦ (by cases h), fun _ ↦ absurd ‹_› (by omega)⟩
    | false => have c := condF h hok; num_at c; exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩
  refine H.walkB T.ok T.pc (bs := frB) (fun q hq ↦ ?_) E4249 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · simp only [frB, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> exact H.aligned T.ok (by decide)
  · have c := mt (cnd _ hl.2.1.1).2 (by decide)
    have k4 := v4429.2.2.2.1
    refine .done _ (.inl ⟨_, H.to T.ok (gd0 T (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ h.dn.cl.f.gh) T.F hl g4249 fun _ hs ↦
      ⟨D.to (fun j hj ↦ keepsG_out k4 (.inr hj)) (D.cl.f.calm (keep_lo k4) hs) fun j' hj' ↦ ?_, by omega, ?_, ?_⟩⟩)
    · show (sv f4249 _).eval _ = _
      rw [same4249 j' hj']
      exact eight_acc s4249 hF hG D.acc hj'
    · show (BinOp.apply .add .W64 (g 162) (BitVec.ofNat 64 1)).toNat = _
      rw [add64, BitVec.toNat_add, v162, BitVec.toNat_ofNat]; omega
    · show (Sym.eval _ (.bin .sub .W64 (.var 163) (.lit 1))).toNat = _
      rw [nv_eval _ (by num_simp; omega)]; num_simp; rw [v163, BitVec.toNat_ofNat]; omega
  · have c := (cnd _ hl.2.1.2.1).1 rfl
    have k4 := v4429.2.2.2.2.1
    rw [← c]
    exact .done _ (.inr ⟨_, H.to T.ok (gd0 T (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ h.cl.f.gh) T.F hl g4249e fun _ hs ↦
      D.to (fun j hj ↦ keepsG_out k4 (.inr hj)) (D.cl.f.calm (keep_lo k4) hs) fun j' hj' ↦ eight_acc s4249b hF hG D.acc hj'⟩)
  · have c := condF hl.2.1.1 (by num_simp; omega)
    num_at c; omega

/-- **All eights of a claim.** -/
theorem eights (T : Tk x k kf ka kd y t o) : ∀ r j g st, r + j = nM y Q (clm y p i) / 8 → HAt x k c4249p (six y t b) (AtEi y t o b Q p i j) g st →
    Eventually (x.c.tr (six y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k c4429 (six y t b) (AtDn y t o b Q p i (8 * (nM y Q (clm y p i) / 8))) g' st') st
  | 0, _, _, _, hr, H => absurd H.p.hk (by omega)
  | r + 1, j, _, _, hr, H => by
    obtain ⟨g1, H1⟩ := ei_open T H
    refine (ei_step T H1).bindR fun st2 h2 ↦ ?_
    rcases h2 with ⟨g2, H2⟩ | h2
    · exact eights T r (j + 1) g2 st2 (by omega) H2
    · exact .done _ h2

/-! ## The reduction -/

omit [Host] in
/-- The lookup through a 32-bit register. -/
theorem shM_eval [Kraken.Labels] {E : Env} (h : Sym) : (shM h).eval E = spill (h.eval E >>> 60) := by
  have hn := nib_lt (h.eval E)
  have e : (Sym.un .trunc .W32 (shr60 h)).eval E = h.eval E >>> 60 := by
    show UnOp.apply .trunc .W32 ((shr60 h).eval E) = _
    rw [shr60_eval]
    generalize h.eval E >>> 60 = v at hn ⊢
    apply BitVec.eq_of_toNat_eq
    simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth]; omega
  have := shuf_at (env := E) (lm := [.un .trunc .W32 (shr60 h), .lit 0]) (fun j hj ↦ by
    interval_cases j
    · show (Sym.eval E (.un .trunc .W32 (shr60 h))).toNat < 16; rw [e]; exact hn
    · show (BitVec.ofNat 64 0).toNat < 16; decide) (j := 0) (by decide)
  rw [shM, this]
  show spill (Sym.eval E (.un .trunc .W32 (shr60 h))) = _
  rw [e]

/-- **The reduced sums are the limbs of the sum so far.** -/
theorem red_sum (D : AtDn y t o b Q p i j g st.data) {S : SState} {A : Cut2} (h1 : ∀ l < 2, acEq 4 (lane S .mm2 l) (redV (sh2 [.var 149, .var 151] l) (.var (148 + 2 * l)) (.var (149 + 2 * l))) = true)
    (h2 : acEq 4 (rv S .rbp) (redG (shM (.var 153)) (.var 152) (.var 153)) = true) {σ : List (Nat × Sym)} (hσ : ∀ l < 3, sv σ (174 + l) = sv (sumS S) (174 + l)) :
    ∀ l < 3, gOf σ (A.envAt k g st.data) (174 + l) = limb (part y Q p (clm y p i) j) l := fun l hl ↦ by
  show (sv σ _).eval _ = _
  have a : ∀ l < 3, red (g (148 + 2 * l)) (g (149 + 2 * l)) = limb (part y Q p (clm y p i) j) l := fun l hl ↦ by
    rw [D.acc (2 * l) (by omega), show 149 + 2 * l = 148 + (2 * l + 1) by omega, D.acc (2 * l + 1) (by omega)]; exact red_acW _ _ hl j
  rw [hσ l hl, ← a l hl]
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl
  · show (lane S .mm2 0).eval _ = _
    rw [acEq_eval _ _ _ (h1 0 (by decide)), redV_eval (h := .var (149 + 2 * 0)) (sh2_eval (h0 := .var 149) (h1 := .var 151) (j := 0) (by decide))]; rfl
  · show (lane S .mm2 1).eval _ = _
    rw [acEq_eval _ _ _ (h1 1 (by decide)), redV_eval (h := .var (149 + 2 * 1)) (sh2_eval (h0 := .var 149) (h1 := .var 151) (j := 1) (by decide))]; rfl
  · show (rv S .rbp).eval _ = _
    rw [acEq_eval _ _ _ h2, redG_eval (shM_eval _)]; rfl

/-- **After the eights**: the products that are left, or the sum. -/
theorem reduce (T : Tk x k kf ka kd y t o) (H : HAt x k c4429 (six y t b) (AtDn y t o b Q p i (8 * (nM y Q (clm y p i) / 8))) g st) :
    Eventually (x.c.tr (six y t b ++ x.old)) (fun st' ↦ (∃ g', HAt x k c4181p (six y t b) (AtSu y t o b Q p i) g' st') ∨ ∃ g', HAt x k c4468p (six y t b) (AtTl y t o b Q p i 0) g' st') st := by
  have D := H.p
  have hc := clm_lt T D.cl
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := nums_c T.nums (Sh.of T D.cl.f.pj) D.cl.hp hc D.lt
  have e4 : (c4429.envAt k g st.data).vars 164 = BitVec.ofNat 64 (nM y Q (clm y p i)) := ofN D.v164
  have e5 : (c4429.envAt k g st.data).vars 165 = BitVec.ofNat 64 (nM y Q (clm y p i)) := ofN D.v165
  have em := mn_ev (cnt_ev e5) (cnt_ev e4) (by omega)
  have cz := isZero_ev em (by omega)
  have keep : ∀ {L : List Nat} {σ : List (Nat × Sym)} {L' : List Nat}, keepsG L σ = true → (∀ j ∈ L', j ∈ L) → ∀ j ∈ L', gOf σ (c4429.envAt k g st.data) j = g j := fun h h' j hj ↦ keepsG_out h (.inr (h' j hj))
  obtain ⟨r1, r2, r3, -, -, k5, k6, -⟩ := v4429
  refine H.walk T.ok T.pc E4429 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · have c : nM y Q (clm y p i) % 8 = 0 := of_decide_eq_true (cz.symm.trans hl.2.1.1)
    refine .done _ (.inl ⟨_, H.to T.ok (gd0 T (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ h.cl.f.gh) T.F hl g4429e fun _ hs ↦
      ⟨D.cl.to (keep k5 (by decide)) (D.cl.f.calm (keep_lo k5) hs), by rw [keepsG_out k5 (.inr (by simp))]; exact D.v96, D.lt, fun l hl' ↦ ?_⟩⟩)
    rw [red_sum D (S := E4429.S0) (fun l hl ↦ (s4429 l hl).1) s4429b.1 (fun _ _ ↦ rfl) l hl', show 8 * (nM y Q (clm y p i) / 8) = nM y Q (clm y p i) by omega, part_all]
  · have c : ¬ nM y Q (clm y p i) % 8 = 0 := of_decide_eq_false (cz.symm.trans hl.2.1.1)
    refine .done _ (.inr ⟨_, H.to T.ok (gd0 T (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ h.cl.f.gh) T.F hl g4429c fun _ hs ↦
      ⟨D.cl.to (keep k6 (by decide)) (D.cl.f.calm (keep_lo k6) hs), by rw [keepsG_out k6 (.inr (by simp))]; exact D.v96, D.lt, ?_, ?_, by omega, rfl, ?_, fun l hl' ↦ ?_⟩⟩)
    · show (rv E4429.S1 .r8).eval _ = _
      rw [r1]
      show BinOp.apply .add .W64 (g 160) ((pastB 164).eval _) = _
      rw [add64, past_ev e4 (by omega), D.v160, shift_add]; congr 2; omega
    · show (rv E4429.S1 .r9).eval _ = _
      rw [r2]
      show BinOp.apply .add .W64 (g 161) ((pastB 165).eval _) = _
      rw [add64, past_ev e5 (by omega), D.v161, shift_add]; congr 2; omega
    · show ((rv E4429.S1 .rcx).eval _).toNat = _
      rw [r3, em, ChunkWalk.toNat_ofNat_of (by omega)]; rfl
    · exact red_sum D (S := E4429.S1) (fun l hl ↦ (s4429 l hl).2) s4429b.2 (by decide +kernel) l hl'

end

end ProverX64V3Clmul.Whir.Project.Body.Fin
