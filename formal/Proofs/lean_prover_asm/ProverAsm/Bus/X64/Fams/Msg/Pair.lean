module

public import ProverAsm.Bus.X64.Fams.Msg.Block
public import ProverAsm.Bus.X64.Fams.Msg.Body.W1s
public import ProverAsm.Bus.X64.Fams.Msg.Body.W1o
public import ProverAsm.Bus.X64.Fams.Msg.Body.W2s
public import ProverAsm.Bus.X64.Fams.Msg.Body.W2o
public import ProverAsm.Bus.X64.Fams.Msg.Body.W3s
public import ProverAsm.Bus.X64.Fams.Msg.Body.W3o
public import ProverAsm.Bus.X64.Fams.Msg.Body.W4s
public import ProverAsm.Bus.X64.Fams.Msg.Body.W4o
public import ProverAsm.Bus.X64.Fams.Msg.Body.W5s
public import ProverAsm.Bus.X64.Fams.Msg.Body.W5o
public import ProverAsm.Bus.X64.Fams.Msg.Body.W6s
public import ProverAsm.Bus.X64.Fams.Msg.Body.W6o
public import ProverAsm.Bus.X64.Fams.Msg.Body.W7
public import ProverAsm.Bus.X64.Fams.Msg.Body.W8
public import ProverAsm.Bus.X64.Fams.Msg.Body.W9
public import ProverAsm.Bus.X64.Rms.PairEnd

/-!
# `fold_and_message_scalar`'s task: a pair's body and its end

`round_message_scalar`'s pair (`Rms.Pair`, `Rms.PairEnd`) over the stage: the pair's loads
(`pair_loads4`) are `lo[idx]` (region 17), its first row (region 18, the stage's elements from
`8 (p - first)`), its second row (region 19, the stage's next four, or region 5, the identity row), so
that the pair's scalars are `famsV`'s (`famsV_get`). `mstep`: a walk with one leaf at the next cut,
its edge and facts checked. `body_step`: from `b501s` or `b501o` to `c759`. `c759_step`: the pair's
summand added to the accumulators (`Rms.sumAt_succ`); the next pair, or the block's end (`QE4`).
-/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.FoldWindow (gOf_low edgeOk2_low)
open ProverAsm.Bus.X64.Coarsen (add64 eq64)
open ProverAsm.Bus.X64.Rms (RD pairX σE keeps keeps_eval keeps_sub lkAll lkAll_eval Fh0 accG sumAt BlkW accInv_congr
  accInv_same accInv_ext accInv_step sumAt_succ fh0_has incr accSpec)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open ProverAsm.Model.Gkr
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0

set_option Elab.async false

@[expose] public section

/-- **The block's end** (`e1034`): the run's invariant from `p0`, the block's words, the accumulators
the block's terms. -/
def QE4 [Kraken.Labels] (pairs : Nat) (identityPairs : List (Nat × Nat)) (eq : SplitEq) (V : Array E)
    (index : Nat) (m0 : MachineData) (p0 : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  RunF pairs identityPairs eq V index m0 p0 g d ∧ BlkW 52 eq p0 g ∧ Rms.AccInv Fh0 g (sumAt eq V p0 (g 52).toNat)

/-- The body's cuts' dirty ranges: the frame's pushed words, the local area. -/
abbrev dirtyM : List (Nat × Nat × Nat) := [(0, 0, 48), (7, 0, 3784)]

theorem blkFG_lt : ∀ j ∈ blkFG, j < 200 := by decide
theorem accG_lt : ∀ j ∈ accG, j < 200 := by decide
theorem runFG_end : ∀ j ∈ runFG, j = 3 ∨ j ∈ loopG := by decide
theorem accSpec_msg (sec : Option Nat) (x : Nat → E) (e : E) :
    accSpec (msgArith sec x e) = accSpec (msgArith sec (fun _ => 0) 0) := rfl
theorem factsHold_sec (sec : Option Nat) (x : Nat → E) (e : E) (F : List (Nat × Fact RD)) (g : Nat → BitVec 64) :
    FactsHold (msgArith sec x e) F g ↔ FactsHold (msgArith none x e) F g := Iff.rfl

theorem fc759_acc : ∀ k < 4, ∀ c < 3, ∀ w < 2, ghostOf Fc759 (.acc k c w) = ghostOf Fh0 (.acc k c w) := by
  decide +kernel

end

/-! ## The pair's loads -/

public section
variable [Host] {rt : Runtime} {S pairs rows : Nat} {identity identityPairs : List (Nat × Nat)} {values : Array E} {r : E}
  {eq : SplitEq} {dst : BitVec 64} {index : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs pairs rows identity values r identityPairs eq dst index m0) m0)]

omit [Host] in
/-- The stage's element `e`. -/
theorem stage_el {g : Nat → BitVec 64} {d : MachineData} (tq : TQ pairs rows index m0 g)
    (mq : MQ values r identity index g d) {e : Nat} (he : e < 128) :
    EsAt d.dmem (stg g + BitVec.ofNat 64 (24 * e)) [stEl values r identity pairs rows index e] := by
  have := mq e he
  unfold stEl
  rwa [tq.2.1] at this

/-- The pair's first row: the stage's elements from `8 (p - first)`. -/
theorem row63 (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) {V : Array E}
    {p0 p : Nat} {g : Nat → BitVec 64} {d : MachineData} (hf : Fixed m0 48 g)
    (hK : BlkF pairs identityPairs eq V index m0 p0 p g d) :
    g 63 = stg g + BitVec.ofNat 64 (24 * (8 * (p - 16 * index))) := by
  rw [hK.r15, hK.run.lf.stage]
  exact stg_row (g3_index hpre hf) (hK.run.fst.trans hK.le)

/-- **The pair's loads**: `lo[idx]`'s limbs, the first row's scalars from the stage, the second row's
from the stage or the identity row. -/
theorem pair_loads4 (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) {A : Cut2} {two : Bool} (hAr : A.rs = baseRs 712 ++ (if two then pairS else pairO))
    {g : Nat → BitVec 64} {d : MachineData} (hB : Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d)
    (tq : TQ pairs rows index m0 g) (mq : MQ values r identity index g d) {p : Nat} {sec : Option Nat}
    (hsec : SecOk sec p rows) (h2 : sec = some 19 → two = true) (hp1 : 16 * index ≤ p)
    (hp2 : p < min (index * LayerState.pairsPerTask + LayerState.pairsPerTask) pairs)
    (hidx : p % 2 ^ eq.loBits < eq.lo.size) (h108 : g 108 = eqLo m0 + BitVec.ofNat 64 (24 * (p % 2 ^ eq.loBits)))
    (h109 : g 109 = stg g + BitVec.ofNat 64 (24 * (8 * (p - 16 * index))))
    (h110 : sec = some 19 → g 110 = g 109 + BitVec.ofNat 64 96) :
    ∀ rg o q, (msgArith sec (pairX (famsV values r identity pairs rows index) p)
        (eq.lo.getD (p % 2 ^ eq.loBits) 0)).load rg o = some q →
      (A.envAt k g d).load rg o 8 = lwk q.2.1 ((msgArith sec (pairX (famsV values r identity pairs rows index) p)
        (eq.lo.getD (p % 2 ^ eq.loBits) 0)).val q.1 q.2.2) := by
  have hp2' : p < 16 * index + 16 := by simp only [LayerState.pairsPerTask] at hp2; omega
  have lo := eq_bufs hpre
  have b17 : (A.envAt k g d).base 17 = g 108 := ProverAsm.Bus.X64.Rms.base_of (by rw [hAr]; cases two <;> rfl) g d
  have b18 : (A.envAt k g d).base 18 = g 109 := ProverAsm.Bus.X64.Rms.base_of (by rw [hAr]; cases two <;> rfl) g d
  intro rg o q h
  change msgLoad sec rg o = some q at h
  unfold msgLoad at h
  split_ifs at h with h17 h18 h19 <;> cases h
  · obtain ⟨rfl, ho, h8⟩ := h17
    show _ = lwk (o / 8) (eq.lo.getD (p % 2 ^ eq.loBits) 0)
    have := es_load hpre (by omega) (A := A) hB lo.1 (by simpa using lo.2.1) (i := p % 2 ^ eq.loBits)
      (by simpa using hidx) (rg := 17) (o := 0)
      (by rw [b17, h108, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]) (j := o / 8) (by omega)
    rw [show 0 + 8 * (o / 8) = o by omega] at this
    rw [this]
    simp [Array.getD, hidx]
  · obtain ⟨rfl, ho, h8⟩ := h18
    show _ = lwk (o % 24 / 8) (pairX (famsV values r identity pairs rows index) p (o / 24))
    have hc : o / 24 < 4 ∨ 2 * p + 1 < rows := .inl (by omega)
    rw [famsV_get hp1 hp2 (by omega)]
    simp only [hc, ↓reduceIte]
    have hb : (A.envAt k g d).base 18 + BitVec.ofNat 64 (24 * (o / 24)) =
        stg g + BitVec.ofNat 64 (24 * (8 * (p - 16 * index) + o / 24)) := by
      rw [b18, h109, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
    have := load_elem hb (stage_el tq mq (e := 8 * (p - 16 * index) + o / 24) (by omega)) (j := o % 24 / 8)
      (by omega)
    rwa [show 24 * (o / 24) + 8 * (o % 24 / 8) = o by omega] at this
  · obtain ⟨hs, ho, h8⟩ := h19
    show _ = lwk (o % 24 / 8) (pairX (famsV values r identity pairs rows index) p (4 + o / 24))
    rw [famsV_get hp1 hp2 (by omega)]
    rcases hsec with ⟨h19', hr⟩ | ⟨h5, hr⟩ | hn
    · rw [h19', Option.some.injEq] at hs
      subst hs
      have hc : 4 + o / 24 < 4 ∨ 2 * p + 1 < rows := .inr hr
      simp only [hc, ↓reduceIte]
      have b19 : (A.envAt k g d).base 19 = g 110 :=
        ProverAsm.Bus.X64.Rms.base_of (by rw [hAr, h2 h19']; rfl) g d
      have hb : (A.envAt k g d).base 19 + BitVec.ofNat 64 (24 * (o / 24)) =
          stg g + BitVec.ofNat 64 (24 * (8 * (p - 16 * index) + (4 + o / 24))) := by
        rw [b19, h110 h19', h109, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
          show 24 * (8 * (p - 16 * index)) + (96 + 24 * (o / 24)) = 24 * (8 * (p - 16 * index) + (4 + o / 24)) by
            omega]
      have := load_elem hb (stage_el tq mq (e := 8 * (p - 16 * index) + (4 + o / 24)) (by omega))
        (j := o % 24 / 8) (by omega)
      rwa [show 24 * (o / 24) + 8 * (o % 24 / 8) = o by omega] at this
    · rw [h5, Option.some.injEq] at hs
      subst hs
      have hc : ¬(4 + o / 24 < 4 ∨ 2 * p + 1 < rows) := by omega
      simp only [hc, ↓reduceIte]
      have hb : (A.envAt k g d).base 5 + BitVec.ofNat 64 (24 * (o / 24)) =
          (Kraken.label! onesL).toBitVec + BitVec.ofNat 64 (24 * (o / 24)) := by
        rw [base_of (show A.rs.take 17 = baseRs 712 by rw [hAr]; cases two <;> rfl) (by decide)]
        exact congrArg (· + _) (hB.lab 2 (by decide))
      have h1 : [(1 : E), 1, 1, 1][o / 24]? = some 1 := by
        have : o / 24 < 4 := by omega
        interval_cases (o / 24) <;> rfl
      have := load_elem hb (esAt_get (ones_at hpre hB) h1) (j := o % 24 / 8) (by omega)
      rwa [show 24 * (o / 24) + 8 * (o % 24 / 8) = o by omega] at this
    · rw [hn] at hs; cases hs

omit [Host] in
/-- The frame's and the local area's dirty ranges, covered across an edge that keeps their regions. -/
theorem cov_base {σ : List (Nat × Sym)} {A B : Cut2} {la lb : Nat} (hA : A.rs.take 17 = baseRs la)
    (hB : B.rs.take 17 = baseRs lb) (hAd : A.dirty = dirtyM) (hBd : B.dirty = dirtyM)
    (h17 : σ.lookup 17 = none) (h22 : σ.lookup 22 = none) : (A.dirty ++ limM).all (covered σ [] A B) = true := by
  have eA : A.rs = baseRs la ++ A.rs.drop 17 := by rw [← hA, List.take_append_drop]
  have eB : B.rs = baseRs lb ++ B.rs.drop 17 := by rw [← hB, List.take_append_drop]
  have b0 : B.rs[0]? = some (17, 56) := by rw [eB]; rfl
  have b7 : B.rs[7]? = some (22, lb) := by rw [eB]; rfl
  have f17 : findVar 17 A.rs = some 0 := by rw [eA]; rfl
  have f22 : findVar 22 A.rs = some 7 := by rw [eA]; rfl
  have s17 : sv σ 17 = .var 17 := by simp only [sv, h17, Option.getD_none]
  have s22 : sv σ 22 = .var 22 := by simp only [sv, h22, Option.getD_none]
  have r0 : rmap σ [] A.toCut B.toCut 0 = some 0 := by
    unfold rmap
    rw [show B.toCut.rs = B.rs from rfl, show A.toCut.rs = A.rs from rfl, b0]
    simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, s17, f17]
  have r7 : rmap σ [] A.toCut B.toCut 7 = some 7 := by
    unfold rmap
    rw [show B.toCut.rs = B.rs from rfl, show A.toCut.rs = A.rs from rfl, b7]
    simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, s22, f22]
  rw [hAd]
  simp [covered, hBd, r0, r7, limM]

/-- The pair's rows are in the stage. -/
theorem wr_pair (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 3840 ≤ S)
    {V : Array E} {p0 p : Nat} {g : Nat → BitVec 64} {d : MachineData} (hf : Fixed m0 48 g) (h22 : g 22 = g 17 - BitVec.ofNat 64 3784)
    (tq : TQ pairs rows index m0 g) (hK : BlkF pairs identityPairs eq V index m0 p0 p g d) :
    (∀ i < 96, C.Wr (g 63 + BitVec.ofNat 64 i)) ∧ ∀ i < 96, C.Wr (g 63 + BitVec.ofNat 64 96 + BitVec.ofNat 64 i) := by
  obtain ⟨hp1, hp16, -⟩ := pair_lt hpre tq hK
  obtain ⟨ts, -⟩ := stg_toNat hpre hS hf h22
  have hst := TaskPre.stack hpre.1
  have e : (g 63).toNat = (rspOf m0).toNat - 3120 + 24 * (8 * (p - 16 * index)) := by
    rw [row63 hpre hf hK, toNat_add_ofNat _ _ (by omega), ts]
  have e2 : (g 63 + BitVec.ofNat 64 96).toNat = (g 63).toNat + 96 := toNat_add_ofNat _ _ (by omega)
  exact ⟨wIn_kind (S := S) (labs := labRs) hpre.1 (by omega) (kd := .stk 48 3120) rfl (inK_stk hpre.1 (by omega) le_rfl (by omega) (by omega) (by omega)),
    wIn_kind (S := S) (labs := labRs) hpre.1 (by omega) (kd := .stk 48 3120) rfl (inK_stk hpre.1 (by omega) le_rfl (by omega) (by omega) (by omega))⟩

/-- **A step of the pair's body**: a walk from `A` with one leaf at `B`, its edge and facts checked. -/
theorem mstep (hp : Placed code k) (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) {A B : Cut2} {twoA twoB : Bool} {sA sB : Option Nat}
    (hAr : A.rs = baseRs 712 ++ (if twoA then pairS else pairO))
    (hBr : B.rs = baseRs 712 ++ (if twoB then pairS else pairO))
    (hAd : A.dirty = dirtyM) (hBd : B.dirty = dirtyM)
    (hBal : B.aliases = (.ptr 7 (-8), 8, 0) :: envAl ++ pairAl) (hBb : B.bounds = alignB ++ [])
    (h2 : sA = some 19 → twoA = true) (hsB : sB = sA ∨ sB = none)
    {F F' : List (Nat × Fact RD)} {lf : Leaf} {fresh pp : Nat} (hfresh : 200 ≤ fresh) (hpp : B.rs.length ≤ pp)
    (hw : run code jumpTargets [B.i] A.i A.S = some [lf]) (hstop : lf.stop = .at B.i)
    (hok : edgeOk2 (σAt lf.S B fresh) A B pp lf.S limM = true)
    (hf : factsOk (msgArith sA (fun _ => 0) 0) (σAt lf.S B fresh) F F' (fun _ _ _ => []) = true)
    {p0 p : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtM pairs rows identity values r identityPairs eq dst index S k m0 A
      (QB4 pairs rows identity values r identityPairs eq index m0 p0 p sA F) g st)
    (hAs : twoA = true → sA = some 19 := by decide)
    (hAw : wrIn A.toCut ([(17, 56), (5, 96), (22, 712), (22, 3784), (23, 8)] ++
      (if twoA then [(109, 96), (110, 96)] else [(109, 96)])) = true := by decide) :
    Eventually C.tr (fun st' => ∃ g', AtM pairs rows identity values r identityPairs eq dst index S k m0 B
      (QB4 pairs rows identity values r identityPairs eq index m0 p0 p sB F') g' st' ∧ g' 42 = g 42) st := by
  obtain ⟨hB, tq, mq, hK, hidx, h108, h109, h110, hsec, hF, hacc⟩ := hA.p
  have hfx := hA.fixed
  obtain ⟨hp1, hp16, -⟩ := pair_lt hpre tq hK
  have hp2 : p < min (index * LayerState.pairsPerTask + LayerState.pairsPerTask) pairs := by
    have := hK.lt; have := hK.run.eW; have := tq.1
    have hb : (g 52).toNat ≤ (g 42).toNat := by rw [hK.w.bend]; exact eq.blockEnd_le _ _
    omega
  have hA17 : A.rs.take 17 = baseRs 712 := by rw [hAr]; cases twoA <;> rfl
  have hB17 : B.rs.take 17 = baseRs 712 := by rw [hBr]; cases twoB <;> rfl
  refine At2.walkWr hp hA (wr_at hS hfx hB _ hAw fun q hq => by
      obtain ⟨w1, w2⟩ := wr_pair (C := C) hpre hS hfx hB.g22 tq hK
      have q1 : ∀ i < 96, C.Wr (g 109 + BitVec.ofNat 64 i) := by rw [h109]; exact w1
      cases twoA with
      | false => rw [List.mem_singleton.mp hq]; exact q1
      | true =>
        simp only [ite_true, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact q1
        · show ∀ i < 96, C.Wr (g 110 + BitVec.ofNat 64 i)
          rw [h110 (hAs rfl)]; exact w2) hw ⟨by show Stop.RetOk _ _ lf.stop; rw [hstop]; trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  rw [hstop] at hpc
  set σ := σAt lf.S B fresh
  set env := A.envAt k g st.data
  have hn : ∀ j < 200, σ.lookup j = none := fun j hj =>
    lookup_none_of_keys (fun q hq => le_trans hfresh (σAt_keys q hq)) hj
  have low : ∀ j < 200, gOf σ env j = g j := fun j hj => by rw [gOf_none (hn j hj)]; rfl
  have hk4 : keeps σ [22, 32, 33, 60] = true := by
    simp only [ProverAsm.Bus.X64.Rms.keeps, List.all_cons, List.all_nil, hn 22 (by decide), hn 32 (by decide), hn 33 (by decide),
      hn 60 (by decide)]; rfl
  obtain ⟨tq', mq'⟩ := tqm_keep (k := k) hpre hS hA17 hA.wf hfx hB.g22 hm hok hk4 tq mq
  have hall : ∀ j ∈ blkFG, gOf σ env j = g j := fun j hj => low j (blkFG_lt j hj)
  have h63 := row63 hpre hfx hK
  refine .done _ ⟨_, fstepF hpre hS hA (fun h => h.1) hA17 hB17 hBal hBb hm hpc hok (List.append_nil _).symm
    (fun _ ⟨_, hq, _⟩ => nomatch hq)
    (List.all_eq_true.mpr fun j hj => by rw [hn _ (by simp at hj; omega)]; rfl) (by decide)
    (cov_base hA17 hB17 hAd hBd (hn 17 (by decide)) (hn 22 (by decide))) (fresh2_none hpp)
    (fun hB' => pair_al (by rw [hBr]; cases twoB <;> rfl) (by rw [hBr]; cases twoB <;> rfl) hB17 hB' tq'.2.2
      (hK.run.lf.congr fun j hj => hall j (runFG_blkFG j hj)) (p := p) (by rw [low 54 (by decide)]; exact hK.cur)
      (by rw [low 108 (by decide)]; exact h108) (by rw [low 109 (by decide), low 63 (by decide)]; exact h109)
      hpre.2.2.2.2.2.2.2.1)
    (fun q hq => by cases hq)
    ⟨tq', mq', hK.congr hall, hidx, by rw [low 108 (by decide)]; exact h108,
      by rw [low 109 (by decide), low 63 (by decide)]; exact h109, fun h => ?_, ?_, ?_,
      accInv_congr (fun j hj => low j (accG_lt j hj)) hacc⟩, low 42 (by decide)⟩
  · rcases hsB with rfl | rfl
    · rw [low 110 (by decide), low 63 (by decide)]; exact h110 h
    · cases h
  · rcases hsB with rfl | rfl
    · exact hsec
    · exact .inr (.inr rfl)
  · exact factsOk_inv (R := msgArith sA (pairX (famsV values r identity pairs rows index) p)
      (eq.lo.getD (p % 2 ^ eq.loBits) 0)) (msgArith_ok _ _ _) (by rw [factsOk_msg]; exact hf) ((factsHold_sec sA _ _ _ _).mpr hF)
      (pair_loads4 hpre hS hAr hB tq mq hsec h2 hp1 hp2 hidx h108 (h109.trans h63)
        fun h => by rw [h110 h, h109])

/-- **The pair's body**, its second row in the stage: from `b501s` to `c759`. -/
theorem body_s (hp : Placed code k) (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) {p0 p : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtM pairs rows identity values r identityPairs eq dst index S k m0 b501s
      (QB4 pairs rows identity values r identityPairs eq index m0 p0 p (some 19) Fb501) g st) :
    Eventually C.tr (fun st' => ∃ g', AtM pairs rows identity values r identityPairs eq dst index S k m0 c759
      (QB4 pairs rows identity values r identityPairs eq index m0 p0 p none Fc759) g' st' ∧ g' 42 = g 42) st := by
  refine (mstep (twoA := true) (twoB := true) (sA := some 19) (sB := some 19) hp hpre hS rfl rfl rfl rfl rfl rfl (fun _ => rfl) (.inl rfl)
    (by decide) (by decide) w1s rfl edge1s facts1s hA).bindR fun _ ⟨_, h1, e1⟩ => ?_
  refine (mstep (twoA := true) (twoB := true) (sA := some 19) (sB := some 19) hp hpre hS rfl rfl rfl rfl rfl rfl (fun _ => rfl) (.inl rfl)
    (by decide) (by decide) w2s rfl edge2s facts2s h1).bindR fun _ ⟨_, h2, e2⟩ => ?_
  refine (mstep (twoA := true) (twoB := true) (sA := some 19) (sB := some 19) hp hpre hS rfl rfl rfl rfl rfl rfl (fun _ => rfl) (.inl rfl)
    (by decide) (by decide) w3s rfl edge3s facts3s h2).bindR fun _ ⟨_, h3, e3⟩ => ?_
  refine (mstep (twoA := true) (twoB := true) (sA := some 19) (sB := some 19) hp hpre hS rfl rfl rfl rfl rfl rfl (fun _ => rfl) (.inl rfl)
    (by decide) (by decide) w4s rfl edge4s facts4s h3).bindR fun _ ⟨_, h4, e4⟩ => ?_
  refine (mstep (twoA := true) (twoB := true) (sA := some 19) (sB := some 19) hp hpre hS rfl rfl rfl rfl rfl rfl (fun _ => rfl) (.inl rfl)
    (by decide) (by decide) w5s rfl edge5s facts5s h4).bindR fun _ ⟨_, h5, e5⟩ => ?_
  refine (mstep (twoA := true) (twoB := false) (sA := some 19) (sB := none) hp hpre hS rfl rfl rfl rfl rfl rfl (fun _ => rfl) (.inr rfl)
    (by decide) (by decide) w6s rfl edge6s facts6s h5).bindR fun _ ⟨_, h6, e6⟩ => ?_
  refine (mstep (twoA := false) (twoB := false) (sA := none) (sB := none) hp hpre hS rfl rfl rfl rfl rfl rfl (fun h => nomatch h) (.inl rfl)
    (by decide) (by decide) w7 rfl edge7 facts7 h6).bindR fun _ ⟨_, h7, e7⟩ => ?_
  refine (mstep (twoA := false) (twoB := false) (sA := none) (sB := none) hp hpre hS rfl rfl rfl rfl rfl rfl (fun h => nomatch h) (.inl rfl)
    (by decide) (by decide) w8 rfl edge8 facts8 h7).monoR fun _ ⟨_, h8, e8⟩ => ⟨_, h8, ?_⟩
  rw [e8, e7, e6, e5, e4, e3, e2, e1]

/-- **The pair's body**, its second row the identity row: from `b501o` to `c759`. -/
theorem body_o (hp : Placed code k) (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) {p0 p : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtM pairs rows identity values r identityPairs eq dst index S k m0 b501o
      (QB4 pairs rows identity values r identityPairs eq index m0 p0 p (some 5) Fb501) g st) :
    Eventually C.tr (fun st' => ∃ g', AtM pairs rows identity values r identityPairs eq dst index S k m0 c759
      (QB4 pairs rows identity values r identityPairs eq index m0 p0 p none Fc759) g' st' ∧ g' 42 = g 42) st := by
  refine (mstep (twoA := false) (twoB := false) (sA := some 5) (sB := some 5) hp hpre hS rfl rfl rfl rfl rfl rfl (by simp) (.inl rfl)
    (by decide) (by decide) w1o rfl edge1o facts1o hA).bindR fun _ ⟨_, h1, e1⟩ => ?_
  refine (mstep (twoA := false) (twoB := false) (sA := some 5) (sB := some 5) hp hpre hS rfl rfl rfl rfl rfl rfl (by simp) (.inl rfl)
    (by decide) (by decide) w2o rfl edge2o facts2o h1).bindR fun _ ⟨_, h2, e2⟩ => ?_
  refine (mstep (twoA := false) (twoB := false) (sA := some 5) (sB := some 5) hp hpre hS rfl rfl rfl rfl rfl rfl (by simp) (.inl rfl)
    (by decide) (by decide) w3o rfl edge3o facts3o h2).bindR fun _ ⟨_, h3, e3⟩ => ?_
  refine (mstep (twoA := false) (twoB := false) (sA := some 5) (sB := some 5) hp hpre hS rfl rfl rfl rfl rfl rfl (by simp) (.inl rfl)
    (by decide) (by decide) w4o rfl edge4o facts4o h3).bindR fun _ ⟨_, h4, e4⟩ => ?_
  refine (mstep (twoA := false) (twoB := false) (sA := some 5) (sB := some 5) hp hpre hS rfl rfl rfl rfl rfl rfl (by simp) (.inl rfl)
    (by decide) (by decide) w5o rfl edge5o facts5o h4).bindR fun _ ⟨_, h5, e5⟩ => ?_
  refine (mstep (twoA := false) (twoB := false) (sA := some 5) (sB := none) hp hpre hS rfl rfl rfl rfl rfl rfl (by simp) (.inr rfl)
    (by decide) (by decide) w6o rfl edge6o facts6o h5).bindR fun _ ⟨_, h6, e6⟩ => ?_
  refine (mstep (twoA := false) (twoB := false) (sA := none) (sB := none) hp hpre hS rfl rfl rfl rfl rfl rfl (fun h => nomatch h) (.inl rfl)
    (by decide) (by decide) w7 rfl edge7 facts7 h6).bindR fun _ ⟨_, h7, e7⟩ => ?_
  refine (mstep (twoA := false) (twoB := false) (sA := none) (sB := none) hp hpre hS rfl rfl rfl rfl rfl rfl (fun h => nomatch h) (.inl rfl)
    (by decide) (by decide) w8 rfl edge8 facts8 h7).monoR fun _ ⟨_, h8, e8⟩ => ⟨_, h8, ?_⟩
  rw [e8, e7, e6, e5, e4, e3, e2, e1]


/-- Where a pair's end goes. -/
@[expose] def PairEnd4 (pairs rows : Nat) (identity : List (Nat × Nat)) (values : Array E) (r : E)
    (identityPairs : List (Nat × Nat)) (eq : SplitEq) (dst : BitVec 64) (index S k : Nat) (m0 : MachineData)
    (p0 p : Nat) (g0 : Nat → BitVec 64) (st : MachineState) : Prop :=
  ∃ g, (AtM pairs rows identity values r identityPairs eq dst index S k m0 h994
      (QH4 pairs identityPairs eq (famsV values r identity pairs rows index) index m0 p0 (p + 1)) g st ∧
      g 42 = g0 42) ∨
    (AtM pairs rows identity values r identityPairs eq dst index S k m0 e1034
      (QE4 pairs identityPairs eq (famsV values r identity pairs rows index) index m0 p0) g st ∧ g 42 = g0 42 ∧
      (g 52).toNat = p + 1)

/-- **A pair's end**: its summand added; the next pair, or the block's end. -/
theorem c759_step (hp : Placed code k) (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) {p0 p : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtM pairs rows identity values r identityPairs eq dst index S k m0 c759
      (QB4 pairs rows identity values r identityPairs eq index m0 p0 p none Fc759) g st) :
    Eventually C.tr (PairEnd4 pairs rows identity values r identityPairs eq dst index S k m0 p0 p g) st := by
  obtain ⟨hB, tq, mq, hK, hidx, h108, h109, -, -, hF, hacc⟩ := hA.p
  have hfx := hA.fixed
  obtain ⟨hp1, hp16, hsm⟩ := pair_lt hpre tq hK
  have hp2 : p < min (index * LayerState.pairsPerTask + LayerState.pairsPerTask) pairs := by
    have := hK.lt; have := hK.run.eW; have := tq.1
    have hb : (g 52).toNat ≤ (g 42).toNat := by rw [hK.w.bend]; exact eq.blockEnd_le _ _
    omega
  let V := famsV values r identity pairs rows index
  let env := c759.envAt k g st.data
  have hl := pair_loads4 (k := k) hpre hS (A := c759) (two := false) rfl hB tq mq (sec := none) (.inr (.inr rfl))
    (fun h => nomatch h) hp1 hp2 hidx h108 (h109.trans (row63 hpre hfx hK)) (fun h => nomatch h)
  have hacc' := accInv_same fc759_acc hacc
  have hsum : ∀ σ : List (Nat × Sym), factsOk MX σ Fc759 Fh0 (accSpec MX) = true →
      Fh0.all (fun q => (σ.lookup q.1).isSome) = true → Rms.AccInv Fh0 (gOf σ env) (sumAt eq V p0 (p + 1)) :=
    fun σ hf hn => accInv_ext (fun k hk => sumAt_succ eq V hK.le hk)
      (accInv_step (R := msgArith none (pairX V p) (eq.lo.getD (p % 2 ^ eq.loBits) 0)) (msgArith_ok _ _ _)
        (env := env) (σ := σ) (F' := Fh0) (by rw [factsOk_msg, accSpec_msg]; exact hf)
        (show FactsHold (msgArith none (pairX V p) (eq.lo.getD (p % 2 ^ eq.loBits) 0)) Fc759 g from hF) hl hacc'
        (fun q hq _ _ _ _ => List.all_eq_true.mp hn q hq) fh0_has)
  have keys : ∀ {B : Cut2}, ∀ j < 54, (σAt w9.S0 B 54).lookup j = none := fun j hj =>
    lookup_none_of_keys (fun q hq => σAt_keys q hq) hj
  have low : ∀ {B : Cut2}, ∀ j < 54, gOf (σAt w9.S0 B 54) env j = g j := fun j hj => by
    rw [gOf_none (keys j hj)]; rfl
  have hkp : ∀ {B : Cut2}, (List.range 14).all (fun j => (σAt w9.S0 B 54).lookup (18 + j) == none) = true :=
    List.all_eq_true.mpr fun j hj => by rw [keys _ (by simp at hj; omega)]; rfl
  have hcv : ∀ {B : Cut2}, B.rs.take 17 = baseRs 712 → B.dirty = dirtyM →
      (c759.dirty ++ limM).all (covered (σAt w9.S0 B 54) [] c759 B) = true := fun hB17 hBd =>
    cov_base (la := 712) rfl hB17 rfl hBd (keys 17 (by decide)) (keys 22 (by decide))
  have e52 : g 52 = g 54 + 1#64 ↔ (g 52).toNat = p + 1 := by
    rw [← hK.cur]
    constructor
    · intro h; rw [h, BitVec.toNat_add]; simp; rw [hK.cur]; omega
    · intro h; apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_add, hK.cur]; simp; omega
  refine At2.walkWr hp hA (wr_at hS hfx hB [(109, 96)] (by decide) fun q hq => by
      rw [List.mem_singleton.mp hq]
      show ∀ i < 96, C.Wr (g 109 + BitVec.ofNat 64 i)
      rw [h109]
      exact (wr_pair (C := C) hpre hS hfx hB.g22 tq hK).1) (cuts := [h994.i, e1034.i]) (jt := jumpTargets) w9 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the block's end
    have c := hc.1
    beta_reduce at c
    change CmpOp.apply .eq .W64 (g 52) (BinOp.apply .add .W64 (g 54) (BitVec.ofNat 64 1)) = true at c
    rw [eq64, add64] at c
    simp only [beq_iff_eq] at c
    have h52 := e52.mp c
    set σ := σAt w9.S0 e1034 54
    have kv : ∀ j ∈ loopG, gOf σ env j = g j := fun j hj => by rw [keeps_eval t759_e hj]; rfl
    have hrun : ∀ j ∈ runFG, gOf σ env j = g j := fun j hj =>
      (runFG_end j hj).elim (fun h => h ▸ low 3 (by decide)) (kv j)
    obtain ⟨tq', mq'⟩ := tqm_keep (k := k) hpre hS (A := c759) rfl hA.wf hfx hB.g22 hm edge9e
      (keeps_sub t759_e (by decide)) tq mq
    refine .done _ ⟨_, .inr ⟨fstepF hpre hS hA (fun h => h.1) (A := c759) (B := e1034) (locA := 712) (locB := 712)
      rfl rfl rfl rfl hm hpc edge9e (List.append_nil _).symm (fun _ ⟨_, hq, _⟩ => nomatch hq) hkp (by decide)
      (hcv rfl rfl) (fresh2_none (by decide)) (fun hB' => task_alias rfl hB' tq'.2.2) (fun q hq => by cases hq)
      ⟨tq', mq', hK.run.congr hrun, hK.w.congr (by decide) kv, ?_⟩, kv 42 (by decide),
      by rw [kv 52 (by decide)]; exact h52⟩⟩
    rw [kv 52 (by decide), h52]
    exact hsum σ facts9e new759e
  · -- the next pair
    have c := hc.1
    beta_reduce at c
    change CmpOp.apply .eq .W64 (g 52) (BinOp.apply .add .W64 (g 54) (BitVec.ofNat 64 1)) = false at c
    rw [eq64, add64] at c
    simp only [beq_eq_false_iff_ne] at c
    have hne : (g 52).toNat ≠ p + 1 := fun h => c (e52.mpr h)
    have hlt := hK.lt
    have ht := t759_h
    simp only [Bool.and_eq_true] at ht
    obtain ⟨hlk, hkp'⟩ := ht
    set σ := σAt w9.S0 h994 54
    have kv : ∀ j ∈ loopG, gOf σ env j = g j := fun j hj => by rw [keeps_eval hkp' hj]; rfl
    have hrun : ∀ j ∈ runFG, gOf σ env j = g j := fun j hj =>
      (runFG_end j hj).elim (fun h => h ▸ low 3 (by decide)) (kv j)
    obtain ⟨tq', mq'⟩ := tqm_keep (k := k) hpre hS (A := c759) rfl hA.wf hfx hB.g22 hm edge9
      (keeps_sub hkp' (by decide)) tq mq
    have g54 : gOf σ env 54 = g 54 + 1#64 := by
      rw [lkAll_eval hlk (j := 54) (T := .bin .add .W64 (.var 54) (.lit 1)) (by simp)]
      show BinOp.apply .add .W64 (g 54) (BitVec.ofNat 64 1) = _
      rw [add64]
    refine .done _ ⟨_, .inl ⟨fstepF hpre hS hA (fun h => h.1) (A := c759) (B := h994) (locA := 712) (locB := 712)
      rfl rfl rfl rfl hm hpc edge9 (List.append_nil _).symm (fun _ ⟨_, hq, _⟩ => nomatch hq) hkp (by decide)
      (hcv rfl rfl) (fresh2_none (by decide)) (fun hB' => task_alias rfl hB' tq'.2.2) (fun q hq => by cases hq)
      ⟨tq', mq', ⟨hK.run.congr hrun, hK.w.congr (by decide) kv, ?_, by have := hK.le; omega, ?_, ?_, ?_, ?_⟩,
        hsum σ facts9 new759⟩, kv 42 (by decide)⟩⟩
    · rw [g54, BitVec.toNat_add, hK.cur]; simp; omega
    · rw [kv 52 (by decide)]; omega
    · rw [lkAll_eval hlk (j := 61) (T := .bin .add .W64 (.lit 8) (.var 61)) (by simp)]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 61) = _
      rw [add64, hK.r9]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · rw [lkAll_eval hlk (j := 62) (T := .bin .add .W64 (.lit 2) (.var 62)) (by simp)]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 2) (g 62) = _
      rw [add64, hK.r14]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · rw [lkAll_eval hlk (j := 63) (T := .bin .add .W64 (.lit 192) (.var 63)) (by simp), kv 39 (by decide)]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 192) (g 63) = _
      rw [add64, hK.r15]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega

end

end ProverAsm.Bus.X64.Fams
