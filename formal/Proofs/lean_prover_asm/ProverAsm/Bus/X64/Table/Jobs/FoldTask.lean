module

public import ProverAsm.Bus.X64.Table.Jobs.FoldMem
public import ProverAsm.Bus.X64.Table.Jobs.Value
import ProverAsm.Heavy

/-!
# The job of `table_sumcheck::fold_and_message`: a task's memory and its values

`fd_tk`: what the code of a task finds (`TkMem`), and `low_vs`: the state that it folds. `slot_start`, `slot_end`: the accumulators of a worker's slot, as the
words of eight unreduced elements. `new_vecs`, `task_acc`: a task's vectors and terms are the model's.
-/

namespace ProverAsm.Bus.X64.Table

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.FieldE ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Model.Table ProverAsm.Bus.X64.Table.Fold
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (limb coef half)

@[expose] public section

/-- The dispatch's start in the field's words: the state's vectors `sF`, the challenge `rF`, `eqr`'s elements `eF`. -/
structure FoldJob.Els (y : FoldJob) (e : DataMem) (sF : Nat → Nat → F192) (rF eF : Nat → F192) : Prop where
  s : ∀ v < 4 * y.quarter, VecW e (y.vec v) (sF v) ∧ ∀ l < 8, (sF v l).toE = y.state v l
  r : VecW e y.rA rF ∧ ∀ l < 8, (rF l).toE = y.r
  e : ∀ i (hi : i < y.eqr.length), (∀ c < 3, WAt e y.eqrP (24 * i + 8 * c) (limb (eF i) c)) ∧ (eF i).toE = y.eqr[i]

/-- The accumulator after the claims `ks` and the tasks from `start` to `t`. -/
def FoldJob.accT (y : FoldJob) (ks : List Claim) (start t : Nat) : Vec8 × Vec8 :=
  (List.range' start (t - start)).foldl (fun a t ↦ add2 a (foldTaskValue y.s y.state y.r y.half y.eqr.toArray y.atOne t)) (y.acc ks)

end

public section

theorem FoldJob.In.els [Kraken.Labels] {y : FoldJob} {e : DataMem} (hi : y.In e) : ∃ sF rF eF, y.Els e sF rF eF := by
  have h1 : ∀ v, ∃ f, v < 4 * y.quarter → VecW e (y.vec v) f ∧ ∀ l < 8, (f l).toE = y.state v l := fun v ↦ by
    by_cases hv : v < 4 * y.quarter
    · obtain ⟨f, hf⟩ := x8At_iff.1 (hi.state v hv)
      exact ⟨f, fun _ ↦ hf⟩
    · exact ⟨fun _ ↦ ⟨0, 0, 0⟩, fun h ↦ absurd h hv⟩
  choose sF hs using h1
  obtain ⟨rF, hr⟩ := x8At_iff.1 hi.r
  obtain ⟨eF, he⟩ := esAt_limbs hi.eqr
  exact ⟨sF, rF, eF, hs, hr, he⟩

theorem FoldJob.accT_succ (y : FoldJob) (ks : List Claim) {start t : Nat} (h : start ≤ t) :
    y.accT ks start (t + 1) = add2 (y.accT ks start t) (foldTaskValue y.s y.state y.r y.half y.eqr.toArray y.atOne t) := by
  unfold FoldJob.accT
  rw [show t + 1 - start = (t - start) + 1 by omega, List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul, show start + (t - start) = t by omega]

theorem FoldJob.accT_stop (y : FoldJob) (ks : List Claim) (c : Claim) : y.accT ks c.start c.stop = y.acc (ks ++ [c]) := by
  unfold FoldJob.accT FoldJob.acc
  rw [List.flatMap_append, List.foldl_append, List.flatMap_singleton]
  rfl

theorem FoldJob.accT_start (y : FoldJob) (ks : List Claim) (start : Nat) : y.accT ks start start = y.acc ks := by
  unfold FoldJob.accT
  rw [Nat.sub_self]
  rfl

/-- **The accumulators of a slot**, `None` as zeros. -/
theorem slot_start {y : FoldJob} {w : Nat} {d : DataMem} (h : ∃ ks, y.K.I w ks d) : ∃ uA uB : Nat → F192Unreduced,
    ((d.get? (y.slot w) = some 1 ∧ ProdW d (off (y.slot w) 32) uA ∧ ProdW d (off (y.slot w) 416) uB) ∨ (d.get? (y.slot w) = some 0 ∧ uA = zeroU ∧ uB = zeroU)) ∧
      ∀ ks, y.K.I w ks d → ∀ l < 8, (uA l).reduce.toE = (y.acc ks).1 l ∧ (uB l).reduce.toE = (y.acc ks).2 l := by
  have tag : ∀ {b : UInt8}, BytesAt d (y.slot w) [b] → d.get? (y.slot w) = some b := fun hb ↦ by
    have := hb 0 (by simp)
    rwa [show y.slot w + BitVec.ofNat 64 0 = y.slot w from BitVec.add_zero _] at this
  obtain ⟨ks, ⟨-, h⟩ | ⟨-, h, hA, hB⟩⟩ := h
  · refine ⟨zeroU, zeroU, .inr ⟨tag h, rfl, rfl⟩, fun ks' h' l _ ↦ ?_⟩
    rcases h' with ⟨rfl, -⟩ | ⟨-, h', -⟩
    · exact ⟨toE_zeroU, toE_zeroU⟩
    · have := (tag h).symm.trans (tag h')
      cases this
  · obtain ⟨uA, pA, vA⟩ := prod8At_iff.1 hA
    obtain ⟨uB, pB, vB⟩ := prod8At_iff.1 hB
    refine ⟨uA, uB, .inl ⟨tag h, pA, pB⟩, fun ks' h' l hl ↦ ?_⟩
    rcases h' with ⟨-, h'⟩ | ⟨-, -, hA', hB'⟩
    · have := (tag h).symm.trans (tag h')
      cases this
    · obtain ⟨uA', pA', vA'⟩ := prod8At_iff.1 hA'
      obtain ⟨uB', pB', vB'⟩ := prod8At_iff.1 hB'
      exact ⟨by rw [prodW_inj pA pA' hl]; exact vA' l hl, by rw [prodW_inj pB pB' hl]; exact vB' l hl⟩

/-- **The slot one claim further.** -/
theorem slot_end {y : FoldJob} {c : Claim} {ks : List Claim} {d : DataMem} {uA uB : Nat → F192Unreduced} (tg : d.get? (y.slot c.worker) = some 1) (pA : ProdW d (off (y.slot c.worker) 32) uA)
    (pB : ProdW d (off (y.slot c.worker) 416) uB) (hv : ∀ l < 8, (uA l).reduce.toE = (y.accT ks c.start c.stop).1 l ∧ (uB l).reduce.toE = (y.accT ks c.start c.stop).2 l) :
    y.K.I c.worker (ks ++ [c]) d := by
  rw [y.accT_stop] at hv
  refine .inr ⟨by simp, fun i hi ↦ ?_, prod8At_iff.2 ⟨uA, pA, fun l hl ↦ (hv l hl).1⟩, prod8At_iff.2 ⟨uB, pB, fun l hl ↦ (hv l hl).2⟩⟩
  obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
  rw [show y.slot c.worker + BitVec.ofNat 64 0 = y.slot c.worker from BitVec.add_zero _]
  exact tg

section
variable [Host] {y : FoldJob} {J : BitVec 64 → Prop} {e : DataMem} {S n : Nat} {tb : BitVec 64} {c : Claim} {m : MachineData} {sF : Nat → Nat → F192} {rF eF : Nat → F192}

/-- **A task's own bytes of the lower quarter `j`.** -/
theorem own_part {t j : Nat} (hj : j < 2) {i : Nat} (hi : i < 192 * ((y.hd c.worker).nb t * y.s.width)) :
    y.slotTasks.P t (y.vec (j * y.quarter + 32 * t * y.s.width) + BitVec.ofNat 64 i) := by
  refine ⟨_, task_vec (c := c) hj (v := i / 192) (by omega), ?_⟩
  rw [← y.vec_add, show y.vec (j * y.quarter + 32 * t * y.s.width) + BitVec.ofNat 64 i = off (y.vec (j * y.quarter + 32 * t * y.s.width)) (192 * (i / 192)) + BitVec.ofNat 64 (i % 192) by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod]]
  exact inRange_ofNat (Nat.mod_lt _ (by decide)) (by decide)

theorem own_in {t j : Nat} (hj : j < 2) {q : BitVec 64} (hq : InRange (y.vec (j * y.quarter + 32 * t * y.s.width)) (192 * ((y.hd c.worker).nb t * y.s.width)) q) : y.slotTasks.P t q := by
  have := own_part (y := y) (c := c) hj hq
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

omit [Host] in
theorem part_noWrap [Kraken.Labels] (hi : y.In e) {t j : Nat} (ht : 32 * t < y.blocks) (hj : j < 4) :
    (y.vec (j * y.quarter + 32 * t * y.s.width)).toNat = y.base.toNat + 192 * (j * y.quarter + 32 * t * y.s.width) ∧
      NoWrap (y.vec (j * y.quarter + 32 * t * y.s.width)) (192 * ((y.hd c.worker).nb t * y.s.width)) ∧ 0 < (y.hd c.worker).nb t * y.s.width ∧
      j * y.quarter + 32 * t * y.s.width + (y.hd c.worker).nb t * y.s.width ≤ (j + 1) * y.quarter := by
  have h1 := part_le (y := y) (c := c) ht
  have h2 : (j + 1) * y.quarter ≤ 4 * y.quarter := Nat.mul_le_mul_right _ hj
  have h3 : 0 < (y.hd c.worker).nb t * y.s.width := Nat.mul_pos (show 0 < min 32 (y.blocks - 32 * t) by omega) (by unfold Summand.width; omega)
  have h4 : j * y.quarter + 32 * t * y.s.width + (y.hd c.worker).nb t * y.s.width ≤ (j + 1) * y.quarter := by rw [Nat.add_mul j, Nat.one_mul]; omega
  have h5 := hi.vecNat (v := j * y.quarter + 32 * t * y.s.width) (by omega)
  have h6 := hi.stateEnd
  refine ⟨h5, ?_, h3, h4⟩
  unfold NoWrap at h6 ⊢
  rw [h5]
  omega

/-- **The state that task `t` folds.** -/
theorem low_vs (hi : y.In e) (H : y.Els e sF rF eF) {t j : Nat} (ht : 32 * t < y.blocks) (hj : j < 2) {d : DataMem} (hd : ∀ q, y.slotTasks.P t q → d.get? q = e.get? q) :
    Vs d (y.vec (j * y.quarter + 32 * t * y.s.width)) ((y.hd c.worker).nb t * y.s.width) fun v ↦ sF (j * y.quarter + 32 * t * y.s.width + v) := fun v hv ↦ by
  rw [y.vec_add]
  have h1 := part_noWrap (c := c) hi ht (show j < 4 by omega)
  have h2 : (j + 1) * y.quarter ≤ 4 * y.quarter := Nat.mul_le_mul_right _ (by omega)
  exact VecW.of_agree (H.s _ (by omega)).1 fun i hi ↦ hd _ ⟨_, task_vec (c := c) hj hv, inRange_ofNat hi (by decide)⟩

/-- **What the code of task `t` finds.** -/
theorem fd_tk (hi : y.In e) (hp : Places y.T (taskCount y.blocks foldBlocks) J y.objs y.slotV y.own) {data : BitVec 64} (E : Entry y.slotTasks S y.T (taskCount y.blocks foldBlocks) J e data tb c m)
    (H : y.Els e sF rF eF) {t : Nat} (hc : t ∈ SlotTasks.tasks c) (ht : 32 * t < y.blocks) :
    TkMem (y.cx S tb c m) ((y.hd c.worker).tk t) (fun v ↦ sF (2 * y.quarter + 32 * t * y.s.width + v)) (fun v ↦ sF (3 * y.quarter + 32 * t * y.s.width + v)) rF (fun kk l ↦ eF (8 * (32 * t + kk) + l)) := by
  have hT : 0 < y.T := by have := E.claim.2.2; omega
  have ok := fold_ok hi hp hT
  have htn : t < taskCount y.blocks foldBlocks := by have := (SlotTasks.mem_tasks.1 hc).2; have := E.claim.2.1; omega
  have P := fun j (hj : j < 4) ↦ part_noWrap (c := c) hi ht hj
  have F := fd_ft hi hp E
  have pe : ∀ j, off ((y.hd c.worker).b j) (192 * (32 * t * y.s.width)) = y.vec (j * y.quarter + 32 * t * y.s.width) := fun j ↦ part_eq _ _
  have w01 : ∀ j < 2, WObj (y.cx S tb c m) (y.vec (j * y.quarter + 32 * t * y.s.width)) (192 * ((y.hd c.worker).nb t * y.s.width)) := fun j hj ↦
    ⟨(P j (by omega)).2.1, by have := (P j (by omega)).2.2.1; omega, fun i hi ↦ Or.inr ⟨t, hc, own_part (c := c) hj hi⟩⟩
  have up : ∀ j, 2 ≤ j → j < 4 → ∃ k, j * y.quarter + 32 * t * y.s.width = 2 * y.quarter + k ∧ k + (y.hd c.worker).nb t * y.s.width ≤ 2 * y.quarter := fun j h2 h4 ↦ by
    have := (P j h4).2.2.2
    interval_cases j
    · exact ⟨32 * t * y.s.width, rfl, by omega⟩
    · exact ⟨y.quarter + 32 * t * y.s.width, by omega, by omega⟩
  have o23 : ∀ j, 2 ≤ j → j < 4 → Obj (y.cx S tb c m) (y.vec (j * y.quarter + 32 * t * y.s.width)) (192 * ((y.hd c.worker).nb t * y.s.width)) := fun j h2 h4 ↦ by
    obtain ⟨k, hk, hle⟩ := up j h2 h4
    have := fd_obj (S := S) (tb := tb) (c := c) (m := m) hp (k := 11) (r := (y.vec (2 * y.quarter), 192 * (2 * y.quarter))) rfl (o := 192 * k) (l := 192 * ((y.hd c.worker).nb t * y.s.width))
      (by have := (P j h4).2.2.1; omega) (by dsimp only; omega)
    rwa [y.vec_add, ← hk] at this
  have v23 : ∀ j, 2 ≤ j → j < 4 → Vs m.dmem (y.vec (j * y.quarter + 32 * t * y.s.width)) ((y.hd c.worker).nb t * y.s.width) fun v ↦ sF (j * y.quarter + 32 * t * y.s.width + v) := fun j h2 h4 v hv ↦ by
    obtain ⟨k, hk, hle⟩ := up j h2 h4
    have h1 := (P j h4).2.2.2
    have h3 : (j + 1) * y.quarter ≤ 4 * y.quarter := Nat.mul_le_mul_right _ h4
    rw [y.vec_add]
    refine VecW.of_agree (H.s _ (by omega)).1 fun i hi' ↦ E.reads _ (.inl ⟨(y.vec (2 * y.quarter), 192 * (2 * y.quarter)), List.mem_of_getElem? (i := 11) rfl, ?_⟩)
    have hs := hi.stateEnd
    unfold NoWrap at hs
    rw [hk, Nat.add_assoc, ← y.vec_add]
    exact inRange_at _ (by omega) (by omega)
  have al : ∀ j < 4, (y.vec (j * y.quarter + 32 * t * y.s.width)).toNat % 32 = 0 := fun j hj ↦ by
    rw [(P j hj).1]
    have := hi.stateAlign
    omega
  have sep : ∀ j < 2, Apart (y.vec (j * y.quarter + 32 * t * y.s.width)) (192 * ((y.hd c.worker).nb t * y.s.width)) (y.slot c.worker) 800 := fun j hj ↦
    apart_of_disj (P j (by omega)).2.1 F.oS.1 (by have := (P j (by omega)).2.2.1; omega) (by decide) fun q hq ↦ (ok.own t htn q (own_in hj hq)).2.1 _ E.claim.2.2
  have hlen := hi.eqrLen
  have nbl : 32 * t + (y.hd c.worker).nb t ≤ y.blocks := by show 32 * t + min 32 (y.blocks - 32 * t) ≤ _; omega
  have ce := fd_obj0 (S := S) (tb := tb) (c := c) (m := m) hp (k := 9) (a := y.eqrP) (l := 24 * y.eqr.length) rfl (by have := hi.blocksPos; omega)
  exact
    { tbl := ⟨fd_obj0 hp (k := 13) rfl (by decide), hi.const.2, bytesAt_agree hi.const.1 fun i hi' ↦ fd_get E (k := 13) rfl (l := 32) hi' (by decide)⟩
      w := rfl
      nbLt := by show min 32 (y.blocks - 32 * t) < _; omega
      loNe := by
        show off ((y.hd c.worker).b 0) (192 * (32 * t * y.s.width)) ≠ 0
        rw [pe]
        intro h0
        have h1 := (P 0 (by decide)).1
        rw [h0] at h1
        exact hi.baseNe (BitVec.eq_of_toNat_eq (show y.base.toNat = 0 by have : (0 : BitVec 64).toNat = 0 := rfl; omega))
      oLo := by have := w01 0 (by decide); rwa [← pe] at this
      oHi := by have := w01 1 (by decide); rwa [← pe] at this
      oLu := by have := o23 2 (by decide) (by decide); rwa [← pe] at this
      oHu := by have := o23 3 (by decide) (by decide); rwa [← pe] at this
      oR := fd_obj0 hp (k := 8) rfl (by decide)
      oO := fd_obj0 hp (k := 10) rfl (by decide)
      oS := F.oS
      oE := fun kk hk ↦ fd_obj hp (k := 9) (r := (y.eqrP, 24 * y.eqr.length)) rfl (by decide) (by
        have : kk < (y.hd c.worker).nb t := hk
        show 192 * (32 * t + kk) + 192 ≤ 24 * y.eqr.length
        omega)
      ap := by
        show Apart (off ((y.hd c.worker).b 0) (192 * (32 * t * y.s.width))) (192 * ((y.hd c.worker).nb t * y.s.width)) (off ((y.hd c.worker).b 1) (192 * (32 * t * y.s.width))) (192 * ((y.hd c.worker).nb t * y.s.width))
        rw [pe, pe]
        left
        rw [(P 0 (by decide)).1, (P 1 (by decide)).1]
        have := (P 0 (by decide)).2.2.2
        omega
      apL := by have := sep 0 (by decide); rwa [← pe] at this
      apH := by have := sep 1 (by decide); rwa [← pe] at this
      aLo := by have := al 0 (by decide); rwa [← pe] at this
      aHi := by have := al 1 (by decide); rwa [← pe] at this
      aLu := by have := al 2 (by decide); rwa [← pe] at this
      aHu := by have := al 3 (by decide); rwa [← pe] at this
      aR := hi.rAlign
      aS := F.aS
      elLe := by show 8 * (32 * t + (y.hd c.worker).nb t) ≤ y.eqr.length; omega
      elLt := by
        show y.eqr.length < 2 ^ 64
        have := ce.1
        unfold NoWrap at this
        omega
      bO := by
        have h0 := hi.atOne 0 (by simp)
        have h1 := fd_get E (k := 10) (a := y.atOneA) (l := 1) rfl (i := 0) (by decide) (by decide)
        have h2 := h1.trans h0
        rw [show y.atOneA + BitVec.ofNat 64 0 = y.atOneA from BitVec.add_zero _] at h2
        exact h2
      vQ := by have := v23 2 (by decide) (by decide); rwa [← pe] at this
      vQ' := by have := v23 3 (by decide) (by decide); rwa [← pe] at this
      vR := VecW.of_agree H.r.1 fun i hi' ↦ fd_get E (k := 8) rfl hi' (by decide)
      vE := fun kk hk l hl c' hc' ↦ by
        have hk : kk < (y.hd c.worker).nb t := hk
        have h1 := (H.e (8 * (32 * t + kk) + l) (by omega)).1 c' hc'
        refine WAt.off.2 ?_
        show WAt m.dmem y.eqrP (192 * (32 * t + kk) + (24 * l + 8 * c')) _
        rw [show 192 * (32 * t + kk) + (24 * l + 8 * c') = 24 * (8 * (32 * t + kk) + l) + 8 * c' by omega]
        refine h1.of_agree fun i hi' ↦ fd_get E (k := 9) (l := 24 * y.eqr.length) rfl (by omega) ?_
        have := ce.1
        unfold NoWrap at this
        omega }

/-- **A task's vectors are the model's.** -/
theorem new_vecs (hi : y.In e) (H : y.Els e sF rF eF) {t : Nat} (ht : 32 * t < y.blocks) {d : DataMem}
    (h : ∀ j < 2, Vs d (y.vec (j * y.quarter + 32 * t * y.s.width)) ((y.hd c.worker).nb t * y.s.width)
      fun v ↦ foldE (sF (j * y.quarter + 32 * t * y.s.width + v)) (sF ((j + 2) * y.quarter + 32 * t * y.s.width + v)) rF) : y.slotTasks.New t d := by
  intro v hv
  obtain ⟨j, hj, i, hi', rfl⟩ := vec_task (c := c) hv
  have h1 := h j hj i hi'
  rw [y.vec_add] at h1
  refine x8At_iff.2 ⟨_, h1, fun l hl ↦ ?_⟩
  have b0 := (part_noWrap (c := c) hi ht (show j < 4 by omega)).2.2.2
  have b2 := (part_noWrap (c := c) hi ht (show j + 2 < 4 by omega)).2.2.2
  have c0 : (j + 1) * y.quarter ≤ 2 * y.quarter := Nat.mul_le_mul_right _ (by omega)
  have c2 : (j + 2 + 1) * y.quarter ≤ 4 * y.quarter := Nat.mul_le_mul_right _ (by omega)
  have hq : y.half / 16 = y.blocks := rfl
  have e1 : 2 * y.blocks * y.s.width = 2 * y.quarter := Nat.mul_assoc ..
  rw [toE_foldE, (H.s _ (by omega)).2 l hl, (H.s _ (by omega)).2 l hl, H.r.2 l hl]
  simp only [foldAndMessage, hq, ite_eq_right (show ¬ y.half < 16 by have := hi.large; omega)]
  rw [e1, ite_eq_left (by omega), show j * y.quarter + 32 * t * y.s.width + i + 2 * y.quarter = (j + 2) * y.quarter + 32 * t * y.s.width + i by rw [Nat.add_mul]; omega]

/-- **A task's terms are the model's.** -/
theorem task_acc (hi : y.In e) (H : y.Els e sF rF eF) {t : Nat} (ht : 32 * t < y.blocks) {uA uB : Nat → F192Unreduced} {acc : Vec8 × Vec8}
    (h : ∀ l < 8, (uA l).reduce.toE = acc.1 l ∧ (uB l).reduce.toE = acc.2 l) {l : Nat} (hl : l < 8) :
    let T := (y.hd c.worker).tk t
    let fv := foldTaskValue y.s y.state y.r y.half y.eqr.toArray y.atOne t
    let F := fun j v ↦ sF (j * y.quarter + 32 * t * y.s.width + v)
    (accF uA (T.tA (F 0) (F 1) (F 2) (F 3) rF fun kk l ↦ eF (8 * (32 * t + kk) + l)) T.nb l).reduce.toE = (add2 acc fv).1 l ∧
      (accF uB (T.tB (F 0) (F 1) (F 2) (F 3) rF fun kk l ↦ eF (8 * (32 * t + kk) + l)) T.nb l).reduce.toE = (add2 acc fv).2 l := by
  intro T fv F
  have P := fun j (hj : j < 4) ↦ (part_noWrap (c := c) hi ht hj).2.2.2
  have hS : ∀ v < 4 * y.quarter, (sF v l).toE = y.state v l := fun v hv ↦ (H.s v hv).2 l hl
  have k0 := P 0 (by decide); have k1 := P 1 (by decide); have k2 := P 2 (by decide); have k3 := P 3 (by decide)
  have hl' := hi.eqrLen
  have nbl : 32 * t + (y.hd c.worker).nb t ≤ y.blocks := by show 32 * t + min 32 (y.blocks - 32 * t) ≤ _; omega
  have hq : y.quarter = y.blocks * y.s.width := rfl
  have V := task_value (y := T) (s := y.s) (state := y.state) (r := y.r) (blocks := y.blocks) (eqr := y.eqr.toArray) (fa := F 0) (fb := F 1) (ga := F 2) (gb := F 3) (fr := rF)
    (fq := fun kk l ↦ eF (8 * (32 * t + kk) + l)) rfl rfl (l := l) (fun v hv ↦ by
      have hv : v < (y.hd c.worker).nb t * y.s.width := hv
      rw [toE_foldE, hS _ (by omega), hS _ (by omega), H.r.2 l hl]
      show y.state _ l + (y.state _ l + y.state _ l) * y.r = y.state (32 * t * y.s.width + v) l + (y.state (32 * t * y.s.width + v) l + y.state (32 * t * y.s.width + v + 2 * y.blocks * y.s.width) l) * y.r
      rw [show 0 * y.quarter + 32 * t * y.s.width + v = 32 * t * y.s.width + v by omega, show 2 * y.quarter + 32 * t * y.s.width + v = 32 * t * y.s.width + v + 2 * y.blocks * y.s.width by rw [hq, Nat.mul_assoc 2]; omega])
    (fun v hv ↦ by
      have hv : v < (y.hd c.worker).nb t * y.s.width := hv
      rw [toE_foldE, hS _ (by omega), hS _ (by omega), H.r.2 l hl]
      show y.state _ l + (y.state _ l + y.state _ l) * y.r = y.state ((y.blocks + 32 * t) * y.s.width + v) l + (y.state ((y.blocks + 32 * t) * y.s.width + v) l + y.state ((y.blocks + 32 * t) * y.s.width + v + 2 * y.blocks * y.s.width) l) * y.r
      have e1 : (y.blocks + 32 * t) * y.s.width = y.quarter + 32 * t * y.s.width := Nat.add_mul ..
      rw [e1, show 1 * y.quarter + 32 * t * y.s.width + v = y.quarter + 32 * t * y.s.width + v by omega,
        show 3 * y.quarter + 32 * t * y.s.width + v = y.quarter + 32 * t * y.s.width + v + 2 * y.blocks * y.s.width by rw [hq, Nat.mul_assoc 2]; omega])
    (fun kk hk ↦ by
      have hk : kk < (y.hd c.worker).nb t := hk
      have hn : 8 * (32 * t + kk) + l < y.eqr.length := by omega
      rw [(H.e _ hn).2]
      show _ = y.eqr.toArray.getD (8 * (32 * t + kk) + l) 0
      simp [Array.getD_eq_getD_getElem?, List.getElem?_eq_getElem hn]) (uA := uA) (uB := uB) (acc := acc) (h l hl).1 (h l hl).2 T.nb (Nat.le_refl _)
  have ev : (List.range' T.t0 T.nb).foldl (fun acc k ↦ foldBlock y.s y.state y.r y.blocks y.eqr.toArray T.one k acc) acc = add2 acc fv := by
    have hr : List.range' T.t0 T.nb = taskRange t (y.half / 16) foldBlocks := by
      show List.range' (32 * t) (min 32 (y.blocks - 32 * t)) = List.range' (t * 32) (min ((t + 1) * 32) y.blocks - t * 32)
      rw [Nat.mul_comm t 32]
      congr 1
      omega
    rw [hr]
    exact foldl_additive_op commOp_add2 (fun k acc ↦ foldBlock y.s y.state y.r y.blocks y.eqr.toArray y.atOne k acc) (fun k acc ↦ foldBlock_add ..) _ acc
  simp only [ev] at V
  exact V

end

end

end ProverAsm.Bus.X64.Table
