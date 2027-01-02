module

public import ProverAsm.Bus.X64.Table.Jobs.ExpMem
import ProverAsm.Heavy

/-!
# The job of `table_sumcheck::expand`: a task's values are the model's

`ent_value`: the vectors that `entries` writes are the model's `entries` of the rows. `exp_vecs`, `exp_acc`: after a task its vectors are those of `expandLarge`'s state, and the accumulators have
gained `expandValue`. `exp_start`, `exp_end`: the accumulators of a worker's slot as the words of eight unreduced elements.
-/

namespace ProverAsm.Bus.X64.Table

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.FieldE ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Model.Table ProverAsm.Bus.X64.Table.Fold
open ProverAsm.Bus.X64.Table.Exp
open ProverAsm.Bus.X64.Table.Ent (EntG Coefs entF_value mixU)
open ProverX64V3Clmul.Whir.Slots

@[expose] public section

/-- The accumulators after the claims `ks` and the tasks from `start` to `t`. -/
def ExpandJob.accT (y : ExpandJob) (ks : List Claim) (start t : Nat) : Vec8 × Vec8 × Vec8 :=
  (List.range' start (t - start)).foldl (fun a t ↦ add3 a (expandValue y.s y.mcols y.eqr.toArray y.half t)) (y.acc ks)

/-- The unreduced accumulators `u1`, `u2`, `u3` are the elements `a`. -/
def AccIs (u1 u2 u3 : Nat → F192Unreduced) (a : Vec8 × Vec8 × Vec8) : Prop := ∀ l < 8, (u1 l).reduce.toE = a.1 l ∧ (u2 l).reduce.toE = a.2.1 l ∧ (u3 l).reduce.toE = a.2.2 l

end

public section

theorem ExpandJob.accT_succ (y : ExpandJob) (ks : List Claim) {start t : Nat} (h : start ≤ t) : y.accT ks start (t + 1) = add3 (y.accT ks start t) (expandValue y.s y.mcols y.eqr.toArray y.half t) := by
  unfold ExpandJob.accT
  rw [show t + 1 - start = (t - start) + 1 by omega, List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul, show start + (t - start) = t by omega]

theorem ExpandJob.accT_stop (y : ExpandJob) (ks : List Claim) (c : Claim) : y.accT ks c.start c.stop = y.acc (ks ++ [c]) := by
  unfold ExpandJob.accT ExpandJob.acc
  rw [List.flatMap_append, List.foldl_append, List.flatMap_singleton]
  rfl

theorem ExpandJob.accT_start (y : ExpandJob) (ks : List Claim) (start : Nat) : y.accT ks start start = y.acc ks := by
  unfold ExpandJob.accT
  rw [Nat.sub_self]
  rfl

/-- The model's loop over a block's groups. -/
theorem groups3 {m : Bk} {G : List (Nat × Lin)} {lo hi : Nat → Vec8} {loK hiK : Nat → K8} {l : Nat} (ha : ∀ g < G.length, (m.fa (2 + 2 * g) l).toE = lo (2 + 2 * g) l) (hb : ∀ g < G.length, (m.fb (2 + 2 * g) l).toE = hi (2 + 2 * g) l)
    (ka : ∀ g < G.length, kOf (m.ka (m.col g) l) = loK (G.getD g default).1 l) (kb : ∀ g < G.length, kOf (m.kb (m.col g) l) = hiK (G.getD g default).1 l) : ∀ n ≤ G.length,
    let ps := (G.zipIdx.take n).foldl (fun (ps : Vec8 × Vec8 × Vec8) (gi : (Nat × Lin) × Nat) ↦ (fun l ↦ ps.1 l + lo (2 + 2 * gi.2) l * ofK (loK gi.1.1 l), fun l ↦ ps.2.1 l + hi (2 + 2 * gi.2) l * ofK (hiK gi.1.1 l),
      fun l ↦ ps.2.2 l + (lo (2 + 2 * gi.2) l + hi (2 + 2 * gi.2) l) * ofK (loK gi.1.1 l + hiK gi.1.1 l))) (zero8, zero8, zero8)
    (accU (tP m) n l).reduce.toE = ps.1 l ∧ (accU (tR m) n l).reduce.toE = ps.2.1 l ∧ (accU (tS m) n l).reduce.toE = ps.2.2 l := by
  intro n
  induction n with
  | zero => exact fun _ ↦ ⟨toE_zeroU, toE_zeroU, toE_zeroU⟩
  | succ n ih =>
    intro hn
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    have hg : n < G.length := hn
    have e : G.zipIdx[n]? = some (G[n], n) := by
      rw [List.getElem?_zipIdx, List.getElem?_eq_getElem hg]
      simp
    have ka := ka n hg
    have kb := kb n hg
    rw [getD_get _ hg] at ka kb
    simp only [List.take_add_one, e, Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨(toE_reduce_xor _ _).trans ?_, (toE_reduce_xor _ _).trans ?_, (toE_reduce_xor _ _).trans ?_⟩
    · rw [h1]
      exact congrArg (_ + ·) ((toE_reduce_mulBaseUnreduced _ _).trans (by rw [ha n hg, ka]))
    · rw [h2]
      exact congrArg (_ + ·) ((toE_reduce_mulBaseUnreduced _ _).trans (by rw [hb n hg, kb]))
    · rw [h3]
      exact congrArg (_ + ·) ((toE_reduce_mulBaseUnreduced _ _).trans (by rw [toE_add, kOf_xor, ha n hg, hb n hg, ka, kb]))

section
variable [Kraken.Labels] {y : ExpandJob} {e : DataMem} {lw : Nat → Nat → F192} {rw : Nat → Nat → Nat → F192} {eF : Nat → F192} {p : BitVec 64} {w t : Nat}

/-- A used column's eight words are the model's scratch. -/
theorem scr_value (hi : y.In e) {c : Nat} (hc : c ∈ y.s.used) (t b j l : Nat) : kOf (scV y.xd y.cw t b j c l) = Model.Table.scratch y.s y.mcols (8 * (16 * t + b) + j * y.half) c l := by
  have hn : c < y.cols.length := hi.usedLt c hc
  unfold scV ExpandJob.cw Model.Table.scratch
  rw [kOf_lane, ite_eq_left hc]
  show _ = (y.mcols.getD c #[]).getD (8 * (16 * t + b) + j * y.half + l) 0
  have em : y.mcols.getD c #[] = (y.cols[c]).toArray := by
    rw [getD_get _ (by unfold ExpandJob.mcols; rw [List.length_map]; exact hn)]
    exact List.getElem_map _
  rw [em, getD_get _ hn, show y.xd.half * j + (128 * t + 8 * b) + l = 8 * (16 * t + b) + j * y.half + l by rw [Nat.mul_comm j]; show y.half * j + _ + l = _; omega]
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- **The vectors of a block are the model's.** -/
theorem ent_value (hi : y.In e) (H : y.Els e lw rw eF) (j b : Nat) {d l : Nat} (hd : d < y.s.width) (hl : l < 8) :
    ((((y.tx lw rw eF p w).q t).ent j b).entF d l).toE = entries y.s (Model.Table.scratch y.s y.mcols (8 * (16 * t + b) + j * y.half)) d l := by
  have C : Coefs (((y.tx lw rw eF p w).q t).ent j b) := ⟨fun i h ↦ (H.lin i h).2, fun g hg i h ↦ (H.right g hg i h).2⟩
  refine (entF_value C hd hl).trans ?_
  show entries y.s (fun c l ↦ kOf (scV y.xd y.cw t b j c l)) d l = _
  rw [entries_eq, entries_eq]
  exact entryE_congr hi.covers (fun c hc ↦ congrArg ofK (scr_value hi hc t b j l)) hd

/-- **A block's terms are the model's.** -/
theorem blk_value (hi : y.In e) (H : y.Els e lw rw eF) {b : Nat} (hb : 16 * t + b < y.blocks) (acc : Vec8 × Vec8 × Vec8) {l : Nat} (hl : l < 8) :
    let q := (y.tx lw rw eF p w).q t
    let E := expandBlock y.s y.mcols y.eqr.toArray y.half (16 * t + b) acc
    acc.1 l + (q.u1 b l).reduce.toE = E.1 l ∧ acc.2.1 l + (q.u2 b l).reduce.toE = E.2.1 l ∧ acc.2.2 l + (q.u3 b l).reduce.toE = E.2.2 l := by
  intro q E
  have hw : y.s.width = 1 + 2 * y.s.groups.length := rfl
  have v0 : ∀ d < y.s.width, ((q.msg b).fa d l).toE = entries y.s (Model.Table.scratch y.s y.mcols (8 * (16 * t + b))) d l := fun d hd ↦ by
    have := ent_value (p := p) (w := w) (t := t) hi H 0 b hd hl
    rwa [Nat.zero_mul, Nat.add_zero] at this
  have v1 : ∀ d < y.s.width, ((q.msg b).fb d l).toE = entries y.s (Model.Table.scratch y.s y.mcols (8 * (16 * t + b) + y.half)) d l := fun d hd ↦ by
    have := ent_value (p := p) (w := w) (t := t) hi H 1 b hd hl
    rwa [Nat.one_mul] at this
  have gu : ∀ g < y.s.groups.length, (y.s.groups.getD g default).1 ∈ y.s.used := fun g hg ↦ (hi.covers.2 _ (by rw [getD_get _ hg]; exact List.getElem_mem hg)).1
  obtain ⟨h1, h2, h3⟩ := groups3 (m := q.msg b) (G := y.s.groups) (l := l) (fun g hg ↦ v0 (2 + 2 * g) (by omega)) (fun g hg ↦ v1 (2 + 2 * g) (by omega))
    (loK := Model.Table.scratch y.s y.mcols (8 * (16 * t + b))) (hiK := Model.Table.scratch y.s y.mcols (8 * (16 * t + b) + y.half))
    (fun g hg ↦ by have := scr_value hi (gu g hg) t b 0 l; rwa [Nat.zero_mul, Nat.add_zero] at this) (fun g hg ↦ by have := scr_value hi (gu g hg) t b 1 l; rwa [Nat.one_mul] at this) _ (Nat.le_refl _)
  have el := hi.eqrLen
  have hb' := hi.large
  have he : (q.eq b l).toE = loadE y.eqr.toArray (8 * (16 * t + b)) l := by
    have hn : 8 * (16 * t + b) + l < y.eqr.length := by omega
    refine (H.e _ hn).2.trans ?_
    show _ = y.eqr.toArray.getD (8 * (16 * t + b) + l) 0
    simp [Array.getD_eq_getD_getElem?, List.getElem?_eq_getElem hn]
  rw [List.take_of_length_le (by rw [List.length_zipIdx])] at h1 h2 h3
  refine ⟨congrArg (acc.1 l + ·) ?_, congrArg (acc.2.1 l + ·) ?_, congrArg (acc.2.2 l + ·) ?_⟩
  · refine (toE_mulU _ _).trans ?_
    rw [toE_add, v0 0 (by omega), he, add_comm]
    exact congrArg (fun z ↦ (z + _) * _) h1
  · refine (toE_mulU _ _).trans ?_
    rw [toE_add, v1 0 (by omega), he, add_comm]
    exact congrArg (fun z ↦ (z + _) * _) h2
  · refine (toE_mulU _ _).trans ?_
    rw [he]
    exact congrArg (fun z ↦ z * _) h3

/-- **A task's terms are the model's.** -/
theorem exp_acc (hi : y.In e) (H : y.Els e lw rw eF) (ht : 16 * t < y.blocks) {u1 u2 u3 : Nat → F192Unreduced} {acc : Vec8 × Vec8 × Vec8} (h : AccIs u1 u2 u3 acc) :
    let q := (y.tx lw rw eF p w).q t
    AccIs (accF u1 q.u1 (y.xd.nb t)) (accF u2 q.u2 (y.xd.nb t)) (accF u3 q.u3 (y.xd.nb t)) (add3 acc (expandValue y.s y.mcols y.eqr.toArray y.half t)) := by
  intro q
  have nbl : 16 * t + y.xd.nb t ≤ y.blocks := by show 16 * t + min 16 (y.blocks - 16 * t) ≤ _; omega
  have key : ∀ n ≤ y.xd.nb t, AccIs (accF u1 q.u1 n) (accF u2 q.u2 n) (accF u3 q.u3 n) ((List.range' (16 * t) n).foldl (fun acc b ↦ expandBlock y.s y.mcols y.eqr.toArray y.half b acc) acc) := by
    intro n
    induction n with
    | zero => exact fun _ ↦ h
    | succ n ih =>
      intro hn l hl
      obtain ⟨i1, i2, i3⟩ := ih (by omega) l hl
      rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul]
      obtain ⟨b1, b2, b3⟩ := blk_value (p := p) (w := w) (t := t) hi H (b := n) (by omega) ((List.range' (16 * t) n).foldl (fun acc b ↦ expandBlock y.s y.mcols y.eqr.toArray y.half b acc) acc) hl
      exact ⟨(toE_reduce_xor _ _).trans ((congrArg (· + _) i1).trans b1), (toE_reduce_xor _ _).trans ((congrArg (· + _) i2).trans b2), (toE_reduce_xor _ _).trans ((congrArg (· + _) i3).trans b3)⟩
  have hr : List.range' (16 * t) (y.xd.nb t) = taskRange t (y.half / 8) taskBlocks := by
    show List.range' (16 * t) (min 16 (y.blocks - 16 * t)) = List.range' (t * 16) (min ((t + 1) * 16) y.blocks - t * 16)
    rw [Nat.mul_comm t 16]
    congr 1
    omega
  have := key _ (Nat.le_refl _)
  rw [hr] at this
  rwa [foldl_additive_op commOp_add3 (fun b acc ↦ expandBlock y.s y.mcols y.eqr.toArray y.half b acc) (fun b acc ↦ expandBlock_add ..) _ acc] at this

/-- **A task's vectors are the model's.** -/
theorem exp_vecs (hi : y.In e) (H : y.Els e lw rw eF) {d : DataMem} (h : ((y.tx lw rw eF p w).q t).Done (y.xd.nb t) d) : ∀ v ∈ y.taskVecs t, X8At d (y.vec v) ((expandLarge y.s y.mcols y.eqr.toArray y.half).1 v) := by
  intro v hv
  obtain ⟨j, hj, b, hb, c, hc, rfl⟩ := vec_ex hv
  have h1 := h b hb j hj c hc
  have hw := hi.width
  have hb16 : 16 * t + b < y.blocks := by have : b < min 16 (y.blocks - 16 * t) := hb; omega
  have ea : off (((y.tx lw rw eF p w).q t).ent j b).out (192 * c) = y.vec (j * y.side + 16 * t * y.s.width + (b * y.s.width + c)) := by
    have e1 : (((y.tx lw rw eF p w).q t).ent j b).out = off (off (y.xd.b j) (192 * (16 * t * y.s.width))) (192 * (y.s.width * b)) := by
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> rfl
    rw [e1, ex_at, y.vec_add, y.vec_add, Nat.add_assoc, Nat.mul_comm y.s.width]
  rw [ea] at h1
  refine x8At_iff.2 ⟨_, h1, fun l hl ↦ (ent_value hi H j b hc hl).trans ?_⟩
  have hq : y.half / 8 = y.blocks := rfl
  have es : y.side = y.blocks * y.s.width := rfl
  simp only [expandLarge, hq]
  have dv : ∀ {z : Nat}, (z * y.s.width + c) / y.s.width = z ∧ (z * y.s.width + c) % y.s.width = c := fun {z} ↦
    ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hc, Nat.zero_add], by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]⟩
  have lt : (16 * t + b) * y.s.width + c < y.blocks * y.s.width := by
    have := Nat.mul_le_mul_right y.s.width (show 16 * t + b + 1 ≤ y.blocks from hb16)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · rw [show 0 * y.side + 16 * t * y.s.width + (b * y.s.width + c) = (16 * t + b) * y.s.width + c by rw [Nat.add_mul (16 * t)]; omega, ite_eq_left lt, dv.1, dv.2, Nat.zero_mul, Nat.add_zero]
  · rw [show 1 * y.side + 16 * t * y.s.width + (b * y.s.width + c) = (y.blocks + (16 * t + b)) * y.s.width + c by rw [es, Nat.add_mul y.blocks, Nat.add_mul (16 * t)]; omega,
      ite_eq_right (by rw [Nat.add_mul]; omega), dv.1, dv.2, Nat.one_mul, Nat.add_sub_cancel_left]

/-! ## The slot -/

omit [Kraken.Labels] in
/-- **The accumulators of a slot that is filled.** -/
theorem exp_start {d : DataMem} {ks : List Claim} (h : y.K.I w ks d) (h0 : ¬ WordAt d (y.slot w) 8 (2 ^ 64 - 1)) : ∃ p u1 u2 u3, y.ScratchVec w d p ∧ ProdW d (off (y.slot w) 32) u1 ∧ ProdW d (off (y.slot w) 416) u2 ∧ ProdW d (off (y.slot w) 800) u3 ∧
    ∀ ks, y.K.I w ks d → AccIs u1 u2 u3 (y.acc ks) := by
  rcases h with ⟨-, h⟩ | ⟨-, ⟨p, hp⟩, h1, h2, h3⟩
  · exact absurd h h0
  obtain ⟨u1, p1, v1⟩ := prod8At_iff.1 h1
  obtain ⟨u2, p2, v2⟩ := prod8At_iff.1 h2
  obtain ⟨u3, p3, v3⟩ := prod8At_iff.1 h3
  refine ⟨p, u1, u2, u3, hp, p1, p2, p3, fun ks' h' l hl ↦ ?_⟩
  rcases h' with ⟨-, h'⟩ | ⟨-, -, h1', h2', h3'⟩
  · exact absurd h' h0
  obtain ⟨u1', p1', v1'⟩ := prod8At_iff.1 h1'
  obtain ⟨u2', p2', v2'⟩ := prod8At_iff.1 h2'
  obtain ⟨u3', p3', v3'⟩ := prod8At_iff.1 h3'
  exact ⟨by rw [prodW_inj p1 p1' hl]; exact v1' l hl, by rw [prodW_inj p2 p2' hl]; exact v2' l hl, by rw [prodW_inj p3 p3' hl]; exact v3' l hl⟩

omit [Kraken.Labels] in
/-- **The slot one claim further.** -/
theorem exp_end {c : Claim} {ks : List Claim} {d : DataMem} {u1 u2 u3 : Nat → F192Unreduced} (hs : y.ScratchVec c.worker d p) (p1 : ProdW d (off (y.slot c.worker) 32) u1) (p2 : ProdW d (off (y.slot c.worker) 416) u2)
    (p3 : ProdW d (off (y.slot c.worker) 800) u3) (hv : AccIs u1 u2 u3 (y.accT ks c.start c.stop)) : y.K.I c.worker (ks ++ [c]) d := by
  rw [y.accT_stop] at hv
  exact .inr ⟨by simp, ⟨p, hs⟩, prod8At_iff.2 ⟨u1, p1, fun l hl ↦ (hv l hl).1⟩, prod8At_iff.2 ⟨u2, p2, fun l hl ↦ (hv l hl).2.1⟩, prod8At_iff.2 ⟨u3, p3, fun l hl ↦ (hv l hl).2.2⟩⟩

omit [Kraken.Labels] in
/-- No claim has run: the accumulators are zeros. -/
theorem acc_zero {d : DataMem} {ks : List Claim} (h : y.K.I w ks d) (h0 : WordAt d (y.slot w) 8 (2 ^ 64 - 1)) (hn : 0 < y.n ∧ y.n < 2 ^ 52) : AccIs zeroU zeroU zeroU (y.acc ks) := by
  rcases h with ⟨rfl, -⟩ | ⟨-, ⟨p, hp, -⟩, -⟩
  · exact fun l _ ↦ ⟨toE_zeroU, toE_zeroU, toE_zeroU⟩
  · have := hp.2.symm.trans h0.2
    omega

end

end

end ProverAsm.Bus.X64.Table
