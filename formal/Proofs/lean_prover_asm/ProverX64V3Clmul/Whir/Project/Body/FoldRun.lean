module

public import ProverX64V3Clmul.Whir.Project.Body.FoldCols
import all ProverX64V3Clmul.Whir.Project.Body.FoldChecks
import all ProverX64V3Clmul.Whir.Project.Body.FoldWalks

/-!
# The closure of `Terms::project`: a block's fold

- `rows_store`: a half of a limb's rows goes to the frame. `limb_run`: a limb.
- `Pj.setFold`: the fold is pending. `fold_run`: from the first turn of the transpose to `c3554`, the model's `rowFold` of the block is the ring's pending fold.
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk ProverX64V3Clmul.Whir.Kernels
open ProverX64V3Clmul.Whir.ChunkWalk
open ProverAsm.Model.Whir.StackOpen (Projection rowFold getD_setIfInBounds')

@[expose] public section

/-- The ring's fold is pending. -/
def setF (a : Array E) (P : Projection) : Projection := { P with folds := P.folds.set! 0 (some a) }

end

public section

theorem zer_acc : ∀ i < 32, sv f3738 (150 + i) = .lit 0 ∧ sv f3807 (150 + i) = .lit 0 := by decide +kernel

theorem Rows.next {x : Fx} {eL : Array E} {B : Array K} {kk : Nat} {d : DataMem} (h : Rows x eL B kk 64 d) : Rows x eL B (kk + 1) 0 d := fun l r hr hl ↦ h l r hr (by omega)

section
variable [Host] {x : Fx} {k kf ka kd : Nat} {y : Project.Lay} {t : Nat} {o : BitVec 64} {b : Pt} {s h : Nat} {P : Projection} {g : Nat → BitVec 64} {st st1 : MachineState}

omit [Host] in
theorem acc_zero {eL : Array E} {B : Array K} {kk hb : Nat} {v : Nat → BitVec 64} (hv : ∀ i < 32, v i = 0) : Acc eL B kk hb 0 v := fun b hb w hw c hc e he ↦ by
  rw [hv _ (by omega), fS_zero, limb_zero]; simp

/-- **A half of a limb's rows** goes to the frame. -/
theorem rows_store (T : Tk x k kf ka kd y t o) {A : Cut2} {F : (Nat → BitVec 64) → MachineData → Prop} {kk hb : Nat} (H : HAt x k A (five y t b) F g st) (C : AtR x y t o b s h P kk hb g st.data) (hk : kk < 3)
    (hhb : hb = 0 ∨ hb = 32) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) (ho : rowsOk (664 + 512 * kk + 8 * hb) S = true)
    (hw : writesWithin S [(0, 664 + 512 * kk + 8 * hb, 664 + 512 * kk + 8 * hb + 256)] = true) :
    Rows x y.ring.fold (bk y t h) kk (hb + 32) st1.data.dmem ∧ Cols x (bk y t h) 128 st1.data.dmem := by
  have fr : ∀ i < 11992, i < 664 + 512 * kk + 8 * hb ∨ 664 + 512 * kk + 8 * hb + 256 ≤ i → st1.data.dmem.get? (x.fb + BitVec.ofNat 64 i) = st.data.dmem.get? (x.fb + BitVec.ofNat 64 i) := fun i hi hoff ↦
    H.frameB T.ok hm hw (by rw [T.F]; exact hi) fun q hq ↦ by obtain rfl := List.mem_singleton.mp hq; simp only [ite_true]; omega
  refine ⟨fun l r hr hl ↦ ?_, C.1.2.1.same (by decide) fun i _ _ ↦ fr i (by omega) (by omega)⟩
  by_cases hn : l = kk ∧ hb ≤ r
  · obtain ⟨rfl, hb1⟩ := hn
    simp only [rowsOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at ho
    obtain ⟨o1, o2⟩ := ho
    obtain ⟨o3, o4⟩ := o2 (r - hb) (by omega)
    have W := H.frameW hm (i := 664 + 512 * l + 8 * hb + 8 * (r - hb)) (by rw [T.F]; omega) (by omega) o1 o3
    rw [show 664 + 512 * l + 8 * hb + 8 * (r - hb) = 664 + 512 * l + 8 * r by omega] at W o4
    have e : (wat S 0 (664 + 512 * l + 8 * r)).eval (A.envAt k g st.data) = limb (fS y.ring.fold (bk y t h) 128 r) l := word_of_bits fun i hi e he ↦ by
      have h4 := o4 i hi
      rw [byB_eval _ _ hi _ he]
      split at h4
      · rename_i v j hv
        rw [Bool.and_eq_true] at h4
        obtain rfl := Nat.eq_of_beq_eq_true h4.1
        obtain rfl := Nat.eq_of_beq_eq_true h4.2
        rw [hv]
        show (g (150 + 4 * i + (r - hb) / 8)).getLsbD (8 * ((r - hb) % 8) + e) = _
        have := C.2 i hi ((r - hb) / 8) (by omega) ((r - hb) % 8) (by omega) e he
        rw [Nat.add_assoc, this, show hb + 8 * ((r - hb) / 8) + (r - hb) % 8 = r by omega]
      · cases h4
    rwa [e] at W
  · exact (C.1.2.2.2 l r hr (by omega)).same fun u hu ↦ by rw [shift_add]; exact fr _ (by omega) (by omega)

omit [Host] in
theorem m480_eq {kk : Nat} (p : BitVec 64) : p + BitVec.ofNat 64 (480 + 512 * kk) + BitVec.ofNat 64 18446744073709551136 = p + BitVec.ofNat 64 (1536 * 0 + 512 * kk) := by
  have e : BitVec.ofNat 64 (480 + 512 * kk + 18446744073709551136) = BitVec.ofNat 64 (1536 * 0 + 512 * kk) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [shift_add, e]

theorem f_keep {E : Env} : (∀ j, j < 93 ∨ j ∈ keepF ∨ j = 146 → gOf f3738 E j = E.vars j) ∧ ∀ j, j < 93 ∨ j ∈ keepF ∨ j = 146 → gOf f3807 E j = E.vars j := by
  have h1 : ∀ p ∈ f3738 ++ f3807, 143 ≤ p.1 ∧ p.1 ≠ 146 := by decide +kernel
  constructor <;>
  · intro j hj
    refine gOf_out fun p hp e ↦ ?_
    have := h1 p (by simp [hp])
    simp only [keepF, List.mem_cons, List.not_mem_nil, or_false] at hj
    omega

/-- After the fold's words are all in the frame. -/
@[expose] def At58 (x : Fx) (y : Project.Lay) (t : Nat) (o : BitVec 64) (b : Pt) (s h : Nat) (P : Projection) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  AtFo y t o b s h P g d ∧ Rows x y.ring.fold (bk y t h) 3 0 d.dmem
/-- The elements are in the frame. -/
@[expose] def At91 (x : Fx) (y : Project.Lay) (t : Nat) (o : BitVec 64) (b : Pt) (s h : Nat) (P : Projection) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  AtFo y t o b s h P g d ∧ Els d.dmem (x.fb + BitVec.ofNat 64 664) 64 fun i ↦ fS y.ring.fold (bk y t h) 128 i

theorem goodF (T : Tk x k kf ka kd y t o) {B : Cut2} (hs : Walk.Shape { L0 with words := [] } [] [] [(73, 8)] B) (ha : B.aliases = [(.var 73, 33, 0)] ++ jobA) {F : (Nat → BitVec 64) → MachineData → Prop}
    (h : ∀ g d, F g d → Gh y t o b g) : Good x k B (five y t b) F := T.good hs ha fun g d _ H ↦ ⟨h g d H, by simp, by
  intro q hq; obtain rfl := List.mem_singleton.mp hq; show Bl _ (g 73) 8; rw [h g d H 73 (by decide) (by decide)]; exact ⟨_, mem_f, 0, (BitVec.add_zero _).symm, by show 0 + 8 ≤ 1544; decide, by decide⟩,
  List.pairwise_singleton _ _, by intro q hq; obtain rfl := List.mem_singleton.mp hq; exact ⟨_, rfl, by decide, (BitVec.add_zero _).symm⟩⟩

omit [Host] in
theorem shape_91 : Walk.Shape { L0 with words := [] } [] [] [(73, 8)] c3991 := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem good3958 (T : Tk x k kf ka kd y t o) : Good x k c3958 (five y t b) (At58 x y t o b s h P) := goodF T ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl fun _ _ h ↦ h.1.rg.gh
theorem good3991 (T : Tk x k kf ka kd y t o) : Good x k c3991 (five y t b) (At91 x y t o b s h P) := goodF T ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl fun _ _ h ↦ h.1.rg.gh
theorem good3997 (T : Tk x k kf ka kd y t o) : Good x k c3997 (five y t b) (AtFo y t o b s h P) ∧ Good x k c3554 (five y t b) (AtFo y t o b s h P) :=
  ⟨good0 T ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl fun _ _ h ↦ h.rg.gh, good0 T ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl fun _ _ h ↦ h.rg.gh⟩

theorem goodLU (T : Tk x k kf ka kd y t o) {kk J : Nat} (hk : kk < 3) : Good x k (c3750 kk) (five y t b) (AtL x y t o b s h P kk J) ∧ Good x k (c3857 kk) (five y t b) (AtU x y t o b s h P kk J) :=
  ⟨good3750 T hk ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl, good3857 T hk ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl⟩

/-- **A limb**, up to the store of its last rows. -/
theorem limb_run (T : Tk x k kf ka kd y t o) {kk : Nat} (hk : kk < 3) (H : HAt x k (c3738 kk) (five y t b) (At38 x y t o b s h P kk) g st) :
    Eventually (x.c.tr (five y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k (c3914 kk) (five y t b) (AtR x y t o b s h P kk 32) g' st') st := by
  obtain ⟨S, hrun, e1, hw⟩ := g3738 kk hk
  obtain ⟨hA, hC, h146, hR⟩ := H.p
  refine H.walkJ T.ok T.pc hrun ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  have z : ∀ i < 32, gOf f3738 ((c3738 kk).envAt k g st.data) (150 + i) = 0 := fun i hi ↦ by
    show (sv f3738 (150 + i)).eval _ = _; rw [(zer_acc i hi).1]; rfl
  have H2 : HAt x k (c3750 kk) (five y t b) (AtL x y t o b s h P kk 0) _ st' := H.to T.ok (goodLU T hk).1 T.F hl e1 fun hp' hs ↦ by
    have fr : ∀ i < 11992, st'.data.dmem.get? (x.fb + BitVec.ofNat 64 i) = st.data.dmem.get? (x.fb + BitVec.ofNat 64 i) := fun i hi ↦ H.frameB T.ok hl.1 hw (by rw [T.F]; exact hi) fun q hq ↦ by cases hq
    refine ⟨⟨hA.to (fun j hj ↦ f_keep.1 j (hj.imp_right .inl)) (hA.rg.pj.same hs fun q hq ↦ absurd hq lim_none), hC.same (by decide) fun i _ _ ↦ fr i (by omega), (f_keep.1 146 (.inr (.inr rfl))).trans h146,
      hR.same (.inl (by omega)) (by decide) fun i _ _ ↦ fr i (by omega), by decide, rfl, ?_, acc_zero z⟩, ?_⟩
    · show BinOp.apply .add .W64 (g 146) (BitVec.ofNat 64 18446744073709551136) = _
      rw [add64, h146, m480_eq]
    · show g 146 = _
      rw [h146, show 480 + 512 * kk = 1536 * 0 + 512 * kk + 480 by omega]
  refine (cols_lo T hk 127 0 _ _ rfl H2).bindR fun st3 ⟨g3, H3⟩ ↦ ?_
  obtain ⟨S', hrun', e1', ho', hw'⟩ := g3807 kk hk
  refine H3.walkJ T.ok T.pc hrun' ⟨trivial, trivial⟩ ⟨fun st4 hl4 ↦ ?_, trivial⟩
  obtain ⟨r1, r2⟩ := rows_store T H3 H3.p hk (.inl rfl) hl4.1 (by rw [Nat.mul_zero, Nat.add_zero]; exact ho') (by rw [show 664 + 512 * kk + 8 * 0 + 256 = 920 + 512 * kk by omega]; exact hw')
  have z' : ∀ i < 32, gOf f3807 ((c3807 kk).envAt k g3 st3.data) (150 + i) = 0 := fun i hi ↦ by
    show (sv f3807 (150 + i)).eval _ = _; rw [(zer_acc i hi).2]; rfl
  have H4 : HAt x k (c3857 kk) (five y t b) (AtU x y t o b s h P kk 0) _ st4 := H3.to T.ok (goodLU T hk).2 T.F hl4 e1' fun hp' hs ↦ by
    obtain ⟨⟨hA3, hC3, h3, hR3⟩, -⟩ := H3.p
    refine ⟨⟨hA3.to (fun j hj ↦ f_keep.2 j (hj.imp_right .inl)) (hA3.rg.pj.same hs fun q hq ↦ absurd hq lim_none), r2, (f_keep.2 146 (.inr (.inr rfl))).trans h3, r1, by decide, rfl, ?_, acc_zero z'⟩, rfl⟩
    show BinOp.apply .add .W64 (g3 146) (BitVec.ofNat 64 18446744073709551136) = _
    rw [add64, h3, m480_eq]
  exact cols_hi T hk 127 0 _ _ rfl H4

/-- **The three limbs.** -/
theorem limbs_run (T : Tk x k kf ka kd y t o) (H : HAt x k (c3738 0) (five y t b) (At38 x y t o b s h P 0) g st) :
    Eventually (x.c.tr (five y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k c3958 (five y t b) (At58 x y t o b s h P) g' st') st := by
  have step : ∀ kk < 2, ∀ (g : Nat → BitVec 64) (st : MachineState), HAt x k (c3738 kk) (five y t b) (At38 x y t o b s h P kk) g st →
      Eventually (x.c.tr (five y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k (c3738 (kk + 1)) (five y t b) (At38 x y t o b s h P (kk + 1)) g' st') st := fun kk hk g st H ↦ by
    refine (limb_run T (by omega) H).bindR fun st2 ⟨g2, H2⟩ ↦ ?_
    obtain ⟨S, hrun, e1, ho, hw⟩ := g3914 kk hk
    refine H2.walkJ T.ok T.pc hrun ⟨trivial, trivial⟩ ⟨fun st3 hl ↦ .done _ ⟨_, H2.to T.ok (good3738 T (kk + 1)) T.F hl e1 fun hp' hs ↦ ?_⟩, trivial⟩
    obtain ⟨r1, r2⟩ := rows_store T H2 H2.p (by omega) (.inr rfl) hl.1 (by rw [show 664 + 512 * kk + 8 * 32 = 920 + 512 * kk by omega]; exact ho)
      (by rw [show 664 + 512 * kk + 8 * 32 + 256 = 1176 + 512 * kk by omega, show 664 + 512 * kk + 8 * 32 = 920 + 512 * kk by omega]; exact hw)
    obtain ⟨⟨hA, -, h3, -⟩, -⟩ := H2.p
    refine ⟨hA.to (fun j hj ↦ keepsF_out (by decide) hj) (hA.rg.pj.same hs fun q hq ↦ absurd hq lim_none), r2, ?_, r1.next⟩
    show BinOp.apply .add .W64 (g2 146) (BitVec.ofNat 64 512) = _
    rw [add64, h3, shift_add, show 480 + 512 * kk + 512 = 480 + 512 * (kk + 1) by omega]
  refine (step 0 (by decide) g st H).bindR fun st2 ⟨g2, H2⟩ ↦ (step 1 (by decide) g2 st2 H2).bindR fun st3 ⟨g3, H3⟩ ↦ (limb_run T (by decide) H3).bindR fun st4 ⟨g4, H4⟩ ↦ ?_
  obtain ⟨e1, ho, hw⟩ := g3914e
  refine H4.walkJ T.ok T.pc F3914_2 ⟨trivial, trivial⟩ ⟨fun st5 hl ↦ .done _ ⟨_, H4.to T.ok (good3958 T) T.F hl e1 fun hp' hs ↦ ?_⟩, trivial⟩
  obtain ⟨r1, -⟩ := rows_store T H4 H4.p (by decide) (.inr rfl) hl.1 ho hw
  obtain ⟨⟨hA, -, -, -⟩, -⟩ := H4.p
  exact ⟨hA.to (fun _ _ ↦ rfl) (hA.rg.pj.same hs fun q hq ↦ absurd hq lim_none), r1.next⟩

/-- **The ring's fold becomes pending.** -/
theorem Pj.setFold {d d' : MachineData} (h : Pj y t b P d.dmem) (hp : Hp x (five y t b) d) {W : BitVec 64 → Prop} (hs : Same x (five y t b) d.dmem d'.dmem W) (a : Array E)
    (hW : ∀ q, W q → (∃ c ∈ five y t b, InRange c.1 c.2 q) → InRange b.f 1544 q) (ht : W8 d'.dmem b.f 1#64) (hv : Els d'.dmem (b.f + 8#64) 64 fun i ↦ a.getD i 0) : Pj y t b (setF a P) d'.dmem := by
  obtain ⟨⟨a1, -, -, -⟩, ⟨a2, a3, a4⟩, -, -⟩ := five_sep hp
  have kq : ∀ q, InRange b.q (24 * (y.P * Body.len y t)) q → ¬ W q := fun q h1 h2 ↦ a4 q (hW q h2 ⟨_, mem_q, h1⟩) h1
  have ks : ∀ q, InRange b.s 1536 q → ¬ W q := fun q h1 h2 ↦ a3 q (hW q h2 ⟨_, mem_s, h1⟩) h1
  have km : ∀ q, InRange b.m 24 q → ¬ W q := fun q h1 h2 ↦ a1 q h1 (hW q h2 ⟨_, mem_m, h1⟩)
  have kd : ∀ q, InRange b.d (32 * y.P) q → ¬ W q := fun q h1 h2 ↦ a2 q (hW q h2 ⟨_, mem_d, h1⟩) h1
  have gf : (P.folds.setIfInBounds 0 (some a)).getD 0 none = some a := by rw [getD_setIfInBounds', ite_eq_left ⟨rfl, by rw [h.fs]; decide⟩]
  exact { h with
    fs := by simpa [setF] using h.fs
    q := h.q.same fun i hi ↦ keepB hs mem_q kq hi
    s := h.s.same fun i hi ↦ keepB hs mem_s ks (by show i < 1536; omega)
    m := h.m.same fun i hi ↦ keepB hs mem_m km (by show i < 24; omega)
    dt := fun i hi ↦ (h.dt i hi).same fun u hu ↦ by rw [shift_add]; exact keepB hs mem_d kd (by show _ < 32 * y.P; omega)
    dv := fun i hi e he ↦ (h.dv i hi e he).same fun u hu ↦ by rw [shift_add]; exact keepB hs mem_d kd (by show _ < 32 * y.P; omega)
    ft := by show W8 _ _ (if ((P.folds.setIfInBounds 0 (some a)).getD 0 none).isSome then _ else _); rw [gf]; exact ht
    fv := fun a' ha' ↦ by
      have ha' : (P.folds.setIfInBounds 0 (some a)).getD 0 none = some a' := ha'
      rw [gf] at ha'; cases ha'; exact hv }

/-- **The shuffle and the two copies.** -/
theorem copy_run (T : Tk x k kf ka kd y t o) (n : Nums y t) (H : HAt x k c3958 (five y t b) (At58 x y t o b s h P) g st) :
    Eventually (x.c.tr (five y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k c3554 (five y t b) (AtFo y t o b s h (setF (rowFold y.ring.fold (bk y t h)) P)) g' st') st := by
  obtain ⟨hA, hR⟩ := H.p
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := g3958
  refine H.walkJ T.ok T.pc F3958 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have e0 : (c3958.envAt k g st.data).base 0 = x.fb := (rs_base H.regs.fr).trans H.fbase
  have hE : ∀ i < 64, ∀ l < 3, W8 st1.data.dmem (x.fb + BitVec.ofNat 64 (2200 + 24 * i + 8 * l)) (limb (fS y.ring.fold (bk y t h) 128 i) l) := fun i hi l hl ↦ by
    obtain ⟨w1, w2⟩ := c8 i hi l hl
    have := H.frameW hm (i := 2200 + 24 * i + 8 * l) (by rw [T.F]; omega) (by omega) c7 w1
    rwa [← unjD_eval, w2, load8 e0 (hR l i hi (by omega))] at this
  refine (HAt.mcpyF T H hm hpc (a := 664) (c := 2200) (by decide) c2 c3 c4 c5 rfl c1 (good3991 T (b := b) (s := s) (h := h) (P := P)) fun g' d2 hg hk hc ↦
    ⟨hA.to (fun j _ ↦ hg j) (hA.rg.pj.of_eq hk), fun i hi l hl u hu ↦ ?_⟩).bindR fun st2 ⟨g2, H2⟩ ↦ ?_
  · rw [shift_add, shift_add, hc _ (by omega)]
    have := (hE i hi l hl).get hu
    rwa [show 2200 + 24 * i + 8 * l + u = 2200 + (24 * i + 8 * l + u) by omega] at this
  obtain ⟨hA2, hE2⟩ := H2.p
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := g3991
  have g73 : g2 73 = b.f := hA2.rg.gh 73 (by decide) (by decide)
  have nwf : NoWrap b.f 1544 := H2.hp.noWrap mem_f
  have nw8 : NoWrap b.f 8 := by unfold NoWrap at nwf ⊢; omega
  have e8 : (b.f + BitVec.ofNat 64 8).toNat = b.f.toNat + 8 := toNat_off nwf (by decide)
  have nwd : NoWrap (b.f + BitVec.ofNat 64 8) 1536 := by unfold NoWrap at nwf ⊢; omega
  have sub : ∀ q, InRange (b.f + BitVec.ofNat 64 8) 1536 q → InRange b.f 1544 q ∧ ¬ InRange b.f 8 q := fun q hq ↦ by
    rw [inRange_iff nwd, e8] at hq; rw [inRange_iff nwf, inRange_iff nw8]; omega
  obtain ⟨nws, es, ers, rgs⟩ := frame_rg T (a := 664) (n := 1536) (by decide) (by decide) (by decide)
  refine H2.walkJ T.ok T.pc F3991 ⟨rfl, trivial⟩ ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
  have hb := env_reg (k := k) (d := st2.data) (A := c3991) (r := 33) (p := (73, 8)) rfl g73
  have hnR : ∀ q, InRange b.f 1544 q → ¬ x.Fr q ∧ ¬ x.Rd q := fun q hq ↦ by
    have := T.ok.blk_off (H2.hp.byte mem_f hq).2
    exact ⟨fun h ↦ this.1 (T.ok.fr h), this.2.2⟩
  have hfb : ∀ j < 1536, st3.data.dmem.get? (x.fb + BitVec.ofNat 64 (664 + j)) = st2.data.dmem.get? (x.fb + BitVec.ofNat 64 (664 + j)) := fun j hj ↦
    H2.frameB T.ok hm3 d6 (by rw [T.F]; omega) fun q hq ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · simp only [ite_true]; omega
      · rw [ite_eq_right (by decide)]; decide
  have hap : Apart (b.f + BitVec.ofNat 64 8) 1536 (x.fb + BitVec.ofNat 64 664) 1536 := by
    refine apart_of (by decide) (by decide) fun i hi j hj e ↦ (hnR _ (sub _ (sub_range nwd hi)).1).1 ?_
    have := rgs _ (sub_range nws hj)
    rw [e]; unfold Fx.Fr; rw [T.F]; omega
  refine (H2.memcpy (B := c3997) T.ok hm3 hpc3 (budget T) d2 (dst := b.f + BitVec.ofNat 64 8) (src := x.fb + BitVec.ofNat 64 664) (n := 1536) ?_ (HAt.frPtr H2 hm3 d4)
    (by rw [show NativeRustcX64.reg st3.data .rdx = _ from hm3.regs _ _ d5]; rfl) nwd nws (by decide) (fun q hq ↦ .inr (.inr ⟨_, mem_f, (sub q hq).1⟩)) (fun q hq ↦ .inl ?_)
    hap rfl (by rw [T.F]; exact d1) (fun q hq ↦ .inr ?_) (good3997 T (b := b) (s := s) (h := h) (P := setF (rowFold y.ring.fold (bk y t h)) P)).1
    fun d4' hp4 hs4 hl4 hc4 ↦ ?_).bindR fun st4 H4 ↦ ?_
  · refine (hm3.regs _ _ d3).trans ?_
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g2 73) = _
    rw [add64, g73, BitVec.add_comm]
  · have := rgs q hq; unfold Fx.Fr; rw [T.F]; omega
  · obtain ⟨q1, q2⟩ := sub q hq
    refine ⟨(hnR q q1).1, (hnR q q1).2, fun r bb nn h0 hr hin ↦ ?_⟩
    rcases shape_91.get h0 hr with ⟨-, -, p, hp, rfl, rfl⟩ | ⟨-, -, p, hp, -⟩ | ⟨i, p, e, -, -, hp, rfl, rfl⟩
    · obtain ⟨w1, w2, w3⟩ := T.ro hA2.rg.gh p (by rw [List.append_nil] at hp; exact hp)
      have hw := (inRange_iff w1).1 hin
      obtain ⟨i, hi, rfl⟩ := addr_of_range hw.1 hw.2
      exact (hnR _ q1).2 (w3 i hi)
    · cases hp
    · have hi := (List.getElem?_eq_some_iff.mp hp).1
      simp only [List.length_singleton] at hi
      obtain rfl : i = 0 := by omega
      obtain rfl : (73, 8) = p := Option.some.inj hp
      rw [show g2 (73, 8).1 = b.f from g73] at hin
      exact q2 hin
  · -- the facts after the copy
    have hk : ∀ j, gC [] [] [] (c3991.envAt k g2 st2.data) d4' j = g2 j := fun j ↦ gC_nil _ _ j
    obtain ⟨nL, hSh⟩ := T.sh
    have bs := (block_get n hSh.low hA2.hl).1
    have wl : ∀ q, InLim (c3991.envAt k g2 st2.data) [(33, 0, 8)] q → InRange b.f 8 q := fun q hq ↦ lim_one (p := (73, 8)) rfl g73 nw8 hq
    refine ⟨⟨fun j h1 h2 ↦ (hk j).trans (hA2.rg.gh j h1 h2), hA2.rg.lt, by rw [hk]; exact hA2.rg.v113, by rw [hk]; exact hA2.rg.v114, by rw [hk]; exact hA2.rg.v115, by rw [hk]; exact hA2.rg.v117, ?_⟩,
      hA2.lo, hA2.hi, by rw [hk]; exact hA2.v110⟩
    refine hA2.rg.pj.setFold H2.hp hs4 _ (fun q hq _ ↦ hq.elim (fun h ↦ ?_) fun h ↦ (sub q h).1) ?_ fun i hi l hl u hu ↦ ?_
    · have := wl q h; rw [inRange_iff nw8] at this; rw [inRange_iff nwf]; omega
    · have hz := (wrote8 hm3 hb (o := 0) (by decide) (by decide) d7 d8).zero
      rw [d9] at hz
      refine hz.same fun u hu ↦ hl4 _ (.inr (.inr (.inr ⟨_, mem_f, inRange_lt (by show u < 1544; omega)⟩))) fun h ↦ (sub _ h).2 (sub_range nw8 hu)
    · have h1 := hc4 (24 * i + 8 * l + u) (by omega)
      rw [shift_add, shift_add, hfb _ (by omega)] at h1
      have h2 := hE2 i hi l hl u hu
      rw [shift_add, shift_add] at h2
      show _ = some (NativeRustcX64.Sym.byteOf (limb ((rowFold y.ring.fold (bk y t h)).getD i 0) l) u)
      rw [fS_last _ bs hi, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, shift_add, shift_add, h1]; exact h2
  · have A4 := H4.p
    exact H4.walkJ T.ok T.pc F3997 ⟨trivial, trivial⟩ ⟨fun st5 hl ↦ .done _ ⟨_, H4.to T.ok (good3997 T).2 T.F hl g3997 fun hp' hs ↦ A4.to (fun _ _ ↦ rfl) (A4.rg.pj.same hs fun q hq ↦ absurd hq lim_none)⟩, trivial⟩

/-- **A block's fold**, from the first turn of the transpose. -/
theorem fold_run (T : Tk x k kf ka kd y t o) (n : Nums y t) (H : HAt x k (c3644 0) (five y t b) (At44 x y t o b s h P 0) g st) :
    Eventually (x.c.tr (five y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k c3554 (five y t b) (AtFo y t o b s h (setF (rowFold y.ring.fold (bk y t h)) P)) g' st') st :=
  (bits_run T n 127 0 g st rfl H).bindR fun _ ⟨_, H2⟩ ↦ (zero_run T H2).bindR fun _ ⟨_, H3⟩ ↦ (limbs_run T H3).bindR fun _ ⟨_, H4⟩ ↦ copy_run T n H4

end

end

end ProverX64V3Clmul.Whir.Project.Body
