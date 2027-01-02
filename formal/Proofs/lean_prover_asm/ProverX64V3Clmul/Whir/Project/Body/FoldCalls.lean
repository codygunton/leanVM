module

public import ProverX64V3Clmul.Whir.Project.Body.FoldKit
import all ProverX64V3Clmul.Whir.Project.Body.FoldChecks

/-!
# The closure of `Terms::project`: the calls of a block's fold that write the frame, and the transpose

- `frame_rg`: a range of the frame. `HAt.msetF`, `HAt.mcpyF`: a call of `memset` or of `memcpy` whose destination is in the frame.
- `bits_run`: the turns of `c3644`: the columns are transposed, and the first `memset` is done. `zero_run`: the second one, up to the first limb.
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk ProverX64V3Clmul.Whir.Kernels
open ProverX64V3Clmul.Whir.ChunkWalk
open ProverAsm.Model.Whir.StackOpen (Projection rowFold)

public section

variable [Host] {x : Fx} {k kf ka kd : Nat} {y : Project.Lay} {t : Nat} {o : BitVec 64} {b : Pt} {s h : Nat} {P : Projection} {g : Nat → BitVec 64} {st st1 : MachineState} {A B : Cut2}
  {F F' : (Nat → BitVec 64) → MachineData → Prop}

/-- **A range of the frame.** -/
theorem frame_rg (T : Tk x k kf ka kd y t o) {a n : Nat} (ha : 8 ≤ a) (hn : a + n ≤ 11984) (h0 : 0 < n) : NoWrap (x.fb + BitVec.ofNat 64 a) n ∧ (x.fb + BitVec.ofNat 64 a).toNat = x.fb.toNat + a ∧
    x.fb.toNat + 11984 = (rspOf x.m0).toNat ∧ ∀ q, InRange (x.fb + BitVec.ofNat 64 a) n q → x.Bd q ∧ x.fb.toNat + a ≤ q.toNat ∧ q.toNat < x.fb.toNat + a + n := by
  have h1 := T.ok.rsp
  have h2 := T.ok.room
  have hF := T.F
  have e : x.fb.toNat = (rspOf x.m0).toNat - 11984 := by unfold Fx.fb; rw [hF, toNat_sub (by omega)]
  have e1 : (x.fb + BitVec.ofNat 64 a).toNat = x.fb.toNat + a := toNat_add_ofNat _ _ (by omega)
  have nw : NoWrap (x.fb + BitVec.ofNat 64 a) n := by unfold NoWrap; omega
  refine ⟨nw, e1, by omega, fun q hq ↦ ?_⟩
  rw [inRange_iff nw, e1] at hq
  refine ⟨?_, by omega, by omega⟩
  unfold Fx.Bd; rw [hF]; omega

theorem Bd_scr (T : Tk x k kf ka kd y t o) {q : BitVec 64} (hq : x.Bd q) : scratchRet x.m0 x.S1 q := by
  have := T.ok.rsp; have := T.ok.room; have := T.F
  exact (T.ok.scrR q).2 (by unfold Fx.Bd at hq; omega)

theorem fb_ne (T : Tk x k kf ka kd y t o) {i : Nat} (hi : i < 11992) : (x.fb + BitVec.ofNat 64 i).toNat = x.fb.toNat + i := by
  have h1 := T.ok.rsp; have h2 := T.ok.room; have hF := T.F
  have e : x.fb.toNat = (rspOf x.m0).toNat - 11984 := by unfold Fx.fb; rw [hF, toNat_sub (by omega)]
  exact toNat_add_ofNat _ _ (by omega)

theorem gC_nil (E : Env) (d : MachineData) (j : Nat) : gC [] [] [] E d j = E.vars j := by
  rw [gC_gok [] [] [] E d j (by simp [exOf])]; rfl

theorem budget (T : Tk x k kf ka kd y t o) : x.c.rt.budget + x.F ≤ x.S1 := by have := T.room; have := T.F; omega

/-- A pointer into the frame, at a leaf. -/
theorem HAt.frPtr (H : HAt x k A (five y t b) F g st) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) {r : Reg64} {a : Nat} (hr : S.reg r = some (.ptr 0 a)) :
    NativeRustcX64.reg st1.data r = x.fb + BitVec.ofNat 64 a := by
  refine (hm.regs r _ hr).trans ?_
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 a = _
  rw [rs_base H.regs.fr, show g (17, x.F + 8).1 = x.fb from H.fbase, BitVec.ofInt_natCast]

/-- **A call of `memset` in the frame**, of `1536` bytes from byte `a` on. -/
theorem HAt.msetF (T : Tk x k kf ka kd y t o) (H : HAt x k A (five y t b) F g st) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) {i a : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memset" i)) (ha : 8 ≤ a ∧ a + 1536 ≤ 11984) (hs : S.reg .rsp = some (.ptr 0 0)) (hd : S.reg .rdi = some (.ptr 0 a))
    (hn : S.reg .rdx = some (.lit 1536)) (hi : B.i = i) (hok : callC 11984 [] [] A B S [] [(0, a, a + 1536)] = true) (hG : Good x k B (five y t b) F')
    (hP : ∀ (g' : Nat → BitVec 64) (d2 : MachineData), (∀ j, g' j = g j) → (∀ q, (∃ c ∈ five y t b, InRange c.1 c.2 q) → d2.dmem.get? q = st.data.dmem.get? q) →
      (∀ j < 11992, j < a ∨ a + 1536 ≤ j → d2.dmem.get? (x.fb + BitVec.ofNat 64 j) = st1.data.dmem.get? (x.fb + BitVec.ofNat 64 j)) → F' g' d2) :
    Eventually (x.c.tr (five y t b ++ x.old)) (fun st2 ↦ ∃ g', HAt x k B (five y t b) F' g' st2) st1 := by
  obtain ⟨nw, -, e0, rg⟩ := frame_rg T ha.1 ha.2 (by decide)
  have r0 : (A.envAt k g st.data).regions[0]? = some (x.fb, 11992) := by rw [← H.fbase]; show (A.regions g)[0]? = _; rw [Cut.regions_get, H.regs.fr, T.F]; rfl
  refine (H.memset T.ok hm hpc (budget T) hs (HAt.frPtr H hm hd) (n := 1536) (by rw [show NativeRustcX64.reg st1.data .rdx = _ from hm.regs _ _ hn]; rfl) nw (by decide) (fun q hq ↦ .inl (rg q hq).1) hi
    (by rw [T.F]; exact hok) (fun q hq ↦ .inl ⟨_, List.mem_singleton_self _, _, _, r0, by have := rg q hq; simp only; omega, by have := rg q hq; simp only; omega⟩) hG fun d2 hp2 hs2 hl2 _ ↦ ?_).monoR fun _ h ↦ ⟨_, h⟩
  refine hP _ _ (fun j ↦ gC_nil _ _ j) (fun q hq ↦ hs2 q (.inr (.inr hq)) fun h ↦ h.elim lim_none fun h ↦ ?_) fun j hj ho ↦ hl2 _ (.inl ?_) fun h ↦ ?_
  · obtain ⟨c, hc, hq⟩ := hq
    exact (T.ok.blk_off (H.hp.byte hc hq).2).1 (Bd_scr T (rg q h).1)
  · have := (T.ok.frameB H.at2.fixed (i := j) (by rw [T.F]; exact hj)).1
    rwa [H.fbase] at this
  · have := rg _ h
    rw [fb_ne T hj] at this; omega

/-- **A call of `memcpy` in the frame**, of `1536` bytes from byte `c` to byte `a`. -/
theorem HAt.mcpyF (T : Tk x k kf ka kd y t o) (H : HAt x k A (five y t b) F g st) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) {i a c : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" i)) (ha : 8 ≤ a ∧ a + 1536 ≤ c ∧ c + 1536 ≤ 11984) (hs : S.reg .rsp = some (.ptr 0 0)) (hd : S.reg .rdi = some (.ptr 0 a))
    (hr : S.reg .rsi = some (.ptr 0 c)) (hn : S.reg .rdx = some (.lit 1536)) (hi : B.i = i) (hok : callC 11984 [] [] A B S [] [(0, a, a + 1536)] = true) (hG : Good x k B (five y t b) F')
    (hP : ∀ (g' : Nat → BitVec 64) (d2 : MachineData), (∀ j, g' j = g j) → (∀ q, (∃ c ∈ five y t b, InRange c.1 c.2 q) → d2.dmem.get? q = st.data.dmem.get? q) →
      (∀ j < 1536, d2.dmem.get? (x.fb + BitVec.ofNat 64 (a + j)) = st1.data.dmem.get? (x.fb + BitVec.ofNat 64 (c + j))) → F' g' d2) :
    Eventually (x.c.tr (five y t b ++ x.old)) (fun st2 ↦ ∃ g', HAt x k B (five y t b) F' g' st2) st1 := by
  obtain ⟨nw, e1, e0, rg⟩ := frame_rg T (a := a) (n := 1536) ha.1 (by omega) (by decide)
  obtain ⟨nw', e1', -, rg'⟩ := frame_rg T (a := c) (n := 1536) (by omega) ha.2.2 (by decide)
  have r0 : (A.envAt k g st.data).regions[0]? = some (x.fb, 11992) := by rw [← H.fbase]; show (A.regions g)[0]? = _; rw [Cut.regions_get, H.regs.fr, T.F]; rfl
  refine (H.memcpy T.ok hm hpc (budget T) hs (HAt.frPtr H hm hd) (HAt.frPtr H hm hr) (n := 1536) (by rw [show NativeRustcX64.reg st1.data .rdx = _ from hm.regs _ _ hn]; rfl) nw nw' (by decide) (fun q hq ↦ .inl (rg q hq).1)
    (fun q hq ↦ .inl ?_) (by unfold Apart; omega) hi (by rw [T.F]; exact hok)
    (fun q hq ↦ .inl ⟨_, List.mem_singleton_self _, _, _, r0, by have := rg q hq; simp only; omega, by have := rg q hq; simp only; omega⟩) hG fun d2 hp2 hs2 hl2 hc2 ↦ ?_).monoR fun _ h ↦ ⟨_, h⟩
  · have := rg' q hq
    unfold Fx.Fr; rw [T.F]; omega
  refine hP _ _ (fun j ↦ gC_nil _ _ j) (fun q hq ↦ hs2 q (.inr (.inr hq)) fun h ↦ h.elim lim_none fun h ↦ ?_) fun j hj ↦ ?_
  · obtain ⟨c, hc, hq⟩ := hq
    exact (T.ok.blk_off (H.hp.byte hc hq).2).1 (Bd_scr T (rg q h).1)
  · have := hc2 j hj
    rwa [shift_add, shift_add] at this

/-! ## The transpose -/

/-- Before turn `i`. -/
@[expose] def At44 (x : Fx) (y : Project.Lay) (t : Nat) (o : BitVec 64) (b : Pt) (s h : Nat) (P : Projection) (i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  AtFo y t o b s h P g d ∧ g 145 = bA y t h ∧ Cols x (bk y t h) i d.dmem

theorem AtFo.hl (H : AtFo y t o b s h P g st.data) : h < Body.len y t := by have := sw_num H.rg.lt; have := H.hi; omega

theorem good3644 (T : Tk x k kf ka kd y t o) (n : Nums y t) (i : Nat) : Good x k (c3644 i) (five y t b) (At44 x y t o b s h P i) := T.good (W := []) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl fun g d _ H ↦
  ⟨H.1.rg.gh, by intro q hq; obtain rfl := List.mem_singleton.mp hq; show In _ (g 145) 8192; rw [H.2.1]; exact (T.blkIn n (AtFo.hl (st := ⟨d, 0⟩) H.1)).1, by simp, List.Pairwise.nil, by
    intro q hq; obtain rfl := List.mem_singleton.mp hq; exact ⟨(145, 8192), rfl, by decide, (BitVec.add_zero _).symm⟩⟩

/-- **What a turn writes** is the next eight columns. -/
theorem turn_cols (T : Tk x k kf ka kd y t o) (n : Nums y t) {i : Nat} (hi : i < 128) (H : HAt x k (c3644 i) (five y t b) (At44 x y t o b s h P i) g st) {S : SState}
    (hm : Match ((c3644 i).envAt k g st.data) S st1.data) (ht : turn i S = true) : ∀ r < 64, ∃ u, st1.data.dmem.get? (x.fb + BitVec.ofNat 64 (3744 + 64 * i + r)) = some u ∧ ColB (bk y t h) i r u := by
  intro r hr
  obtain ⟨hA, h145, -⟩ := H.p
  obtain ⟨w2, w3⟩ := T.blkIn n hA.hl
  simp only [turn, Bool.and_eq_true, List.all_eq_true, List.mem_range, turnW, Bool.or_eq_true] at ht
  obtain ⟨ht1, ht2⟩ := ht
  obtain ⟨hk, hw⟩ := ht2 (r / 8) (by omega)
  have W := H.frameW hm (i := 3744 + 64 * i + 8 * (r / 8)) (by rw [T.F]; omega) (by omega) ht1 hk
  have e33 : ((c3644 i).envAt k g st.data).base 33 = bA y t h := (rs_base (p := (145, 8192)) rfl).trans h145
  have hf : ∀ q < 8, (Sym.load 33 (64 * i + 8 * q) 8).eval ((c3644 i).envAt k g st.data) = ((bk y t h).getD (8 * i + q) 0).lane.toBitVec := fun q hq ↦ by
    refine load8 e33 ?_
    have := Hp.readW H.hp T.ok w2 (by omega) (w3 (8 * i + q) (by omega))
    rwa [show 8 * (8 * i + q) = 64 * i + 8 * q by omega] at this
  have hb : ∃ bb, wat S 0 (3744 + 64 * i + 8 * (r / 8)) = tt (pk (fun q ↦ .load 33 (64 * i + 8 * q) 8) (r / 8) bb) := by
    rcases hw with hw | hw
    · exact ⟨_, eq_of_beq hw⟩
    · exact ⟨_, eq_of_beq hw⟩
  obtain ⟨bb, hb⟩ := hb
  have := W.get (o := 3744 + 64 * i + 8 * (r / 8)) (t := r % 8) (by omega)
  rw [show 3744 + 64 * i + 8 * (r / 8) + r % 8 = 3744 + 64 * i + r by omega] at this
  refine ⟨_, this, fun q hq ↦ ?_⟩
  rw [byte_bit _ hq, hb, tt_bit _ (by omega), show (8 * (r % 8) + q) % 8 = q by omega, show (8 * (r % 8) + q) / 8 = r % 8 by omega, pk_bit _ (by omega) _ (by omega), show (8 * q + r % 8) / 8 = q by omega, hf q hq,
    show 8 * (r / 8) + (8 * q + r % 8) % 8 = r by omega]
  rfl

/-- At the cuts without regions. -/
@[expose] def At18 (x : Fx) (y : Project.Lay) (t : Nat) (o : BitVec 64) (b : Pt) (s h : Nat) (P : Projection) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  AtFo y t o b s h P g d ∧ Cols x (bk y t h) 128 d.dmem

theorem good3718 (T : Tk x k kf ka kd y t o) : Good x k c3718 (five y t b) (At18 x y t o b s h P) := good0 T ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl fun _ _ h ↦ h.1.rg.gh
theorem good3733 (T : Tk x k kf ka kd y t o) : Good x k c3733 (five y t b) (At18 x y t o b s h P) := good0 T ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl fun _ _ h ↦ h.1.rg.gh

omit [Host] in
/-- Memory that is the same in the blocks holds the same projection. -/
theorem Pj.of_eq {d d' : MachineData} (h : Pj y t b P d.dmem) (hs : ∀ q, (∃ c ∈ five y t b, InRange c.1 c.2 q) → d'.dmem.get? q = d.dmem.get? q) : Pj y t b P d'.dmem := by
  have kk : ∀ {c : BitVec 64 × Nat}, c ∈ five y t b → ∀ {i}, i < c.2 → d'.dmem.get? (c.1 + BitVec.ofNat 64 i) = d.dmem.get? (c.1 + BitVec.ofNat 64 i) := fun hc _ hi ↦ hs _ ⟨_, hc, inRange_lt hi⟩
  exact { h with
    q := h.q.same fun i hi ↦ kk mem_q hi
    s := h.s.same fun i hi ↦ kk mem_s (by show i < 1536; omega)
    m := h.m.same fun i hi ↦ kk mem_m (by show i < 24; omega)
    dt := fun i hi ↦ (h.dt i hi).same fun u hu ↦ by rw [shift_add]; exact kk mem_d (by show _ < 32 * y.P; omega)
    dv := fun i hi e he ↦ (h.dv i hi e he).same fun u hu ↦ by rw [shift_add]; exact kk mem_d (by show _ < 32 * y.P; omega)
    ft := h.ft.same fun u hu ↦ kk mem_f (by show u < 1544; omega)
    fv := fun a ha ↦ (h.fv a ha).same fun j hj ↦ by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, shift_add]; exact kk mem_f (by show _ < 1544; omega) }

/-- **The turns of the transpose.** -/
theorem bits_run (T : Tk x k kf ka kd y t o) (n : Nums y t) : ∀ m i (g : Nat → BitVec 64) (st : MachineState), i + m = 127 → HAt x k (c3644 i) (five y t b) (At44 x y t o b s h P i) g st →
    Eventually (x.c.tr (five y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k c3718 (five y t b) (At18 x y t o b s h P) g' st') st := by
  intro m
  induction m with
  | zero =>
    intro i g st hm0 H
    obtain rfl : i = 127 := by omega
    obtain ⟨hA, h145, hC⟩ := H.p
    obtain ⟨c1, c2, c3, c4, -, c6, c7⟩ := g3644
    refine H.walkJ T.ok T.pc F3644 ⟨rfl, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    have hT := turn_cols T n (by decide) H hm c2
    have hC' : Cols x (bk y t h) 128 st'.data.dmem := fun j hj r hr ↦ by
      by_cases e : j = 127
      · subst e; exact hT r hr
      · obtain ⟨u, h1, h2⟩ := hC j (by omega) r hr
        refine ⟨u, (H.frameB T.ok hm c7 (by rw [T.F]; omega) ?_).trans h1, h2⟩
        intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> simp only [ite_true] <;> omega
    exact HAt.msetF T H hm hpc (a := 2200) (by decide) c3 c4 c6 rfl c1 (good3718 T) fun g' d2 hg hk hf ↦ ⟨hA.to (fun j _ ↦ hg j) (hA.rg.pj.of_eq hk), hC'.same (by decide) fun i h1 h2 ↦ hf i (by omega) (by omega)⟩
  | succ m ih =>
    intro i g st hm0 H
    obtain ⟨hA, h145, hC⟩ := H.p
    obtain ⟨S, hrun, hS⟩ := one_spec (bits3644 i (by omega))
    simp only [Bool.and_eq_true] at hS
    obtain ⟨⟨hE, ht⟩, hw⟩ := hS
    refine H.walkJ T.ok T.pc hrun ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
    refine ih (i + 1) _ st' (by omega) (H.to T.ok (good3644 T n (i + 1)) T.F hl hE fun hp' hs ↦ ⟨hA.to (fun _ _ ↦ rfl) (hA.rg.pj.same hs fun q hq ↦ absurd hq lim_none), h145, fun j hj r hr ↦ ?_⟩)
    by_cases e : j = i
    · subst e; exact turn_cols T n (by omega) H hl.1 ht r hr
    · obtain ⟨u, h1, h2⟩ := hC j (by omega) r hr
      refine ⟨u, (H.frameB T.ok hl.1 hw (by rw [T.F]; omega) ?_).trans h1, h2⟩
      intro q hq
      obtain rfl := List.mem_singleton.mp hq
      simp only [ite_true]; omega

/-- Before limb `kk`. -/
@[expose] def At38 (x : Fx) (y : Project.Lay) (t : Nat) (o : BitVec 64) (b : Pt) (s h : Nat) (P : Projection) (kk : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  AtFo y t o b s h P g d ∧ Cols x (bk y t h) 128 d.dmem ∧ g 146 = y.nibp + BitVec.ofNat 64 (480 + 512 * kk) ∧ Rows x y.ring.fold (bk y t h) kk 0 d.dmem

theorem good3738 (T : Tk x k kf ka kd y t o) (kk : Nat) : Good x k (c3738 kk) (five y t b) (At38 x y t o b s h P kk) := good0 T ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl fun _ _ h ↦ h.1.rg.gh

/-- **The second `memset`**, up to the first limb. -/
theorem zero_run (T : Tk x k kf ka kd y t o) (H : HAt x k c3718 (five y t b) (At18 x y t o b s h P) g st) :
    Eventually (x.c.tr (five y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k (c3738 0) (five y t b) (At38 x y t o b s h P 0) g' st') st := by
  obtain ⟨hA, hC⟩ := H.p
  obtain ⟨c1, c2, c3, -, c5, c6⟩ := g3718
  refine H.walkJ T.ok T.pc F3718 ⟨rfl, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hC' := hC.same (d' := st'.data) (by decide) fun i h1 h2 ↦ H.frameB T.ok hm c6 (by rw [T.F]; omega) (by intro q hq; obtain rfl := List.mem_singleton.mp hq; simp only [ite_true]; omega)
  refine (HAt.msetF T H hm hpc (a := 664) (by decide) c2 c3 c5 rfl c1 (good3733 T (b := b) (s := s) (h := h) (P := P)) fun g' d2 hg hk hf ↦
    ⟨hA.to (fun j _ ↦ hg j) (hA.rg.pj.of_eq hk), hC'.same (by decide) fun i h1 h2 ↦ hf i (by omega) (by omega)⟩).bindR fun st2 ⟨g2, H2⟩ ↦ ?_
  obtain ⟨hA2, hC2⟩ := H2.p
  refine H2.walkJ T.ok T.pc F3733 ⟨trivial, trivial⟩ ⟨fun st3 hl ↦ .done _ ⟨_, H2.to T.ok (good3738 T 0) T.F hl g3733.1 fun hp' hs ↦ ⟨hA2.to (fun j hj ↦ keepsF_out (by decide) hj)
    (hA2.rg.pj.same hs fun q hq ↦ absurd hq lim_none), hC2.same (by decide) fun i h1 h2 ↦ H2.frameB T.ok hl.1 g3733.2 (by rw [T.F]; omega) (by intro q hq; cases hq), ?_, fun l r hr hl' ↦ by omega⟩⟩, trivial⟩
  show BinOp.apply .add .W64 (g2 57) (BitVec.ofNat 64 480) = _
  rw [add64, hA2.rg.gh 57 (by decide) (by decide)]; rfl

end

end ProverX64V3Clmul.Whir.Project.Body
