module

public import ProverX64V3Clmul.Whir.Project.Body.FoldRun
public import ProverX64V3Clmul.Whir.Project.Body.FlushCall
public import ProverX64V3Clmul.Whir.Project.Body.RingChecks
import all ProverX64V3Clmul.Whir.Project.Body.RingChecks

/-!
# The closure of `Terms::project`: a sweep's pass over the ring

- `RB`: the projection after the blocks below `h` of the pass. `setM`: the mass grows by a block's entry of `e_hi`.
- `tag_run`: a block that is no repeat flushes. `ring_run`: a block at the ring, its fold computed if none is pending. `rings`: the whole pass, `Rings`.
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk ProverX64V3Clmul.Whir.Kernels
open ProverX64V3Clmul.Whir.ChunkWalk
open ProverAsm.Model.Whir.StackOpen (Projection rowFold getD_modify' flush_fields)

@[expose] public section

/-- After the blocks below `h` of the rings' pass of sweep `s`. -/
def RB (y : Project.Lay) (t s h : Nat) : Projection := (List.range' (sLo s) (h - sLo s)).foldl (Projection.ringBlock y.T (words y t) (rep y t)) (prM y t s)

/-- The ring's mass grows by `e`. -/
def setM (e : E) (P : Projection) : Projection := { P with masses := P.masses.modify 0 (· + e) }

/-- A block that is no repeat flushes. -/
def flushB (y : Project.Lay) (t h : Nat) (P : Projection) : Projection := if rep y t h then P else P.flush

/-- The entry of `e_hi` of block `h`. -/
def eH (y : Project.Lay) (t h : Nat) : E := y.ring.eHi.getD (Body.lo y t + h) 0

/-- The ring at block `h`. -/
def atRing (y : Project.Lay) (t h : Nat) (P : Projection) : Projection :=
  if eH y t h = 0 then P else if (P.folds.getD 0 none).isSome then setM (eH y t h) P else setF (rowFold y.ring.fold (bk y t h)) (setM (eH y t h) P)

section
variable [Kraken.Labels] (y : Project.Lay) (t : Nat) (o : BitVec 64) (b : Pt)

/-- **Block `h` of the pass**, with the projection `P`. -/
structure AtG (s h : Nat) (P : Projection) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  rg : AtRg y t o b s P g d
  lo : sLo s ≤ h
  hi : h < sHi y t s
  v118 : (g 118).toNat = h

/-- The block's entry of `e_hi` is known. -/
structure AtE (s h : Nat) (P : Projection) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  ag : AtG y t o b s h P g d
  v111 : g 111 = y.ehp + BitVec.ofNat 64 (24 * (Body.lo y t + h))

end

end

public section

theorem RB_zero (y : Project.Lay) (t s : Nat) : RB y t s (sLo s) = prM y t s := by unfold RB; rw [Nat.sub_self]; rfl

theorem RB_last (y : Project.Lay) (t s : Nat) : RB y t s (sHi y t s) = prS y t (s + 1) := (prS_succ y t s).symm

theorem ring_eq {y : Project.Lay} (hr : y.T.rings.length = 1) : y.T.rings = [y.ring] := by
  obtain ⟨r, hr⟩ := List.length_eq_one_iff.mp hr
  unfold Project.Lay.ring; rw [hr]; rfl

theorem RB_succ {y : Project.Lay} {t s h : Nat} (hr : y.T.rings.length = 1) (hh : sLo s ≤ h) (hs : (flushB y t h (RB y t s h)).start = Body.lo y t) :
    RB y t s (h + 1) = atRing y t h (flushB y t h (RB y t s h)) := by
  have e1 : RB y t s (h + 1) = Projection.ringBlock y.T (words y t) (rep y t) (RB y t s h) h := by
    unfold RB
    rw [show h + 1 - sLo s = (h - sLo s) + 1 by omega, List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul, Nat.add_sub_cancel' hh]
  rw [e1]
  have e2 : Projection.ringBlock y.T (words y t) (rep y t) (RB y t s h) h = (Projection.ringAt (bk y t h) h (flushB y t h (RB y t s h), none) (y.ring, 0)).1 := by
    unfold Projection.ringBlock; rw [ring_eq hr]; rfl
  rw [e2]
  generalize flushB y t h (RB y t s h) = Q at hs ⊢
  unfold Projection.ringAt atRing eH
  simp only [hs]
  by_cases h0 : y.ring.eHi.getD (Body.lo y t + h) 0 = 0
  · rw [ite_eq_left h0]; simp [h0]
  · rw [ite_eq_right h0]
    simp only [beq_iff_eq, h0, ite_false]
    cases hq : Q.folds.getD 0 none with
    | none => rfl
    | some a => rfl

variable [Host] {x : Fx} {k kf ka kd : Nat} {y : Project.Lay} {t : Nat} {o : BitVec 64} {b : Pt} {s h : Nat} {P : Projection} {g : Nat → BitVec 64} {st st1 : MachineState}

/-- **The mass grows.** -/
theorem Pj.setMass {d d' : MachineData} (h : Pj y t b P d.dmem) (hp : Hp x (five y t b) d) {W : BitVec 64 → Prop} (hs : Same x (five y t b) d.dmem d'.dmem W) (e : E)
    (hW : ∀ q, W q → InRange b.m 24 q) (hv : ∀ l < 3, W8 d'.dmem (b.m + BitVec.ofNat 64 (8 * l)) (limb (P.masses.getD 0 0) l ^^^ limb e l)) : Pj y t b (setM e P) d'.dmem := by
  obtain ⟨⟨a1, a2, a3, a4⟩, -, -, -⟩ := five_sep hp
  have kq : ∀ q, InRange b.q (24 * (y.P * Body.len y t)) q → ¬ W q := fun q h1 h2 ↦ a4 q (hW q h2) h1
  have ks : ∀ q, InRange b.s 1536 q → ¬ W q := fun q h1 h2 ↦ a3 q (hW q h2) h1
  have kf : ∀ q, InRange b.f 1544 q → ¬ W q := fun q h1 h2 ↦ a1 q (hW q h2) h1
  have kd : ∀ q, InRange b.d (32 * y.P) q → ¬ W q := fun q h1 h2 ↦ a2 q (hW q h2) h1
  exact { h with
    ms := by simpa [setM] using h.ms
    q := h.q.same fun i hi ↦ keepB hs mem_q kq hi
    s := h.s.same fun i hi ↦ keepB hs mem_s ks (by show i < 1536; omega)
    dt := fun i hi ↦ (h.dt i hi).same fun u hu ↦ by rw [shift_add]; exact keepB hs mem_d kd (by show _ < 32 * y.P; omega)
    dv := fun i hi e he ↦ (h.dv i hi e he).same fun u hu ↦ by rw [shift_add]; exact keepB hs mem_d kd (by show _ < 32 * y.P; omega)
    ft := h.ft.same fun u hu ↦ keepB hs mem_f kf (by show u < 1544; omega)
    fv := fun a ha ↦ (h.fv a ha).same fun j hj ↦ by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, shift_add]; exact keepB hs mem_f kf (by show _ < 1544; omega)
    m := fun i hi l hl ↦ by
      obtain rfl : i = 0 := by omega
      show W8 _ _ (limb ((P.masses.modify 0 (· + e)).getD 0 0) l)
      rw [getD_modify', ite_eq_left ⟨rfl, by rw [h.ms]; decide⟩, limb_add, Nat.mul_zero, Nat.zero_add]
      exact hv l hl }

theorem AtG.to {g' : Nat → BitVec 64} {d d' : MachineData} {P' : Projection} (H : AtG y t o b s h P g d) (hg : ∀ j, j < 93 ∨ j ∈ [113, 114, 115, 117, 118] → g' j = g j) (hj : Pj y t b P' d'.dmem) : AtG y t o b s h P' g' d' :=
  ⟨H.rg.to (fun j h ↦ hg j (h.imp_right fun h ↦ by revert h; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)) hj, H.lo, H.hi, by rw [hg _ (.inr (by decide))]; exact H.v118⟩

theorem AtG.hl {d : MachineData} (H : AtG y t o b s h P g d) : h < Body.len y t := by have := sw_num H.rg.lt; have := H.hi; omega

theorem good3560 (T : Tk x k kf ka kd y t o) : Good x k c3560 (five y t b) (AtG y t o b s h P) ∧ Good x k c3567 (five y t b) (AtG y t o b s h P) ∧ Good x k c3575 (five y t b) (AtG y t o b s h P) ∧
    Good x k c3362 (five y t b) (AtRg y t o b s P) := ⟨good0 T ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl fun _ _ h ↦ h.rg.gh, good0 T ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl fun _ _ h ↦ h.rg.gh, good0 T ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl fun _ _ h ↦ h.rg.gh,
      good0 T ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl fun _ _ h ↦ h.gh⟩

/-- The entries of `e_hi`. -/
theorem Tk.ehIn (T : Tk x k kf ka kd y t o) (n : Nums y t) (hh : h < Body.len y t) : In x.Rd (y.ehp + BitVec.ofNat 64 (24 * (Body.lo y t + h))) 24 ∧
    ∀ l < 3, W8 x.m0.dmem (y.ehp + BitVec.ofNat 64 (24 * (Body.lo y t + h)) + BitVec.ofNat 64 (8 * l)) (limb (eH y t h) l) := by
  obtain ⟨nL, hS⟩ := T.sh
  have hz : y.ring.eHi.size = nB y := hS.ring.2.1
  have hm : (y.ehp, y.ring.eHi.toList.flatMap E.toBytes) ∈ y.regs := List.mem_append_left _ (List.mem_append_left _ (by simp))
  have hl : (y.ring.eHi.toList.flatMap E.toBytes).length = 24 * nB y := by simp [List.length_flatMap, length_eBytes, Nat.mul_comm, hz]
  have hb := n.hiB
  have hi : Body.lo y t + h < nB y := by unfold Body.len at hh; omega
  have := regIn T.inm T.rd hm (by rw [hl]; omega)
  rw [hl] at this
  refine ⟨this.part (by omega) (by decide), fun l hl' ↦ ?_⟩
  have hr := T.inm.regs _ hm
  have := W8.of_wordAt (es_word (xs := y.ring.eHi.toList) (d := x.m0.dmem) (a := y.ehp) ⟨by rw [show 24 * y.ring.eHi.toList.length = 24 * nB y by simp [hz]]; rw [← hl]; exact hr.1, hr.2⟩ (i := Body.lo y t + h) (by simpa [hz] using hi) hl')
  rw [ofNat_toNat, ProverAsm.Model.Whir.Induce.array_getD_toList] at this
  rw [shift_add]; exact this

/-- The place of a block's entry of `e_hi`, as the code finds it. -/
theorem el_e (n : Nums y t) {u : Nat → BitVec 64} (hg : Gh y t o b u) (h1 : (u 118).toNat = h) (hh : h < Body.len y t) {env : Env} (he : env.vars = u) :
    (el 58 (.bin .add .W64 (.var 62) (.var 118))).eval env = y.ehp + BitVec.ofNat 64 (24 * (Body.lo y t + h)) := by
  have hb := n.PB
  have hP := n.P0
  have hl := n.hiB
  have hB : nB y ≤ nB y * y.P := Nat.le_mul_of_pos_right _ hP
  have v62 := (hg.nv n).v62
  unfold Body.len at hh
  show BinOp.apply .add .W64 (env.vars 58) ((Sym.bin .mul .W64 (.bin .add .W64 (.bin .add .W64 (.var 62) (.var 118)) (.bin .mul .W64 (.bin .add .W64 (.var 62) (.var 118)) (.lit 2))) (.lit 8)).eval env) = _
  rw [nv_eval _ (by num_simp), add64, he, hg 58 (by decide) (by decide)]
  congr 2
  num_simp
  rw [he, h1, v62]; omega

theorem good3581 (T : Tk x k kf ka kd y t o) (n : Nums y t) : Good x k c3581 (five y t b) (AtE y t o b s h P) := T.good (W := []) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl fun g d hP H ↦ by
  have A := H.ag
  have g73 : g 73 = b.f := A.rg.gh 73 (by decide) (by decide)
  have g74 : g 74 = b.m := A.rg.gh 74 (by decide) (by decide)
  have p1 : Part (b.f, 1544) b.f 8 := ⟨0, (BitVec.add_zero _).symm, by show 0 + 8 ≤ 1544; decide, by decide⟩
  have p2 : Part (b.m, 24) b.m 24 := ⟨0, (BitVec.add_zero _).symm, by show 0 + 24 ≤ 24; decide, by decide⟩
  refine ⟨A.rg.gh, ?_, ?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩, ?_⟩
  · intro q hq; obtain rfl := List.mem_singleton.mp hq; show In _ (g 111) 24; rw [H.v111]; exact (T.ehIn n A.hl).1
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show Bl _ (g 73) 8; rw [g73]; exact ⟨_, mem_f, p1⟩
    · show Bl _ (g 74) 24; rw [g74]; exact ⟨_, mem_m, p2⟩
  · intro q hq
    obtain rfl := List.mem_singleton.mp hq
    show Apart (g 73) 8 (g 74) 24
    rw [g73, g74]
    obtain ⟨⟨h1, -⟩, -⟩ := five_sep hP
    exact apart_of (by decide) (by decide) fun i hi j hj e ↦ h1 _ (p2.in_ hj) (e ▸ p1.in_ hi)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨(111, 24), rfl, by decide, ?_⟩
      show _ = g 111 + 0#64
      rw [el_e (env := c3581.envAt k g d) n A.rg.gh A.v118 A.hl rfl, H.v111, BitVec.add_zero]
    · exact ⟨(73, 8), rfl, by decide, (BitVec.add_zero _).symm⟩
    · exact ⟨(74, 24), rfl, by decide, (BitVec.add_zero _).symm⟩

/-- **The repeat tag**: a block that is no repeat flushes. -/
theorem tag_run (T : Tk x k kf ka kd y t o) (n : Nums y t) (H : HAt x k c3560 (five y t b) (AtG y t o b s h P) g st) :
    Eventually (x.c.tr (five y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k c3581 (five y t b) (AtE y t o b s h (flushB y t h P)) g' st') st := by
  have keep1 : ∀ {σ : List (Nat × Sym)} {E : Env}, σ.all (fun p ↦ p.1 == 111 || p.1 == 127) = true → ∀ j, j < 93 ∨ j ∈ [113, 114, 115, 117, 118] → gOf σ E j = E.vars j := fun hσ j hj ↦ gOf_out fun p hp e ↦ by
    have := List.all_eq_true.mp hσ p hp
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    omega
  -- the flush
  have fl : ∀ (g : Nat → BitVec 64) (st : MachineState), rep y t h = false → HAt x k c3567 (five y t b) (AtG y t o b s h P) g st →
      Eventually (x.c.tr (five y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k c3581 (five y t b) (AtE y t o b s h (flushB y t h P)) g' st') st := fun g st hr H ↦ by
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := h3567
    have A := H.p
    have gs := five_sep H.hp
    have hfb : flushB y t h P = P.flush := by unfold flushB; rw [hr]; rfl
    refine H.walkJ T.ok T.pc R3567 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    obtain ⟨hp1, hs1⟩ := H.leaf T.ok hm (lim := []) (by rw [T.F]; decide +kernel) (by simp)
    have hj1 := A.rg.pj.same hs1 fun q hq ↦ absurd hq lim_none
    have hpq : (five y t b).Pairwise (· ≠ ·) := H.hp.sep.imp_of_mem fun {a c} ha _ hd e ↦ by
      subst e
      have h0 := (H.hp.blk _ ha).pos
      have hb := inRange_lt (b := a.1) h0
      exact hd _ hb hb
    refine (HAt.flush T H hm hpc c2 ((hm.regs _ _ c3).trans (A.rg.gh 73 (by decide) (by decide))) ((hm.regs _ _ c4).trans rfl) ((hm.regs _ _ c5).trans (A.rg.gh 74 (by decide) (by decide))) ((hm.regs _ _ c6).trans rfl)
      ((hm.regs _ _ c7).trans (A.rg.gh 71 (by decide) (by decide))) ((hm.regs _ _ c8).trans rfl) (fun _ h ↦ h) hpq hp1 hj1 (B := c3575) rfl c1 (fun q hq r bb nn h0 hr hin ↦ ?_)
      (good3560 T (b := b) (s := s) (h := h) (P := P.flush)).2.2.1 fun d2 _ _ hj2 ↦ A.to (fun j _ ↦ gC_nil _ _ j) hj2).bindR fun st2 H2 ↦ ?_
    · have hsh : Walk.Shape { L0 with words := [] } [] [] [] c3567 := ⟨rfl, rfl, rfl, rfl, rfl⟩
      rcases hsh.get h0 hr with ⟨-, -, p, hp, rfl, rfl⟩ | ⟨-, -, p, hp, -⟩ | ⟨i, p, -, -, -, hp, -⟩
      · obtain ⟨w1, w2, w3⟩ := T.ro A.rg.gh p (by simpa using hp)
        have hw := (inRange_iff w1).1 hin
        obtain ⟨i, hi, rfl⟩ := addr_of_range hw.1 hw.2
        have hbl : ∃ c ∈ five y t b, InRange c.1 c.2 (g p.1 + BitVec.ofNat 64 i) := by
          rcases hq with hq | hq | hq
          · refine ⟨_, mem_f, ?_⟩
            have nwf := H.hp.noWrap (mem_f (y := y) (t := t) (b := b))
            rw [inRange_iff (by unfold NoWrap at nwf ⊢; omega)] at hq
            exact (inRange_iff nwf).2 (by simp only; omega)
          · exact ⟨_, mem_m, hq⟩
          · exact ⟨_, mem_s, hq⟩
        obtain ⟨c, hc, hq⟩ := hbl
        exact (T.ok.blk_off (H.hp.byte hc hq).2).2.2 (w3 i hi)
      · cases hp
      · simp at hp
    · obtain A2 := H2.p
      exact H2.walkJ T.ok T.pc R3575 ⟨trivial, trivial⟩ ⟨fun st3 hl ↦ .done _ ⟨_, H2.to T.ok (good3581 T n) T.F hl h3575 fun hp' hs ↦ ⟨by rw [hfb]; exact A2.to (keep1 rfl) (A2.rg.pj.same hs fun q hq ↦ absurd hq lim_none),
        el_e n A2.rg.gh A2.v118 A2.hl rfl⟩⟩, trivial⟩
  have A := H.p
  have V := A.rg.gh.nv n
  have v118 := A.v118
  have v67 := V.v67
  refine H.walkJ T.ok T.pc R3560 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · have c := condT hl.2.1.1 (by num_simp; omega)
    num_at c
    exact fl _ _ ((rep_tag n A.hl).2 (by omega)) (H.to T.ok (good3560 T).2.1 T.F hl h3560.1 fun hp' hs ↦ A.to (fun _ _ ↦ rfl) (A.rg.pj.same hs fun q hq ↦ absurd hq lim_none))
  · have c := condF hl.2.1.1 (by num_simp; omega)
    num_at c
    obtain ⟨r1, r2⟩ := T.repIn n (show h < nRep y t by omega)
    have cl2 : Good x k c3564 (five y t b) (fun g d ↦ AtG y t o b s h P g d ∧ g 127 = repP y t + BitVec.ofNat 64 h) := T.good (W := []) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl fun g d _ H ↦
      ⟨H.1.rg.gh, by intro q hq; obtain rfl := List.mem_singleton.mp hq; show In _ (g 127) 1; rw [H.2]; exact r1, by simp, List.Pairwise.nil, by
          intro q hq; obtain rfl := List.mem_singleton.mp hq
          refine ⟨(127, 1), rfl, by decide, ?_⟩
          show BinOp.apply .add .W64 (g 68) (g 118) = g 127 + 0#64
          rw [H.2, add64, H.1.rg.gh 68 (by decide) (by decide), show g 118 = BitVec.ofNat 64 h by rw [← H.1.v118, ofNat_toNat], BitVec.add_zero]; rfl⟩
    have H2 := H.to T.ok cl2 T.F hl h3560.2 fun hp' hs ↦ ⟨A.to (keep1 rfl) (A.rg.pj.same hs fun q hq ↦ absurd hq lim_none), by
      show BinOp.apply .add .W64 (g 68) (g 118) = _
      rw [add64, A.rg.gh 68 (by decide) (by decide), show g 118 = BitVec.ofNat 64 h by rw [← v118, ofNat_toNat]]; rfl⟩
    obtain ⟨A2, e2⟩ := H2.p
    generalize gOf _ (c3560.envAt k g st.data) = g2 at H2 A2 e2
    have tg := tag_eq (env := c3564.envAt k g2 st'.data) (r := 33) (B := rep y t h) ((rs_base (p := (127, 1)) rfl).trans e2) (by
      rw [show (c3564.envAt k g2 st'.data).mem0 = st'.data.dmem from rfl, H2.hp.read T.ok (by have := r1.2.2 0 (by decide); rwa [show repP y t + BitVec.ofNat 64 h + BitVec.ofNat 64 0 = repP y t + BitVec.ofNat 64 h from BitVec.add_zero _] at this)]
      exact r2)
    refine H2.walkJ T.ok T.pc R3564 ⟨trivial, trivial, trivial⟩ ⟨fun st3 hl3 ↦ ?_, fun st3 hl3 ↦ ?_, trivial⟩
    · have c : _ = true := hl3.2.1.1
      rw [SBool.eval, tg.1] at c
      have hr : rep y t h = true := by simpa using c
      exact .done _ ⟨_, H2.to T.ok (good3581 T n) T.F hl3 h3564.1 fun hp' hs ↦ ⟨by unfold flushB; rw [hr]; exact A2.to (keep1 rfl) (A2.rg.pj.same hs fun q hq ↦ absurd hq lim_none), el_e n A2.rg.gh A2.v118 A2.hl rfl⟩⟩
    · have c : _ = false := hl3.2.1.1
      rw [SBool.eval, tg.1] at c
      exact fl _ _ (by simpa using c) (H2.to T.ok (good3560 T).2.1 T.F hl3 h3564.2 fun hp' hs ↦ A2.to (fun _ _ ↦ rfl) (A2.rg.pj.same hs fun q hq ↦ absurd hq lim_none))

theorem or_zero3 {a b c : BitVec 64} : a ||| b ||| c = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  constructor
  · intro h
    have k : ∀ i, (a.getLsbD i || b.getLsbD i || c.getLsbD i) = false := fun i ↦ by rw [← BitVec.getLsbD_or, ← BitVec.getLsbD_or, h]; simp
    refine ⟨?_, ?_, ?_⟩ <;>
    · apply BitVec.eq_of_getLsbD_eq
      intro i _
      have := k i
      simp only [Bool.or_eq_false_iff] at this
      simp [this]
  · rintro ⟨rfl, rfl, rfl⟩; simp

/-- **The ring at a block**, its fold computed if none is pending. -/
theorem ring_run (T : Tk x k kf ka kd y t o) (n : Nums y t) (H : HAt x k c3581 (five y t b) (AtE y t o b s h P) g st) :
    Eventually (x.c.tr (five y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k c3554 (five y t b) (AtFo y t o b s h (atRing y t h P)) g' st') st := by
  have A := H.p.ag
  have V := A.rg.gh.nv n
  have hhl := A.hl
  have hl2 := n.hiB
  have hhn : Body.lo y t + h < nB y := by unfold Body.len at hhl; omega
  have hB : nB y < 2 ^ 58 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ n.P0) n.PB
  have v118 := A.v118
  have v62 := V.v62
  have v27 := V.v27
  have v69 := V.v69
  obtain ⟨i1, i2⟩ := T.ehIn n hhl
  have e33 : (c3581.envAt k g st.data).base 33 = y.ehp + BitVec.ofNat 64 (24 * (Body.lo y t + h)) := (rs_base (p := (111, 24)) rfl).trans H.p.v111
  have g74 : g 74 = b.m := A.rg.gh 74 (by decide) (by decide)
  have e35 : (c3581.envAt k g st.data).base 35 = b.m := (rs_base (p := (74, 24)) rfl).trans g74
  have L1 : ∀ l < 3, (Sym.load 33 (8 * l) 8).eval (c3581.envAt k g st.data) = limb (eH y t h) l := fun l hl ↦ load8 e33 (Hp.readW H.hp T.ok i1 (by omega) (i2 l hl))
  have L2 : ∀ l < 3, (Sym.load 35 (8 * l) 8).eval (c3581.envAt k g st.data) = limb (P.masses.getD 0 0) l := fun l hl ↦ load8 e35 (by
    have := A.rg.pj.m 0 (by decide) l hl
    rwa [Nat.mul_zero, Nat.zero_add] at this)
  have hz : (SBool.cmp .eq .W64 (.bin .or .W64 (.bin .or .W64 (.load 33 8 8) (.load 33 0 8)) (.load 33 16 8)) (.lit 0)).eval (c3581.envAt k g st.data) = decide (eH y t h = 0) := by
    rw [ev_eq]
    have e : (Sym.bin .or .W64 (.bin .or .W64 (.load 33 8 8) (.load 33 0 8)) (.load 33 16 8)).eval (c3581.envAt k g st.data) = limb (eH y t h) 1 ||| limb (eH y t h) 0 ||| limb (eH y t h) 2 := by
      show BinOp.apply .or .W64 (BinOp.apply .or .W64 _ _) _ = _
      rw [or64, or64]
      exact congrArg₂ (· ||| ·) (congrArg₂ (· ||| ·) (L1 1 (by decide)) (L1 0 (by decide))) (L1 2 (by decide))
    rw [e]
    congr 1
    apply propext
    constructor
    · intro h0
      obtain ⟨h1, h2, h3⟩ := or_zero3.mp h0
      refine limb_ext fun l hl ↦ ?_
      rw [limb_zero]
      rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;> assumption
    · intro h0; rw [h0, limb_zero, limb_zero, limb_zero]; rfl
  have t2 := tag_eq (env := c3581.envAt k g st.data) (r := 34) (B := (P.folds.getD 0 none).isSome) ((rs_base (p := (73, 8)) rfl).trans (A.rg.gh 73 (by decide) (by decide))) (tag_w A.rg.pj.ft)
  have inc : ∀ {σ : List (Nat × Sym)}, σ.all (fun p ↦ p.1 == 110 || p.1 == 145) = true → ∀ j, j < 93 ∨ j ∈ [113, 114, 115, 117] → gOf σ (c3581.envAt k g st.data) j = g j := fun hσ j hj ↦ gOf_out fun p hp e ↦ by
    have := List.all_eq_true.mp hσ p hp
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    omega
  have v110 : (BinOp.apply .add .W64 (g 118) (BitVec.ofNat 64 1)).toNat = h + 1 := by rw [add64, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have nwm : NoWrap b.m 24 := H.hp.noWrap mem_m
  have mass : ∀ {st' : MachineState} {S : SState}, Match (c3581.envAt k g st.data) S st'.data → wal S 35 = true → (∀ l < 3, wok S 35 (8 * l) = true ∧ acEq 1 (wat S 35 (8 * l)) (xo (.load 35 (8 * l) 8) (.load 33 (8 * l) 8)) = true) →
      Same x (five y t b) st.data.dmem st'.data.dmem (InLim (c3581.envAt k g st.data) [(35, 0, 24)]) → Pj y t b (setM (eH y t h) P) st'.data.dmem := fun {st' S} hm ha hw hs ↦ by
    refine A.rg.pj.setMass H.hp hs _ (fun q hq ↦ lim_one (p := (74, 24)) rfl g74 nwm hq) fun l hl ↦ ?_
    have := wrote8 hm (env_reg (k := k) (d := st.data) (A := c3581) (r := 35) (p := (74, 24)) rfl g74) (o := 8 * l) (by show 8 * l + 8 ≤ 24; omega) (by omega) ha (hw l hl).1
    rw [acEq_eval _ _ _ (hw l hl).2] at this
    rw [← L1 l hl, ← L2 l hl, ← xor64]; exact this
  refine H.walkJ T.ok T.pc R3581 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · have c := condT hl.2.1.1 (by num_simp; omega)
    num_at c
    omega
  · have c := hz.symm.trans hl.2.1.1
    rw [show atRing y t h P = P by unfold atRing; rw [ite_eq_left (by simpa using c)]]
    exact .done _ ⟨_, H.to T.ok (good3997 T).2 T.F hl h3581.1 fun hp' hs ↦ ⟨A.rg.to (inc rfl) (A.rg.pj.same hs fun q hq ↦ absurd hq lim_none), A.lo, A.hi, v110⟩⟩
  · have c := hz.symm.trans hl.2.1.2.1
    have c' : _ = true := hl.2.1.1
    rw [SBool.eval, t2.1] at c'
    rw [show atRing y t h P = setM (eH y t h) P by unfold atRing; rw [ite_eq_right (by simpa using c), ite_eq_left (by simpa using c')]]
    exact .done _ ⟨_, H.to T.ok (good3997 T).2 T.F hl h3581.2.1 fun hp' hs ↦ ⟨A.rg.to (inc rfl) (mass hl.1 m3581.1 (fun l hl ↦ (m3581.2.2 l hl).1) hs), A.lo, A.hi, v110⟩⟩
  · have c := condT hl.2.1.1 (by num_simp; omega)
    num_at c
    omega
  · have c' := condF hl.2.1.2.1 (by num_simp; omega)
    num_at c'
    have c := condT hl.2.1.1 (by num_simp; omega)
    num_at c
    omega
  · have c := hz.symm.trans hl.2.1.2.2.2.1
    have c' : _ = false := hl.2.1.2.2.1
    rw [SBool.eval, t2.1] at c'
    have hn : (P.folds.getD 0 none).isSome = false := by simpa using c'
    rw [show atRing y t h P = setF (rowFold y.ring.fold (bk y t h)) (setM (eH y t h) P) by unfold atRing; rw [ite_eq_right (by simpa using c), ite_eq_right (by rw [hn]; decide)]]
    refine fold_run T n (H.to T.ok (good3644 T n 0) T.F hl h3581.2.2 fun hp' hs ↦ ⟨⟨A.rg.to (inc rfl) (mass hl.1 m3581.2.1 (fun l hl ↦ (m3581.2.2 l hl).2) hs), A.lo, A.hi, v110⟩, ?_, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩)
    show BinOp.apply .add .W64 (g 76) (Sym.eval (c3581.envAt k g st.data) (.bin .mul .W64 (.bin .shl .W64 (.var 118) (.lit 10)) (.lit 8))) = _
    rw [nv_eval _ (by num_simp), add64, A.rg.gh 76 (by decide) (by decide)]
    num_simp
    rw [v118]
    unfold bA
    show y.sp + BitVec.ofNat 64 (8 * w1 y t) + _ = _
    rw [shift_add]; congr 2; omega

/-- **The blocks from `h` on.** -/
theorem ring_loop (T : Tk x k kf ka kd y t o) (n : Nums y t) : ∀ u h (g : Nat → BitVec 64) (st : MachineState), h + u + 1 = sHi y t s → HAt x k c3560 (five y t b) (AtG y t o b s h (RB y t s h)) g st →
    Eventually (x.c.tr (five y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k c3362 (five y t b) (AtRg y t o b s (prS y t (s + 1))) g' st') st := by
  obtain ⟨nL, hSh⟩ := T.sh
  intro u
  induction u with
  | zero =>
    intro h g st hu H
    have hlo := H.p.lo
    refine (tag_run T n H).bindR fun st2 ⟨g2, H2⟩ ↦ ?_
    have hst := H2.p.ag.rg.pj.start
    refine (ring_run T n H2).bindR fun st3 ⟨g3, H3⟩ ↦ ?_
    have A := H3.p
    have v110 := A.v110; have v117 := A.rg.v117
    rw [← RB_succ hSh.rings hlo hst] at A
    refine H3.walkJ T.ok T.pc R3554 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ⟨_, H3.to T.ok (good3560 T).2.2.2 T.F hl h3554.1 fun hp' hs ↦ A.rg.to (fun _ _ ↦ rfl) ?_⟩, fun st' hl ↦ ?_, trivial⟩
    · rw [← RB_last, ← hu]; exact A.rg.pj.same hs fun q hq ↦ absurd hq lim_none
    · have c := condF hl.2.1.1 (by num_simp; omega)
      num_at c
      omega
  | succ u ih =>
    intro h g st hu H
    have hlo := H.p.lo
    refine (tag_run T n H).bindR fun st2 ⟨g2, H2⟩ ↦ ?_
    have hst := H2.p.ag.rg.pj.start
    refine (ring_run T n H2).bindR fun st3 ⟨g3, H3⟩ ↦ ?_
    have A := H3.p
    have v110 := A.v110; have v117 := A.rg.v117
    rw [← RB_succ hSh.rings hlo hst] at A
    refine H3.walkJ T.ok T.pc R3554 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
    · have c := condT hl.2.1.1 (by num_simp; omega)
      num_at c
      omega
    · refine ih (h + 1) _ st' (by omega) (H3.to T.ok (good3560 T).1 T.F hl h3554.2 fun hp' hs ↦ ⟨A.rg.to (fun j hj ↦ gOf_out fun p hp ↦ ?_) (A.rg.pj.same hs fun q hq ↦ absurd hq lim_none), by omega, by omega, A.v110⟩)
      obtain rfl := List.mem_singleton.mp hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; simp only; omega

/-- **The rings' pass of a sweep.** -/
theorem rings (T : Tk x k kf ka kd y t o) (n : Nums y t) : Rings x k y t o := by
  intro b s g st H
  have D := H.p
  have V := D.gh.nv n
  have hw := sw_num D.lt
  have v64 := V.v64; have v115 := D.v115
  refine H.walkJ T.ok T.pc R3546 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · refine ring_loop T n (sHi y t s - sLo s - 1) (sLo s) _ st' (by omega) (H.to T.ok (good3560 T).1 T.F hl h3546 fun hp' hs ↦ ⟨D.to (fun j hj ↦ gOf_out fun p hp ↦ ?_) ?_, Nat.le_refl _, hw.1, D.v115⟩)
    · obtain rfl := List.mem_singleton.mp hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; simp only; omega
    · rw [RB_zero]; exact D.pj.same hs fun q hq ↦ absurd hq lim_none
  · have c := condF hl.2.1.1 (by num_simp; omega)
    num_at c
    omega

end

end ProverX64V3Clmul.Whir.Project.Body

#guard_axioms ProverX64V3Clmul.Whir.Project.Body.rings
