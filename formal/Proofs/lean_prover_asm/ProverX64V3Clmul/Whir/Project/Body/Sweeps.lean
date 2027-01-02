module

public import ProverX64V3Clmul.Whir.Project.Body.Setup
public import ProverX64V3Clmul.Whir.Project.Body.Checks4

/-!
# The closure of `Terms::project`: the loop over the sweeps

`sweeps`: from the two passes of a sweep (`Patterns`, `Rings`), all sweeps, by induction on their number.
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk

public section

variable [Host] {x : Fx} {k kf ka kd : Nat} {y : Project.Lay} {t : Nat} {o : BitVec 64} {b : Pt} {new : List (BitVec 64 × Nat)}
  {g : Nat → BitVec 64} {st : MachineState} {d d' : MachineData}

omit [Host] in
/-- The two words that the setup's walk finds in another form. -/
theorem words3370 : (c3370.words.all fun w ↦ !(Nat.beq w.r 0 && (Nat.beq w.off 96 || Nat.beq w.off 128)) ||
    (Nat.beq w.n 8 && (w == ⟨0, 96, 8, .var 64⟩ || w == ⟨0, 128, 8, .bin .add .W64 (.var 35) (.lit 18446744073709551496)⟩))) = true ∧
    (⟨0, 96, 8, .var 112⟩ : Write) ∈ c3370b.words ∧ (⟨0, 128, 8, .var 111⟩ : Write) ∈ c3370b.words := by decide +kernel

/-- A step that writes no block keeps the projection. -/
theorem Pj.keep {P : ProverAsm.Model.Whir.StackOpen.Projection} (h : Pj y t b P d.dmem) (hp : Hp x (five y t b) d) (hs : ∀ q, Live x (five y t b) q → d'.dmem.get? q = d.dmem.get? q) :
    Pj y t b P d'.dmem := by
  have B : ∀ c ∈ five y t b, ∀ o n, o + n ≤ c.2 → ∀ i < n, d'.dmem.get? (c.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = d.dmem.get? (c.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun c hc o n ho i hi ↦ by
    rw [shift_add]; exact hs _ (.inr (.inr ⟨c, hc, sub_range (hp.noWrap hc) (by omega)⟩))
  have B0 : ∀ c ∈ five y t b, ∀ i < c.2, d'.dmem.get? (c.1 + BitVec.ofNat 64 i) = d.dmem.get? (c.1 + BitVec.ofNat 64 i) := fun c hc i hi ↦ hs _ (.inr (.inr ⟨c, hc, sub_range (hp.noWrap hc) hi⟩))
  exact { h with
    q := h.q.same (B0 (b.q, 24 * (y.P * Body.len y t)) (by simp [five]))
    s := h.s.same (B0 (b.s, 1536) (by simp [five]))
    dt := fun i hi ↦ (h.dt i hi).same (B (b.d, 32 * y.P) (by simp [five]) (32 * i) 8 (by show _ ≤ 32 * y.P; omega))
    dv := fun i hi e he ↦ (h.dv i hi e he).same (B (b.d, 32 * y.P) (by simp [five]) (32 * i + 8) 24 (by show _ ≤ 32 * y.P; omega))
    ft := h.ft.same fun i hi ↦ B0 (b.f, 1544) (by simp [five]) i (by show i < 1544; omega)
    fv := fun a ha ↦ (h.fv a ha).same (B (b.f, 1544) (by simp [five]) 8 1536 (by show _ ≤ 1544; decide))
    m := h.m.same (B0 (b.m, 24) (by simp [five])) }

theorem sweeps (T : Tk x k kf ka kd y t o) (hP : Patterns x k y t o) (hR : Rings x k y t o) : Sweeps x k y t o := fun b g st h ↦ by
  have n := T.nums
  have v := h.p.1.nv n
  have pr := n.prods
  have h1 := n.lohi
  have hlen : 0 < len y t := by unfold len; omega
  have h2 : len y t < 2 ^ 51 := by have := n.hiB; have := n.lnB; have := n.st; unfold len; omega
  have hS : 0 < nS y t := by unfold nS; omega
  have hS' : nS y t ≤ len y t := by unfold nS; omega
  -- the loop
  have loop : ∀ r s g st, r + s + 1 = nS y t → HAt x k c3370 (five y t b) (AtSw y t o b s) g st →
      Eventually (x.c.tr (five y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k c4007 (five y t b) (AtP y t o b (prS y t (nS y t))) g' st') st := by
    intro r
    induction r with
    | zero =>
      intro s g st hr h
      refine (hP b s g st h).bindR fun st1 ⟨g1, h1⟩ ↦ (hR b s g1 st1 h1).bindR fun st2 ⟨g2, h2⟩ ↦ ?_
      have e : nS y t = s + 1 := by omega
      have v3 := h2.p.v113
      refine h2.walk T.ok T.pc W3362 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ⟨_, h2.to T.ok (T.good0 (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ ⟨b, h.1⟩) T.F hl e3362b
        fun _ hs ↦ ⟨h2.p.gh.loop rfl rfl, ?_⟩⟩, fun st' hl ↦ ?_, trivial⟩
      · rw [e]; exact h2.p.pj.keep h2.hp fun q hq ↦ hs q hq (by rintro ⟨_, h, _⟩; cases h)
      · have := cond_nb hl.2.1.1 (by num_simp; rw [v3]; omega)
        revert this; num_simp; rw [v3]; omega
    | succ r ih =>
      intro s g st hr h
      refine (hP b s g st h).bindR fun st1 ⟨g1, h1⟩ ↦ (hR b s g1 st1 h1).bindR fun st2 ⟨g2, h2⟩ ↦ ?_
      have v3 := h2.p.v113
      have v4 := h2.p.v114
      have v5 := h2.p.v115
      refine h2.walk T.ok T.pc W3362 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ih (s + 1) _ st' (by omega) (h2.to T.ok (T.good0 (L.cut_shape _ _ _ _ _ _ _ _ _) rfl
        fun _ _ h ↦ ⟨b, h.gh⟩) T.F hl e3362a fun _ hs ↦ ⟨h2.p.gh.loop rfl rfl, by omega, ?_, ?_, ?_, h2.p.pj.keep h2.hp fun q hq ↦ hs q hq (by rintro ⟨_, h, _⟩; cases h)⟩), trivial⟩
      · have := cond_nb hl.2.1.1 (by num_simp; rw [v3]; omega)
        revert this; num_simp; rw [v3]; omega
      · show (Sym.eval _ (.bin .sub .W64 (.var 113) (.lit 1))).toNat = _
        rw [nv_eval _ (by num_simp; rw [v3]; omega)]; num_simp; rw [v3, BitVec.toNat_ofNat]; omega
      · show (BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g2 114)).toNat = _
        rw [ChunkWalk.add64, BitVec.toNat_add, v4, BitVec.toNat_ofNat]; omega
      · show (BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g2 115)).toNat = _
        rw [ChunkWalk.add64, BitVec.toNat_add, v5, BitVec.toNat_ofNat]; omega
  refine h.walk T.ok T.pc W3316 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · have := cond_nb hl.2.1.1 (by nums v pr; omega)
    nums_at v pr at this; omega
  have hb := h.to (P' := fun g d ↦ Gh y t o b g ∧ (g 112).toNat = len y t ∧ g 111 = y.rp + BitVec.ofNat 64 18446744073709551496 ∧ (g 113).toNat = nS y t ∧ (g 114).toNat = 32 ∧
      (g 115).toNat = 0 ∧ Pj y t b (P0 y t) d.dmem) T.ok (T.good0 (B := c3370b) (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ ⟨b, h.1⟩) T.F hl e3316 fun _ hs ↦ by
    refine ⟨h.p.1.loop rfl rfl, ?_, ?_, ?_, rfl, rfl, h.p.2.keep h.hp fun q hq ↦ hs q hq (by rintro ⟨_, h, _⟩; cases h)⟩
    · show (Sym.eval _ (.bin .shr .W64 (.var 69) (.lit 10))).toNat = _
      rw [nv_eval _ (by nums v pr; omega)]; nums v pr; rw [BitVec.toNat_ofNat]; omega
    · show BinOp.apply .add .W64 _ (g 35) = _
      rw [ChunkWalk.add64, h.p.1 35 (by decide) (by decide), BitVec.add_comm]; rfl
    · show (Sym.eval _ (.bin .shr .W64 (.bin .add .W64 (.bin .shr .W64 (.var 69) (.lit 10)) (.lit 31)) (.lit 5))).toNat = _
      rw [nv_eval _ (by nums v pr; omega)]; nums v pr; rw [BitVec.toNat_ofNat]; unfold nS; omega
  obtain ⟨hg, q1, q2, q3, q4, q5, hpj⟩ := hb.p
  have v' := hg.nv n
  generalize gOf s3316 (c3316.envAt k g st.data) = g1 at *
  refine loop (nS y t - 1) 0 g1 st' (by omega) (hb.recut T.ok [] [(0, 96), (0, 128)] r3370
    (T.good0 (B := c3370) (new := five y t b) (P := fun g _ ↦ Gh y t o b g) (L.cut_shape _ _ _ _ _ _ _ _ _) rfl (fun _ _ h ↦ ⟨b, h⟩) g1 st'.data hg hb.hp).1
    (T.good0 (B := c3370) (new := five y t b) (P := fun g _ ↦ Gh y t o b g) (L.cut_shape _ _ _ _ _ _ _ _ _) rfl (fun _ _ h ↦ ⟨b, h⟩) g1 st'.data hg hb.hp).2
    (fun p _ h ↦ absurd h List.not_mem_nil) (fun w hw hx ↦ ?_) ⟨hg, hS, by rw [q3]; rfl, by rw [q4], by rw [q5], hpj⟩)
  have e0 : (c3370.envAt k g1 st'.data).base 0 = (c3370b.envAt k g1 st'.data).base 0 := (rs_base (p := (17, 11992)) rfl).trans (rs_base (p := (17, 11992)) rfl).symm
  have hw' := List.all_eq_true.mp words3370.1 w hw
  have hx' : (Nat.beq w.r 0 && (Nat.beq w.off 96 || Nat.beq w.off 128) : Bool) = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> rfl
  rw [hx'] at hw'
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hw'
  rcases hw'.2 with rfl | rfl
  · intro i hi
    refine ((congrArg _ (congrArg (· + _) e0)).trans (hb.word words3370.2.1 i hi)).trans ?_
    show some (NativeRustcX64.Sym.byteOf (g1 112) i) = some (NativeRustcX64.Sym.byteOf (g1 64) i)
    rw [show g1 112 = g1 64 from BitVec.eq_of_toNat_eq (q1.trans v'.v64.symm)]
  · intro i hi
    refine ((congrArg _ (congrArg (· + _) e0)).trans (hb.word words3370.2.2 i hi)).trans ?_
    show some (NativeRustcX64.Sym.byteOf (g1 111) i) = some (NativeRustcX64.Sym.byteOf (BinOp.apply .add .W64 (g1 35) (BitVec.ofNat 64 18446744073709551496)) i)
    rw [q2, ChunkWalk.add64, hg 35 (by decide) (by decide)]; rfl

end

end ProverX64V3Clmul.Whir.Project.Body

#guard_axioms ProverX64V3Clmul.Whir.Project.Body.sweeps
