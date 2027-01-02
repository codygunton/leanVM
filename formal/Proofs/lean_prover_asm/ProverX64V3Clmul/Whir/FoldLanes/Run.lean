module

public import ProverX64V3Clmul.Whir.FoldLanes.Lanes

/-!
# `fold_lanes`' job meets its contract

- `t_s`, `s_o`, `o_next`, `store`: the accumulators reduced and stored, eight elements at a time.
- `entry`: the prologue, which aligns RSP. `bounds`, `n_next`: the code around a chunk. `loop`: the claim's loop as the family takes it (`Loop`).
- `foldLanes_run`: **the contract** (`FoldLanesRun`): each claim writes the folded words of its chunks, and none stops.
-/

namespace ProverX64V3Clmul.Whir.FoldLanes

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk
  ProverX64V3Clmul.Whir.Kernels
open ProverAsm.Field.Lanes (red)
open ProverX64V3Clmul.Whir.Closure1Closure0Closure0

public section

variable [Host] {tr : MachineState → (MachineState → Prop) → Prop} {rt : Runtime} {k : Nat} {A : FoldLanesAt} {es : List (E × List K)} {n : Nat} {c : Claim}
  {m : MachineData} {S t b a e : Nat} {dT : DataMem} {g : Nat → BitVec 64} {st st' : MachineState}

/-! ## The store -/

/-- The code's ways to the places of eight elements. -/
theorem al_s (R : Rn tr rt k A es n c m S) {env : Env} (hQ : Qs A n t m b env.vars) (h40 : env.vars 40 = locP m) (e9 : env.base 9 = env.vars 40) :
    (env.base 10 = env.vars 64 → (∀ q ∈ cS.aliases, q.1.eval env = env.base q.2.1 + BitVec.ofInt 64 q.2.2) ∧ ∀ q ∈ cS.bounds, (q.1.eval env).toNat < q.2) ∧
      (env.base 10 = env.vars 70 → ∀ q ∈ cO.aliases, q.1.eval env = env.base q.2.1 + BitVec.ofInt 64 q.2.2) := by
  obtain ⟨⟨-, -, h53⟩, hb, h64, h68, -, h70⟩ := hQ
  obtain ⟨p1, p2, p3, p4⟩ := place R.h R.hS
  have hb : b < 64 := by unfold m8 at hb; omega
  have hr := (rspOf m).isLt
  refine ⟨fun e10 ↦ ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩, fun e10 q hq ↦ ?_⟩
  · obtain rfl : q = accAt 9 (.bin .mul .W64 (.var 68) (.lit 2)) := List.mem_singleton.mp hq
    show BinOp.apply .add .W64 (env.base 9 + BitVec.ofInt 64 ((8 : Nat) : Int)) (BinOp.apply .mul .W64 (env.vars 68) (BitVec.ofNat 64 2)) =
      env.base 10 + BitVec.ofInt 64 (-64)
    rw [e9, e10, h40, h64, h68, mul64, nmul, add64, BitVec.ofInt_natCast, accP, show 192 * b * 2 = 384 * b by omega]
    bv_omega
  · obtain rfl : q = alignFact 10 32 := List.mem_singleton.mp hq
    refine align_ok (k := 5) (by decide) ?_
    rw [e10, h64, toNat_off (n := 24576) (by unfold NoWrap; omega) (by omega)]; omega
  · obtain rfl : q = (add (.var 53) (.var 68), 10, 0) := List.mem_singleton.mp hq
    show BinOp.apply .add .W64 (env.vars 53) (env.vars 68) = env.base 10 + BitVec.ofNat 64 0
    rw [e10, h70, h53, h68, add64, ent, ent, add_ofNat_add, add_ofNat_add]; congr 2; omega

/-- The region of eight accumulators, and that of eight elements. -/
theorem reg_s (R : Rn tr rt k A es n c m S) (hst : c.start ≤ t) (ht : t < c.stop) (h40 : g 40 = locP m) (hQ : Qs A n t m b g) :
    StOwn L.F (Xc A es n c m S) (loc ++ blk) g ∧ WrReg (Xc A es n c m S) (g 70) 192 ∧ Own L.F (Xc A es n c m S) (loc ++ [(70, 192)]) g := by
  obtain ⟨-, hb, h64, -, -, h70⟩ := hQ
  obtain ⟨-, a2, a3, -, -, a6, -⟩ := nums R.h ht
  have hw : WrReg (Xc A es n c m S) (g 70) 192 := by
    rw [h70]
    exact out_reg (x := Xc A es n c m S) (k := 8) rfl R.h.inv.fits hst ht (by rw [a2]; omega) (by rw [a3]; omega) (by decide)
  refine ⟨own_two R.h R.hS h40 (by decide) (by omega) h64, hw, ⟨fun p hp ↦ ?_, ?_⟩⟩
  · rcases List.mem_append.mp hp with hp | hp
    · exact .inr ((own_loc R.h R.hS h40).1 p hp)
    · obtain rfl := List.mem_singleton.mp hp; exact .inl hw
  · simp only [loc, List.cons_append, List.nil_append, List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil, false_implies, implies_true,
      List.Pairwise.nil, and_true]
    refine apart_of (by decide) (by decide) fun i hi j hj e ↦ ?_
    have h1 := ((own_loc R.h R.hS h40).1 (40, locN) (by simp [loc])).2.2 i hi
    have h2 := (hw.2.2 j hj).out
    have h1 : (rspOf m).toNat - S ≤ (g 40 + BitVec.ofNat 64 i).toNat ∧ (g 40 + BitVec.ofNat 64 i).toNat + 48 < (rspOf m).toNat := h1
    rw [show g 40 + BitVec.ofNat 64 i = _ from e] at h1
    exact R.h.off _ ((R.h.scrR _).2 ⟨h1.1, by show _ < (rspOf m).toNat + 8; omega⟩) (.inr h2)

/-- **To the first eight elements.** -/
theorem t_s (R : Rn tr rt k A es n c m S) (ht : t < c.stop) (hA : At k A es n c m S cT dT a e (Qk A n t) (AccOk m es n t fun _ ↦ es.length) g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A es n c m S cS dT a e (Qs A n t m 0) (AccOk m es n t fun _ ↦ es.length) g' st') st := by
  have hQ := hA.p.1.q
  obtain ⟨-, h52, h53⟩ := hA.p.1.q
  obtain ⟨-, -, -, -, a5, a6, -⟩ := nums R.h ht
  have hown := own_loc R.h R.hS (g40 hA)
  have hs : ShapeL L [] loc cT := ⟨rfl, rfl, rfl, rfl⟩
  have hz : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 52) (.var 52)) (.lit 0)).eval (cT.envAt k g st.data) = false := by
    rw [ev_eq]
    show decide (BinOp.apply .and .W64 (g 52) (g 52) = BitVec.ofNat 64 0) = _
    rw [and64, BitVec.and_self, h52]
    exact decide_eq_false fun h ↦ by have := ofNat_inj (by omega) (by decide) h; omega
  have e8 : eightS.eval (cT.envAt k g st.data) = BitVec.ofNat 64 (m8 n t) := by
    show (if SBool.eval (cT.envAt k g st.data) (.cmp .ult .W64 (.var 52) (.lit 64)) then g 52 else BitVec.ofNat 64 64) = _
    rw [ev_ult, show Sym.eval (cT.envAt k g st.data) (.var 52) = _ from h52, show Sym.eval _ (.lit 64) = BitVec.ofNat 64 64 from rfl,
      toNat_ofNat_of (by omega), toNat_ofNat_of (by decide), h52]
    by_cases h : m8 n t < 64
    · rw [decide_eq_true h]; rfl
    · rw [decide_eq_false h, show m8 n t = 64 by omega]; rfl
  refine walkL R.hl R.hp R.h (con_ok R.h) hs hA hA.p.1 (by simp) hown.own wT ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · exact absurd (hz.symm.trans hcd.1) Bool.false_ne_true
  · have hQ' : Qs A n t m 0 (gOf σT (cT.envAt k g st.data)) := by
      refine ⟨hQ, a5, g41 hA, rfl, ?_, h53⟩
      refine (x3_eval (shl_eval (k := 6) (by decide) e8)).trans ?_
      congr 1; omega
    obtain ⟨al, bd⟩ := (al_s R (env := cS.envAt k (gOf σT (cT.envAt k g st.data)) st'.data) hQ' (by have h := g40 hA; exact h) rfl).1 rfl
    exact .done _ ⟨_, stepS (M := fun _ d ↦ AccOk m es n t (fun _ ↦ es.length) d) R.h (con_ok R.h) hA hA.p.1 hs (Lay.cutL_shape ..) hm hpc eTS hown.1 (by simp)
      (StOwn.own (own_two R.h R.hS (by have h := g40 hA; exact h) (by decide) (by omega) hQ'.2.2.1)) al bd hQ' (acc_keep R hA hs hm eTS)⟩

/-- **Eight elements reduced.** -/
theorem s_o (R : Rn tr rt k A es n c m S) (hst : c.start ≤ t) (ht : t < c.stop)
    (hA : At k A es n c m S cS dT a e (Qs A n t m b) (AccOk m es n t fun _ ↦ es.length) g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A es n c m S cO dT a e (Qo A es n t m b) (AccOk m es n t fun _ ↦ es.length) g' st') st := by
  have hQ := hA.p.1.q
  obtain ⟨-, hb, h64, -⟩ := hA.p.1.q
  obtain ⟨-, -, -, -, a5, a6, -⟩ := nums R.h ht
  have hown := (reg_s R hst ht (g40 hA) hQ).1
  have hs : ShapeL L [] (loc ++ blk) cS := ⟨rfl, rfl, rfl, rfl⟩
  have kp : ∀ j < 100, gOf σS (cS.envAt k g st.data) j = g j := fun j hj ↦ by
    show (sv σS j).eval _ = _
    rw [keepS j hj]; rfl
  have hQ' : Qs A n t m b (gOf σS (cS.envAt k g st.data)) := by
    simp only [Qs, Qk, Qt, kp 50 (by decide), kp 52 (by decide), kp 53 (by decide), kp 54 (by decide), kp 55 (by decide), kp 64 (by decide), kp 68 (by decide),
      kp 69 (by decide), kp 70 (by decide)]
    exact hQ
  have e40 : gOf σS (cS.envAt k g st.data) 40 = locP m := (kp 40 (by decide)).trans (g40 hA)
  have hv : ∀ x < 8, ∀ l < 3, gOf σS (cS.envAt k g st.data) (100 + 3 * x + l) = limb (sumE es es.length (512 * t + 8 * b + x)) l := fun x hx l hl ↦ by
    have hh : x / 4 < 2 := by omega
    have hv : x % 4 < 4 := Nat.mod_lt _ (by decide)
    have ex : 4 * (x / 4) + x % 4 = x := Nat.div_add_mod x 4
    have ho : ∀ p < 2, (cS.envAt k g st.data).load 10 (8 * slot (x / 4) l (x % 4) p) 8 =
        wd st.data.dmem (accP m + BitVec.ofNat 64 (384 * b + 8 * slot (x / 4) l (x % 4) p)) := fun p hp ↦
      load_wd (by show g 64 + _ = _; rw [h64, add_ofNat_add]) fun j hj ↦ by
        have := slot_lt hh hl hv hp
        rw [add_ofNat_add]; exact acc_mapped R hA (by omega)
    have h1 := acEq_eval (env := cS.envAt k g st.data) _ _ _ (outS (x / 4) hh l hl (x % 4) hv)
    rw [ex, outV_eval (by
      rw [show hiS (x / 4) l = [.load 10 (8 * slot (x / 4) l 0 1) 8, .load 10 (8 * slot (x / 4) l 1 1) 8, .load 10 (8 * slot (x / 4) l 2 1) 8,
        .load 10 (8 * slot (x / 4) l 3 1) 8] from rfl, sh4_eval hv]
      congr 2
      rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h | h | h | h <;> rw [h] <;> rfl)] at h1
    have h1 : g 99 ^^^ (sv σS (100 + 3 * x + l)).eval (cS.envAt k g st.data) = g 99 ^^^ red ((cS.envAt k g st.data).load 10 (8 * slot (x / 4) l (x % 4) 0) 8)
      ((cS.envAt k g st.data).load 10 (8 * slot (x / 4) l (x % 4) 1) 8) := h1
    rw [BitVec.xor_right_inj, ho 0 (by decide), ho 1 (by decide), hA.p.2 b hb (x / 4) hh l hl (x % 4) hv, ex] at h1
    exact h1
  refine walkL R.hl R.hp R.h (con_ok R.h) hs hA hA.p.1 (by simp) hown.own wS ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine .done _ ⟨_, stepS (M := fun _ d ↦ AccOk m es n t (fun _ ↦ es.length) d) R.h (con_ok R.h) hA hA.p.1 hs (Lay.cutL_shape ..) hm hpc (edgeS_of eSO) hown.1 (by simp)
    (reg_s R hst ht e40 hQ').2.2 ((al_s R (env := cO.envAt k (gOf σS (cS.envAt k g st.data)) st'.data) hQ' e40 rfl).2 rfl) (fun _ hq ↦ by cases hq) ⟨hQ', hv⟩
    (acc_keepB R hA hs hm eSO)⟩

/-- **Eight elements stored**: the next eight, or the chunk's end. -/
theorem o_next (R : Rn tr rt k A es n c m S) (hst : c.start ≤ t) (ht : t < c.stop)
    (hA : At k A es n c m S cO dT a (512 * t + 8 * b) (Qo A es n t m b) (AccOk m es n t fun _ ↦ es.length) g st) :
    Eventually tr (fun st' ↦ ∃ g', (b + 1 < m8 n t ∧
        At k A es n c m S cS dT a (512 * t + 8 * (b + 1)) (Qs A n t m (b + 1)) (AccOk m es n t fun _ ↦ es.length) g' st') ∨
      (b + 1 = m8 n t ∧ At k A es n c m S cN dT a (512 * t + 8 * (b + 1)) (Qt t) (fun _ ↦ True) g' st')) st := by
  obtain ⟨hQ, hv⟩ := hA.p.1.q
  obtain ⟨hq, hb, h64, h68, h69, h70⟩ := hA.p.1.q.1
  obtain ⟨a1, -, -, a4, a5, a6, a7⟩ := nums R.h ht
  obtain ⟨-, hw, hown⟩ := reg_s R hst ht (g40 hA) hQ
  have hloc := own_loc R.h R.hS (g40 hA)
  have hs : ShapeL L [] (loc ++ [(70, 192)]) cO := ⟨rfl, rfl, rfl, rfl⟩
  have hnew : ∀ {st' : MachineState}, Match (cO.envAt k g st.data) wO.S0 st'.data → ∀ i < 192, st'.data.dmem.get? (g 70 + BitVec.ofNat 64 i) =
      some ((foldLanesJob A es n).new st.data.dmem (512 * t + 8 * b + i / 24) (i % 24)) := fun hm i hi ↦
    elem_bytes (k := 8) (v := fun j ↦ g (100 + 3 * (j / 3) + j % 3)) (y := fun x ↦ sumE es es.length (512 * t + 8 * b + x))
      (fun i hi ↦ stored_get hm storeO (N := 192) rfl (Nat.le_refl _) hi) (fun x hx l hl ↦ by
        show g (100 + 3 * ((3 * x + l) / 3) + (3 * x + l) % 3) = _
        rw [show (3 * x + l) / 3 = x by omega, show (3 * x + l) % 3 = l by omega, hv x hx l hl]) hi
  have hkeep : ∀ {st' : MachineState}, Match (cO.envAt k g st.data) wO.S0 st'.data → AccOk m es n t (fun _ ↦ es.length) st'.data.dmem := fun hm ↦ by
    refine hA.p.2.congr (fun _ _ ↦ rfl) fun o ho ↦ ?_
    obtain ⟨h0, h1, h2⟩ := acc_off R.h R.hS ho
    obtain ⟨-, p2, p3, -⟩ := place R.h R.hS
    have hr := (rspOf m).isLt
    refine unchanged R.h hA hs hm eOS h1 fun p hp i hi e ↦ ?_
    rcases List.mem_append.mp hp with hp | hp
    · obtain rfl : p = (40, 72) := List.mem_singleton.mp hp
      simp only [g40 hA] at e hi
      rw [e, toNat_off (n := 72) (by unfold NoWrap; omega) hi] at h0
      omega
    · obtain rfl := List.mem_singleton.mp hp
      have h3 := (hw.2.2 i hi).out
      simp only at e
      rw [← e] at h3
      have h1 : (accP m + BitVec.ofNat 64 o).toNat + 48 < (rspOf m).toNat := h1
      exact R.h.off _ ((R.h.scrR _).2 ⟨h2, by show _ < (rspOf m).toNat + 8; omega⟩) (.inr h3)
  have e68 : BinOp.apply .add .W64 (BitVec.ofNat 64 192) (g 68) = BitVec.ofNat 64 (192 * (b + 1)) := by rw [h68, add64, nadd]; congr 1; omega
  have hz : (SBool.cmp .eq .W64 (.var 69) (add (.lit 192) (.var 68))).eval (cO.envAt k g st.data) = decide (b + 1 = m8 n t) := by
    rw [ev_eq]
    show decide (g 69 = BinOp.apply .add .W64 (BitVec.ofNat 64 192) (g 68)) = _
    rw [h69, e68]
    exact decide_eq_decide.mpr ⟨fun h ↦ by have := ofNat_inj (by omega) (by omega) h; omega, fun h ↦ by rw [h]⟩
  refine walkL R.hl R.hp R.h (con_ok R.h) hs hA hA.p.1 (by simp) hown wO ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · have h1 : ¬ b + 1 = m8 n t := by
      have h0 : (!SBool.eval (cO.envAt k g st.data) (.cmp .eq .W64 (.var 69) (add (.lit 192) (.var 68)))) = true := hcd.1
      rw [hz] at h0
      simpa using h0
    have hQ' : Qs A n t m (b + 1) (gOf σO (cO.envAt k g st.data)) := by
      refine ⟨hq, by omega, ?_, e68, h69, ?_⟩
      · show BinOp.apply .add .W64 (g 64) (BitVec.ofNat 64 384) = _
        rw [h64, add64, add_ofNat_add]; rfl
      · show BinOp.apply .add .W64 (g 70) (BitVec.ofNat 64 192) = _
        rw [h70, add64, ent, ent, add_ofNat_add]; congr 2
    obtain ⟨al, bd⟩ := (al_s R (env := cS.envAt k (gOf σO (cO.envAt k g st.data)) st'.data) hQ' (by have h := g40 hA; exact h) rfl).1 rfl
    exact .done _ ⟨_, .inl ⟨by omega, stepSW (M := fun _ d ↦ AccOk m es n t (fun _ ↦ es.length) d) R.h (con_ok R.h) hA hA.p.1 hs (Lay.cutL_shape ..) hm hpc eOS hloc.1
      (by omega) (show 512 * t + 8 * (b + 1) ≤ n by omega) h70 (by show 192 = 24 * _; omega) hw.2.2 (hnew hm) (by simp) (StOwn.own (reg_s R hst ht (by have h := g40 hA; exact h) hQ').1) al bd hQ'
      (hkeep hm)⟩⟩
  · have h1 : b + 1 = m8 n t := by
      have h0 : (!SBool.eval (cO.envAt k g st.data) (.cmp .eq .W64 (.var 69) (add (.lit 192) (.var 68)))) = false := hcd.1
      rw [hz] at h0
      simpa using h0
    exact .done _ ⟨_, .inr ⟨h1, stepSW (M := fun _ _ ↦ True) R.h (con_ok R.h) hA hA.p.1 hs (Lay.cutL_shape ..) hm hpc eON hloc.1
      (by omega) (show 512 * t + 8 * (b + 1) ≤ n by omega) h70 (by show 192 = 24 * _; omega) hw.2.2 (hnew hm) (by simp) (StOwn.own (own_loc R.h R.hS (by have h := g40 hA; exact h))) (fun _ hq ↦ by cases hq)
      (fun _ hq ↦ by cases hq) hq.1 trivial⟩⟩

/-- **The store of a chunk.** -/
theorem store (R : Rn tr rt k A es n c m S) (hst : c.start ≤ t) (ht : t < c.stop) : ∀ (r b : Nat) (g : Nat → BitVec 64) (st : MachineState), b + r = m8 n t →
    At k A es n c m S cS dT a (512 * t + 8 * b) (Qs A n t m b) (AccOk m es n t fun _ ↦ es.length) g st →
    Eventually tr (fun st' ↦ ∃ g', At k A es n c m S cN dT a (512 * t + 8 * m8 n t) (Qt t) (fun _ ↦ True) g' st') st
  | 0, b, g, st, hf, hA => by have := hA.p.1.q.2.1; omega
  | r + 1, b, g, st, hf, hA => (s_o R hst ht hA).bindR fun _ ⟨_, h1⟩ ↦ (o_next R hst ht h1).bindR fun _ ⟨_, h3⟩ ↦ by
    rcases h3 with ⟨-, h3⟩ | ⟨h1, h3⟩
    · exact store R hst ht r (b + 1) _ _ (by omega) h3
    · rw [h1] at h3; exact .done _ ⟨_, h3⟩

/-! ## The entry -/

/-- The claim's first chunk and its end, in the entry's registers. -/
theorem claim_regs (R : Rn tr rt k A es n c m S) (hf : Fixed m L.F g) : (g 4).toNat = c.start ∧ (g 3).toNat = c.stop := by
  refine ⟨?_, ?_⟩
  · rw [show g 4 = m.regs.get64 .rsi from hf.regs .rsi]; exact R.h.rsi
  · rw [show g 3 = m.regs.get64 .rdx from hf.regs .rdx]; exact R.h.rdx

theorem stop_lt (R : Rn tr rt k A es n c m S) : c.stop < 2 ^ 64 := by
  have := R.h.rdx
  rw [← show (m.regs.get64 .rdx).toNat = c.stop from this]; exact BitVec.isLt _

/-- **A region's base renamed**: the cut after RSP's alignment, with the base as the ghost `40`. -/
theorem rename (hA : At k A es n c m S (cR 49) dT a e (fun g ↦ g 49 = locP m) (fun _ ↦ True) g st) :
    At k A es n c m S (cR 40) dT a e (fun _ ↦ True) (fun _ ↦ True) g st := by
  have e : g 49 = g 40 := hA.p.1.q.trans (g40 hA).symm
  have hr : (cR 49).regions g = (cR 40).regions g := by
    show (_ :: _ : List (BitVec 64 × Nat)) = _ :: _
    simp only [List.map_cons, List.map_append, List.map_nil, e]
  have he : ∀ d, (cR 49).envAt k g d = (cR 40).envAt k g d := fun d ↦ by
    unfold Cut.envAt Cut.env
    rw [hr]; rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hA
  rw [he] at h3 h4 h6
  exact ⟨h1, h2, h3, h4, h5, h6, fun r b n hb ↦ h7 r b n (by rw [hr]; exact hb), fun r h b n hb ↦ h8 r h b n (by rw [hr]; exact hb), ⟨{ h9.1 with q := trivial }, trivial⟩⟩

/-- **The trampoline's entry**: RSP aligned below the pushes, then the claim's first chunk. -/
theorem entry (R : Rn tr rt k A es n c m S) : Eventually tr (fun st ↦ ∃ g, At k A es n c m S cH m.dmem ((foldLanesJob A es n).lo c.start)
    ((foldLanesJob A es n).lo c.start) (Qt c.start) (fun _ ↦ True) g st) ⟨m, Host.addrOf k⟩ := by
  have hf := g0_fixed (Xc A es n c m S) L.F (G A es n m)
  have hc : ∀ j, 18 ≤ j → j < L.N → g0 (Xc A es n c m S) L.F (G A es n m) j = G A es n m j := fun j h1 _ ↦ ite_eq_right (by omega)
  have hE := enter (k := k) R.h (con_ok R.h) (al := [(.var 5, 1, 0)]) (bd := []) ((foldLanesJob A es n).lo c.start) (ChunkJob.lo_le _)
    (words_at R.h (fun j hj ↦ by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) hc)
    (fun p hp ↦ by
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> rfl)
    (fun p hp ↦ by
      obtain rfl : p = (.var 5, 1, 0) := List.mem_singleton.mp hp
      exact ((hf.regs .rdi).trans R.h.rdi).trans (BitVec.add_zero _).symm)
    (fun _ hq ↦ by cases hq)
  obtain ⟨p1, p2, p3, p4⟩ := place R.h R.hS
  have own : ∀ {j : Nat} {g : Nat → BitVec 64}, g j = locP m → StOwn L.F (Xc A es n c m S) [(j, 24680)] g := fun {j g} hj ↦
    ⟨fun p hp ↦ by
      obtain rfl : p = (j, 24680) := List.mem_singleton.mp hp
      simp only [hj]; exact stReg (by decide) (by omega) (by omega), by simp⟩
  have hsE : ShapeL L [] [] cE := ⟨rfl, rfl, rfl, rfl⟩
  have hnil : ∀ g, StOwn L.F (Xc A es n c m S) [] g := fun _ ↦ ⟨by simp, by simp⟩
  refine walkL R.hl R.hp R.h (con_ok R.h) hsE hE hE.p (by simp) (hnil _).own wE ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have e49 : gOf σE (cE.envAt k (g0 (Xc A es n c m S) L.F (G A es n m)) m) 49 = locP m := by
    have e17 : g0 (Xc A es n c m S) L.F (G A es n m) 17 = rspOf m - 48#64 := by
      rw [← show g0 (Xc A es n c m S) L.F (G A es n m) 17 + 48#64 = rspOf m from hf.base, BitVec.add_sub_cancel]
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 (g0 (Xc A es n c m S) L.F (G A es n m) 17 + BitVec.ofInt 64 0) (BitVec.ofNat 64 (2 ^ 64 - 32)))
      (BitVec.ofNat 64 24680) = _
    rw [e17, sub64, and64, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl
  obtain ⟨g1, h1⟩ : ∃ g1, At k A es n c m S (cR 40) m.dmem ((foldLanesJob A es n).lo c.start) ((foldLanesJob A es n).lo c.start) (fun _ ↦ True) (fun _ ↦ True) g1 st1 :=
    ⟨_, rename (stepS (Q' := fun g ↦ g 49 = locP m) (M := fun _ _ ↦ True) R.h (con_ok R.h) hE hE.p hsE (Lay.cutL_shape ..) hm hpc eE (hnil _).1 (by simp)
    (own e49).own (fun q hq ↦ by
      obtain rfl : q = (.var 5, 1, 0) := List.mem_singleton.mp hq
      exact ((hf.regs .rdi).trans R.h.rdi).trans (BitVec.add_zero _).symm) (fun _ hq ↦ by cases hq) e49 trivial)⟩
  have hsR : ShapeL L [] [(40, 24680)] (cR 40) := ⟨rfl, rfl, rfl, rfl⟩
  have ho := own (g40 h1)
  obtain ⟨h4, h3⟩ := claim_regs R h1.fixed
  have hlt := R.h.st
  have hb : 512 * c.start < n := (nums R.h hlt).1
  have hb2 := (nums R.h hlt).2.2.2.2.2.2
  refine walkL R.hl R.hp R.h (con_ok R.h) hsR h1 h1.p.1 (by simp) ho.own wR ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · have h0 : (!SBool.eval _ (.cmp .ult .W64 (.var 4) (.var 3))) = true := hcd.1
    rw [ev_ult, show Sym.eval _ (.var 4) = g1 4 from rfl, show Sym.eval _ (.var 3) = g1 3 from rfl, h4, h3, decide_eq_true hlt] at h0
    cases h0
  · have e4 : g1 4 = BitVec.ofNat 64 c.start := by rw [← h4, ofNat_toNat]
    have hQ' : Qt c.start (gOf σR ((cR 40).envAt k g1 st1.data)) := by
      refine ⟨e4, ?_, ?_⟩
      · have : (shl (.var 4) 6).eval ((cR 40).envAt k g1 st1.data) = BitVec.ofNat 64 (c.start * 2 ^ 6) := shl_eval (by decide) e4
        show UnOp.apply .neg .W64 ((shl (.var 4) 6).eval ((cR 40).envAt k g1 st1.data)) = _
        rw [this, show c.start * 2 ^ 6 = 64 * c.start by omega]
        simp [UnOp.apply, low, ext]
      · have : (shl (.var 4) 12).eval ((cR 40).envAt k g1 st1.data) = BitVec.ofNat 64 (c.start * 2 ^ 12) := shl_eval (by decide) e4
        show BinOp.apply .or .W64 ((shl (.var 4) 12).eval ((cR 40).envAt k g1 st1.data)) (BitVec.ofNat 64 32) = _
        rw [this, or64]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_or, toNat_ofNat_of (by omega), toNat_ofNat_of (by decide), toNat_ofNat_of (by omega), Nat.mul_comm c.start,
          ← Nat.two_pow_add_eq_or_of_lt (by decide : 32 < 2 ^ 12)]
    exact .done _ ⟨_, stepS (M := fun _ _ ↦ True) R.h (con_ok R.h) h1 h1.p.1 hsR (Lay.cutL_shape ..) hm hpc eR ho.1 (by simp) (StOwn.own (own_loc R.h R.hS (by have h := g40 h1; exact h)))
      (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) hQ' trivial⟩

/-! ## A chunk -/

/-- **From a chunk's start to its bounds.** -/
theorem bounds (R : Rn tr rt k A es n c m S) (ht : t < c.stop) (hA : At k A es n c m S cH dT a e (Qt t) (fun _ ↦ True) g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A es n c m S cK dT a e (Qk A n t) (fun _ ↦ True) g' st') st := by
  obtain ⟨a1, -, -, a4, -, -, a7⟩ := nums R.h ht
  refine (bcode.boundsL (own_loc R.h R.hS rfl) R.hp R.hl R.h (con_ok R.h) (show 0 < 512 by decide) (show 512 < 2 ^ 64 by decide) (show n < 2 ^ 64 by omega) rfl rfl
    (fun g j v hj hq ↦ ⟨(setG_ne (by omega)).trans hq.1, (setG_ne (by omega)).trans hq.2.1, (setG_ne (by omega)).trans hq.2.2⟩)
    (Nat.lt_of_lt_of_le ht R.h.le) (fun _ hq ↦ hq.1) (forget hA hA.p.1)).bindR fun st1 ⟨g1, h1⟩ ↦ ?_
  have hq := h1.p.q
  have g23 : g1 23 = A.base := h1.p.con 23 (by decide) (by decide)
  have g24 : g1 24 = BitVec.ofNat 64 512 := h1.p.con 24 (by decide) (by decide)
  have g25 : g1 25 = BitVec.ofNat 64 n := h1.p.con 25 (by decide) (by decide)
  have h40 : g1 40 = locP m := h1.p.con 40 (by decide) (by decide)
  have h41 : g1 41 = accP m + BitVec.ofNat 64 0 := (h1.p.con 41 (by decide) (by decide)).trans (BitVec.add_zero _).symm
  have el := wtS_eval (env := cC.envAt k g1 st1.data) g24 hq.1
  have en := lenS_eval (env := cC.envAt k g1 st1.data) g24 g25 hq.1 (by decide) (by omega) (by omega)
  have hown := own_loc R.h R.hS h40
  have hs : ShapeL L [] loc cC := ⟨rfl, rfl, rfl, rfl⟩
  refine walkL R.hl R.hp R.h (con_ok R.h) hs h1 h1.p (by simp) hown.own wC ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine .done _ ⟨_, stepS (M := fun _ _ ↦ True) R.h (con_ok R.h) h1 h1.p hs (show ShapeL L [] (loc ++ [(41, 24576)]) cK from ⟨rfl, rfl, rfl, rfl⟩) hm hpc eC hown.1 (by simp)
    (StOwn.own (own_two (N := 24576) (o := 0) R.h R.hS (by exact h40) (by decide) (by decide) (by exact h41))) (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) ⟨hq, ?_, ?_⟩ trivial⟩
  · show BinOp.apply .shr .W64 (lenS.eval (cC.envAt k g1 st1.data)) (BitVec.ofNat 64 3) = _
    rw [en, shr64 _ (by decide), nshr 3 (by omega)]; rfl
  · show BinOp.apply .add .W64 (g1 23) ((shl (x3 wtS) 3).eval (cC.envAt k g1 st1.data)) = _
    rw [shl_eval (by decide) (x3_eval el), add64, g23, ent]; congr 2; omega

/-- **After a chunk**: the next one, or the epilogue. -/
theorem n_next (R : Rn tr rt k A es n c m S) (ht : t < c.stop) (hA : At k A es n c m S cN dT a e (Qt t) (fun _ ↦ True) g st) :
    Eventually tr (fun st' ↦ ∃ g', (t + 1 < c.stop ∧ At k A es n c m S cH dT a e (Qt (t + 1)) (fun _ ↦ True) g' st') ∨
      (t + 1 = c.stop ∧ At k A es n c m S cX dT a e (fun _ ↦ True) (fun _ ↦ True) g' st')) st := by
  obtain ⟨h50, h54, h55⟩ := hA.p.1.q
  have h3 := (claim_regs R hA.fixed).2
  have hst := stop_lt R
  have hown := own_loc R.h R.hS (g40 hA)
  have hs : ShapeL L [] loc cN := ⟨rfl, rfl, rfl, rfl⟩
  have e50 : BinOp.apply .add .W64 (g 50) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (t + 1) := by rw [h50, add64, nadd]
  have hz : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 50) (.lit 1)) (.var 3)).eval (cN.envAt k g st.data) = decide (t + 1 = c.stop) := by
    rw [ev_eq]
    show decide (BinOp.apply .add .W64 (g 50) (BitVec.ofNat 64 1) = g 3) = _
    rw [e50, ← ofNat_toNat (g 3), h3]
    exact decide_eq_decide.mpr ⟨fun h ↦ ofNat_inj (by omega) hst h, fun h ↦ congrArg _ h⟩
  refine walkL R.hl R.hp R.h (con_ok R.h) hs hA hA.p.1 (by simp) hown.own wN ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · exact .done _ ⟨_, .inr ⟨of_decide_eq_true (hz.symm.trans hcd.1), stepS (M := fun _ _ ↦ True) R.h (con_ok R.h) hA hA.p.1 hs (show ShapeL L [] [] cX from ⟨rfl, rfl, rfl, rfl⟩) hm hpc eNX
      hown.1 (by simp) ⟨by simp, by simp⟩ (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) trivial trivial⟩⟩
  · have h0 := of_decide_eq_false (hz.symm.trans hcd.1)
    refine .done _ ⟨_, .inl ⟨by omega, stepS (M := fun _ _ ↦ True) R.h (con_ok R.h) hA hA.p.1 hs (Lay.cutL_shape ..) hm hpc eNH hown.1 (by simp) (StOwn.own (own_loc R.h R.hS (by have h := g40 hA; exact h)))
      (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) ⟨e50, ?_, ?_⟩ trivial⟩⟩
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 (2 ^ 64 - 64)) (g 54) = _
      rw [h54, add64, show 64 * (t + 1) = 64 * t + 64 by omega, ← nadd]
      bv_omega
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 4096) (g 55) = _
      rw [h55, add64, nadd]; congr 1; omega

/-- **The claim's loop.** -/
theorem loop (R : Rn tr rt k A es n c m S) : Loop (Xc A es n c m S) L k tr (G A es n m) cH cX Qt fun _ ↦ True where
  enter := (entry R).monoR fun _ ⟨g, h⟩ ↦ ⟨g, forget h h.p.1⟩
  turn t g st hst ht hA := by
    obtain ⟨-, a2, a3, -⟩ := nums R.h ht
    rw [show (Xc A es n c m S).J.lo t = 512 * t from a2] at hA ⊢
    rw [show (Xc A es n c m S).J.lo (t + 1) = 512 * t + 8 * m8 n t from a3]
    refine (bounds R ht ({ hA with p := ⟨hA.p, trivial⟩ })).bindR fun _ ⟨_, h1⟩ ↦ (summed R ht h1).bindR fun _ ⟨_, h2⟩ ↦ (t_s R ht h2).bindR fun _ ⟨_, h3⟩ ↦
      (store R hst ht (m8 n t) 0 _ _ (Nat.zero_add _) h3).bindR fun _ ⟨_, h4⟩ ↦ (n_next R ht h4).monoR fun _ ⟨g', h5⟩ ↦ ⟨g', ?_⟩
    exact h5.imp (fun h ↦ ⟨h.1, forget h.2 h.2.p.1⟩) fun h ↦ ⟨h.1, forget h.2 h.2.p.1⟩
  leave g dT a b st hA := by
    refine walkL R.hl R.hp R.h (con_ok R.h) (wsA := []) ⟨rfl, rfl, rfl, rfl⟩ hA hA.p (by simp) ⟨by simp, by simp⟩ wX ⟨trivial, trivial⟩
      ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    exact .done _ (ChunkWalk.leave hA hm hpc eX)

/-- **`fold_lanes`' trampoline meets its contract**: each claim writes the folded words of its chunks, and no claim stops. -/
theorem foldLanes_run : FoldLanesRun := fun k hp rt S T vt cell A es n Stp hS ↦ by
  have he : (Kraken.label! foldLanesLabel : Int64) = Host.addrOf k := hp.label (j := 0) rfl
  rw [he]
  exact chunksRun_at (foldLanes_ok A es n) (by show 48 ≤ S; unfold frame at hS; omega) foldLanes_mapped fun c m h tr hl hms ↦ loop ⟨hp, hl, hms, h, hS⟩

#guard_axioms foldLanes_run

end

end ProverX64V3Clmul.Whir.FoldLanes
