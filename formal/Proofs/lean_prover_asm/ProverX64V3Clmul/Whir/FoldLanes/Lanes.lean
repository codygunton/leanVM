module

public import ProverX64V3Clmul.Whir.FoldLanes.Facts

/-!
# `fold_lanes`' job: the lanes of a chunk

`k_m`: `memset` clears the accumulators. `m_next`: to the first lane, or to the store when there is none. A lane (`l_b`, `b_next`, and their loop `blocks`) adds its
words times its weight to the accumulators of its eights. `i_next`, `lanes`: all the lanes.
-/

namespace ProverX64V3Clmul.Whir.FoldLanes

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk
  ProverX64V3Clmul.Whir.Kernels
open ProverAsm.Statement.Whir (EsAt)
open ProverAsm.Field.Lanes (red red_xor rp)
open ProverX64V3Clmul.Whir.Closure1Closure0Closure0

@[expose] public section

/-- **A run of the trampoline's code**: where the code is, the step relation takes the claim's steps and its calls of the C library, and what the claim found. -/
structure Rn [Host] (tr : MachineState → (MachineState → Prop) → Prop) (rt : Runtime) (k : Nat) (A : FoldLanesAt) (es : List (E × List K)) (n : Nat) (c : Claim)
    (m : MachineData) (S : Nat) : Prop where
  hp : Placed code k
  hl : ∀ s' P, step1Acc (Ctx.Rd (Xc A es n c m S)) (Ctx.Wr (Xc A es n c m S)) Host.exe s' P → tr s' P
  hms : ∀ s' P, MemCallIn rt.loose (Ctx.Rd (Xc A es n c m S)) (Ctx.Wr (Xc A es n c m S)) s' P → tr s' P
  h : Ok L.F (Xc A es n c m S)
  hS : frame + rt.budget ≤ S

/-- **At cut `B`**: the elements `i` to `e` are made since memory was `dT`, the ghosts meet `Q`, and memory meets `M`. -/
abbrev At [Host] (k : Nat) (A : FoldLanesAt) (es : List (E × List K)) (n : Nat) (c : Claim) (m : MachineData) (S : Nat) (B : Cut2) (dT : DataMem) (i e : Nat)
    (Q : (Nat → BitVec 64) → Prop) (M : DataMem → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m L.F ((Xc A es n c m S).Out L.F) noH B (fun g d ↦ PB (Xc A es n c m S) L.N (G A es n m) dT i e Q g d ∧ M d.dmem) g st

end

public section

variable [Host] {tr : MachineState → (MachineState → Prop) → Prop} {rt : Runtime} {k : Nat} {A : FoldLanesAt} {es : List (E × List K)} {n : Nat} {c : Claim}
  {m : MachineData} {S t b i a e : Nat} {dT : DataMem} {B : Cut2} {Q : (Nat → BitVec 64) → Prop} {M : DataMem → Prop} {f : Nat → Nat} {g : Nat → BitVec 64}
  {st st' : MachineState}

/-! ## The stack -/

omit [Host] in
theorem one [Kraken.Labels] {x : Ctx} {j n : Nat} {g : Nat → BitVec 64} {b : BitVec 64} (hg : g j = b) (h : RdReg x b n) :
    ∀ p ∈ [(j, n)], RdReg x (g p.1) p.2 := fun p hp ↦ by
  obtain rfl : p = (j, n) := List.mem_singleton.mp hp
  simp only [hg]; exact h

/-- The same state, of whose memory something else is said. -/
theorem mem (hA : At k A es n c m S B dT a e Q M g st) {M' : DataMem → Prop} (h : M' st.data.dmem) : At k A es n c m S B dT a e Q M' g st :=
  { hA with p := ⟨hA.p.1, h⟩ }

/-- The places of the locals and of the accumulators are ghosts of every cut. -/
theorem g40 (hA : At k A es n c m S B dT a e Q M g st) : g 40 = locP m := hA.p.1.con 40 (by decide) (by decide)
theorem g41 (hA : At k A es n c m S B dT a e Q M g st) : g 41 = accP m + BitVec.ofNat 64 0 :=
  (hA.p.1.con 41 (by decide) (by decide)).trans (BitVec.add_zero _).symm

/-- The accumulators are mapped. -/
theorem acc_mapped (R : Rn tr rt k A es n c m S) (hA : At k A es n c m S B dT a e Q M g st) {o : Nat} (ho : o < 24576) :
    (st.data.dmem.get? (accP m + BitVec.ofNat 64 o)).isSome := by
  obtain ⟨-, h1, h2⟩ := acc_off R.h R.hS ho
  have hr : S ≤ (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 := R.h.rsp
  have h1 : (accP m + BitVec.ofNat 64 o).toNat + 48 < (rspOf m).toNat := h1
  have e1 : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S := toNat_sub hr.1
  obtain ⟨j, hj, e⟩ := addr_of_range (b := rspOf m - BitVec.ofNat 64 S) (n := S + 8) (a := accP m + BitVec.ofNat 64 o) (by omega) (by omega)
  rw [e]
  exact hA.kept _ (R.h.stk.2.2 j hj)

/-- **The accumulators stay** over an edge from a cut that has the locals only. -/
theorem acc_keep (R : Rn tr rt k A es n c m S) {rx : List (Nat × Nat)} (hA : At k A es n c m S B dT a e Q (AccOk m es n t f) g st) (hsB : ShapeL L rx loc B)
    {T : SState} (hm : Match (B.envAt k g st.data) T st'.data) {σ : List (Nat × Sym)} {B' : Cut2} (hok : edgeS L rx loc σ B B' T = true) :
    AccOk m es n t f st'.data.dmem := by
  refine hA.p.2.congr (fun _ _ ↦ rfl) fun o ho ↦ ?_
  obtain ⟨h0, h1, h2⟩ := acc_off R.h R.hS ho
  obtain ⟨-, p2, p3, -⟩ := place R.h R.hS
  refine unchanged R.h hA hsB hm hok h1 fun p hp i hi e ↦ ?_
  obtain rfl : p = (40, 72) := List.mem_singleton.mp hp
  simp only [g40 hA] at e hi
  rw [e, toNat_off (n := 72) (by unfold NoWrap; have := (rspOf m).isLt; omega) hi] at h0
  omega

/-- The same over an edge that writes no local. -/
theorem acc_keepB (R : Rn tr rt k A es n c m S) {rx ws : List (Nat × Nat)} (hA : At k A es n c m S B dT a e Q (AccOk m es n t f) g st) (hsB : ShapeL L rx ws B)
    {T : SState} (hm : Match (B.envAt k g st.data) T st'.data) {σ : List (Nat × Sym)} {B' : Cut2} (hok : edgeB L σ B B' T = true) :
    AccOk m es n t f st'.data.dmem :=
  hA.p.2.congr (fun _ _ ↦ rfl) fun _ ho ↦ unchangedB R.h hA hsB hm hok (acc_off R.h R.hS ho).2.1

/-! ## The start -/

/-- **`memset` clears the accumulators.** -/
theorem k_m (R : Rn tr rt k A es n c m S) (hA : At k A es n c m S cK dT a e (Qk A n t) (fun _ ↦ True) g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A es n c m S cM dT a e (Qk A n t) (AccOk m es n t fun _ ↦ 0) g' st') st := by
  have hown := own_two R.h R.hS (g40 hA) (N := 24576) (by decide) (by decide) (g41 hA)
  have hs : ShapeL L [] (loc ++ [(41, 24576)]) cK := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨p1, p2, p3, p4⟩ := place R.h R.hS
  have e40 : (g 40).toNat = (locP m).toNat := congrArg _ (g40 hA)
  have e41 : (g 41).toNat = (accP m).toNat := by rw [g41 hA, BitVec.add_zero]
  refine walkL R.hl R.hp R.h (con_ok R.h) hs hA hA.p.1 (by simp) hown.own wK ⟨rfl, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine (memsetL (M := fun _ d ↦ AccOk m es n t (fun _ ↦ 0) d) R.h (con_ok R.h) R.hms hA hA.p.1 hs (Lay.cutL_shape ..) (by simp) hown
    (by show (rspOf m).toNat - S + rt.budget ≤ _; omega)
    (by rw [g41 hA, g40 hA, BitVec.add_zero]; rfl) (by omega) hm hpc rfl eK (fun d q hq ↦ ?_) (fun d q hq ↦ ?_) fun d hd ↦ ?_).monoR fun _ h ↦ ⟨_, h⟩
  · obtain rfl : q = (.var 31, 6, -8) := List.mem_singleton.mp hq
    show g 31 = g 28 + BitVec.ofInt 64 (-8)
    rw [hA.p.1.con 31 (by decide) (by decide), hA.p.1.con 28 (by decide) (by decide)]
    show A.lv = A.lv + 8#64 + BitVec.ofInt 64 (-8)
    bv_omega
  · obtain rfl : q = alignFact 7 32 := List.mem_singleton.mp hq
    exact align_ok (k := 5) (by decide) (by
      show (g 18).toNat % 32 = 0
      rw [hA.p.1.con 18 (by decide) (by decide)]; exact R.h.inv.src.1.2.2.2.2.1.2)
  · refine AccOk.zero fun o ho ↦ ?_
    have := hd o ho
    rwa [g41 hA, BitVec.add_zero] at this

/-- **After `memset`**: the first lane, or the store. -/
theorem m_next (R : Rn tr rt k A es n c m S) (hA : At k A es n c m S cM dT a e (Qk A n t) (AccOk m es n t fun _ ↦ 0) g st) :
    Eventually tr (fun st' ↦ ∃ g', (es.length = 0 ∧ At k A es n c m S cT dT a e (Qk A n t) (AccOk m es n t fun _ ↦ 0) g' st') ∨
      At k A es n c m S cL dT a e (Ql A es n t 0) (AccOk m es n t fun _ ↦ 0) g' st') st := by
  have hown := own_two R.h R.hS (g40 hA) (N := 24576) (by decide) (by decide) (g41 hA)
  have hs : ShapeL L [] (loc ++ [(41, 24576)]) cM := ⟨rfl, rfl, rfl, rfl⟩
  have hQ := hA.p.1.q
  have e29 : g 29 = A.lp := hA.p.1.con 29 (by decide) (by decide)
  have e30 : g 30 = BitVec.ofNat 64 es.length := hA.p.1.con 30 (by decide) (by decide)
  have hlt : es.length < 2 ^ 64 := word_lt R.h.inv.src.1.2.2.2.1
  have hz : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 30) (.var 30)) (.lit 0)).eval (cM.envAt k g st.data) = decide (es.length = 0) := by
    rw [ev_eq]
    show decide (BinOp.apply .and .W64 (g 30) (g 30) = BitVec.ofNat 64 0) = _
    rw [and64, BitVec.and_self, e30]
    exact decide_eq_decide.mpr ⟨fun h ↦ ofNat_inj hlt (by decide) h, fun h ↦ congrArg _ h⟩
  refine walkL R.hl R.hp R.h (con_ok R.h) hs hA hA.p.1 (by simp) hown.own wM ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · exact .done _ ⟨_, .inl ⟨of_decide_eq_true (hz.symm.trans hcd.1), stepS (M := fun _ d ↦ AccOk m es n t (fun _ ↦ 0) d) R.h (con_ok R.h) hA hA.p.1 hs
      (Lay.cutL_shape ..) hm hpc (edgeS_of eMT) hown.1 (by simp) (StOwn.own (own_loc R.h R.hS (by have h := g40 hA; exact h))) (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) hQ
      (acc_keepB R hA hs hm eMT)⟩⟩
  · have h0 := of_decide_eq_false (hz.symm.trans hcd.1)
    have e59 : (add (.var 29) (mul (add (.var 30) (mul (.var 30) 4)) 8)).eval (cM.envAt k g st.data) = A.lp + BitVec.ofNat 64 (40 * es.length) := by
      show BinOp.apply .add .W64 (g 29) ((mul (add (.var 30) (mul (.var 30) 4)) 8).eval (cM.envAt k g st.data)) = _
      have : (add (.var 30) (mul (.var 30) 4)).eval (cM.envAt k g st.data) = BitVec.ofNat 64 (es.length + es.length * 4) := by
        show BinOp.apply .add .W64 (g 30) ((mul (.var 30) 4).eval (cM.envAt k g st.data)) = _
        rw [mul_eval (env := cM.envAt k g st.data) (s := .var 30) e30, e30, add64, nadd]
      rw [mul_eval this, e29, add64]; congr 2; omega
    have hQ' : Ql A es n t 0 (gOf σM (cM.envAt k g st.data)) := by
      refine ⟨hQ, by omega, ?_, e59, ?_⟩
      · show g 29 = _
        rw [e29]; exact (BitVec.add_zero _).symm
      · refine (shl_eval (env := cM.envAt k g st.data) (s := .var 50) (k := 6) (by decide) hQ.1.1).trans ?_
        congr 1; omega
    exact .done _ ⟨_, .inr (stepS (M := fun _ d ↦ AccOk m es n t (fun _ ↦ 0) d) R.h (con_ok R.h) hA hA.p.1 hs (Lay.cutL_shape ..) hm hpc (edgeS_of eML) hown.1
      (one hQ'.2.2.1 (lane_reg R.h (by omega))) (StOwn.own (own_loc R.h R.hS (by have h := g40 hA; exact h))) (fun q hq ↦ by
        obtain rfl : q = (.var 57, 9, 0) := List.mem_singleton.mp hq
        exact (BitVec.add_zero _).symm) (fun _ hq ↦ by cases hq) hQ' (acc_keepB R hA hs hm eML))⟩

/-! ## A lane -/

/-- The words of lane `i`'s entry. -/
theorem entry_words (hA : At k A es n c m S B dT a e Q M g st) (hi : i < es.length) (h9 : (B.envAt k g st.data).base 9 = A.lp + BitVec.ofNat 64 (40 * i)) :
    (∀ l < 3, (B.envAt k g st.data).load 9 (8 * l) 8 = limb (wtOf es i) l) ∧ (B.envAt k g st.data).load 9 24 8 = A.sp i ∧
      (B.envAt k g st.data).load 9 32 8 = BitVec.ofNat 64 ((laneOf es i).length / 8) := by
  obtain ⟨p1, p2, p3, -⟩ := hA.p.1.inv.src.2.1 i hi
  have hN := hA.p.1.inv.src.2.2.1.2.2.2.1
  refine ⟨fun l hl ↦ ?_, ?_, ?_⟩
  · have he : EsAt st.data.dmem (A.lp + BitVec.ofNat 64 (40 * i)) [wtOf es i] := ⟨noWrap_sub hN (by show 40 * i + 24 * 1 ≤ _; omega), by
      rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact p1⟩
    have := load_limb (env := B.envAt k g st.data) he (r := 9) (j := 0) (i := 0) (h9.trans (BitVec.add_zero _).symm) (by simp) hl
    rwa [Nat.mul_zero, Nat.zero_add] at this
  · exact load_word (by rw [h9, add_ofNat_add]) p2
  · exact LibcWitness.load_of_wordAt (by rw [h9, add_ofNat_add]; exact p3)

/-- The code's ways to the places of a lane's eight words. -/
theorem al_b (R : Rn tr rt k A es n c m S) {env : Env} (hQ : Qb A es n t i m b env.vars) (h40 : env.vars 40 = locP m) (e9 : env.base 9 = env.vars 57)
    (e10 : env.base 10 = env.vars 63) (e11 : env.base 11 = env.vars 40) (e12 : env.base 12 = env.vars 64) :
    (∀ q ∈ cB.aliases, q.1.eval env = env.base q.2.1 + BitVec.ofInt 64 q.2.2) ∧ ∀ q ∈ cB.bounds, (q.1.eval env).toNat < q.2 := by
  obtain ⟨-, hb, h63, h64, -, h66, h67⟩ := hQ
  obtain ⟨p1, p2, p3, p4⟩ := place R.h R.hS
  have hb : b < 64 := by unfold fill at hb; omega
  have hr := (rspOf m).isLt
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · have hq : q ∈ [(.var 57, 9, 0), (.var 66, 10, 32), accAt 11 (.var 67)] := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · show env.vars 57 = env.base 9 + BitVec.ofInt 64 0
      rw [e9]; exact (BitVec.add_zero _).symm
    · show env.vars 66 = env.base 10 + BitVec.ofNat 64 32
      rw [e10, h66, h63, add_ofNat_add]
    · show BinOp.apply .add .W64 (env.base 11 + BitVec.ofInt 64 ((8 : Nat) : Int)) (env.vars 67) = env.base 12 + BitVec.ofInt 64 (-64)
      rw [e11, e12, h40, h64, h67, add64, BitVec.ofInt_natCast, accP]
      bv_omega
  · have hq : q ∈ [alignFactAt 11 40 (2 ^ 4), alignFact 12 (2 ^ 5)] := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · refine alignAt_ok (by decide) ?_
      rw [e11, h40, toNat_off (n := 72) (by unfold NoWrap; omega) (by decide)]; omega
    · refine align_ok (by decide) ?_
      rw [e12, h64, toNat_off (n := 24576) (by unfold NoWrap; omega) (by omega)]; omega

/-- The regions of a lane's eight words. -/
theorem reg_b (R : Rn tr rt k A es n c m S) (ht : t < c.stop) (h40 : g 40 = locP m) (hQ : Qb A es n t i m b g) :
    (∀ p ∈ [(57, 40), (63, 64)], RdReg (Xc A es n c m S) (g p.1) p.2) ∧ StOwn L.F (Xc A es n c m S) (loc ++ blk) g := by
  obtain ⟨⟨-, hi, h57, -⟩, hb, h63, h64, -⟩ := hQ
  obtain ⟨-, -, l3, l4⟩ := lane_len R.h ht hi
  refine ⟨fun p hp ↦ ?_, own_two R.h R.hS h40 (by decide) (by omega) h64⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · simp only [h57]; exact lane_reg R.h hi
  · simp only [h63]; exact words_reg R.h hi (by omega)

/-- **A lane's first eight words**: no check fails. -/
theorem l_b (R : Rn tr rt k A es n c m S) (ht : t < c.stop) (hA : At k A es n c m S cL dT a e (Ql A es n t i) (AccOk m es n t f) g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A es n c m S cB dT a e (Qb A es n t i m 0) (AccOk m es n t f) g' st') st := by
  have hQ := hA.p.1.q
  obtain ⟨⟨⟨h50, h54, h55⟩, h52, h53⟩, hi, h57, h59, h62⟩ := hA.p.1.q
  obtain ⟨l1, l2, l3, l4⟩ := lane_len R.h ht hi
  obtain ⟨a1, -, -, a4, a5, a6, a7⟩ := nums R.h ht
  obtain ⟨-, w2, w3⟩ := entry_words hA hi (show g 57 = _ from h57)
  have hlt : (laneOf es i).length / 8 < 2 ^ 64 := word_lt (R.h.inv.src.2.1 i hi).2.2.1
  have hown := own_loc R.h R.hS (g40 hA)
  have hs : ShapeL L [(57, 40)] loc cL := ⟨rfl, rfl, rfl, rfl⟩
  have c1 : (SBool.cmp .ult .W64 (.var 62) (.load 9 32 8)).eval (cL.envAt k g st.data) = true := by
    rw [ev_ult, show Sym.eval _ (.load 9 32 8) = _ from w3, show Sym.eval (cL.envAt k g st.data) (.var 62) = _ from h62, toNat_ofNat_of (by omega), toNat_ofNat_of hlt]
    exact decide_eq_true l1
  have c2 : (SBool.cmp .eq .W64 (.var 62) (.load 9 32 8)).eval (cL.envAt k g st.data) = false := by
    rw [ev_eq, show Sym.eval _ (.load 9 32 8) = _ from w3, show Sym.eval (cL.envAt k g st.data) (.var 62) = _ from h62]
    exact decide_eq_false fun h ↦ by have := ofNat_inj (by omega) hlt h; omega
  have er : (add (.var 54) (.load 9 32 8)).eval (cL.envAt k g st.data) = BitVec.ofNat 64 ((laneOf es i).length / 8 - 64 * t) := by
    show BinOp.apply .add .W64 (g 54) ((cL.envAt k g st.data).load 9 32 8) = _
    rw [w3, h54, add64, ← nsub (by omega)]; bv_omega
  have ef : fillS.eval (cL.envAt k g st.data) = BitVec.ofNat 64 (fill es t i) := by
    show (if (!SBool.eval (cL.envAt k g st.data) (.cmp .ult .W64 (add (.var 54) (.load 9 32 8)) (.lit 64))) then BitVec.ofNat 64 64 else
      (add (.var 54) (.load 9 32 8)).eval (cL.envAt k g st.data)) = _
    rw [ev_ult, er, show Sym.eval _ (.lit 64) = BitVec.ofNat 64 64 from rfl, toNat_ofNat_of (by omega), toNat_ofNat_of (by decide)]
    unfold fill
    by_cases h : (laneOf es i).length / 8 - 64 * t < 64
    · rw [decide_eq_true h, Nat.min_eq_right (by omega)]; rfl
    · rw [decide_eq_false h, Nat.min_eq_left (by omega)]; rfl
  have e66 : (add (.var 55) (.load 9 24 8)).eval (cL.envAt k g st.data) = A.sp i + BitVec.ofNat 64 (64 * (64 * t + 0) + 32) := by
    show BinOp.apply .add .W64 (g 55) ((cL.envAt k g st.data).load 9 24 8) = _
    rw [w2, h55, add64, BitVec.add_comm]; congr 2; omega
  refine walkL R.hl R.hp R.h (con_ok R.h) hs hA hA.p.1 (one h57 (lane_reg R.h hi)) hown.own wL ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · have h0 : (!SBool.eval _ (.cmp .ult .W64 (.var 62) (.load 9 32 8)) && _) = true := hcd.1
    rw [c1] at h0; cases h0
  · exact absurd (c2.symm.trans hcd.1) Bool.false_ne_true
  · have hQ' : Qb A es n t i m 0 (gOf σL (cL.envAt k g st.data)) := by
      refine ⟨hQ, by omega, ?_, g41 hA, ?_, e66, rfl⟩
      · show BinOp.apply .sub .W64 ((add (.var 55) (.load 9 24 8)).eval (cL.envAt k g st.data)) (BitVec.ofNat 64 32) = _
        rw [e66, sub64, ← nadd, ← BitVec.add_assoc, BitVec.add_sub_cancel]
      · refine (x3_eval (shl_eval (k := 7) (by decide) ef)).trans ?_
        congr 1; omega
    obtain ⟨rx, rw⟩ := reg_b (g := gOf σL (cL.envAt k g st.data)) R ht (by have h := g40 hA; exact h) hQ'
    obtain ⟨al, bd⟩ := al_b R (env := cB.envAt k (gOf σL (cL.envAt k g st.data)) st'.data) hQ' (by have h := g40 hA; exact h) rfl rfl rfl rfl
    exact .done _ ⟨_, stepS (M := fun _ d ↦ AccOk m es n t f d) R.h (con_ok R.h) hA hA.p.1 hs
      (show ShapeL L [(57, 40), (63, 64)] (loc ++ blk) cB from ⟨rfl, rfl, rfl, rfl⟩) hm hpc eLB hown.1 rx rw.own al bd hQ'
      (acc_keep R hA hs hm eLB)⟩

/-- **The accumulators after eight words of a lane.** -/
theorem acc_add (R : Rn tr rt k A es n c m S) (ht : t < c.stop) (hA : At k A es n c m S cB dT a e (Qb A es n t i m b) (AccOk m es n t fun j ↦ if j < b then i + 1 else i) g st)
    (hm : Match (cB.envAt k g st.data) wB.S0 st'.data) : AccOk m es n t (fun j ↦ if j < b + 1 then i + 1 else i) st'.data.dmem := by
  have hQ := hA.p.1.q
  obtain ⟨⟨-, hi, h57, -⟩, hb, h63, h64, -⟩ := hA.p.1.q
  obtain ⟨l1, l2, l3, l4⟩ := lane_len R.h ht hi
  obtain ⟨w1, -, -⟩ := entry_words hA hi (show g 57 = _ from h57)
  obtain ⟨rx, rw⟩ := reg_b R ht (g40 hA) hQ
  obtain ⟨-, p2, p3, -⟩ := place R.h R.hS
  have hr := (rspOf m).isLt
  intro b' hb' h hh l hl v hv
  have hb64 : b' < 64 := by have := (nums R.h ht).2.2.2.2.2.1; omega
  have old := hA.p.2 b' hb' h hh l hl v hv
  by_cases e : b' = b
  · subst e
    have hd : 8 * (64 * t + b') + (4 * h + v) < (laneOf es i).length := by omega
    have ho : ∀ p < 2, (cB.envAt k g st.data).load 12 (8 * slot h l v p) 8 = wd st.data.dmem (accP m + BitVec.ofNat 64 (384 * b' + 8 * slot h l v p)) := fun p hp ↦
      load_wd (by show g 64 + _ = _; rw [h64, add_ofNat_add]) fun j hj ↦ by
        have := slot_lt hh hl hv hp
        rw [add_ofNat_add]; exact acc_mapped R hA (by omega)
    have hx : (cB.envAt k g st.data).load 10 (8 * (4 * h + v)) 8 = ((laneOf es i).getD (512 * t + 8 * b' + (4 * h + v)) 0).lane.toBitVec := by
      have := ks_word (hA.p.1.inv.src.2.1 i hi).2.2.2 hd
      rw [show 512 * t + 8 * b' + (4 * h + v) = 8 * (64 * t + b') + (4 * h + v) by omega]
      exact load_word (by show g 63 + _ = _; rw [h63, add_ofNat_add]; congr 2; omega) this
    have new : ∀ p < 2, wd st'.data.dmem (accP m + BitVec.ofNat 64 (384 * b' + 8 * slot h l v p)) =
        (xo ((if p = 0 then cl else ch) (wW l) (xW (4 * h + v))) (.load 12 (8 * slot h l v p) 8)).eval (cB.envAt k g st.data) := fun p hp ↦ wd_of fun j hj ↦ by
      have := slot_lt hh hl hv hp
      have hw := hm.mem 12 (g 64) 384 rfl (8 * slot h l v p + j) (by omega)
      unfold memByte at hw
      rw [beq_iff_eq.mp (addB h hh l hl v hv p hp j hj)] at hw
      rw [add_ofNat_add, Nat.add_assoc, ← add_ofNat_add, ← h64]
      exact hw
    have n0 : wd st'.data.dmem (accP m + BitVec.ofNat 64 (384 * b' + 8 * slot h l v 0)) =
        ProverAsm.Field.Lanes.pl (limb (wtOf es i) l) ((laneOf es i).getD (512 * t + 8 * b' + (4 * h + v)) 0).lane.toBitVec ^^^
          wd st.data.dmem (accP m + BitVec.ofNat 64 (384 * b' + 8 * slot h l v 0)) := by
      rw [new 0 (by decide)]
      show BinOp.apply .xor .W64 (BinOp.apply .clmul .W64 ((cB.envAt k g st.data).load 9 (8 * l) 8) ((cB.envAt k g st.data).load 10 (8 * (4 * h + v)) 8))
        ((cB.envAt k g st.data).load 12 (8 * slot h l v 0) 8) = _
      rw [ho 0 (by decide), hx, w1 l hl, xor64, clmul64]
    have n1 : wd st'.data.dmem (accP m + BitVec.ofNat 64 (384 * b' + 8 * slot h l v 1)) =
        ProverAsm.Field.Lanes.ph (limb (wtOf es i) l) ((laneOf es i).getD (512 * t + 8 * b' + (4 * h + v)) 0).lane.toBitVec ^^^
          wd st.data.dmem (accP m + BitVec.ofNat 64 (384 * b' + 8 * slot h l v 1)) := by
      rw [new 1 (by decide)]
      show BinOp.apply .xor .W64 (BinOp.apply .clmulhi .W64 ((cB.envAt k g st.data).load 9 (8 * l) 8) ((cB.envAt k g st.data).load 10 (8 * (4 * h + v)) 8))
        ((cB.envAt k g st.data).load 12 (8 * slot h l v 1) 8) = _
      rw [ho 1 (by decide), hx, w1 l hl, xor64, clmulhi64]
    simp only [Nat.lt_irrefl, ite_false] at old
    simp only [Nat.lt_succ_self, ite_true]
    rw [n0, n1, red_xor, old, sumE_succ es _ hi, limb_add, mulK_limb _ _ hl, BitVec.xor_comm]
  · have w : ∀ p < 2, wd st'.data.dmem (accP m + BitVec.ofNat 64 (384 * b' + 8 * slot h l v p)) =
        wd st.data.dmem (accP m + BitVec.ofNat 64 (384 * b' + 8 * slot h l v p)) := fun p hp ↦ wd_congr fun j hj ↦ by
      have := slot_lt hh hl hv hp
      have ho : 384 * b' + 8 * slot h l v p + j < 24576 := by omega
      rw [add_ofNat_add]
      obtain ⟨h0, h1, -⟩ := acc_off R.h R.hS ho
      refine unchanged R.h hA (rxA := [(57, 40), (63, 64)]) (wsA := loc ++ blk) ⟨rfl, rfl, rfl, rfl⟩ hm eBI h1 fun q hq o hoq he ↦ ?_
      simp only [loc, blk, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · simp only [g40 hA] at he hoq
        rw [he, toNat_off (n := 72) (by unfold NoWrap; omega) hoq] at h0
        have hoq : o < 72 := hoq
        omega
      · simp only [h64, add_ofNat_add] at he hoq
        rw [he, (acc_off R.h R.hS (i := 384 * b + o) (by omega)).1] at h0
        omega
    rw [w 0 (by decide), w 1 (by decide), old]
    simp only [show (b' < b + 1) = (b' < b) from propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩]

/-- **After eight words of a lane**: the next eight, or the lane's end. -/
theorem b_next (R : Rn tr rt k A es n c m S) (ht : t < c.stop)
    (hA : At k A es n c m S cB dT a e (Qb A es n t i m b) (AccOk m es n t fun j ↦ if j < b then i + 1 else i) g st) :
    Eventually tr (fun st' ↦ ∃ g', (b + 1 < fill es t i ∧ At k A es n c m S cB dT a e (Qb A es n t i m (b + 1)) (AccOk m es n t fun j ↦ if j < b + 1 then i + 1 else i) g' st') ∨
      (b + 1 = fill es t i ∧ At k A es n c m S cI dT a e (Ql A es n t i) (AccOk m es n t fun j ↦ if j < b + 1 then i + 1 else i) g' st')) st := by
  have hQ := hA.p.1.q
  obtain ⟨hl, hb, h63, h64, h65, h66, h67⟩ := hA.p.1.q
  obtain ⟨l1, l2, l3, l4⟩ := lane_len R.h ht hl.2.1
  obtain ⟨rx, rw⟩ := reg_b R ht (g40 hA) hQ
  obtain ⟨al, bd⟩ := al_b R (env := cB.envAt k g st.data) hQ (g40 hA) rfl rfl rfl rfl
  have hs : ShapeL L [(57, 40), (63, 64)] (loc ++ blk) cB := ⟨rfl, rfl, rfl, rfl⟩
  have e67 : BinOp.apply .add .W64 (BitVec.ofNat 64 384) (g 67) = BitVec.ofNat 64 (384 * (b + 1)) := by rw [h67, add64, nadd]; congr 1; omega
  have hz : (SBool.cmp .eq .W64 (.var 65) (add (.lit 384) (.var 67))).eval (cB.envAt k g st.data) = decide (b + 1 = fill es t i) := by
    rw [ev_eq]
    show decide (g 65 = BinOp.apply .add .W64 (BitVec.ofNat 64 384) (g 67)) = _
    rw [h65, e67]
    exact decide_eq_decide.mpr ⟨fun h ↦ by have := ofNat_inj (by omega) (by omega) h; omega, fun h ↦ by rw [h]⟩
  refine walkL R.hl R.hp R.h (con_ok R.h) hs hA hA.p.1 rx rw.own wB ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · have h1 : ¬ b + 1 = fill es t i := by
      have h0 : (!SBool.eval (cB.envAt k g st.data) (.cmp .eq .W64 (.var 65) (add (.lit 384) (.var 67)))) = true := hcd.1
      rw [hz] at h0
      simpa using h0
    have hQ' : Qb A es n t i m (b + 1) (gOf σB (cB.envAt k g st.data)) := by
      refine ⟨hl, by omega, ?_, ?_, h65, ?_, e67⟩
      · show BinOp.apply .add .W64 (g 63) (BitVec.ofNat 64 64) = _
        rw [h63, add64, add_ofNat_add]; rfl
      · show BinOp.apply .add .W64 (g 64) (BitVec.ofNat 64 384) = _
        rw [h64, add64, add_ofNat_add]; rfl
      · show BinOp.apply .add .W64 (BitVec.ofNat 64 64) (g 66) = _
        rw [h66, add64, BitVec.add_comm, add_ofNat_add]; congr 2
    obtain ⟨rx', rw'⟩ := reg_b (g := gOf σB (cB.envAt k g st.data)) R ht (by have h := g40 hA; exact h) hQ'
    obtain ⟨al', bd'⟩ := al_b R (env := cB.envAt k (gOf σB (cB.envAt k g st.data)) st'.data) hQ' (by have h := g40 hA; exact h) rfl rfl rfl rfl
    exact .done _ ⟨_, .inl ⟨by omega, stepS (M := fun _ d ↦ AccOk m es n t (fun j ↦ if j < b + 1 then i + 1 else i) d) R.h (con_ok R.h) hA hA.p.1 hs hs hm hpc eBB
      rw.1 rx' rw'.own al' bd' hQ' (acc_add R ht hA hm)⟩⟩
  · have h1 : b + 1 = fill es t i := by
      have h0 : (!SBool.eval (cB.envAt k g st.data) (.cmp .eq .W64 (.var 65) (add (.lit 384) (.var 67)))) = false := hcd.1
      rw [hz] at h0
      simpa using h0
    exact .done _ ⟨_, .inr ⟨h1, stepS (M := fun _ d ↦ AccOk m es n t (fun j ↦ if j < b + 1 then i + 1 else i) d) R.h (con_ok R.h) hA hA.p.1 hs
      (Lay.cutL_shape ..) hm hpc eBI rw.1 (by simp) (StOwn.own (own_loc R.h R.hS (by have h := g40 hA; exact h))) (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) hl (acc_add R ht hA hm)⟩⟩

/-- **A lane's loop.** -/
theorem blocks (R : Rn tr rt k A es n c m S) (ht : t < c.stop) : ∀ (r b : Nat) (g : Nat → BitVec 64) (st : MachineState), b + r = fill es t i →
    At k A es n c m S cB dT a e (Qb A es n t i m b) (AccOk m es n t fun j ↦ if j < b then i + 1 else i) g st →
    Eventually tr (fun st' ↦ ∃ g', At k A es n c m S cI dT a e (Ql A es n t i) (AccOk m es n t fun j ↦ if j < fill es t i then i + 1 else i) g' st') st
  | 0, b, g, st, hf, hA => by have := hA.p.1.q.2.1; omega
  | r + 1, b, g, st, hf, hA => (b_next R ht hA).bindR fun _ ⟨_, h3⟩ ↦ by
    rcases h3 with ⟨-, h3⟩ | ⟨h1, h3⟩
    · exact blocks R ht r (b + 1) _ _ (by omega) h3
    · rw [h1] at h3; exact .done _ ⟨_, h3⟩

/-- **A lane's end**: the next lane, or the store. -/
theorem i_next (R : Rn tr rt k A es n c m S) (ht : t < c.stop)
    (hA : At k A es n c m S cI dT a e (Ql A es n t i) (AccOk m es n t fun j ↦ if j < fill es t i then i + 1 else i) g st) :
    Eventually tr (fun st' ↦ ∃ g', (i + 1 < es.length ∧ At k A es n c m S cL dT a e (Ql A es n t (i + 1)) (AccOk m es n t fun _ ↦ i + 1) g' st') ∨
      (i + 1 = es.length ∧ At k A es n c m S cT dT a e (Qk A n t) (AccOk m es n t fun _ ↦ i + 1) g' st')) st := by
  obtain ⟨hq, hi, h57, h59, h62⟩ := hA.p.1.q
  obtain ⟨-, l2, -⟩ := lane_len R.h ht hi
  have hN := R.h.inv.src.2.2.1.2.2.2.1
  unfold NoWrap at hN
  have hown := own_loc R.h R.hS (g40 hA)
  have hs : ShapeL L [] loc cI := ⟨rfl, rfl, rfl, rfl⟩
  have e57 : BinOp.apply .add .W64 (BitVec.ofNat 64 40) (g 57) = A.lp + BitVec.ofNat 64 (40 * (i + 1)) := by
    rw [h57, add64, BitVec.add_comm, add_ofNat_add]; rfl
  have hz : (SBool.cmp .eq .W64 (add (.lit 40) (.var 57)) (.var 59)).eval (cI.envAt k g st.data) = decide (i + 1 = es.length) := by
    rw [ev_eq]
    show decide (BinOp.apply .add .W64 (BitVec.ofNat 64 40) (g 57) = g 59) = _
    rw [e57, h59]
    refine decide_eq_decide.mpr ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have h := ofNat_inj (by omega) (by omega) (BitVec.add_right_inj _ |>.mp h)
    omega
  have hM : ∀ {st' : MachineState}, Match (cI.envAt k g st.data) wI.S0 st'.data → AccOk m es n t (fun _ ↦ i + 1) st'.data.dmem := fun hm ↦
    (acc_keep R hA hs hm eIL).congr (fun b hb ↦ (ite_eq_left (by omega)).symm) fun _ _ ↦ rfl
  refine walkL R.hl R.hp R.h (con_ok R.h) hs hA hA.p.1 (by simp) hown.own wI ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · exact .done _ ⟨_, .inr ⟨of_decide_eq_true (hz.symm.trans hcd.1), stepS (M := fun _ d ↦ AccOk m es n t (fun _ ↦ i + 1) d) R.h (con_ok R.h) hA hA.p.1 hs
      (Lay.cutL_shape ..) hm hpc eIT hown.1 (by simp) hown.own (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) hq (hM hm)⟩⟩
  · have h0 := of_decide_eq_false (hz.symm.trans hcd.1)
    have hQ' : Ql A es n t (i + 1) (gOf σI (cI.envAt k g st.data)) := ⟨hq, by omega, e57, h59, h62⟩
    exact .done _ ⟨_, .inl ⟨by omega, stepS (M := fun _ d ↦ AccOk m es n t (fun _ ↦ i + 1) d) R.h (con_ok R.h) hA hA.p.1 hs (Lay.cutL_shape ..) hm hpc eIL hown.1
      (one e57 (lane_reg R.h (by omega))) (StOwn.own (own_loc R.h R.hS (by have h := g40 hA; exact h))) (fun q hq ↦ by
        obtain rfl : q = (.var 57, 9, 0) := List.mem_singleton.mp hq
        exact (BitVec.add_zero _).symm) (fun _ hq ↦ by cases hq) hQ' (hM hm)⟩⟩

/-- **The loop over the lanes.** -/
theorem lanes (R : Rn tr rt k A es n c m S) (ht : t < c.stop) : ∀ (r i : Nat) (g : Nat → BitVec 64) (st : MachineState), i + r = es.length →
    At k A es n c m S cL dT a e (Ql A es n t i) (AccOk m es n t fun _ ↦ i) g st →
    Eventually tr (fun st' ↦ ∃ g', At k A es n c m S cT dT a e (Qk A n t) (AccOk m es n t fun _ ↦ es.length) g' st') st
  | 0, i, g, st, hf, hA => by have := hA.p.1.q.2.1; omega
  | r + 1, i, g, st, hf, hA => (l_b R ht hA).bindR fun st1 ⟨g1, h1⟩ ↦ by
      have h1' : At k A es n c m S cB dT a e (Qb A es n t i m 0) (AccOk m es n t fun j ↦ if j < 0 then i + 1 else i) g1 st1 :=
        mem h1 (h1.p.2.congr (fun b _ ↦ ite_eq_right (Nat.not_lt_zero b)) fun _ _ ↦ rfl)
      refine (blocks R ht (fill es t i) 0 _ _ (Nat.zero_add _) h1').bindR fun _ ⟨_, h2⟩ ↦ (i_next R ht h2).bindR fun _ ⟨_, h3⟩ ↦ ?_
      rcases h3 with ⟨-, h3⟩ | ⟨h1, h3⟩
      · exact lanes R ht r (i + 1) _ _ (by omega) h3
      · rw [h1] at h3; exact .done _ ⟨_, h3⟩

/-- **From a chunk's bounds to its store.** -/
theorem summed (R : Rn tr rt k A es n c m S) (ht : t < c.stop) (hA : At k A es n c m S cK dT a e (Qk A n t) (fun _ ↦ True) g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A es n c m S cT dT a e (Qk A n t) (AccOk m es n t fun _ ↦ es.length) g' st') st :=
  (k_m R hA).bindR fun _ ⟨_, h1⟩ ↦ (m_next R h1).bindR fun _ ⟨_, h2⟩ ↦ by
    rcases h2 with ⟨h0, h2⟩ | h2
    · rw [← h0] at h2; exact .done _ ⟨_, h2⟩
    · exact lanes R ht es.length 0 _ _ (Nat.zero_add _) h2

end

end ProverX64V3Clmul.Whir.FoldLanes
