module

public import ProverAsm.Bus.X64.LeafFill.Terms

/-!
# `LeafBlock::fill`: a turn of the lanes' loop

- `lk_step`: a term's four products added to the unreduced sums; `lt_loop`: all the terms.
- `le_step`: the sums reduced, the constant added (and the slots' old content, when the block adds), the four slots written and the powers
  stepped by `g^4`.
- `lanes_loop`: all the turns, to the release of the buffer with the model's `fillLanes` in the output.
-/

namespace ProverAsm.Bus.X64.LeafFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Field.Lanes
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees
open ProverX64V3Clmul.Bus.LeafBlockFill (code)
open ProverX64V3Clmul.Pool.GPowers (gWord)

set_option Elab.async false

public section

theorem xo_eval [Kraken.Labels] {env : Env} (a b : Sym) : (xo a b).eval env = a.eval env ^^^ b.eval env := by
  simp [xo, Sym.eval, BinOp.apply, low]

/-- **A term added to the sums.** -/
theorem acc_eval [Kraken.Labels] {env : Env} {S : SState} (h : accOk S = true) {l c : Nat} (hl : l < 4) (hc : c < 3) :
    red ((laneOf S (acReg c l) (2 * (l / 2))).eval env) ((laneOf S (acReg c l) (2 * (l / 2) + 1)).eval env) =
      red (env.vars (acL c l)) (env.vars (acL c l + 1)) ^^^ rp (env.vars (120 + 4 * c + l)) (env.vars (132 + l)) := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h c (List.mem_range.mpr hc)) l (List.mem_range.mpr hl)
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1
  have e1 : (laneOf S (acReg c l) (2 * (l / 2))).eval env = env.vars (acL c l) ^^^ pl (env.vars (120 + 4 * c + l)) (env.vars (132 + l)) := by
    rcases h1.1 with e | e <;> rw [e, xo_eval, lo64_eval]
    · rfl
    · exact BitVec.xor_comm _ _
  have e2 : (laneOf S (acReg c l) (2 * (l / 2) + 1)).eval env = env.vars (acL c l + 1) ^^^ ph (env.vars (120 + 4 * c + l)) (env.vars (132 + l)) := by
    rcases h1.2 with e | e <;> rw [e, xo_eval, hi64_eval]
    · rfl
    · exact BitVec.xor_comm _ _
  rw [e1, e2, red_xor]

section
variable [Host] {k : Nat} {x : Ctx} {bf : Option (BitVec 64)} {A : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **At the head of the loop over the terms**, from what an edge gives. -/
theorem to_lt (hx : Ok x) (hA : At k x bf A Q g st) {S : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + lt.i)) {σ : List (Nat × Sym)} (hok : eOk σ A lt [.out, .rd, .heap] 9 [alignFact 10 32] S [] = true)
    {s j : Nat} (hQ : LtQ x bf s j (gOf σ (A.envAt k g st.data)) st'.data) :
    At k x bf lt (LtQ x bf s j) (gOf σ (A.envAt k g st.data)) st' := by
  obtain ⟨⟨-, σ1, hnow, hb⟩, -⟩ := hA.p
  obtain ⟨hL, hS, hT, h84, h85⟩ := id hQ
  have hj := hT.lt
  have hB := hL.buf
  cases bf with
  | none => exact absurd hB.1 (by omega)
  | some p =>
  rw [hB.2.2.1] at h85
  have hc2 : 96 * j + 96 ≤ x.H := by show _ ≤ 96 * x.T; omega
  obtain ⟨hh1, hh2, -⟩ := inK_heap hb (o := 96 * j) (len := 96) hc2 (by decide)
  refine edgeF (B := lt) (Q' := LtQ x (some p) s j) hx hA hm hpc hok (l := [(46, 96), (84, 48), (85, 96)]) rfl (by decide) (fun r q hq ↦ ?_)
    (fun q hq ↦ ?_) (fun q hq ↦ ?_) fun _ ↦ hQ
  · rcases r with _ | _ | _ | r
    · cases hq
      exact ⟨hL.out4 hx, fun h ↦ by cases h⟩
    · cases hq
      exact ⟨by show InK x .rd (gOf σ (A.envAt k g st.data) 84) 48; rw [h84]; exact inK_tm hx (by omega) (by decide), fun h ↦ by cases h⟩
    · cases hq
      exact ⟨by show InK x .heap (gOf σ (A.envAt k g st.data) 85) 96; rw [h85]; exact hh1,
        fun _ ↦ by show HeapIn x _ _ (gOf σ (A.envAt k g st.data) 85) 96; rw [h85]; exact hh2⟩
    · cases hq
  · have hq' : q = alT ∨ q = alC := by simpa using (show q ∈ [alT, alC] from hq)
    rcases hq' with rfl | rfl
    · show BinOp.apply .add .W64 (gOf σ (A.envAt k g st.data) 35) (gOf σ (A.envAt k g st.data) 82) =
        (lt.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base 9 + BitVec.ofNat 64 16
      rw [env_base (A := lt) (r := 9) (j := 84) (n := 48) rfl, h84, hL.tm.1, hT.g82, add64, add_ofNat, Nat.add_comm]
    · show BinOp.apply .add .W64 (gOf σ (A.envAt k g st.data) 38) (BinOp.apply .mul .W64 (gOf σ (A.envAt k g st.data) 82) (BitVec.ofNat 64 2)) =
        (lt.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base 10 + BitVec.ofNat 64 32
      rw [env_base (A := lt) (r := 10) (j := 85) (n := 96) rfl, h85, hB.2.2.1, hT.g82, add64, mul64', ← BitVec.ofNat_mul, add_ofNat]
      congr 2; omega
  · obtain rfl := List.mem_singleton.mp hq
    show (BinOp.apply .and .W64 ((lt.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base 10 + BitVec.ofInt 64 0) (BitVec.ofNat 64 31)).toNat < 1
    rw [env_base (A := lt) (r := 10) (j := 85) (n := 96) rfl, h85]
    exact heap_align hb.2.2 hb.2.1.2.1 (by omega)

/-- **The accumulation**, then the next term or the reduction. -/
theorem lk_step {ρ : RunCfg} {Sr : Nat} (hr : InRun ρ x Sr) (hp : Placed code k) (hx : Ok x) {s j : Nat} (hA : At k x bf lk (LkQ x bf s j) g st) :
    Eventually ρ.tr (fun st' ↦ ∃ g', At k x bf le (LeQ x bf s) g' st' ∨ At k x bf lt (LtQ x bf s (j + 1)) g' st') st := by
  obtain ⟨-, hL, hS, hT, hC, hV⟩ := hA.p
  have hj := hT.lt
  have hfew := hx.few
  have hsum : ∀ {l c : Nat}, l < 4 → c < 3 → red ((laneOf wLk.S0 (acReg c l) (2 * (l / 2))).eval (lk.envAt k g st.data))
      ((laneOf wLk.S0 (acReg c l) (2 * (l / 2) + 1)).eval (lk.envAt k g st.data)) = lm (x.psum (x.z0 + 4 * s + l) (j + 1)) c := fun {l c} hl hc ↦ by
    rw [acc_eval vLk hl hc]
    show red (g (acL c l)) (g (acL c l + 1)) ^^^ rp (g (120 + 4 * c + l)) (g (132 + l)) = _
    rw [hS l hl c hc, hC c hc l hl, hV l hl, psum_succ, lm_add, lm_mulK]
  have hsub : BinOp.apply .sub .W64 (g 83) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (x.T - (j + 1)) := by
    rw [hT.g83, sub64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, nat64 (by omega), nat64 (by omega), nat64 (by omega)]
    omega
  have hc : (SBool.cmp .eq .W64 (.bin .sub .W64 (.var 83) (.lit 1)) (.lit 0)).eval (lk.envAt k g st.data) = decide (x.T - (j + 1) = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (g 83) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = _
    rw [hsub, eq64, nat64 (by omega)]; rfl
  refine hA.walk hr hp hx wLk ⟨trivial, trivial, trivial⟩ ⟨fun st' h ↦ ?_, fun st' h ↦ ?_, trivial⟩
  · have h0 := hc.symm.trans (holds_cond h (b := true) (by decide +kernel))
    rw [decide_eq_true_eq] at h0
    have hg := gOf_ge (n := 80) (σ := sAcc wLk.S0) (by simp [sAcc, List.range_succ, acL]) (env := lk.envAt k g st.data)
    refine .done _ ⟨_, .inl (edgeF (B := le) (Q' := LeQ x bf s) hx hA h.1 h.2.2 eLkE (l := [(46, 96)]) rfl (by decide) (out_reg hx hL (hg 46 (by decide)))
      (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) fun hSm ↦ ⟨hL.move hx hA (fun j hj ↦ hg j (by omega)) hSm, fun l hl c hc ↦ ?_⟩)⟩
    rw [show x.T = j + 1 by omega, ← hsum hl hc]
    congr 1 <;> (interval_cases l <;> interval_cases c <;> rfl)
  · have h0 := hc.symm.trans (holds_cond h (b := false) (by decide +kernel))
    rw [decide_eq_false_iff_not] at h0
    have hg := gOf_ge (n := 80) (σ := sLkT wLk.S0) (by simp [sLkT, sAcc, List.range_succ, acL]) (env := lk.envAt k g st.data)
    have hSm := same_of hA h.1 (eOk_parts eLkT).1 (by decide)
    have h82 : BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 82) = BitVec.ofNat 64 (48 * (j + 1)) := by
      rw [add64, hT.g82, ← BitVec.ofNat_add]; congr 1; omega
    refine .done _ ⟨_, .inr (to_lt (s := s) (j := j + 1) hx hA h.1 h.2.2 eLkT ⟨hL.move hx hA (fun j hj ↦ hg j (by omega)) hSm, fun l hl c hc ↦ ?_,
      ⟨by omega, hT.g80, hT.g81, ?_, hsub⟩, ?_, ?_⟩)⟩
    · rw [← hsum hl hc]
      congr 1 <;> (interval_cases l <;> interval_cases c <;> rfl)
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 48) (g 82) = _
      rw [add64, hT.g82, ← BitVec.ofNat_add]; congr 1; omega
    · show BinOp.apply .add .W64 (g 35) (BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 82)) = _
      rw [h82, add64, hL.tm.1]
    · show BinOp.apply .add .W64 (g 38) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 82)) (BitVec.ofNat 64 2)) =
        g 38 + _
      rw [h82, add64, mul64', ← BitVec.ofNat_mul]
      congr 2; omega

/-- **All the terms of a turn.** -/
theorem lt_loop {ρ : RunCfg} {Sr : Nat} (hr : InRun ρ x Sr) (hp : Placed code k) (hx : Ok x) {s n : Nat} : ∀ {j : Nat} {g : Nat → BitVec 64} {st : MachineState}, x.T - j = n →
    At k x bf lt (LtQ x bf s j) g st → Eventually ρ.tr (fun st' ↦ ∃ g', At k x bf le (LeQ x bf s) g' st') st := by
  induction n with
  | zero => intro j g st hn hA; have := hA.p.2.2.2.1.lt; omega
  | succ n ih =>
    intro j g st hn hA
    refine (lt_step hr hp hx hA).bindR fun st1 ⟨g1, h1⟩ ↦ (lk_step hr hp hx h1).bindR fun st2 ⟨g2, h2⟩ ↦ ?_
    rcases h2 with h2 | h2
    · exact .done _ ⟨g2, h2⟩
    · exact ih (by omega) h2

/-- **A turn's start**: the sums at zero, then the terms. -/
theorem lq_step {ρ : RunCfg} {Sr : Nat} (hr : InRun ρ x Sr) (hp : Placed code k) (hx : Ok x) {s : Nat} (hA : At k x bf lq (LG x bf s) g st) :
    Eventually ρ.tr (fun st' ↦ ∃ g', At k x bf le (LeQ x bf s) g' st') st := by
  have hL := hA.p.2
  have hro := hL.rows hx
  have hfew := hx.few
  have c36 := zero_eval (env := lq.envAt k g st.data) (v := .var 36) (n := x.T) (by omega) hL.tm.2
  have hrow : BinOp.apply .add .W64 (g 4) (BinOp.apply .mul .W64 (g 47) (BitVec.ofNat 64 4)) = BitVec.ofNat 64 (x.z0 + 4 * s) := by
    rw [hL.g4, hL.g47, add64, mul64', ← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.mul_comm]
  have hov : (SBool.and (.not (.cmp .ult .W64 rowS (.lit 18446744073709551611))) (.not (.cmp .eq .W64 rowS (.lit 18446744073709551611)))).eval
      (lq.envAt k g st.data) = false := by
    show (!(CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g 4) (BinOp.apply .mul .W64 (g 47) (BitVec.ofNat 64 4))) _) &&
      !(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 4) (BinOp.apply .mul .W64 (g 47) (BitVec.ofNat 64 4))) _)) = false
    rw [hrow]
    exact (gt_eval (by omega) (by decide)).trans (decide_eq_false (by omega))
  have zero : ∀ {G : Nat → BitVec 64}, (∀ i < 114, 90 ≤ i → G i = 0) → SumG x s 0 G := fun h l hl c hc ↦ by
    unfold acL
    rw [h _ (by omega) (by omega), h _ (by omega) (by omega), psum_zero, lm_zero, red_def]
    simp
  refine hA.walk hr hp hx wLq ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' h ↦ ?_, fun st' h ↦ ?_, fun st' h ↦ ?_, trivial⟩
  · have h0 := c36.symm.trans (holds_cond h (b := true) (by decide +kernel))
    rw [decide_eq_true_eq] at h0
    have hg := gOf_ge (n := 90) (σ := sZ) (by decide) (env := lq.envAt k g st.data)
    refine .done _ ⟨_, edgeF (B := le) (Q' := LeQ x bf s) hx hA h.1 h.2.2 eLqE (l := [(46, 96)]) rfl (by decide) (out_reg hx hL (hg 46 (by decide)))
      (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) fun hSm ↦ ⟨hL.move hx hA (fun j hj ↦ hg j (by omega)) hSm, ?_⟩⟩
    rw [h0]
    exact zero fun i h1 h2 ↦ by interval_cases i <;> rfl
  · exact absurd (hov.symm.trans (holds_cond h (b := true) (by decide +kernel))) (by decide)
  · have h0 := c36.symm.trans (holds_cond h (b := false) (by decide +kernel))
    rw [decide_eq_false_iff_not] at h0
    have hg := gOf_ge (n := 80) (σ := sLqT) (by decide) (env := lq.envAt k g st.data)
    have hSm := same_of hA h.1 (eOk_parts eLqT).1 (by decide)
    refine lt_loop hr hp hx rfl (to_lt (s := s) (j := 0) hx hA h.1 h.2.2 eLqT ⟨hL.move hx hA (fun j hj ↦ hg j (by omega)) hSm,
      zero fun i h1 h2 ↦ by interval_cases i <;> rfl, ⟨by omega, hrow, ?_, rfl, hL.tm.2⟩, ?_, ?_⟩)
    · show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 4) (BinOp.apply .mul .W64 (g 47) (BitVec.ofNat 64 4))) (BitVec.ofNat 64 4) = _
      rw [hrow, add64, ← BitVec.ofNat_add]
    · exact hL.tm.1.trans (BitVec.add_zero _).symm
    · exact (BitVec.add_zero _).symm

end

end

end ProverAsm.Bus.X64.LeafFill
