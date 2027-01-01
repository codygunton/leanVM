module

public import ProverX64V3Clmul.Whir.FoldLsb.Block

/-!
# `fold_lsb`'s job: the chunk's last pairs, one by one

`t_next`: after the blocks the code tests whether pairs are left. `s_m`, `m_next`: a pair's product, its fold and its store. `pairs`: the loop.
-/

namespace ProverX64V3Clmul.Whir.FoldLsb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk
  ProverX64V3Clmul.Whir.Kernels
open ProverAsm.Field.Lanes (red)
open ProverX64V3Clmul.Whir.Closure0Closure0Closure0

public section

variable [Host] {tr : MachineState → (MachineState → Prop) → Prop} {k : Nat} {A : FoldLsbAt} {xs : List E} {r : E} {n : Nat} {c : Claim} {m : MachineData}
  {S t i e a : Nat} {dT : DataMem} {g : Nat → BitVec 64} {st : MachineState}

/-- The code's ways to a pair's places. -/
theorem alS {env : Env} (hQ : Qs A n t i env.vars) (h9 : env.base 9 = env.vars 56) (h10 : env.base 10 = env.vars 57) : ∀ q ∈ cS.aliases,
    q.1.eval env = env.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  obtain ⟨-, -, ⟨h56, h57⟩, h58, h62, h63, h64, -⟩ := hQ
  intro q hq
  have hq : q ∈ [(add (.var 62) (.bin .mul .W64 (.var 58) (.lit 2)), 9, 40), (add (.var 63) (.bin .mul .W64 (.var 58) (.lit 2)), 9, 24),
    ((add (.var 64) (.var 58), 10, 16) : Sym × Nat × Int)] := hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · show BinOp.apply .add .W64 (env.vars 62) (BinOp.apply .mul .W64 (env.vars 58) (BitVec.ofNat 64 2)) = env.base 9 + BitVec.ofNat 64 40
    rw [h9, h56, h58, h62, add64, mul64, nmul, BitVec.add_assoc, BitVec.add_assoc, nadd, nadd]
    congr 2; omega
  · show BinOp.apply .add .W64 (env.vars 63) (BinOp.apply .mul .W64 (env.vars 58) (BitVec.ofNat 64 2)) = env.base 9 + BitVec.ofNat 64 24
    rw [h9, h56, h58, h63, add64, mul64, nmul, BitVec.add_assoc, BitVec.add_assoc, nadd, nadd]
    congr 2; omega
  · show BinOp.apply .add .W64 (env.vars 64) (env.vars 58) = env.base 10 + BitVec.ofNat 64 16
    rw [h10, h57, h58, h64, add64, BitVec.add_assoc, BitVec.add_assoc, nadd, nadd]
    congr 2; omega

omit [Host] in
theorem tl_add (n t : Nat) : tl n t + cnt n t % 8 = 2048 * t + cnt n t ∧ 2048 * t ≤ tl n t := by unfold tl; omega

/-- The regions of pair `i`. -/
theorem regS (R : Rn tr k A xs r n c m S) (hst : c.start ≤ t) (ht : t < c.stop) (hQ : Qs A n t i g) :
    (∀ p ∈ [(56, 48)], RdReg (Xc A xs r n c m S) (g p.1) p.2) ∧ ∀ p ∈ some (57, 24), WrReg (Xc A xs r n c m S) (g p.1) p.2 := by
  obtain ⟨-, hi, ⟨h56, h57⟩, -⟩ := hQ
  obtain ⟨-, -, -, a4, -, -, -, a8⟩ := nums R.h ht
  obtain ⟨e1, e2⟩ := tl_add n t
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rw [List.mem_singleton] at hp; subst hp
    simp only [h56]
    exact in_reg R (i := 2) (by omega) (by decide)
  · cases hp
    simp only [h57]
    exact to_reg R hst ht (i := 1) (by omega) (by omega) (by decide)

omit [Host] in
/-- The low bits of the count of blocks are all of it. -/
theorem low_eval [Kraken.Labels] {env : Env} {v : Sym} {b : Nat} (hb : 9 ≤ b) (hb' : b < 64) (h : env.vars 52 = BitVec.ofNat 64 (cnt n t)) :
    (lowS v b).eval env = BitVec.ofNat 64 (cnt n t / 8) := by
  have hc : cnt n t ≤ 2048 := Nat.min_le_right _ _
  have h9 : 2 ^ 9 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb
  show BinOp.apply .bzhi .W64 (BinOp.apply .shr .W64 (env.vars 52) (BitVec.ofNat 64 3)) (BinOp.apply .merge .W8 (v.eval env) (BitVec.ofNat 64 b)) = _
  rw [shr64 _ (by decide), h, nshr 3 (by omega), show cnt n t / 2 ^ 3 = cnt n t / 8 from rfl]
  exact nbzhi _ (by omega) hb'

omit [Host] in
theorem x3_eval [Kraken.Labels] {env : Env} {s : Sym} {v : Nat} (h : s.eval env = BitVec.ofNat 64 v) : (x3 s).eval env = BitVec.ofNat 64 (3 * v) := by
  show BinOp.apply .add .W64 (s.eval env) (BinOp.apply .mul .W64 (s.eval env) (BitVec.ofNat 64 2)) = _
  rw [h, add64, mul64, nmul, nadd]; congr 1; omega

omit [Host] in
theorem shl_eval [Kraken.Labels] {env : Env} {s : Sym} {v k : Nat} (hk : k < 64) (h : s.eval env = BitVec.ofNat 64 v) :
    (shl s k).eval env = BitVec.ofNat 64 (v * 2 ^ k) := by
  show BinOp.apply .shl .W64 (s.eval env) (BitVec.ofNat 64 k) = _
  rw [h, shl64 _ hk, nshl]

omit [Host] in
theorem and7 {a : Nat} (h : a < 2 ^ 64) : BitVec.ofNat 64 a &&& BitVec.ofNat 64 7 = BitVec.ofNat 64 (a % 8) := nand 3 (by decide) h

/-- **After the blocks**: the chunk is done, or the first of its last pairs. -/
theorem t_next (R : Rn tr k A xs r n c m S) (hst : c.start ≤ t) (ht : t < c.stop)
    (hA : At k A xs r n c m S cT dT a (tl n t) (Qk A n t) g st) :
    Eventually tr (fun st' ↦ ∃ g', (cnt n t % 8 = 0 ∧ At k A xs r n c m S cN dT a (tl n t) (Qt t) g' st') ∨
      At k A xs r n c m S cS dT a (tl n t + 0) (Qs A n t 0) g' st') st := by
  obtain ⟨hq, h52, h53⟩ := hA.p.q
  have hc : cnt n t ≤ 2048 := Nat.min_le_right _ _
  have hz : (SBool.cmp .eq .W64 restP (.lit 0)).eval (cT.envAt k g st.data) = decide (cnt n t % 8 = 0) := by
    rw [ev_eq]
    show decide (BinOp.apply .and .W64 (g 52) (BitVec.ofNat 64 7) = BitVec.ofNat 64 0) = _
    rw [h52, and64, and7 (by omega)]
    exact decide_eq_decide.mpr ⟨fun h ↦ ofNat_inj (by omega) (by decide) h, fun h ↦ congrArg _ h⟩
  refine walk R.hl R.hp R.h (con_ok R.h) (Lay.cut_shape ..) hA (by simp) (by simp) wT ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · have h0 : SBool.eval (cT.envAt k g st.data) (.cmp .eq .W64 restP (.lit 0)) = true := hcd.1
    rw [hz] at h0
    exact .done _ ⟨_, .inl ⟨of_decide_eq_true h0, step R.h (con_ok R.h) hA (Lay.cut_shape ..) (Lay.cut_shape ..) hm hpc eTN (by simp) (by simp)
      (fun _ hq ↦ by cases hq) (bdsN R hA (edgeB_all eTN) rfl rfl rfl) hq⟩⟩
  · have h0 : SBool.eval (cT.envAt k g st.data) (.cmp .eq .W64 restP (.lit 0)) = false := hcd.1
    rw [hz] at h0
    have h0 := of_decide_eq_false h0
    have h28 : g 28 = A.xp := hA.p.con 28 (by decide) (by decide)
    have h51 := hq.2
    have hX : ∀ o, (tailX o).eval (cT.envAt k g st.data) = A.xp + BitVec.ofNat 64 (48 * tl n t + o) := fun o ↦ by
      have e1 := x3_eval (shl_eval (k := 7) (by decide) (low_eval (env := cT.envAt k g st.data) (v := .reg .rcx) (b := 55) (by decide) (by decide) h52))
      show BinOp.apply .add .W64 (g 28) (BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 51) (BitVec.ofNat 64 o)) ((x3 (shl (lowS (.reg .rcx) 55) 7)).eval _)) = _
      rw [e1, add64, add64, add64, h28, h51, nadd, nadd]
      congr 2; unfold tl; omega
    have hO : tailOut.eval (cT.envAt k g st.data) = A.base + BitVec.ofNat 64 (24 * tl n t + 16) := by
      have e1 := shl_eval (k := 6) (by decide) (x3_eval (low_eval (env := cT.envAt k g st.data) (v := .var 28) (b := 56) (by decide) (by decide) h52))
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (BinOp.apply .add .W64 (g 53) ((shl (x3 (lowS (.var 28) 56)) 6).eval _)) = _
      rw [e1, add64, add64, h53, BitVec.add_comm, BitVec.add_assoc, BitVec.add_assoc, nadd, nadd]
      congr 2; unfold tl; omega
    have back : ∀ (a : BitVec 64) (u v : Nat), a + BitVec.ofNat 64 (u + v) - BitVec.ofNat 64 v = a + BitVec.ofNat 64 u := fun a u v ↦ by
      rw [← nadd, ← BitVec.add_assoc, BitVec.add_sub_cancel]
    have hQ' : Qs A n t 0 (gOf σT (cT.envAt k g st.data)) := by
      refine ⟨hq, by omega, ⟨?_, ?_⟩, rfl, hX 40, hX 24, hO, ?_⟩
      · show BinOp.apply .sub .W64 ((tailX 24).eval _) (BitVec.ofNat 64 24) = _
        rw [hX, sub64, back]; congr 2; omega
      · show BinOp.apply .sub .W64 (tailOut.eval _) (BitVec.ofNat 64 16) = _
        rw [hO, sub64, back]; rfl
      · have e1 : Sym.eval (cT.envAt k g st.data) (.bin .shl .W32 restP (.lit 3)) = BitVec.ofNat 64 (8 * (cnt n t % 8)) := by
          show BinOp.apply .shl .W32 (BinOp.apply .and .W64 (g 52) (BitVec.ofNat 64 7)) (BitVec.ofNat 64 3) = _
          rw [h52, and64, and7 (by omega)]
          exact (by decide : ∀ v < 8, BinOp.apply .shl .W32 (BitVec.ofNat 64 v) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (8 * v)) _ (Nat.mod_lt _ (by decide))
        refine (x3_eval e1).trans ?_
        congr 1; omega
    obtain ⟨rx', rw'⟩ := regS R hst ht hQ'
    exact .done _ ⟨_, .inr (step R.h (con_ok R.h) hA (Lay.cut_shape ..) (Lay.cut_shape ..) hm hpc eTS rx' rw' (alS hQ' rfl rfl)
      (bdsN R hA (edgeB_all eTS) rfl rfl rfl) hQ')⟩

/-- **A pair's product.** -/
theorem s_m (R : Rn tr k A xs r n c m S) (hst : c.start ≤ t) (ht : t < c.stop) (hA : At k A xs r n c m S cS dT a e (Qs A n t i) g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A xs r n c m S cM dT a e (Qm A xs r n t i) g' st') st := by
  have hQ := hA.p.q
  obtain ⟨-, hi, ⟨h56, -⟩, -⟩ := hA.p.q
  obtain ⟨-, -, -, a4, -, -, -, a8⟩ := nums R.h ht
  obtain ⟨e1, -⟩ := tl_add n t
  obtain ⟨rx, rw⟩ := regS R hst ht hQ
  have kp : ∀ j < 100, gOf σS (cS.envAt k g st.data) j = g j := fun j hj ↦ by
    show (sv σS j).eval _ = _
    rw [keepS j hj]; rfl
  have hQ' : Qs A n t i (gOf σS (cS.envAt k g st.data)) := by
    simp only [Qs, Qt, Qj, kp 50 (by decide), kp 51 (by decide), kp 56 (by decide), kp 57 (by decide), kp 58 (by decide), kp 62 (by decide),
      kp 63 (by decide), kp 64 (by decide), kp 65 (by decide)]
    exact hQ
  obtain ⟨-, rw'⟩ := regS R hst ht hQ'
  have al := alS (env := cS.envAt k (gOf σS (cS.envAt k g st.data)) st.data) hQ' rfl rfl
  refine walk R.hl R.hp R.h (con_ok R.h) (Lay.cut_shape ..) hA rx rw wS ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine .done _ ⟨_, step R.h (con_ok R.h) hA (Lay.cut_shape ..) (Lay.cut_shape ..) hm hpc eS (by simp) rw' (fun q hq ↦ ?_)
    (bdsN R hA (edgeB_all eS) rfl rfl rfl) ⟨hQ', prods_of (k := 1) (r_limbs hA) (loads_of hA (K := 2) h56 (by omega)) loadS netS⟩⟩
  obtain rfl : q = (add (.var 64) (.var 58), 9, 16) := List.mem_singleton.mp hq
  exact al _ (.tail _ (.tail _ (.head _)))

/-- **A pair's fold and its store**: the next pair, or the chunk's end. -/
theorem m_next (R : Rn tr k A xs r n c m S) (hst : c.start ≤ t) (ht : t < c.stop)
    (hA : At k A xs r n c m S cM dT a (tl n t + i) (Qm A xs r n t i) g st) :
    Eventually tr (fun st' ↦ ∃ g', (i + 1 < cnt n t % 8 ∧ At k A xs r n c m S cS dT a (tl n t + (i + 1)) (Qs A n t (i + 1)) g' st') ∨
      (i + 1 = cnt n t % 8 ∧ At k A xs r n c m S cN dT a (tl n t + (i + 1)) (Qt t) g' st')) st := by
  obtain ⟨hQ, hx, hp⟩ := hA.p.q
  obtain ⟨-, rw⟩ := regS R hst ht hQ
  obtain ⟨hq, hi, ⟨h56, h57⟩, h58, h62, h63, h64, h65⟩ := hQ
  obtain ⟨-, -, -, a4, -, a6, -, -⟩ := nums R.h ht
  obtain ⟨e1, e2⟩ := tl_add n t
  have h58' : BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 58) = BitVec.ofNat 64 (24 * (i + 1)) := by
    rw [add64, h58, nadd]; congr 1; omega
  have hz : (SBool.cmp .eq .W64 (.var 65) (.bin .add .W64 (.lit 24) (.var 58))).eval (cM.envAt k g st.data) = decide (i + 1 = cnt n t % 8) := by
    rw [ev_eq]
    show decide (g 65 = BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 58)) = _
    rw [h58', h65]
    refine decide_eq_decide.mpr ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have := ofNat_inj (by omega) (by omega) h
    omega
  have hout : ∀ l < 3, (outM l).eval (cM.envAt k g st.data) = limb (out xs r (tl n t + i)) l := fun l hl ↦ by
    have v : g (100 + 3 * 0 + l) ^^^ red (g (150 + 6 * 0 + 2 * l)) (g (150 + 6 * 0 + 2 * l + 1)) = limb (out xs r (tl n t + i)) l := by
      rw [hx 0 (by decide) l hl, hp 0 (by decide) l hl, out, interp_limb]; rfl
    rw [← v]
    rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl
    · exact outV_eval (sh2_eval (by decide))
    · exact outV_eval (sh2_eval (by decide))
    · exact outG_eval (shN_eval _)
  have hnew : ∀ {st' : MachineState}, Match (cM.envAt k g st.data) wM.S0 st'.data → ∀ o < 24, st'.data.dmem.get? (g 57 + BitVec.ofNat 64 o) =
      some ((foldLsbJob A xs r n).new st.data.dmem (tl n t + i + o / 24) (o % 24)) := fun {st'} hm o ho ↦
    elem_bytes (k := 1) (v := fun j ↦ (outM j).eval (cM.envAt k g st.data)) (y := fun e ↦ out xs r (tl n t + i + e)) (fun o ho ↦ by
      have h := storeM o ho
      rw [hm.mem 9 (g 57) 24 rfl o ho]
      unfold memByte
      revert h
      cases findWrite 9 o wM.S0.mem with
      | none => intro h; cases h
      | some p =>
        intro h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        simp only
        rw [acEq_eval _ _ _ h.1, h.2]) (fun e he l hl ↦ by
      obtain rfl : e = 0 := by omega
      rw [Nat.mul_zero, Nat.zero_add, Nat.add_zero]
      exact hout l hl) ho
  refine walk R.hl R.hp R.h (con_ok R.h) (Lay.cut_shape ..) hA (by simp) rw wM ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · have h1 : ¬ i + 1 = cnt n t % 8 := by
      have h0 : (!SBool.eval (cM.envAt k g st.data) (.cmp .eq .W64 (.var 65) (.bin .add .W64 (.lit 24) (.var 58)))) = true := hcd.1
      rw [hz] at h0
      simpa using h0
    have hQ' : Qs A n t (i + 1) (gOf σM (cM.envAt k g st.data)) := by
      refine ⟨hq, by omega, ⟨?_, ?_⟩, h58', h62, h63, h64, h65⟩
      · show BinOp.apply .add .W64 (g 56) (BitVec.ofNat 64 48) = _
        rw [add64, h56, BitVec.add_assoc, nadd]; congr 2
      · show BinOp.apply .add .W64 (g 57) (BitVec.ofNat 64 24) = _
        rw [add64, h57, BitVec.add_assoc, nadd]; congr 2
    obtain ⟨rx', rw'⟩ := regS R hst ht hQ'
    exact .done _ ⟨_, .inl ⟨by omega, stepW R.h (con_ok R.h) hA (Lay.cut_shape ..) rfl (Lay.cut_shape ..) hm hpc eMS (by omega)
      (show tl n t + (i + 1) ≤ n by omega) h57 (by show 24 = 24 * _; omega) (rw _ rfl).2.2 (hnew hm) rx' rw' (alS hQ' rfl rfl)
      (bdsN R hA (edgeW_all eMS) rfl rfl rfl) hQ'⟩⟩
  · have h1 : i + 1 = cnt n t % 8 := by
      have h0 : (!SBool.eval (cM.envAt k g st.data) (.cmp .eq .W64 (.var 65) (.bin .add .W64 (.lit 24) (.var 58)))) = false := hcd.1
      rw [hz] at h0
      simpa using h0
    exact .done _ ⟨_, .inr ⟨h1, stepW R.h (con_ok R.h) hA (Lay.cut_shape ..) rfl (Lay.cut_shape ..) hm hpc eMN (by omega)
      (show tl n t + (i + 1) ≤ n by omega) h57 (by show 24 = 24 * _; omega) (rw _ rfl).2.2 (hnew hm) (by simp) (by simp)
      (fun _ hq ↦ by cases hq) (bdsN R hA (edgeW_all eMN) rfl rfl rfl) hq⟩⟩

/-- **The loop over the last pairs.** -/
theorem pairs (R : Rn tr k A xs r n c m S) (hst : c.start ≤ t) (ht : t < c.stop) : ∀ (f i : Nat) (g : Nat → BitVec 64) (st : MachineState),
    i + f = cnt n t % 8 → At k A xs r n c m S cS dT a (tl n t + i) (Qs A n t i) g st →
    Eventually tr (fun st' ↦ ∃ g', At k A xs r n c m S cN dT a (2048 * t + cnt n t) (Qt t) g' st') st
  | 0, i, g, st, hf, hA => by have := hA.p.q.2.1; omega
  | f + 1, i, g, st, hf, hA =>
    (s_m R hst ht hA).bindR fun _ ⟨_, h1⟩ ↦ (m_next R hst ht h1).bindR fun _ ⟨_, h3⟩ ↦ by
      rcases h3 with ⟨-, h3⟩ | ⟨h1, h3⟩
      · exact pairs R hst ht f (i + 1) _ _ (by omega) h3
      · rw [h1, (tl_add n t).1] at h3; exact .done _ ⟨_, h3⟩

end

end ProverX64V3Clmul.Whir.FoldLsb
