module

public import ProverX64V3Clmul.Whir.Glue.Pass
public import ProverX64V3Clmul.Whir.FnDisp.Alone

/-!
# `glue`'s job meets its contract

- `renew`, `rejoin`: a pass starts from the memory that it finds. `both`, `passes`: the two passes make the job's entries.
- `chunk`: from a chunk's start, over its bounds (`bounds`, `first`) and the two passes, to the next chunk (`n_next`) or to the epilogue.
- `loop`: the claim's loop as the family takes it (`Loop`).
- `glue_run`: **the contract** (`GlueRun`): each claim adds the two scaled weights to its chunks' entries, and none stops.
-/

namespace ProverX64V3Clmul.Whir.Glue

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk
  ProverX64V3Clmul.Whir.Kernels
open ProverX64V3Clmul.Whir.WhirGlueClosure0

public section

variable [Host] {tr : MachineState → (MachineState → Prop) → Prop} {k : Nat} {N N' : DataMem → Nat → Nat → UInt8} {A : GlueAt} {b : Fin 2 → List E}
  {s : Fin 2 → E} {w n : Nat} {c : Claim} {m : MachineData} {S t a e : Nat} {dT : DataMem} {B : Cut2} {Q : (Nat → BitVec 64) → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-! ## The two passes -/

/-- **The same state, for other new entries**, counted from here. -/
theorem renew (hA : At k N A b s w n c m S B dT a e Q g st) {j : Nat} (hj : j ≤ n) : At k N' A b s w n c m S B st.data.dmem j j Q g st :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born,
    ⟨hA.p.df, hA.p.con, Nat.le_refl _, hj, inv_jn hA.p.inv, inv_jn hA.p.inv, ChunkJob.Grown.refl _ _ _ _ _, hA.p.q⟩⟩

omit [Host] in
/-- **Two passes make the job's entries.** -/
theorem both [Kraken.Labels] {d d1 d2 : DataMem} (h0 : (Jn (newP A b s 0) A b s w n).Grown m S a e d d1)
    (h1 : (Jn (newP A b s 1) A b s w n).Grown m S a e d1 d2) : (Jn (newG A b s) A b s w n).Grown m S a e d d2 := by
  refine ⟨fun j ha he i hi ↦ ?_, fun p hp hp' ↦ (h1.same p hp hp').trans (h0.same p hp hp'), fun p hp ↦ h1.kept p (h0.kept p hp)⟩
  have e0 : eAt d1 (ent A j) = outE A b s 0 d j := eAt_bytes fun i hi ↦ by rw [ent, add_ofNat_add]; exact h0.new j ha he i hi
  refine (h1.new j ha he i hi).trans ?_
  show some ((eAt d1 (ent A j) + s 1 * (b 1).getD j 0).toBytes.getD i 0) = _
  rw [e0]; rfl

/-- The same run for a pass. -/
theorem Rn.pass (R : Rn tr k N A b s w n c m S) (τ : Fin 2) : Rn tr k (newP A b s τ) A b s w n c m S := ⟨R.hp, R.hl, ok_jn R.h (pass_ok τ)⟩

/-- **The state for the job's own entries**, given that they are made since `d`. -/
theorem rejoin (hA : At k N A b s w n c m S B dT a e Q g st) {d : DataMem} {j : Nat} (hj : j ≤ e) (hi : (Jn N' A b s w n).ChunkInv d)
    (hg : (Jn N' A b s w n).Grown m S j e d st.data.dmem) : At k N' A b s w n c m S B d j e Q g st :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, ⟨hA.p.df, hA.p.con, hj, hA.p.bn, hi, inv_jn hA.p.inv, hg, hA.p.q⟩⟩

/-- **After the first pass**: the second. -/
theorem z_a (R : Rn tr k N A b s w n c m S) (hA : At k N A b s w n c m S (cZ 0) dT a e (Qa A w n t) g st) :
    Eventually tr (fun st' ↦ ∃ g', At k N A b s w n c m S (cA 1) dT a e (Qa A w n t) g' st') st := by
  refine walk R.hl R.hp R.h (con_ok R.h) (Lay.cut_shape ..) hA (by simp) (by simp) wZ0 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine .done _ ⟨_, step R.h (con_ok R.h) hA (Lay.cut_shape ..) (Lay.cut_shape ..) hm hpc eZA (by simp) (by simp) (fun q hq ↦ ?_)
    (bdsN R hA (edgeB_all eZA) rfl rfl rfl) hA.p.q⟩
  obtain rfl : q = (.var 43, 12, -56) := List.mem_singleton.mp hq
  show g 43 = g 42 + BitVec.ofInt 64 (-56)
  rw [hA.p.con 43 (by decide) (by decide), hA.p.con 42 (by decide) (by decide)]
  show A.pend = A.pend + BitVec.ofNat 64 56 + BitVec.ofInt 64 (-56)
  bv_omega

/-- **After the second pass**: the chunk's end. -/
theorem z_n (R : Rn tr k N A b s w n c m S) (hA : At k N A b s w n c m S (cZ 1) dT a e (Qa A w n t) g st) :
    Eventually tr (fun st' ↦ ∃ g', At k N A b s w n c m S cN dT a e (Qt t) g' st') st := by
  refine walk R.hl R.hp R.h (con_ok R.h) (Lay.cut_shape ..) hA (by simp) (by simp) wZ1 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  exact .done _ ⟨_, step R.h (con_ok R.h) hA (Lay.cut_shape ..) (Lay.cut_shape ..) hm hpc eZN (by simp) (by simp) (fun _ hq ↦ by cases hq)
    (bdsN R hA (edgeB_all eZN) rfl rfl rfl) hA.p.q.1.1⟩

/-- **The two passes over a chunk.** -/
theorem passes (R : Rn tr k (newG A b s) A b s w n c m S) (hst : c.start ≤ t) (ht : t < c.stop)
    (hA : At k (newG A b s) A b s w n c m S (cA 0) dT (w * t) (w * t) (Qa A w n t) g st) :
    Eventually tr (fun st' ↦ ∃ g', At k (newG A b s) A b s w n c m S cN dT (w * t) (w * t + cnt w n t) (Qt t) g' st') st := by
  obtain ⟨a1, -, -, a4, -⟩ := nums R.h ht
  refine (pass (τ := 0) (R.pass 0) hst ht (renew hA (Nat.le_of_lt a1))).bindR fun _ ⟨_, h1⟩ ↦ (z_a (R.pass 0) h1).bindR fun _ ⟨_, h2⟩ ↦ ?_
  refine (pass (τ := 1) (R.pass 1) hst ht (renew h2 (Nat.le_of_lt a1))).bindR fun _ ⟨_, h3⟩ ↦ (z_n (R.pass 1) h3).bindR fun _ ⟨_, h4⟩ ↦ ?_
  exact .done _ ⟨_, rejoin h4 (Nat.le_add_right _ _) hA.p.inv0
    (hA.p.grown.trans R.h.ok hA.p.inv0 R.h.off (both h2.p.grown h4.p.grown) (Nat.le_refl _) (Nat.le_add_right _ _) a4)⟩

/-! ## The entry -/

/-- The claim's first chunk and its end, in the entry's registers. -/
theorem claim_regs (R : Rn tr k N A b s w n c m S) (hf : Fixed m L.F g) : (g 4).toNat = c.start ∧ (g 3).toNat = c.stop := by
  refine ⟨?_, ?_⟩
  · rw [show g 4 = m.regs.get64 .rsi from hf.regs .rsi]; exact R.h.rsi
  · rw [show g 3 = m.regs.get64 .rdx from hf.regs .rdx]; exact R.h.rdx

theorem stop_lt (R : Rn tr k N A b s w n c m S) : c.stop < 2 ^ 64 := by
  have := R.h.rdx
  rw [← show (m.regs.get64 .rdx).toNat = c.stop from this]; exact BitVec.isLt _

/-- **The trampoline's entry**: to the claim's first chunk. -/
theorem entry (R : Rn tr k N A b s w n c m S) : Eventually tr (fun st ↦ ∃ g, At k N A b s w n c m S cH m.dmem ((Jn N A b s w n).lo c.start)
    ((Jn N A b s w n).lo c.start) (Qt c.start) g st) ⟨m, Host.addrOf k⟩ := by
  have hf := g0_fixed (Xc N A b s w n c m S) L.F (G A b s w n)
  have hc : ∀ j, 18 ≤ j → j < L.N → g0 (Xc N A b s w n c m S) L.F (G A b s w n) j = G A b s w n j := fun j h1 _ ↦ ite_eq_right (by omega)
  have hE := enter (k := k) R.h (con_ok R.h) (al := [(.var 5, 1, 0)]) (bd := tabB) ((Jn N A b s w n).lo c.start) (ChunkJob.lo_le _)
    (words_at R.h (fun j hj ↦ by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) hc)
    (fun p hp ↦ by
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> rfl)
    (fun p hp ↦ by
      obtain rfl : p = (.var 5, 1, 0) := List.mem_singleton.mp hp
      exact ((hf.regs .rdi).trans R.h.rdi).trans (BitVec.add_zero _).symm)
    (bds R.h hf hc rfl rfl rfl)
  obtain ⟨h4, h3⟩ := claim_regs R hf
  have hlt := R.h.st
  have hst := stop_lt R
  refine walk R.hl R.hp R.h (con_ok R.h) (Lay.cut_shape ..) hE (by simp) (by simp) wE ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · have h0 : (!SBool.eval _ (.cmp .ult .W64 (.var 4) (.var 3))) = true := hcd.1
    rw [ev_ult, show Sym.eval _ (.var 4) = g0 (Xc N A b s w n c m S) L.F (G A b s w n) 4 from rfl,
      show Sym.eval _ (.var 3) = g0 (Xc N A b s w n c m S) L.F (G A b s w n) 3 from rfl, h4, h3, decide_eq_true hlt] at h0
    cases h0
  · have e4 : g0 (Xc N A b s w n c m S) L.F (G A b s w n) 4 = BitVec.ofNat 64 c.start := by rw [← h4, ofNat_toNat]
    exact .done _ ⟨_, step R.h (con_ok R.h) hE (Lay.cut_shape ..) (Lay.cut_shape ..) hm hpc eE (by simp) (by simp) (fun _ hq ↦ by cases hq)
      (bdsN R hE (edgeB_all eE) rfl rfl rfl) ⟨e4, by
        have e : Sym.eval ((L.entry [(.var 5, 1, 0)] tabB).envAt k (g0 (Xc N A b s w n c m S) L.F (G A b s w n)) m) (.var 4) = BitVec.ofNat 64 c.start := e4
        refine (x3_eval (mul_eval (k := 8) e)).trans ?_
        congr 1; omega⟩⟩

/-! ## A chunk -/

/-- **From a chunk's start to its bounds.** -/
theorem bounds (R : Rn tr k N A b s w n c m S) (ht : t < c.stop) (hA : At k N A b s w n c m S cH dT a e (Qt t) g st) :
    Eventually tr (fun st' ↦ ∃ g', At k N A b s w n c m S cK dT a e (Qk A w n t) g' st') st := by
  obtain ⟨a1, -, -, a4, -, a6⟩ := nums R.h ht
  have hw : w < 2 ^ 64 := LibcWitness.WordAt.lt64 R.h.inv.widthAt
  refine (bcode.bounds R.hp R.hl R.h (con_ok R.h) R.h.inv.width hw (show n < 2 ^ 64 by omega) rfl rfl
    (fun g j v hj hq ↦ ⟨(setG_ne (by omega)).trans hq.1, (setG_ne (by omega)).trans hq.2⟩) (Nat.lt_of_lt_of_le ht R.h.le) (fun _ hq ↦ hq.1) hA).bindR
    fun st1 ⟨g1, h1⟩ ↦ ?_
  have hq := h1.p.q
  have g23 : g1 23 = A.base := h1.p.con 23 (by decide) (by decide)
  have g24 : g1 24 = BitVec.ofNat 64 w := h1.p.con 24 (by decide) (by decide)
  have g25 : g1 25 = BitVec.ofNat 64 n := h1.p.con 25 (by decide) (by decide)
  have el : loS.eval (cC.envAt k g1 st1.data) = BitVec.ofNat 64 (w * t) := by
    show BinOp.apply .mul .W64 (g1 24) (g1 50) = _
    rw [mul64, g24, hq.1, nmul]
  have er : restS.eval (cC.envAt k g1 st1.data) = BitVec.ofNat 64 (n - w * t) := by
    show BinOp.apply .sub .W64 (g1 25) (loS.eval (cC.envAt k g1 st1.data)) = _
    rw [el, sub64, g25, nsub (by omega)]
  refine walk R.hl R.hp R.h (con_ok R.h) (Lay.cut_shape ..) h1 (by simp) (by simp) wC ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine .done _ ⟨_, step R.h (con_ok R.h) h1 (Lay.cut_shape ..) (Lay.cut_shape ..) hm hpc eC (by simp) (by simp) (fun _ hq ↦ by cases hq)
    (bdsN R h1 (edgeB_all eC) rfl rfl rfl) ⟨hq, ?_, ?_⟩⟩
  · show (if (!SBool.eval (cC.envAt k g1 st1.data) (.cmp .ult .W64 restS (.var 24))) then g1 24 else restS.eval (cC.envAt k g1 st1.data)) = _
    rw [ev_ult, er, show Sym.eval _ (.var 24) = g1 24 from rfl, g24, toNat_ofNat_of (by omega), toNat_ofNat_of hw]
    unfold cnt
    by_cases h : n - w * t < w
    · rw [decide_eq_true h, Nat.min_eq_left (by omega)]; rfl
    · rw [decide_eq_false h, Nat.min_eq_right (by omega)]; rfl
  · show BinOp.apply .add .W64 (g1 23) ((shl (x3 loS) 3).eval (cC.envAt k g1 st1.data)) = _
    rw [shl_eval (by decide) (x3_eval el), add64, g23, ent]; congr 2; omega

omit [Host] in
/-- The number of last entries, by operations of 32 bits. -/
theorem rest_eval [Kraken.Labels] {env : Env} {v : Nat} (h : env.vars 52 = BitVec.ofNat 64 v) : restE.eval env = BitVec.ofNat 64 (v % 8) := by
  show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (env.vars 52)) (BitVec.ofNat 64 7) = _
  rw [h]
  apply BitVec.eq_of_toNat_eq
  have e7 : ∀ x : Nat, x &&& 7 = x % 8 := fun x ↦ Nat.and_two_pow_sub_one_eq_mod x 3
  simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, e7]
  omega

omit [Host] in
/-- `24` times it. -/
theorem restO_eval [Kraken.Labels] {env : Env} {v : Nat} (h : env.vars 52 = BitVec.ofNat 64 v) :
    restO.eval env = BitVec.ofNat 64 (24 * (v % 8)) := by
  have e1 : Sym.eval env (.un .trunc .W32 (mul restE 8)) = BitVec.ofNat 64 (8 * (v % 8)) := by
    show UnOp.apply .trunc .W32 ((mul restE 8).eval env) = _
    rw [mul_eval (rest_eval h)]
    exact (by decide : ∀ u < 8, UnOp.apply .trunc .W32 (BitVec.ofNat 64 (u * 8)) = BitVec.ofNat 64 (8 * u)) _ (Nat.mod_lt _ (by decide))
  refine (x3_eval e1).trans ?_
  congr 1; omega

/-- **From a chunk's bounds to its first pass.** -/
theorem first (R : Rn tr k N A b s w n c m S) (ht : t < c.stop) (hA : At k N A b s w n c m S cK dT a e (Qk A w n t) g st) :
    Eventually tr (fun st' ↦ ∃ g', At k N A b s w n c m S (cA 0) dT a e (Qa A w n t) g' st') st := by
  have hq := hA.p.q
  obtain ⟨⟨h50, h51⟩, h52, h53⟩ := hA.p.q
  obtain ⟨a1, -, -, a4, -, a6⟩ := nums R.h ht
  have hs := n_small R.h
  have g24 : g 24 = BitVec.ofNat 64 w := hA.p.con 24 (by decide) (by decide)
  have el : loS.eval (cK.envAt k g st.data) = BitVec.ofNat 64 (w * t) := by
    show BinOp.apply .mul .W64 (g 24) (g 50) = _
    rw [mul64, g24, h50, nmul]
  have eo : chunkO.eval (cK.envAt k g st.data) = BitVec.ofNat 64 (24 * (w * t)) := by
    show BinOp.apply .mul .W64 (g 24) (g 51) = _
    rw [mul64, g24, h51, nmul, Nat.mul_left_comm]
  have ee : (add loS (.var 52)).eval (cK.envAt k g st.data) = BitVec.ofNat 64 (w * t + cnt w n t) := by
    show BinOp.apply .add .W64 (loS.eval _) (g 52) = _
    rw [el, h52, add64, nadd]
  have eb : blocksO.eval (cK.envAt k g st.data) = BitVec.ofNat 64 (192 * (cnt w n t / 8)) := by
    have e1 : Sym.eval (cK.envAt k g st.data) (.bin .bzhi .W64 blocksS (.bin .merge .W8 loS (.lit 56))) = BitVec.ofNat 64 (cnt w n t / 8) := by
      show BinOp.apply .bzhi .W64 (BinOp.apply .shr .W64 (g 52) (BitVec.ofNat 64 3)) (BinOp.apply .merge .W8 (loS.eval _) (BitVec.ofNat 64 56)) = _
      rw [shr64 _ (by decide), h52, nshr 3 (by omega)]
      exact nbzhi _ (show cnt w n t / 2 ^ 3 < 2 ^ 56 by omega) (by decide)
    refine (x3_eval (shl_eval (k := 6) (by decide) e1)).trans ?_
    congr 1; omega
  refine walk R.hl R.hp R.h (con_ok R.h) (Lay.cut_shape ..) hA (by simp) (by simp) wK ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · have h0 : SBool.eval (cK.envAt k g st.data) (.cmp .ult .W64 (add loS (.var 52)) loS) = true := hcd.1
    rw [ev_ult, ee, el, toNat_ofNat_of (by omega), toNat_ofNat_of (by omega)] at h0
    have := of_decide_eq_true h0
    omega
  · have hQ' : Qa A w n t (gOf σK (cK.envAt k g st.data)) := by
      refine ⟨hq, restO_eval h52, rest_eval h52, ?_, ee, ?_, eo⟩
      · show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (BinOp.apply .add .W64 (g 53) (blocksO.eval (cK.envAt k g st.data))) = _
        rw [eb, h53, ent, add64, add64, BitVec.add_comm, BitVec.add_assoc, BitVec.add_assoc, nadd, nadd]
        congr 2; unfold tl; omega
      · show BinOp.apply .add .W64 (chunkO.eval (cK.envAt k g st.data)) (blocksO.eval (cK.envAt k g st.data)) = _
        rw [eb, eo, add64, nadd]; congr 1; unfold tl; omega
    exact .done _ ⟨_, step R.h (con_ok R.h) hA (Lay.cut_shape ..) (Lay.cut_shape ..) hm hpc eK (by simp) (by simp) (fun q hq ↦ by
      obtain rfl : q = (.var 43, 7, -8) := List.mem_singleton.mp hq
      show g 43 = g 29 + BitVec.ofInt 64 (-8)
      rw [hA.p.con 43 (by decide) (by decide), hA.p.con 29 (by decide) (by decide)]
      show A.pend = A.pend + BitVec.ofNat 64 8 + BitVec.ofInt 64 (-8)
      bv_omega) (bdsN R hA (edgeB_all eK) rfl rfl rfl) hQ'⟩

/-- **After a chunk**: the next one, or the epilogue. -/
theorem n_next (R : Rn tr k N A b s w n c m S) (ht : t < c.stop) (hA : At k N A b s w n c m S cN dT a e (Qt t) g st) :
    Eventually tr (fun st' ↦ ∃ g', (t + 1 < c.stop ∧ At k N A b s w n c m S cH dT a e (Qt (t + 1)) g' st') ∨
      (t + 1 = c.stop ∧ At k N A b s w n c m S cX dT a e (fun _ ↦ True) g' st')) st := by
  obtain ⟨h50, h51⟩ := hA.p.q
  have h3 := (claim_regs R hA.fixed).2
  have hst := stop_lt R
  have e50 : BinOp.apply .add .W64 (g 50) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (t + 1) := by rw [h50, add64, nadd]
  have hz : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 50) (.lit 1)) (.var 3)).eval (cN.envAt k g st.data) = decide (t + 1 = c.stop) := by
    rw [ev_eq]
    show decide (BinOp.apply .add .W64 (g 50) (BitVec.ofNat 64 1) = g 3) = _
    rw [e50, ← ofNat_toNat (g 3), h3]
    exact decide_eq_decide.mpr ⟨fun h ↦ ofNat_inj (by omega) hst h, fun h ↦ congrArg _ h⟩
  refine walk R.hl R.hp R.h (con_ok R.h) (Lay.cut_shape ..) hA (by simp) (by simp) wN ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · exact .done _ ⟨_, .inr ⟨of_decide_eq_true (hz.symm.trans hcd.1), step R.h (con_ok R.h) hA (Lay.cut_shape ..) (Lay.cut_shape ..) hm hpc eNX (by simp)
      (by simp) (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) trivial⟩⟩
  · have h0 := of_decide_eq_false (hz.symm.trans hcd.1)
    exact .done _ ⟨_, .inl ⟨by omega, step R.h (con_ok R.h) hA (Lay.cut_shape ..) (Lay.cut_shape ..) hm hpc eNH (by simp) (by simp)
      (fun _ hq ↦ by cases hq) (bdsN R hA (edgeB_all eNH) rfl rfl rfl) ⟨e50, by
        show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 51) = _
        rw [add64, h51, nadd]; congr 1; omega⟩⟩⟩

/-- **The claim's loop.** -/
theorem loop (R : Rn tr k (newG A b s) A b s w n c m S) :
    Loop (Xc (newG A b s) A b s w n c m S) L k tr (G A b s w n) cH cX Qt fun _ ↦ True where
  enter := entry R
  turn t g st hst ht hA := by
    obtain ⟨-, a2, a3, -⟩ := nums R.h ht
    rw [show (Xc (newG A b s) A b s w n c m S).J.lo t = w * t from a2] at hA ⊢
    rw [show (Xc (newG A b s) A b s w n c m S).J.lo (t + 1) = w * t + cnt w n t from a3]
    exact (bounds R ht hA).bindR fun _ ⟨_, h1⟩ ↦ (first R ht h1).bindR fun _ ⟨_, h2⟩ ↦ (passes R hst ht h2).bindR fun _ ⟨_, h3⟩ ↦ n_next R ht h3
  leave g dT a b st hA := by
    refine walk R.hl R.hp R.h (con_ok R.h) (Lay.cut_shape ..) hA (by simp) (by simp) wX ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    exact .done _ (ChunkWalk.leave hA hm hpc eX)

omit [Host] in
/-- What the code reads is among what the contract lets it read. -/
theorem rdn_sub [Kraken.Labels] (q : BitVec 64) (h : Rdn A b q) : (glueJob A b s w n).Rd q := by
  have hp : ∀ o, o + 16 ≤ 96 → InRange (A.pend + BitVec.ofNat 64 o) 16 q → InRange A.pend 96 q := fun o ho h ↦ by
    unfold InRange at h ⊢; bv_omega
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl (hp 8 (by decide) h))))
  · exact .inr (.inr (.inr (.inl (hp 56 (by decide) h))))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))))

/-- **`glue`'s trampoline meets its contract**: each claim adds the two scaled weights to its chunks' entries, and no claim stops. -/
theorem glue_run : GlueRun := fun k hp rt S T vt cell A b s w n Stp hS ↦ by
  have he : (Kraken.label! glueLabel : Int64) = Host.addrOf k := hp.label (j := 0) rfl
  rw [he]
  have h : (Jn (newG A b s) A b s w n).ChunksRun rt S T vt cell (Host.addrOf k) Stp :=
    chunksRun_of glue_ok' hS mapped fun c m h tr hl _ ↦ loop ⟨hp, hl, h⟩
  exact narrow (J := glueJob A b s w n) rdn_sub h

/-- **`glue`'s trampoline called alone** makes all entries. -/
theorem glue_alone' (hp : Placed WhirGlueClosure0.code k) (hS : 904 ≤ S) (hw : 0 < w) (hn : 0 < n) : (glueJob A b s w n).Alone S (Host.addrOf k) := by
  have h : (Jn (newG A b s) A b s w n).Alone S (Host.addrOf k) := FnDisp.alone_of glue_ok' hS mapped hn hw fun c m h tr hl ↦ loop ⟨hp, hl, h⟩
  exact fun m h1 h2 h3 h4 h5 h6 h7 ↦ h m h1 h2 h3 h4 h5 (fun p hs hb ↦ h6 p hs (hb.imp_left (Or.imp_right (rdn_sub p))))
    ⟨h7.data, h7.cl, h7.view, h7.base, h7.widthAt, h7.len, h7.width, h7.noWrap, h7.mapped, h7.fits, fun p hp hq ↦ h7.apart p hp (hq.imp_right (rdn_sub p)), h7.src⟩

#guard_axioms glue_run
#guard_axioms glue_alone'

end

end ProverX64V3Clmul.Whir.Glue
