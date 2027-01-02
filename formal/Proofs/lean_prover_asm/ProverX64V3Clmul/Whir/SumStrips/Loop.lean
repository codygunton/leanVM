module

public import ProverX64V3Clmul.Whir.SumStrips.Add

/-!
# The sparse transform's second pass: the loops that add a replica

- `addTurn`: a turn of either loop, of twelve words or of three. `addLoop`: all turns.
-/

namespace ProverX64V3Clmul.Whir.SumStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of toNat_off ofNat_inj conds_mem ev_eq ev_ult ev_ptr byte_of_word load_word xor64 add64 sub64)
open ProverX64V3Clmul.Whir.RunReplica (tw tileAfter stored storesAt noOwn at_of sCut)

public section

variable {A : SumAt} {D : SumData} {c : Claim} {m : MachineData} {S : Nat} {bs : List (BitVec 64 × Nat)} {d : DataMem} {b1 b2 b : BitVec 64 × Nat} {s n : Nat}

theorem Hd.of {g g' : Nat → BitVec 64} {d d' : DataMem} (h : Hd A D c b1 b2 s g d) (e : ∀ i < 56, g' i = g i) (k : Kd A D c s d') : Hd A D c b1 b2 s g' d' :=
  ⟨h.toBuf.of fun i hi ↦ e i (by omega), (e 53 (by decide)).trans h.g53, h.ge, h.lt, k⟩

/-- The elements of a buffer are a multiple of four. -/
theorem mask_all {r : Nat} (h : r < 2 ^ 50) : BitVec.ofNat 64 576460752303423484 &&& BitVec.ofNat 64 (r * 16) = BitVec.ofNat 64 (r * 16) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : ∀ i : Fin 64, (BitVec.ofNat 64 576460752303423484).getLsbD i.val = (decide (2 ≤ i.val) && decide (i.val < 59)) := by decide +kernel
  have h2 : (BitVec.ofNat 64 (r * 16)).getLsbD i = (decide (4 ≤ i) && r.testBit (i - 4)) := by
    rw [BitVec.getLsbD_ofNat, show r * 16 = 2 ^ 4 * r by omega, Nat.testBit_two_pow_mul]
    simp [hi]
  rw [BitVec.getLsbD_and, h1 ⟨i, hi⟩, h2]
  by_cases h4 : 4 ≤ i
  · by_cases h5 : i < 59
    · simp [h4, h5, show 2 ≤ i by omega]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))]; simp
  · simp [h4]

theorem sG : Shape L [] [] cG := ⟨rfl, rfl, rfl, rfl⟩

section
variable [Host] {rt : Runtime} {ids : Prop} {tb : BitVec 64} {k e o w t : Nat} {g : Nat → BitVec 64} {st : MachineState} {A' : Cut2} {σ : List (Nat × Sym)} {more : SBool}
  {ok : Leaf → Bool}

/-- **A claim's strips stay** when the stack and a block change. -/
theorem Clm.keepB (hcl : Clm A D c m S) (hsg : Sg A D c m S bs d) (hb : b ∈ bs) {d1 d2 : DataMem} (hk : Kd A D c s d1) (hs : s ≤ c.stop)
    (e : ∀ q, ¬ scratchRet m S q → ¬ InRange b.1 b.2 q → d2.get? q = d1.get? q) : Kd A D c s d2 :=
  hcl.keep hk hs fun q hq ↦ e q (fun hsc ↦ (hcl.fix_stk hsc).2 hq) fun hi ↦ ((hsg.blk b hb).2 q hi).2.2.1 hq

/-- What a loop's leaves pass. -/
abbrev LoopOk (A' : Cut2) (σ : List (Nat × Sym)) (more : SBool) (e : Nat) (ok : Leaf → Bool) : Prop := ∀ lf, ok lf = true → ∃ i, lf.stop = .at i ∧ storesAt 13 0 (3 * e) sP lf.S = true ∧
  ((lf.conds.contains (more, true) = true ∧ i = A'.i ∧ edge L σ A' A' lf.S [(13, 0, 24 * e)] = true) ∨
    (lf.conds.contains (more, false) = true ∧ (lf.conds.contains (fullS, false) = true ∨ repEnd A' [(13, 0, 24 * e)] i lf = true)))

/-- **A loop that adds the second buffer to the first**, to its end. -/
theorem addLoop (hp : Placed code k) (hcl : Clm A D c m S) (hsg : Sg A D c m S bs d) (T : Two A D b1 b2 bs) (he : 0 < e)
    (hsA : Shape L [] [(57, 24 * e), (58, 24 * e)] A') (hrun : walkOf A' ok = true) (hok' : LoopOk A' σ more e ok)
    (hal : A'.aliases = [(.bin .add .W64 (.var 40) (.var 59), 13, (o : Int)), (.bin .add .W64 (.var 41) (.var 59), 14, (o : Int))]) (hbd : A'.bounds = [])
    (σ1 : ∀ env : Env, ∀ j, j < 57 → gOf σ env j = env.vars j) (σ2 : ∀ env : Env, ∀ j ∈ [57, 58, 59], gOf σ env j = env.vars j + BitVec.ofNat 64 (24 * e))
    (σ3 : ∀ env : Env, gOf σ env 60 + BitVec.ofNat 64 e = env.vars 60) (hmore : ∀ env : Env, more.eval env = !decide (gOf σ env 60 = 0)) :
    ∀ t w g st, AT A D c m S k bs d A' (Ad A D c b1 b2 s n e o w (t + 1)) g st → Eventually (Tr rt A D c ids tb m S bs) (RepEnd A D c m S k bs d b1 b2 s (n + 1)) st := by
  have hok := hcl.ok hsg hcl.mapped
  have hC : ConOk (CX A D c m S bs d) L (Gj A D) := conOk hcl
  obtain ⟨r0, r50⟩ := hcl.rows
  have hR := hcl.reps
  have eE : El D = D.rows * 16 := rfl
  obtain ⟨T1, T2, n1, n2, ap⟩ := T
  have N1 := (hsg.blk b1 T1).1
  have N2 := (hsg.blk b2 T2).1
  have hN1 : b1.1.toNat + b1.2 ≤ 2 ^ 64 := N1
  have hN2 : b2.1.toNat + b2.2 ≤ 2 ^ 64 := N2
  have own : ∀ {g : Nat → BitVec 64} {w : Nat}, g 57 = b1.1 + BitVec.ofNat 64 (8 * w) → g 58 = b2.1 + BitVec.ofNat 64 (8 * w) → w + 3 * e ≤ 48 * D.rows →
      OwnOk (CX A D c m S bs d) [(57, 24 * e), (58, 24 * e)] g := fun {g w} h1 h2 hw ↦ by
    refine ⟨fun p hp ↦ ?_, List.pairwise_pair.mpr ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · show Reg _ (g 57) _
        rw [h1]; exact blkReg T1 N1 (by omega) (by omega)
      · show Reg _ (g 58) _
        rw [h2]; exact blkReg T2 N2 (by omega) (by omega)
    · show Apart (g 57) _ (g 58) _
      unfold Apart at ap ⊢
      rw [h1, h2, toNat_off N1 (by omega), toNat_off N2 (by omega)]; omega
  have als : ∀ {g : Nat → BitVec 64} {w : Nat} (d' : MachineData), g 40 = b1.1 → g 41 = b2.1 → g 57 = b1.1 + BitVec.ofNat 64 (8 * w) → g 58 = b2.1 + BitVec.ofNat 64 (8 * w) →
      g 59 = BitVec.ofNat 64 (8 * w + o) → ∀ q ∈ A'.aliases, q.1.eval (A'.envAt k g d') = (A'.envAt k g d').base q.2.1 + BitVec.ofInt 64 q.2.2 := by
    intro g w d' h40 h41 h57 h58 h59 q hq
    have e13 : (A'.envAt k g d').base 13 = g 57 := Env.base_eq (env := A'.envAt k g d') (hsA.own_get (i := 0) rfl g)
    have e14 : (A'.envAt k g d').base 14 = g 58 := Env.base_eq (env := A'.envAt k g d') (hsA.own_get (i := 1) rfl g)
    rw [hal] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show BinOp.apply .add .W64 (g 40) (g 59) = (A'.envAt k g d').base 13 + BitVec.ofInt 64 (o : Int)
      rw [e13, add64, h40, h59, h57, BitVec.ofInt_natCast, add_ofNat_add]
    · show BinOp.apply .add .W64 (g 41) (g 59) = (A'.envAt k g d').base 14 + BitVec.ofInt 64 (o : Int)
      rw [e14, add64, h41, h59, h58, BitVec.ofInt_natCast, add_ofNat_add]
  have hle : ∀ w t, w + 3 * (e * (t + 1)) = 48 * D.rows → w + 3 * e ≤ 48 * D.rows := fun w t h ↦ by
    have : e * 1 ≤ e * (t + 1) := Nat.mul_le_mul_left e (by omega)
    omega
  intro t
  induction t with
  | zero => ?_
  | succ t ih => ?_
  all_goals
    intro w g st hA
    have hP := hA.p.p
    have hl := hP.left
    have hw : w + 3 * e ≤ 48 * D.rows := hle _ _ hl
    have hO := own hP.g57 hP.g58 hw
    have v57 : (g 57).toNat = b1.1.toNat + 8 * w := by rw [hP.g57, toNat_off N1 (by omega)]
    refine walkAt (step_lift (fun q ↦ sub_rd (d := d) (q := q)) (fun q ↦ sub_wr (d := d) (q := q))) hp hok hC hsA hA (by simp) hO hrun (fun lf hk ↦ ?_)
      fun lf st' hk hm hcs hpc ↦ ?_
    · obtain ⟨i, hs, -⟩ := hok' lf hk; rw [hs]; trivial
    obtain ⟨i, hs, hst, hk⟩ := hok' lf hk
    have hpc : st'.pc = Host.addrOf (k + i) := by rw [hs] at hpc; exact hpc
    have h13 : (A'.envAt k g st.data).regions[13]? = some (g 57, 24 * e) := hsA.own_get (i := 0) rfl g
    have h14 : (A'.envAt k g st.data).regions[14]? = some (g 58, 24 * e) := hsA.own_get (i := 1) rfl g
    -- what the turn stores
    have val : ∀ l < 3 * e, (sP l).eval (A'.envAt k g st.data) = sw D s (n + 1) (w + l) := fun l hl ↦ by
      have l1 : (Sym.load 13 (8 * l) 8).eval (A'.envAt k g st.data) = sw D s n (w + l) := by
        refine load_word (b := b1.1 + BitVec.ofNat 64 (8 * (w + l))) ?_ ?_
        · rw [Env.base_eq (env := A'.envAt k g st.data) h13, hP.g57, add_ofNat_add, Nat.mul_add]
        · have := hP.sum (w + l) (by omega)
          rwa [mw, ite_eq_right (by omega)] at this
      have l2 : (Sym.load 14 (8 * l) 8).eval (A'.envAt k g st.data) = tw (tileAfter D s (n + 1)) (w + l) := by
        refine load_word (b := b2.1 + BitVec.ofNat 64 (8 * (w + l))) ?_ (hP.tile (w + l) (by omega))
        rw [Env.base_eq (env := A'.envAt k g st.data) h14, hP.g58, add_ofNat_add, Nat.mul_add]
      show BinOp.apply .xor .W64 _ _ = _
      rw [xor64, l1, l2]; rfl
    have lim : ∀ q ∈ [(13, 0, 24 * e)], ∀ b' n', (A'.regions g)[q.1]? = some (b', n') → q.2.2 ≤ n' := fun q hq b' n' h ↦ by
      rw [List.mem_singleton] at hq
      subst hq
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (h13.symm.trans h))
      exact Nat.le_refl _
    have inB1 : ∀ i o, i < 48 * D.rows → o < 8 → InRange b1.1 b1.2 (b1.1 + BitVec.ofNat 64 (8 * i + o)) ∧ (b1.1 + BitVec.ofNat 64 (8 * i + o)).toNat = b1.1.toNat + (8 * i + o) :=
      fun i o hi ho ↦ by
        have e := toNat_off N1 (i := 8 * i + o) (by omega)
        exact ⟨by rw [inRange_iff N1, e]; omega, e⟩
    have nsc : ∀ b' ∈ bs, ∀ q, InRange b'.1 b'.2 q → ¬ scratch m S q := fun b' hb q hq hsc ↦ ((hsg.blk b' hb).2 q hq).2.2.2 (LibcWitness.scratch_scratchRet hsc)
    have hnew := fun (hsm : ∀ q, ¬ scratch m S q → ¬ InLim (A'.envAt k g st.data) [(13, 0, 24 * e)] q → st'.data.dmem.get? q = st.data.dmem.get? q) ↦ by
      have h1 : BW b1 (mw D s n (w + 3 * e)) (48 * D.rows) st'.data.dmem := by
        refine hP.sum.upd (m := w) (n := 3 * e) (fun i hi hc o ho ↦ ?_) (fun l hl o ho ↦ ?_) fun i hi hc ↦ ?_
        · obtain ⟨i1, i2⟩ := inB1 i o hi ho
          refine hsm _ (nsc b1 T1 _ i1) fun hlm ↦ ?_
          have := inLim13 hsA hlm
          rw [i2] at this; omega
        · have := stored hm h13 hst (by omega) hl ho
          rw [hP.g57, add_ofNat_add, show 8 * w + (8 * l + o) = 8 * (w + l) + o by omega, val l hl] at this
          rw [this, mw, ite_eq_left (by omega)]
        · unfold mw
          by_cases h : i < w
          · rw [ite_eq_left h, ite_eq_left (by omega)]
          · rw [ite_eq_right h, ite_eq_right (by omega)]
      have h2 : BW b2 (tw (tileAfter D s (n + 1))) (48 * D.rows) st'.data.dmem := by
        refine hP.tile.keep N2 (by omega) fun q hq ↦ hsm q (nsc b2 T2 q hq) fun hlm ↦ ?_
        have h3 := inLim13 hsA hlm
        have h4 := (inRange_iff N2).1 hq
        unfold Apart at ap; omega
      have h3 : Kd A D c s st'.data.dmem := by
        refine hcl.keepB hsg T1 hP.done (Nat.le_of_lt hP.lt) fun q h1 h2 ↦ hsm q (fun h ↦ h1 (LibcWitness.scratch_scratchRet h)) fun hlm ↦ h2 ?_
        have := inLim13 hsA hlm
        rw [inRange_iff N1]; omega
      exact (⟨h1, h2, h3⟩ : _ ∧ _ ∧ _)
    have s57 := σ2 (A'.envAt k g st.data) 57 (by simp)
    have s58 := σ2 (A'.envAt k g st.data) 58 (by simp)
    have s59 := σ2 (A'.envAt k g st.data) 59 (by simp)
    have s60 := σ3 (A'.envAt k g st.data)
    have q57 : gOf σ (A'.envAt k g st.data) 57 = b1.1 + BitVec.ofNat 64 (8 * (w + 3 * e)) := s57.trans (by
      show g 57 + _ = _
      rw [hP.g57, add_ofNat_add]; congr 2; omega)
    have q58 : gOf σ (A'.envAt k g st.data) 58 = b2.1 + BitVec.ofNat 64 (8 * (w + 3 * e)) := s58.trans (by
      show g 58 + _ = _
      rw [hP.g58, add_ofNat_add]; congr 2; omega)
    have q59 : gOf σ (A'.envAt k g st.data) 59 = BitVec.ofNat 64 (8 * (w + 3 * e) + o) := s59.trans (by
      show g 59 + _ = _
      rw [hP.g59, ← BitVec.ofNat_add]; congr 1; omega)
    have q60 : ∀ x, g 60 = BitVec.ofNat 64 (x + e) → gOf σ (A'.envAt k g st.data) 60 = BitVec.ofNat 64 x := fun x hx ↦ by
      refine (BitVec.add_left_inj (BitVec.ofNat 64 e)).1 (s60.trans ?_)
      show g 60 = _
      rw [hx, BitVec.ofNat_add]
    have low : ∀ j < 57, gOf σ (A'.envAt k g st.data) j = g j := σ1 _
    -- the end of the loop
    have fin : w + 3 * e = 48 * D.rows → repEnd A' [(13, 0, 24 * e)] i lf = true → Eventually (Tr rt A D c ids tb m S bs) (RepEnd A D c m S k bs d b1 b2 s (n + 1)) st' := by
      intro hw hr
      have hsum : ∀ {d' : DataMem}, BW b1 (mw D s n (w + 3 * e)) (48 * D.rows) d' → BW b1 (sw D s (n + 1)) (48 * D.rows) d' := fun h ↦
        h.congr fun i hi ↦ by rw [mw, ite_eq_left (by omega)]
      have hlast : lastR.eval (A'.envAt k g st.data) = decide (n + 2 = 2 ^ D.R) := by
        have g37 : g 37 = BitVec.ofNat 64 (2 ^ D.R) := hA.p.con 37 (by decide) (show 37 < 40 by decide)
        rw [lastR, ev_eq]
        show decide (BinOp.apply .add .W64 (g 56) (BitVec.ofNat 64 1) = g 37) = _
        rw [add64, hP.g56, g37, ← BitVec.ofNat_add]
        refine decide_eq_decide.mpr ⟨fun q ↦ ofNat_inj (by have := hP.next; omega) (by omega) q, fun q ↦ by rw [← q]⟩
      simp only [repEnd, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hr
      rcases hr with ⟨⟨h1, rfl⟩, hr⟩ | ⟨⟨h1, rfl⟩, hr⟩
      · have h1 := hlast.symm.trans (conds_mem hcs h1)
        exact .done _ (.inr ⟨of_decide_eq_true h1, _, step (B := cS) hok hC hA hsA hO sCut hm hpc hr lim (by simp) noOwn (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
          fun hsm ↦ let ⟨a1, _, a3⟩ := hnew hsm; ⟨hP.toHd.of (fun _ _ ↦ rfl) a3, hsum a1⟩⟩)
      · have h1 := of_decide_eq_false (hlast.symm.trans (conds_mem hcs h1))
        have hx := hP.next
        refine .done _ (.inl ⟨_, step (B := cG) hok hC hA hsA hO sG hm hpc hr lim (by simp) noOwn (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
          fun hsm ↦ let ⟨a1, _, a3⟩ := hnew hsm; ⟨⟨hP.toHd.of (fun i hi ↦ ChunkWalk.gOf_none (by simp [List.lookup, beq_eq_false_iff_ne.mpr (show i ≠ 56 by omega)])) a3, hsum a1⟩, ?_, by omega⟩⟩)
        show BinOp.apply .add .W64 (g 56) (BitVec.ofNat 64 1) = _
        rw [add64, hP.g56, ← BitVec.ofNat_add]
    have hmo := hmore (A'.envAt k g st.data)
    have hfull : fullS.eval (A'.envAt k g st.data) = true := by
      have hn := nS_at hA
      rw [fullS, ev_eq]
      refine decide_eq_true ?_
      show nS.eval _ = BinOp.apply .and .W64 (BitVec.ofNat 64 576460752303423484) (nS.eval _)
      rw [hn, ChunkWalk.and64]
      exact (mask_all r50).symm
  · rw [q60 0 (by rw [hP.g60]; congr 1)] at hmo
    rcases hk with ⟨h1, -, -⟩ | ⟨-, h1 | hk⟩
    · exact absurd (hmo.symm.trans (conds_mem hcs h1)) (by decide)
    · exact absurd (hfull.symm.trans (conds_mem hcs h1)) (by decide)
    · exact fin (by omega) hk
  · have hx : e * (t + 1 + 1) = e * (t + 1) + e := Nat.mul_succ ..
    have hx2 : e * 1 ≤ e * (t + 1) := Nat.mul_le_mul_left e (by omega)
    have hx' : g 60 = BitVec.ofNat 64 (e * (t + 1) + e) := hP.g60.trans (by rw [hx])
    rw [q60 _ hx'] at hmo
    rcases hk with ⟨-, rfl, hk⟩ | ⟨h1, -⟩
    · have hO' := own q57 q58 (by omega)
      exact ih (w + 3 * e) _ _ (step hok hC hA hsA hO hsA hm hpc hk lim (by simp) hO'
        (als _ ((low 40 (by decide)).trans hP.g40) ((low 41 (by decide)).trans hP.g41) q57 q58 q59) (fun q hq ↦ by rw [hbd] at hq; cases hq)
        fun hsm ↦ let ⟨a1, a2, a3⟩ := hnew hsm
          ⟨hP.toHd.of (fun i hi ↦ low i (by omega)) a3, (low 56 (by decide)).trans hP.g56, hP.next, q57, q58, q59, q60 _ hx', by omega, a1, a2⟩)
    · have h1 := hmo.symm.trans (conds_mem hcs h1)
      have h2 : BitVec.ofNat 64 (e * (t + 1)) = 0 := by simpa using h1
      have h2 := ofNat_inj (b := 0) (by omega) (by decide) h2
      omega

end

end

end ProverX64V3Clmul.Whir.SumStrips
