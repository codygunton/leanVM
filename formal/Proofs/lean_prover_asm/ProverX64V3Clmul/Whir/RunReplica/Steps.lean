module

public import ProverX64V3Clmul.Whir.RunReplica.Loops

/-!
# `run_replica`: the blocks and the steps

- `block`: a block, whichever loop it takes. `stepRun`: a step. `stepsRun`: all steps, to the epilogue.
-/

namespace ProverX64V3Clmul.Whir.RunReplica

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.SumStrips ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of ofNat_inj conds_mem ev_eq ev_ult add64 sub64 mul64 and64 shl64 gOf_none load_word)

@[expose] public section

/-- **At the start of block `i`.** -/
structure BI (R : RepAt) (D : SumData) (c rep j i : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop extends Blk R D rep j i g where
  tile : TW R (wBl D c rep j i) (48 * D.rows) d

/-- The tile's words after `j` steps. -/
abbrev wSt (D : SumData) (c rep j : Nat) : Nat → BitVec 64 :=
  tw (steps (D.plans.getD rep []) (rowsT D.occ D.stage D.rows c rep (Array.replicate (D.rows * 16) 0)) j)

/-- **At the start of step `j`.** -/
structure JI (R : RepAt) (D : SumData) (c rep j : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop extends Js R D rep j g where
  g57 : g 57 = R.A.endsB + BitVec.ofNat 64 (8 * (rep * D.k + j))
  tile : TW R (wSt D c rep j) (48 * D.rows) d

/-- After step `j`: the next one's start, or the epilogue. -/
def JEnd [Host] (R : RepAt) (D : SumData) (c rep j : Nat) (m0 : MachineData) (S k : Nat) (b : Bool) (st : MachineState) : Prop :=
  (j + 1 < D.k ∧ ∃ g, At2 k m0 (L (pd b)).F ((Cx R D m0 S).Out (L (pd b)).F) noH (cJ (pd b)) (PB (Cx R D m0 S) (L (pd b)).N (Gj R D c) (JI R D c rep (j + 1))) g st) ∨
    (j + 1 = D.k ∧ ∃ g, At2 k m0 (L (pd b)).F ((Cx R D m0 S).Out (L (pd b)).F) noH (cR (pd b))
      (PB (Cx R D m0 S) (L (pd b)).N (Gj R D c) fun _ d ↦ TW R (wSt D c rep D.k) (48 * D.rows) d) g st)

end

public section

variable {R : RepAt} {D : SumData} {c rep j i : Nat} {m0 : MachineData} {S : Nat} {g : Nat → BitVec 64}

theorem σ_keep2 : ∀ n ∈ blkG, σM.lookup n = none ∧ σO.lookup n = none ∧ σX0.lookup n = none ∧ σX1.lookup n = none ∧ σV.lookup n = none := by decide +kernel

/-- A tile that no byte of changed. -/
theorem TW.same {F : Nat} {w : Nat → BitVec 64} {n : Nat} {d d' : DataMem} [Kraken.Labels] (h : Ok F (Cx R D m0 S)) (hW : NoWrap R.tile (384 * D.rows)) (hn : n ≤ 48 * D.rows)
    (hT : TW R w n d) (hs : ∀ q, ¬ scratch m0 S q → d'.get? q = d.get? q) : TW R w n d' :=
  TW.grow (m := 0) hT (fun i hi o ho ↦ hs _ fun hsc ↦ (h.off _ (LibcWitness.scratch_scratchRet hsc)).2 (inTile (D := D) hW (by omega)).1)
    fun s hs ↦ absurd hs (by omega)

section
variable [Host] {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {st : MachineState} {b : Bool}
  (hp : Placed code k) (hl : ∀ s P, step1Acc (Cx R D m0 S).Rd (Cx R D m0 S).Wr Host.exe s P → tr s P)
  (h : Ok (L (pd b)).F (Cx R D m0 S)) (hi : RepInv R D c m0.dmem) (hN : Nums D c rep) (hr : rep < 2 ^ D.R)

omit [Host] in
/-- Nothing of the function's own bytes was written. -/
theorem noLim {env : Env} {d d' : DataMem} (hs : ∀ q, ¬ scratch m0 S q → ¬ InLim env [] q → d'.get? q = d.get? q) :
    ∀ q, ¬ scratch m0 S q → d'.get? q = d.get? q := fun q hq ↦ hs q hq (by rintro ⟨_, h, _⟩; cases h)

include hp hl h hi hN hr

/-- **From the overlap tests**, whatever they say, to the block's end. -/
theorem overlap (hlt : i < (bls D rep j).length) (hj : j < D.k) (h0 : tw0 D rep j i = 0)
    (hA : At2 k m0 (L (pd b)).F ((Cx R D m0 S).Out (L (pd b)).F) noH (cO (pd b)) (PB (Cx R D m0 S) (L (pd b)).N (Gj R D c) fun g d ↦ BI R D c rep j i g d ∧
      g 76 = BitVec.ofNat 64 ((bls D rep j).getD i (0, 0)).1 ∧ g 56 = R.tile + BitVec.ofNat 64 (8 * lo0 D rep j i) ∧
      g 58 = R.tile + BitVec.ofNat 64 (8 * (lo0 D rep j i + 3 * hf j))) g st) : Eventually tr (AtT R D c rep j i m0 S k b) st := by
  have hC := conOk (m0 := m0) (S := S) hi (pd b)
  have hW := hi.tileN
  obtain ⟨z1, z2, z3, z4, z5⟩ := half_le hi.fit hN hr hj hlt
  obtain ⟨hP, g76, g56, g58⟩ := hA.p.p
  refine walkAt hl hp h hC sCut hA (by simp) noOwn (wO b) (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
  · obtain ⟨i, hs, -⟩ := at_of hk; rw [hs]; trivial
  obtain ⟨i', hs, hk⟩ := at_of hk
  have hpc : st'.pc = Host.addrOf (k + i') := by rw [hs] at hpc; exact hpc
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
  rcases hk with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
  · have hB : Blk R D rep j i (gOf σX1 ((cO (pd b)).envAt k g st.data)) := hP.toBlk.congr fun n hn ↦ gOf_none (σ_keep2 n hn).2.2.2.1
    have hPl : Pl R (lo0 D rep j i) (3 * hf j) (3 * 0) (gOf σX1 ((cO (pd b)).envAt k g st.data)) := ⟨g56, g58⟩
    have q77 : gOf σX1 ((cO (pd b)).envAt k g st.data) 77 = R.tile + BitVec.ofNat 64 (8 * lo0 D rep j i + 24 * 0 + 16) := by
      show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 4) (BitVec.ofNat 64 16)) (BinOp.apply .mul .W64 (g 76) (g 73)) = _
      rw [add64, add64, mul64, hP.g4, g76, hP.g73, ← BitVec.ofNat_mul, add_ofNat_add]
      congr 2
      have e : lo0 D rep j i = 3 * (((bls D rep j).getD i (0, 0)).1 * (2 * hf j)) := rfl
      rw [e]; ring
    refine xorLoop hp hl h hi hN hr hlt hj h0 (hf j - 1) 0 _ st' (by omega) (step h hC hA sCut noOwn sCut hm hpc hk (by simp) (by simp)
      (turnOwn hW hPl (n := 3) (by omega) (by decide) z3) ?_ (tabBd hi.src rfl hA.p.con (show 18 < 47 by decide)) fun hsm ↦
        ⟨⟨hB, hPl, by rw [bw_zero]; exact hP.tile.same h hW (Nat.le_refl _) (noLim hsm)⟩, hP.g71, q77⟩)
    exact halfAl (env := (cX (pd b)).envAt k (gOf σX1 ((cO (pd b)).envAt k g st.data)) st'.data) (s1 := .var 77) (s2 := .bin .add .W64 (.var 77) (.var 72))
      (o := 3 * 0) rfl rfl hPl.g57 hPl.g59 q77 (by
      show BinOp.apply .add .W64 (gOf σX1 ((cO (pd b)).envAt k g st.data) 77) (g 72) = R.tile + BitVec.ofNat 64 (8 * lo0 D rep j i + 24 * 0 + 16 + 24 * hf j)
      rw [q77, hP.g72]; exact move rfl rfl) 16 (by omega) (by omega)
  · have hB : Blk R D rep j i (gOf σV ((cO (pd b)).envAt k g st.data)) := hP.toBlk.congr fun n hn ↦ gOf_none (σ_keep2 n hn).2.2.2.2
    have hPl : Pl R (lo0 D rep j i) (3 * hf j) (12 * 0) (gOf σV ((cO (pd b)).envAt k g st.data)) := ⟨g56, g58⟩
    have q76 : gOf σV ((cO (pd b)).envAt k g st.data) 76 = BitVec.ofNat 64 (96 * 0) := rfl
    refine vecLoop hp hl h hi hN hr hlt hj h0 (hf j / 4 - 1) 0 _ st' (by omega) (step h hC hA sCut noOwn sCut hm hpc hk (by simp) (by simp)
      (turnOwn hW hPl (n := 12) (by omega) (by decide) z3) ?_ (tabBd hi.src rfl hA.p.con (show 18 < 47 by decide)) fun hsm ↦
        ⟨⟨hB, hPl, by rw [bw_zero]; exact hP.tile.same h hW (Nat.le_refl _) (noLim hsm)⟩, q76, g56, g58⟩)
    exact halfAl (env := (cV (pd b)).envAt k (gOf σV ((cO (pd b)).envAt k g st.data)) st'.data) (o := 12 * 0)
      rfl rfl hPl.g57 hPl.g59 (idx_eval (p := 56) (B := 8 * lo0 D rep j i) (s := .var 76) g56 q76)
      (idx_eval (p := 58) (B := 8 * (lo0 D rep j i + 3 * hf j)) (s := .var 76) g58 q76) 0 (by omega) (by omega)

/-- **A block.** -/
theorem block (hA : At2 k m0 (L (pd b)).F ((Cx R D m0 S).Out (L (pd b)).F) noH (cB (pd b)) (PB (Cx R D m0 S) (L (pd b)).N (Gj R D c) (BI R D c rep j i)) g st) :
    Eventually tr (AtT R D c rep j i m0 S k b) st := by
  have hC := conOk (m0 := m0) (S := S) hi (pd b)
  have hW := hi.tileN
  have hP := hA.p.p
  have hj := hP.lt
  have hlt := hP.lti
  obtain ⟨z1, z2, z3, z4, z5⟩ := half_le hi.fit hN hr hj hlt
  obtain ⟨n1, n2⟩ := entry_eq hi.fit hr hj hlt
  have hpl := hN.plan64
  have hbl := blk_le hi.fit hr hj hlt
  have hlen : len j = 2 * hf j := rfl
  generalize hq : ((bls D rep j).getD i (0, 0)).1 = bn at hbl
  have hprod : (bn + 1) * len j = bn * (2 * hf j) + 2 * hf j := by rw [hlen, Nat.succ_mul]
  have hbn : bn < 2 ^ 64 := by
    have := Nat.le_mul_of_pos_right (bn + 1) (show 0 < len j by omega)
    omega
  have hlo0 : lo0 D rep j i = 3 * (bn * (2 * hf j)) := by rw [← hq]; rfl
  have hX : ∀ p ∈ [(54, 16)], Reg (Cx R D m0 S).Fix (g p.1) p.2 := fun p hp ↦ by
    rw [List.mem_singleton] at hp
    subst hp
    show Reg (repFix R D) (g 54) 16
    rw [hP.g54]
    exact reg_sub hi.place.plan (by omega) (by decide) fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq))))))))
  let env := (cB (pd b)).envAt k g st.data
  -- the entry's two words
  have hw := plan_words hi.src.plan n1
  rw [n2, hq] at hw
  have same : ∀ {o v : Nat}, o + 8 ≤ 16 → WordAt m0.dmem (R.A.planB + BitVec.ofNat 64 (16 * (fst D rep j + i) + o)) 8 v →
      WordAt st.data.dmem (R.A.planB + BitVec.ofNat 64 (16 * (fst D rep j + i) + o)) 8 v := fun {o v} ho hv ↦ by
    have hv' := ChunkWalk.word_lt hv
    rw [← toNat_ofNat_of hv']
    refine ChunkWalk.wordAt_of_bytes fun t ht ↦ ?_
    have hf := (reg_sub (X := repFix R D) hi.place.plan (o := 16 * (fst D rep j + i) + o) (n := 8) (by omega) (by decide)
      fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq))))))))).2.2 t ht
    rw [hA.p.fix _ hf]
    exact ChunkWalk.byte_of_word hv (toNat_ofNat_of hv') ht
  have b15 : env.base 15 = g 54 := rfl
  have elo : lo.eval env = BitVec.ofNat 64 bn := load_word (b := R.A.planB + BitVec.ofNat 64 (16 * (fst D rep j + i) + 0))
    (by rw [b15, hP.g54, add_ofNat_add]) (same (o := 0) (by decide) hw.1)
  have ehi : RunReplica.hi.eval env = tw0 D rep j i := load_word (b := R.A.planB + BitVec.ofNat 64 (16 * (fst D rep j + i) + 8))
    (by rw [b15, hP.g54, add_ofNat_add]) (same (o := 8) (by decide) hw.2)
  have eat : atS.eval env = BitVec.ofNat 64 (bn * (2 * hf j)) := by
    show BinOp.apply .mul .W64 (lo.eval env) (g 62) = _
    rw [mul64, elo, hP.g62, ← BitVec.ofNat_mul]
  have eto : toS.eval env = BitVec.ofNat 64 (bn * (2 * hf j) + 2 * hf j) := by
    show BinOp.apply .mul .W64 (BinOp.apply .add .W64 (lo.eval env) (BitVec.ofNat 64 1)) (g 62) = _
    rw [mul64, add64, elo, hP.g62, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, Nat.succ_mul]
  have etop : topS.eval env = R.tile + BitVec.ofNat 64 (8 * lo0 D rep j i) := by
    show BinOp.apply .add .W64 (g 4) ((Sym.bin .mul .W64 (w3 atS) (.lit 8)).eval env) = _
    rw [add64, hP.g4, mulS_eval (m := 8) (w3_eval eat), hlo0]
    congr 2; omega
  have ebot : botS.eval env = R.tile + BitVec.ofNat 64 (8 * (lo0 D rep j i + 3 * hf j)) := by
    show BinOp.apply .add .W64 (topS.eval env) ((Sym.bin .mul .W64 (w3 (.var 63)) (.lit 8)).eval env) = _
    rw [mulS_eval (m := 8) (w3_eval (show (Sym.var 63).eval env = _ from hP.g63))]
    exact move etop (by omega)
  have c1 : (SBool.cmp .ult .W64 toS atS).eval env = false := by
    rw [ev_ult, eat, eto, toNat_ofNat_of (by omega), toNat_ofNat_of (by omega)]; exact decide_eq_false (by omega)
  have c2 : (SBool.and (.not (.cmp .ult .W64 toS (.var 3))) (.not (.cmp .eq .W64 toS (.var 3)))).eval env = false := by
    show ((!(SBool.cmp .ult .W64 toS (.var 3)).eval env) && !(SBool.cmp .eq .W64 toS (.var 3)).eval env) = false
    rw [ev_ult, ev_eq, eto, show (Sym.var 3).eval env = _ from hP.g3, toNat_ofNat_of (by omega), toNat_ofNat_of (by omega)]
    rcases Nat.lt_or_eq_of_le (show bn * (2 * hf j) + 2 * hf j ≤ D.rows * 16 by omega) with e | e
    · rw [decide_eq_true e]; rfl
    · rw [e, decide_eq_true rfl, Bool.and_comm]; rfl
  have c3 : zero71.eval env = false := by
    rw [zero71, ev_eq]; refine decide_eq_false fun e ↦ ?_
    have e : g 71 = BitVec.ofNat 64 0 := e
    rw [hP.g71] at e
    have := ofNat_inj (by omega) (by decide) e; omega
  have c4 : zero68.eval env = false := by
    rw [zero68, ev_eq]; refine decide_eq_false fun e ↦ ?_
    have e : g 68 = BitVec.ofNat 64 0 := e
    rw [hP.g68] at e
    have := ofNat_inj (by omega) (by decide) e; omega
  have c5 : noMulS.eval env = decide (tw0 D rep j i = 0) := by
    rw [noMulS, ev_eq]
    show decide (BinOp.apply .and .W64 (RunReplica.hi.eval env) (RunReplica.hi.eval env) = BitVec.ofNat 64 0) = _
    rw [and64, BitVec.and_self, ehi]; rfl
  refine walkAt hl hp h hC sCut hA hX noOwn (wB b) (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
  · exact ret_ok (by
      unfold okB at hk
      rw [Bool.or_eq_true, Bool.and_eq_true] at hk
      rcases hk with hk | hk
      · exact hk.2
      · obtain ⟨i', hs, -⟩ := at_of hk; unfold noCall; rw [hs])
  unfold okB at hk
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hk
  rcases hk with hk | hk
  · exact absurd (c4.symm.trans (conds_mem hcs hk.1.2)) (by decide)
  obtain ⟨i', hs, hk⟩ := at_of hk
  have hpc : st'.pc = Host.addrOf (k + i') := by rw [hs] at hpc; exact hpc
  simp only [badB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
  rcases hk with ((hk | hk) | ⟨h0, ((hk | ⟨⟨-, rfl⟩, hk⟩) | ⟨rfl, hk⟩)⟩) | ⟨⟨h0, rfl⟩, hk⟩
  · exact absurd (c1.symm.trans (conds_mem hcs hk)) (by decide)
  · exact absurd (c2.symm.trans (conds_mem hcs hk)) (by decide)
  · exact absurd (c3.symm.trans (conds_mem hcs hk)) (by decide)
  · have h0 := of_decide_eq_true (c5.symm.trans (conds_mem hcs h0))
    have hB : Blk R D rep j i (gOf σO env) := hP.toBlk.congr fun n hn ↦ gOf_none (σ_keep2 n hn).2.1
    exact overlap hp hl h hi hN hr hlt hj h0 (step h hC hA sCut noOwn sCut hm hpc hk (by simp) (by simp) noOwn (fun _ hq ↦ by cases hq)
      (tabBd hi.src rfl hA.p.con (show 18 < 47 by decide)) fun hsm ↦ ⟨⟨hB, hP.tile.same h hW (Nat.le_refl _) (noLim hsm)⟩, by rw [hq]; exact elo, etop, ebot⟩)
  · have h0 := of_decide_eq_true (c5.symm.trans (conds_mem hcs h0))
    have hB : Blk R D rep j i (gOf σX0 env) := hP.toBlk.congr fun n hn ↦ gOf_none (σ_keep2 n hn).2.2.1
    have hPl : Pl R (lo0 D rep j i) (3 * hf j) (3 * 0) (gOf σX0 env) := ⟨etop, ebot⟩
    have q77 : gOf σX0 env 77 = R.tile + BitVec.ofNat 64 (8 * lo0 D rep j i + 24 * 0 + 16) := by
      show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 4) (BitVec.ofNat 64 16)) (BinOp.apply .mul .W64 (lo.eval env) (g 73)) = _
      rw [add64, add64, mul64, hP.g4, elo, hP.g73, ← BitVec.ofNat_mul, add_ofNat_add, hlo0]
      congr 2; ring
    refine xorLoop hp hl h hi hN hr hlt hj h0 (hf j - 1) 0 _ st' (by omega) (step h hC hA sCut noOwn sCut hm hpc hk (by simp) (by simp)
      (turnOwn hW hPl (n := 3) (by omega) (by decide) z3) ?_ (tabBd hi.src rfl hA.p.con (show 18 < 47 by decide)) fun hsm ↦
        ⟨⟨hB, hPl, by rw [bw_zero]; exact hP.tile.same h hW (Nat.le_refl _) (noLim hsm)⟩, hP.g71, q77⟩)
    exact halfAl (env := (cX (pd b)).envAt k (gOf σX0 env) st'.data) (s1 := .var 77) (s2 := .bin .add .W64 (.var 77) (.var 72))
      (o := 3 * 0) rfl rfl hPl.g57 hPl.g59 q77 (by
      show BinOp.apply .add .W64 (gOf σX0 env 77) (g 72) = R.tile + BitVec.ofNat 64 (8 * lo0 D rep j i + 24 * 0 + 16 + 24 * hf j)
      rw [q77, hP.g72]; exact move rfl rfl) 16 (by omega) (by omega)
  · have hB : Blk R D rep j i (gOf σM env) := hP.toBlk.congr fun n hn ↦ gOf_none (σ_keep2 n hn).1
    have hPl : Pl R (lo0 D rep j i) (3 * hf j) (4 * 0) (gOf σM env) := ⟨etop, ebot⟩
    have q76 : gOf σM env 76 = BitVec.ofNat 64 (4 * 0) := rfl
    refine mulLoop hp hl h hi hN hr hlt hj (3 * hf j / 4 - 1) 0 _ st' (by omega) (step h hC hA sCut noOwn sCut hm hpc hk (by simp) (by simp)
      (turnOwn hW hPl (n := 4) (by omega) (by decide) z3) ?_ (tabBd hi.src rfl hA.p.con (show 18 < 47 by decide)) fun hsm ↦
        ⟨⟨hB, hPl, by rw [bw_zero]; exact hP.tile.same h hW (Nat.le_refl _) (noLim hsm)⟩, q76, rfl, ehi, etop, ebot⟩)
    exact halfAl (env := (cM (pd b)).envAt k (gOf σM env) st'.data) (o := 4 * 0)
      rfl rfl hPl.g57 hPl.g59 (idx_eval (p := 56) (B := 8 * lo0 D rep j i) etop (mulS_eval (m := 8) (q := .var 76) q76))
      (idx_eval (p := 58) (B := 8 * (lo0 D rep j i + 3 * hf j)) ebot (mulS_eval (m := 8) (q := .var 76) q76)) 0 (by omega) (by omega)

/-! ## A step -/

omit hp hl h in
/-- The replica's range of steps, and what a step's two words of `ends` are below. -/
theorem step_le (hj : j < D.k) : rep * D.k + j + 1 ≤ D.steps.length ∧ fst D rep (j + 1) = fst D rep j + (bls D rep j).length ∧
    fst D rep (j + 1) ≤ D.steps.flatten.length ∧ D.steps.flatten.length < 2 ^ 60 + 1 := by
  have h1 := hN.steps
  have h2 := hN.plan64
  exact ⟨by omega, fst_succ hi.fit hr hj, first_le D _, by omega⟩

omit hp hl hr in
/-- `plan` is not all of memory: the tile is apart from it. -/
theorem plan_lt : 16 * D.steps.flatten.length < 2 ^ 64 := by
  have h1 := hN.plan64
  have h2 := hi.place.plan
  have h3 := hN.rows0
  refine Nat.lt_of_le_of_ne h1 fun e ↦ ?_
  have t := (inTile (D := D) hi.tileN (i := 0) (o := 0) (by omega)).1
  refine h.apart _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))))) t
  unfold NoWrap at h2
  rw [inRange_iff h2]
  have := (R.tile + BitVec.ofNat 64 (8 * 0 + 0)).isLt
  omega

omit hp hl h hr in
/-- The region of a step's two words, and its aliases. -/
theorem jReg (hj : j < D.k) {G : Nat → BitVec 64} (g57 : G 57 = R.A.endsB + BitVec.ofNat 64 (8 * (rep * D.k + j))) :
    ∀ p ∈ [(57, 16)], Reg (Cx R D m0 S).Fix (G p.1) p.2 := fun p hp ↦ by
  have h1 := hN.steps
  rw [List.mem_singleton] at hp
  subst hp
  show Reg (repFix R D) (G 57) 16
  rw [g57]
  exact reg_sub hi.place.ends (by omega) (by decide) fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))))

omit hp hl h hi hN hr in
theorem jAl {G : Nat → BitVec 64} {d : MachineData} (g35 : G 35 = R.A.endsB) (g51 : G 51 = BitVec.ofNat 64 (rep * D.k + j))
    (g57 : G 57 = R.A.endsB + BitVec.ofNat 64 (8 * (rep * D.k + j))) :
    ∀ q ∈ (cJ (pd b)).aliases, q.1.eval ((cJ (pd b)).envAt k G d) = ((cJ (pd b)).envAt k G d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  have hq : q ∈ [(Sym.bin .add .W64 (.var 35) (.bin .mul .W64 (.var 51) (.lit 8)), 15, (0 : Int)),
    (.bin .add .W64 (.var 35) (.bin .mul .W64 (.bin .add .W64 (.var 51) (.lit 1)) (.lit 8)), 15, 8)] := hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show BinOp.apply .add .W64 (G 35) (BinOp.apply .mul .W64 (G 51) (BitVec.ofNat 64 8)) = G 57 + BitVec.ofNat 64 0
    rw [add64, mul64, g35, g51, g57, ← BitVec.ofNat_mul, add_ofNat_add]
    congr 2; omega
  · show BinOp.apply .add .W64 (G 35) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (G 51) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 8)) = G 57 + BitVec.ofNat 64 8
    rw [add64, add64, mul64, g35, g51, g57, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, add_ofNat_add]
    congr 2; omega

omit hp hl hr in
/-- **After a step**: the edges to the next step and to the epilogue. -/
theorem stepEnd {A : Cut2} {rx : List (Nat × Nat)} {P : (Nat → BitVec 64) → DataMem → Prop} {st' : MachineState} {SS : SState} {cs : List (SBool × Bool)} {i' : Nat}
    (hA : At2 k m0 (L (pd b)).F ((Cx R D m0 S).Out (L (pd b)).F) noH A (PB (Cx R D m0 S) (L (pd b)).N (Gj R D c) P) g st)
    (hsA : Shape (L (pd b)) rx [] A) (hJ : Js R D rep j g) (hT : TW R (wSt D c rep (j + 1)) (48 * D.rows) st.data.dmem)
    (hm : Match (A.envAt k g st.data) SS st'.data) (hcs : CondsOk (A.envAt k g st.data) cs) (hpc : st'.pc = Host.addrOf (k + i'))
    (hk : (cs.contains (lastJ, true) = true ∧ i' = 505 ∧ edge (L (pd b)) [] A (cR (pd b)) SS = true) ∨
      (cs.contains (lastJ, false) = true ∧ i' = 85 ∧ edge (L (pd b)) σJ A (cJ (pd b)) SS = true)) : JEnd R D c rep j m0 S k b st' := by
  have hC := conOk (m0 := m0) (S := S) hi (pd b)
  have hW := hi.tileN
  have hj := hJ.lt
  have hk50 := (rows_small hN).1
  have g39 : g 39 = BitVec.ofNat 64 D.k := hA.p.con 39 (by decide) (show 39 < 47 by decide)
  have g35 : g 35 = R.A.endsB := hA.p.con 35 (by decide) (show 35 < 47 by decide)
  have e50 : BinOp.apply .add .W64 (g 50) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (j + 1) := by rw [add64, hJ.g50, ← BitVec.ofNat_add]
  have hl : lastJ.eval (A.envAt k g st.data) = decide (j + 1 = D.k) := by
    rw [lastJ, ev_eq]
    refine decide_eq_decide.mpr ?_
    show BinOp.apply .add .W64 (g 50) (BitVec.ofNat 64 1) = g 39 ↔ _
    rw [e50, g39]
    exact ⟨fun e ↦ ofNat_inj (by omega) (by omega) e, fun e ↦ by rw [e]⟩
  rcases hk with ⟨hk1, rfl, hk⟩ | ⟨hk1, rfl, hk⟩
  · have e := of_decide_eq_true (hl.symm.trans (conds_mem hcs hk1))
    exact .inr ⟨e, _, step h hC hA hsA noOwn sCut hm hpc hk (by simp) (by simp) noOwn (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) fun hsm ↦ by
      rw [← e]; exact hT.same h hW (Nat.le_refl _) (noLim hsm)⟩
  · have e := of_decide_eq_false (hl.symm.trans (conds_mem hcs hk1))
    have hj' : j + 1 < D.k := by omega
    have q51 : gOf σJ (A.envAt k g st.data) 51 = BitVec.ofNat 64 (rep * D.k + (j + 1)) := by
      show BinOp.apply .add .W64 (g 51) (BitVec.ofNat 64 1) = _
      rw [add64, hJ.g51, ← BitVec.ofNat_add, Nat.add_assoc]
    have q57 : gOf σJ (A.envAt k g st.data) 57 = R.A.endsB + BitVec.ofNat 64 (8 * (rep * D.k + (j + 1))) := by
      show BinOp.apply .add .W64 (g 35) (BinOp.apply .mul .W64 (gOf σJ (A.envAt k g st.data) 51) (BitVec.ofNat 64 8)) = _
      rw [add64, mul64, g35, q51, ← BitVec.ofNat_mul, Nat.mul_comm]
    exact .inl ⟨hj', _, step h hC hA hsA noOwn sCut hm hpc hk (by simp) (jReg hi hN hj' q57) noOwn (jAl g35 q51 q57)
      (tabBd hi.src rfl hA.p.con (show 18 < 47 by decide)) fun hsm ↦
        ⟨⟨⟨hJ.g2, hJ.g3, hJ.g4⟩, hj', e50, q51, hJ.g53⟩, q57, hT.same h hW (Nat.le_refl _) (noLim hsm)⟩⟩

/-- **The blocks from block `i` on**, to the step's end. -/
theorem blocksRun : ∀ r i g st, i + r + 1 = (bls D rep j).length →
    At2 k m0 (L (pd b)).F ((Cx R D m0 S).Out (L (pd b)).F) noH (cB (pd b)) (PB (Cx R D m0 S) (L (pd b)).N (Gj R D c) (BI R D c rep j i)) g st →
    Eventually tr (JEnd R D c rep j m0 S k b) st := by
  have hC := conOk (m0 := m0) (S := S) hi (pd b)
  have hW := hi.tileN
  intro r
  induction r with
  | zero => ?_
  | succ r ih => ?_
  all_goals
    intro i g st hlen hA
    refine Eventually.bindR (block hp hl h hi hN hr hA) fun st1 hT1 ↦ ?_
    obtain ⟨g1, h1⟩ := hT1
    have hP := h1.p.p
    have hj := hP.lt
    obtain ⟨s1, s2, s3, s4⟩ := step_le hi hN hr hj
    have hpl := hN.plan64
    have hn := plan_lt h hi hN
    have hl' : lastB.eval ((cT (pd b)).envAt k g1 st1.data) = decide (i + 1 = (bls D rep j).length) := by
      rw [lastB, ev_eq]
      refine decide_eq_decide.mpr ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g1 54) = g1 55 ↔ _
      rw [add64, hP.g54, hP.g55, BitVec.add_comm, add_ofNat_add]
      constructor
      · intro e
        have := ofNat_inj (by omega) (by omega) (BitVec.add_right_inj _ |>.mp e)
        omega
      · intro e; congr 2; omega
    refine walkAt hl hp h hC sCut h1 (by simp) noOwn (wT b) (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
    · obtain ⟨i, hs, -⟩ := at_of hk; rw [hs]; trivial
    obtain ⟨i', hs, hk⟩ := at_of hk
    have hpc : st'.pc = Host.addrOf (k + i') := by rw [hs] at hpc; exact hpc
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
  · rcases hk with ⟨-, hk⟩ | ⟨⟨hk1, -⟩, -⟩
    · refine .done _ (stepEnd h hi hN h1 sCut hP.toJs ?_ hm hcs hpc (hk.imp (fun q ↦ ⟨q.1.1, q.1.2, q.2⟩) fun q ↦ ⟨q.1.1, q.1.2, q.2⟩))
      have := hP.done
      unfold wBl at this
      rw [show i + 1 = (bls D rep j).length by omega, List.take_length] at this
      exact this
    · have := of_decide_eq_false (hl'.symm.trans (conds_mem hcs hk1)); omega
  · rcases hk with ⟨hk1, -⟩ | ⟨⟨-, rfl⟩, hk⟩
    · have := of_decide_eq_true (hl'.symm.trans (conds_mem hcs hk1)); omega
    · have q54 : gOf σT ((cT (pd b)).envAt k g1 st1.data) 54 = R.A.planB + BitVec.ofNat 64 (16 * (fst D rep j + (i + 1))) := move hP.g54 (by omega)
      have hB : Blk R D rep j (i + 1) (gOf σT ((cT (pd b)).envAt k g1 st1.data)) :=
        { toJs := ⟨⟨hP.g2, hP.g3, hP.g4⟩, hj, hP.g50, hP.g51, hP.g53⟩
          toSz := ⟨hP.g62, hP.g63, hP.g65, hP.g66, hP.g67, hP.g68, hP.g69, hP.g70, hP.g71, hP.g72, hP.g73, hP.g74, hP.g75⟩
          lti := by omega
          g54 := q54
          g55 := hP.g55 }
      refine ih (i + 1) _ st' (by omega) (step h hC h1 sCut noOwn sCut hm hpc hk (by simp) ?_ noOwn ?_ (tabBd hi.src rfl h1.p.con (show 18 < 47 by decide))
        fun hsm ↦ ⟨hB, hP.done.same h hW (Nat.le_refl _) (noLim hsm)⟩)
      · intro p hp
        rw [List.mem_singleton] at hp
        subst hp
        show Reg (repFix R D) (gOf σT ((cT (pd b)).envAt k g1 st1.data) 54) 16
        rw [q54]
        exact reg_sub hi.place.plan (by omega) (by decide) fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq))))))))
      · intro q hq
        have hq : q ∈ [(Sym.var 54, 15, (0 : Int))] := hq
        rw [List.mem_singleton] at hq
        subst hq
        exact (BitVec.add_zero _).symm

/-- **A step.** -/
theorem stepRun (hA : At2 k m0 (L (pd b)).F ((Cx R D m0 S).Out (L (pd b)).F) noH (cJ (pd b)) (PB (Cx R D m0 S) (L (pd b)).N (Gj R D c) (JI R D c rep j)) g st) :
    Eventually tr (JEnd R D c rep j m0 S k b) st := by
  have hC := conOk (m0 := m0) (S := S) hi (pd b)
  have hW := hi.tileN
  have hP := hA.p.p
  have hj := hP.lt
  have hc := hA.p.con
  obtain ⟨s1, s2, s3, s4⟩ := step_le hi hN hr hj
  have h64 := hN.steps64
  obtain ⟨hk50, hr50⟩ := rows_small hN
  have hX := jReg (S := S) (m0 := m0) hi hN hj hP.g57
  let env := (cJ (pd b)).envAt k g st.data
  have g34 : g 34 = R.A.planB := hc 34 (by decide) (show 34 < 47 by decide)
  have g39 : g 39 = BitVec.ofNat 64 D.k := hc 39 (by decide) (show 39 < 47 by decide)
  have g43 : g 43 = BitVec.ofNat 64 D.steps.flatten.length := hc 43 (by decide) (show 43 < 47 by decide)
  have g44 : g 44 = BitVec.ofNat 64 (D.steps.length + 1) := hc 44 (by decide) (show 44 < 47 by decide)
  -- the step's two words of `ends`
  have same : ∀ {o n : Nat}, o + 8 ≤ 16 → rep * D.k + j + o / 8 = n → o % 8 = 0 →
      WordAt st.data.dmem (R.A.endsB + BitVec.ofNat 64 (8 * (rep * D.k + j) + o)) 8 (BitVec.ofNat 64 (D.first n)).toNat := fun {o n} ho hn h8 ↦ by
    have hv := hi.src.ends n (by omega)
    have hv' := ChunkWalk.word_lt hv
    refine ChunkWalk.wordAt_of_bytes fun t ht ↦ ?_
    have hf := (reg_sub (X := repFix R D) hi.place.ends (o := 8 * (rep * D.k + j) + o) (n := 8) (by omega) (by decide)
      fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))))).2.2 t ht
    rw [hA.p.fix _ hf, show 8 * (rep * D.k + j) + o = 8 * n by omega]
    exact ChunkWalk.byte_of_word hv (toNat_ofNat_of hv') ht
  have b15 : env.base 15 = g 57 := rfl
  have elo : lo.eval env = BitVec.ofNat 64 (fst D rep j) := load_word (b := R.A.endsB + BitVec.ofNat 64 (8 * (rep * D.k + j) + 0))
    (by rw [b15, hP.g57, add_ofNat_add]) (same (o := 0) (by decide) (by omega) (by decide))
  have ehi : RunReplica.hi.eval env = BitVec.ofNat 64 (fst D rep (j + 1)) := load_word (b := R.A.endsB + BitVec.ofNat 64 (8 * (rep * D.k + j) + 8))
    (by rw [b15, hP.g57, add_ofNat_add]) (same (o := 8) (by decide) (by omega) (by decide))
  have c1 : (SBool.cmp .eq .W64 (.var 50) (.var 53)).eval env = false := by
    rw [ev_eq]; refine decide_eq_false fun e ↦ ?_
    have e : g 50 = g 53 := e
    rw [hP.g50, hP.g53] at e
    have := ofNat_inj (by omega) (by omega) e; omega
  have c2 : (SBool.not (.cmp .ult .W64 (.bin .add .W64 (.var 51) (.lit 1)) (.var 44))).eval env = false := by
    show (!(SBool.cmp .ult .W64 _ _).eval env) = false
    have e : (Sym.bin .add .W64 (.var 51) (.lit 1)).eval env = BitVec.ofNat 64 (rep * D.k + j + 1) := by
      show BinOp.apply .add .W64 (g 51) (BitVec.ofNat 64 1) = _
      rw [add64, hP.g51, ← BitVec.ofNat_add]
    rw [ev_ult, e, show (Sym.var 44).eval env = _ from g44, toNat_ofNat_of (by omega), toNat_ofNat_of (by omega), decide_eq_true (by omega)]; rfl
  have c3 : (SBool.cmp .ult .W64 RunReplica.hi lo).eval env = false := by
    rw [ev_ult, elo, ehi, toNat_ofNat_of (by omega), toNat_ofNat_of (by omega)]; exact decide_eq_false (by omega)
  have c4 : (SBool.and (.not (.cmp .ult .W64 RunReplica.hi (.var 43))) (.not (.cmp .eq .W64 RunReplica.hi (.var 43)))).eval env = false := by
    show ((!(SBool.cmp .ult .W64 RunReplica.hi (.var 43)).eval env) && !(SBool.cmp .eq .W64 RunReplica.hi (.var 43)).eval env) = false
    rw [ev_ult, ev_eq, ehi, show (Sym.var 43).eval env = _ from g43, toNat_ofNat_of (by omega), toNat_ofNat_of (by omega)]
    rcases Nat.lt_or_eq_of_le s3 with e | e
    · rw [decide_eq_true e]; rfl
    · rw [e, decide_eq_true rfl, Bool.and_comm]; rfl
  have c5 : emptyS.eval env = decide ((bls D rep j).length = 0) := by
    rw [emptyS, ev_eq, elo, ehi]
    exact decide_eq_decide.mpr ⟨fun e ↦ by have := ofNat_inj (by omega) (by omega) e; omega, fun e ↦ by rw [s2, e, Nat.add_zero]⟩
  refine walkAt hl hp h hC sCut hA hX noOwn (wJ b) (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
  · obtain ⟨i, hs, -⟩ := at_of hk; rw [hs]; trivial
  obtain ⟨i', hs, hk⟩ := at_of hk
  have hpc : st'.pc = Host.addrOf (k + i') := by rw [hs] at hpc; exact hpc
  simp only [badStep, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
  rcases hk with ((((hk | hk) | hk) | hk) | ⟨hk0, hk⟩) | ⟨⟨hk0, rfl⟩, hk⟩
  · exact absurd (c1.symm.trans (conds_mem hcs hk)) (by decide)
  · exact absurd (c2.symm.trans (conds_mem hcs hk)) (by decide)
  · exact absurd (c3.symm.trans (conds_mem hcs hk)) (by decide)
  · exact absurd (c4.symm.trans (conds_mem hcs hk)) (by decide)
  · -- a step without a block
    have e := of_decide_eq_true (c5.symm.trans (conds_mem hcs hk0))
    refine .done _ (stepEnd h hi hN hA sCut hP.toJs ?_ hm hcs hpc (hk.imp (fun q ↦ ⟨q.1.1, q.1.2, q.2⟩) fun q ↦ ⟨q.1.1, q.1.2, q.2⟩))
    have ht := hP.tile
    have hb : bls D rep j = [] := List.length_eq_zero_iff.mp e
    have : wSt D c rep (j + 1) = wSt D c rep j := by
      show tw (blocks j (bls D rep j) _) = _
      rw [hb]; rfl
    rw [this]; exact ht
  · have e := of_decide_eq_false (c5.symm.trans (conds_mem hcs hk0))
    have hpl := hN.plan64
    have h2k : hf j ≤ D.rows * 8 := by
      have : D.rows = 2 ^ (D.k - (j + 1)) * (2 * 2 ^ j) := by rw [← pow_succ', ← pow_add]; show 2 ^ D.k = _; congr 1; omega
      have := Nat.le_mul_of_pos_left (2 * 2 ^ j) (Nat.two_pow_pos (D.k - (j + 1)))
      unfold hf; omega
    have hsz : Sz (hf j) (gOf σB env) := sizes_eval (len_eval (env := env) hk50 hj hP.g3 g39 hP.g50) (Nat.mul_mod_left _ _) (by omega)
    have at16 : ∀ {q : Sym} {n : Nat}, q.eval env = BitVec.ofNat 64 n → (Sym.bin .add .W64 (.var 34) (.bin .shl .W64 q (.lit 4))).eval env =
        R.A.planB + BitVec.ofNat 64 (16 * n) := fun {q n} e ↦ by
      show BinOp.apply .add .W64 (g 34) (BinOp.apply .shl .W64 (q.eval env) (BitVec.ofNat 64 4)) = _
      rw [add64, shl64 _ (by decide), g34, e, BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 4 = BitVec.ofNat 64 16 by decide, ← BitVec.ofNat_mul, Nat.mul_comm]
    have q54 : gOf σB env 54 = R.A.planB + BitVec.ofNat 64 (16 * (fst D rep j + 0)) := at16 elo
    have q55 : gOf σB env 55 = R.A.planB + BitVec.ofNat 64 (16 * (fst D rep j + (bls D rep j).length)) := (at16 ehi).trans (by rw [s2])
    have hB : Blk R D rep j 0 (gOf σB env) :=
      { toJs := ⟨⟨hP.g2, hP.g3, hP.g4⟩, hj, hP.g50, hP.g51, hP.g53⟩, toSz := hsz, lti := by omega, g54 := q54, g55 := q55 }
    refine blocksRun hp hl h hi hN hr ((bls D rep j).length - 1) 0 _ st' (by omega) (step h hC hA sCut noOwn sCut hm hpc hk (by simp) ?_ noOwn ?_
      (tabBd hi.src rfl hA.p.con (show 18 < 47 by decide)) fun hsm ↦ ⟨hB, hP.tile.same h hW (Nat.le_refl _) (noLim hsm)⟩)
    · intro p hp
      rw [List.mem_singleton] at hp
      subst hp
      show Reg (repFix R D) (gOf σB env 54) 16
      rw [q54]
      exact reg_sub hi.place.plan (by omega) (by decide) fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq))))))))
    · intro q hq
      have hq : q ∈ [(Sym.var 54, 15, (0 : Int))] := hq
      rw [List.mem_singleton] at hq
      subst hq
      exact (BitVec.add_zero _).symm

/-- At the epilogue. -/
@[expose] def AtR (R : RepAt) (D : SumData) (c rep : Nat) (m0 : MachineData) (S k : Nat) (b : Bool) (st : MachineState) : Prop :=
  ∃ g, At2 k m0 (L (pd b)).F ((Cx R D m0 S).Out (L (pd b)).F) noH (cR (pd b))
    (PB (Cx R D m0 S) (L (pd b)).N (Gj R D c) fun _ d ↦ TW R (wSt D c rep D.k) (48 * D.rows) d) g st

/-- **The steps from step `j` on.** -/
theorem stepsRun : ∀ r j g st, j + r + 1 = D.k →
    At2 k m0 (L (pd b)).F ((Cx R D m0 S).Out (L (pd b)).F) noH (cJ (pd b)) (PB (Cx R D m0 S) (L (pd b)).N (Gj R D c) (JI R D c rep j)) g st →
    Eventually tr (AtR R D c rep m0 S k b) st := by
  intro r
  induction r with
  | zero =>
    intro j g st hj hA
    refine Eventually.bindR (stepRun hp hl h hi hN hr hA) fun st1 h1 ↦ ?_
    rcases h1 with ⟨h1, -⟩ | ⟨-, h1⟩
    · omega
    · exact .done _ h1
  | succ r ih =>
    intro j g st hj hA
    refine Eventually.bindR (stepRun hp hl h hi hN hr hA) fun st1 h1 ↦ ?_
    rcases h1 with ⟨-, g1, h1⟩ | ⟨h1, -⟩
    · exact ih (j + 1) g1 st1 (by omega) h1
    · omega

/-- **From the rows to the epilogue.** -/
theorem allSteps (hA : At2 k m0 (L (pd b)).F ((Cx R D m0 S).Out (L (pd b)).F) noH (cS (pd b)) (PB (Cx R D m0 S) (L (pd b)).N (Gj R D c) (Sk R D c rep)) g st) :
    Eventually tr (AtR R D c rep m0 S k b) st := by
  have hC := conOk (m0 := m0) (S := S) hi (pd b)
  have hW := hi.tileN
  have hP := hA.p.p
  have hc := hA.p.con
  have h1 := hN.steps
  have h64 := hN.steps64
  have g35 : g 35 = R.A.endsB := hc 35 (by decide) (show 35 < 47 by decide)
  have g39 : g 39 = BitVec.ofNat 64 D.k := hc 39 (by decide) (show 39 < 47 by decide)
  have g44 : g 44 = BitVec.ofNat 64 (D.steps.length + 1) := hc 44 (by decide) (show 44 < 47 by decide)
  let env := (cS (pd b)).envAt k g st.data
  have ef : (Sym.bin .mul .W64 (.var 39) (.var 2)).eval env = BitVec.ofNat 64 (rep * D.k) := by
    show BinOp.apply .mul .W64 (g 39) (g 2) = _
    rw [mul64, g39, hP.g2, ← BitVec.ofNat_mul, Nat.mul_comm]
  have e1 : noStepS.eval env = decide (D.k = 0) := by
    show (!(SBool.cmp .ult .W64 _ _).eval env) = _
    have e : (Sym.bin .mul .W64 (.bin .add .W64 (.var 2) (.lit 1)) (.var 39)).eval env = BitVec.ofNat 64 (rep * D.k + D.k) := by
      show BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g 2) (BitVec.ofNat 64 1)) (g 39) = _
      rw [mul64, add64, g39, hP.g2, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, Nat.succ_mul]
    rw [ev_ult, ef, e, toNat_ofNat_of (by omega), toNat_ofNat_of (by omega)]
    by_cases h0 : D.k = 0
    · rw [decide_eq_true h0, decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false h0, decide_eq_true (by omega)]; rfl
  refine walkAt hl hp h hC sCut hA (by simp) noOwn (wS b) (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
  · obtain ⟨i, hs, -⟩ := at_of hk; rw [hs]; trivial
  obtain ⟨i', hs, hk⟩ := at_of hk
  have hpc : st'.pc = Host.addrOf (k + i') := by rw [hs] at hpc; exact hpc
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
  rcases hk with ⟨⟨hk0, rfl⟩, hk⟩ | ⟨⟨hk0, rfl⟩, hk⟩
  · have e := of_decide_eq_true (e1.symm.trans (conds_mem hcs hk0))
    refine .done _ ⟨_, step h hC hA sCut noOwn sCut hm hpc hk (by simp) (by simp) noOwn (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) fun hsm ↦ ?_⟩
    rw [e]
    exact hP.done.same h hW (Nat.le_refl _) (noLim hsm)
  · have e := of_decide_eq_false (e1.symm.trans (conds_mem hcs hk0))
    have q53 : gOf σS env 53 = BitVec.ofNat 64 (D.steps.length + 1 - rep * D.k) := by
      show (if (SBool.cmp .ult .W64 (.var 44) (.bin .mul .W64 (.var 39) (.var 2))).eval env = true then BitVec.ofNat 64 0 else
        BinOp.apply .sub .W64 (g 44) ((Sym.bin .mul .W64 (.var 39) (.var 2)).eval env)) = _
      rw [ev_ult, ef, show (Sym.var 44).eval env = _ from g44, toNat_ofNat_of (by omega), toNat_ofNat_of (by omega), ite_eq_right (fun e ↦ by have := of_decide_eq_true e; omega), sub64, g44]
      apply BitVec.eq_of_toNat_eq
      rw [ChunkWalk.toNat_sub (by rw [toNat_ofNat_of (by omega)]; omega), toNat_ofNat_of (by omega), toNat_ofNat_of (by omega)]
    have q57 : gOf σS env 57 = R.A.endsB + BitVec.ofNat 64 (8 * (rep * D.k + 0)) := by
      show BinOp.apply .add .W64 (g 35) ((Sym.bin .mul .W64 (.bin .mul .W64 (.var 39) (.var 2)) (.lit 8)).eval env) = _
      rw [add64, g35, mulS_eval ef]; congr 2; omega
    exact stepsRun hp hl h hi hN hr (D.k - 1) 0 _ st' (by omega) (step h hC hA sCut noOwn sCut hm hpc hk (by simp) (jReg hi hN (by omega) q57) noOwn (jAl (D := D) (rep := rep) (j := 0) g35 ef q57)
      (tabBd hi.src rfl hA.p.con (show 18 < 47 by decide)) fun hsm ↦
        ⟨⟨⟨hP.g2, hP.g3, hP.g4⟩, by omega, rfl, ef, q53⟩, q57, hP.done.same h hW (Nat.le_refl _) (noLim hsm)⟩)

end

end

end ProverX64V3Clmul.Whir.RunReplica
