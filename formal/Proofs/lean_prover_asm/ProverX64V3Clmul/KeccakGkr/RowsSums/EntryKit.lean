module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.State

/-!
# `rows_and_sums`' claim closures: the entry's words and alignments

- `chainB`, `chain_base`: the words of the environment's chain and of the reduction's table, for both closures;
- `bounds_ok`: the alignment of the table and of the frame's vectors.
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE

/-- The environment's chain, but the row closure's captures, and the table. -/
@[expose] public def chainB : List Write :=
  [⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 (-16)⟩, ⟨2, 0, 8, .var 31⟩, ⟨2, 8, 8, .lit 1⟩, ⟨2, 16, 8, .var 32⟩, ⟨3, 0, 8, .ptr 4 0⟩,
    ⟨4, 0, 8, .ptr 5 0⟩, ⟨4, 8, 8, .ptr 6 0⟩, ⟨5, 0, 8, .ptr 7 0⟩, ⟨6, 0, 8, .var 33⟩, ⟨6, 8, 8, .lit 1024⟩, ⟨6, 16, 8, .var 35⟩,
    ⟨8, 0, 8, .lit ProverAsm.Field.Lanes.tab0⟩, ⟨8, 8, 8, .lit ProverAsm.Field.Lanes.tab1⟩]

public section

variable [Kraken.Labels] {x : Cx}

/-- **The chain's words are in memory.** -/
theorem chain_base (h : Good x) {env : Env}
    (v31 : env.vars 31 = x.E.slots) (v32 : env.vars 32 = BitVec.ofNat 64 x.T) (v33 : env.vars 33 = x.E.rowsP) (v35 : env.vars 35 = BitVec.ofNat 64 x.n)
    (hb : ∀ r < 9, env.base r = [env.vars 17, x.E.env, x.E.view, x.E.run + 16#64, x.E.mrc, x.E.fcl, x.E.rowsV, x.src.cl, addrOf x.lc].getD r 0) :
    ∀ w ∈ chainB, ∀ i < 8, x.m0.dmem.get? (env.base w.r + BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (w.v.eval env) i) := by
  have hI := h.inv
  have z : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
  have p : ∀ {r : Nat} {a : BitVec 64}, env.base r = a → Sym.eval env (.ptr r 0) = a := fun {r a} e ↦ by
    show env.base r + BitVec.ofInt 64 0 = _
    rw [e]; exact BitVec.add_zero a
  -- word `j` of an array of words
  have ws : ∀ {r n j : Nat} {a : BitVec 64} {f : ℕ → BitVec 64} {s : Sym}, WordsAt x.m0.dmem a n f → env.base r = a → j < n → s.eval env = f j →
      ∀ i < 8, x.m0.dmem.get? (env.base r + BitVec.ofNat 64 (8 * j + i)) = some (Sym.byteOf (s.eval env) i) := fun hw hb hj hv ↦
    StepSums.word_bytes (hw _ hj) (by rw [hb]) (congrArg BitVec.toNat hv)
  have w1 : ∀ {r : Nat} {a b : BitVec 64} {s : Sym}, WordAt x.m0.dmem a 8 b.toNat → env.base r = a → s.eval env = b →
      ∀ i < 8, x.m0.dmem.get? (env.base r + BitVec.ofNat 64 (0 + i)) = some (Sym.byteOf (s.eval env) i) := fun hw hb hv ↦
    StepSums.word_bytes hw (by rw [hb]; exact z _) (congrArg BitVec.toNat hv)
  intro w hw
  simp only [chainB, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ws (j := 0) hI.env (hb 1 (by decide)) (by decide) (p (hb 2 (by decide)))
  · refine ws (j := 1) hI.env (hb 1 (by decide)) (by decide) ?_
    show env.base 3 + BitVec.ofInt 64 (-16) = x.E.run
    rw [hb 3 (by decide)]
    show x.E.run + 16#64 + BitVec.ofInt 64 (-16) = x.E.run
    rw [BitVec.add_assoc]
    exact BitVec.add_zero _
  · exact ws (j := 0) hI.view (hb 2 (by decide)) (by decide) v31
  · exact ws (j := 1) hI.view (hb 2 (by decide)) (by decide) rfl
  · exact ws (j := 2) hI.view (hb 2 (by decide)) (by decide) v32
  · exact w1 hI.run (hb 3 (by decide)) (p (hb 4 (by decide)))
  · exact ws (j := 0) hI.mrc (hb 4 (by decide)) (by decide) (p (hb 5 (by decide)))
  · exact ws (j := 1) hI.mrc (hb 4 (by decide)) (by decide) (p (hb 6 (by decide)))
  · exact w1 hI.fcl (hb 5 (by decide)) (p (hb 7 (by decide)))
  · exact ws (j := 0) hI.rowsV (hb 6 (by decide)) (by decide) v33
  · exact ws (j := 1) hI.rowsV (hb 6 (by decide)) (by decide) rfl
  · exact ws (j := 2) hI.rowsV (hb 6 (by decide)) (by decide) v35
  all_goals
    have hk := hI.const.1
    intro i hi
    have hb8 : env.base 8 = addrOf x.lc := hb 8 (by decide)
    show x.m0.dmem.get? (env.base 8 + _) = _
    rw [hb8]
  · have e : ∀ i < 8, UInt8.ofNat (constWord / 256 ^ i) = Sym.byteOf (BitVec.ofNat 64 ProverAsm.Field.Lanes.tab0) i := by decide +kernel
    rw [Nat.zero_add]
    exact (hk.byte (i := i) (by omega)).trans (congrArg some (e i hi))
  · have e : ∀ i < 8, UInt8.ofNat (constWord / 256 ^ (8 + i)) = Sym.byteOf (BitVec.ofNat 64 ProverAsm.Field.Lanes.tab1) i := by decide +kernel
    exact (hk.byte (i := 8 + i) (by omega)).trans (congrArg some (e i hi))

omit [Kraken.Labels] in
theorem and15_zero {a : BitVec 64} (h : a.toNat % 16 = 0) : (a &&& 15#64).toNat < 1 := by
  rw [BitVec.toNat_and, show (15#64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- **The alignment facts.** -/
theorem bounds_ok (h : Good x) {env : Env} {g : Nat → BitVec 64} (hf : Fixed x.m0 x.fsz g) (h0 : env.base 0 = g 17) (h8 : env.base 8 = addrOf x.lc)
    {l : List Nat} (hl : ∀ o ∈ l, o < x.fsz ∧ o % 16 = 8) (h16 : x.fsz % 16 = 0) : ∀ q ∈ alignFact 8 16 :: l.map (fun o : Nat ↦ alignFactAt 0 o 16), (q.1.eval env).toNat < q.2 := by
  have ev : ∀ (r : Nat) (o : Int), (Sym.bin .and .W64 (.ptr r o) (.lit (16 - 1))).eval env = (env.base r + BitVec.ofInt 64 o) &&& 15#64 := fun r o ↦ by
    show BinOp.apply .and .W64 _ _ = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  have hfb := h.fb hf
  have hal := h.al
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · show ((Sym.bin .and .W64 (.ptr 8 0) (.lit (16 - 1))).eval env).toNat < 1
    rw [ev, h8]
    refine and15_zero ?_
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact h.inv.const.2
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hq
    show ((Sym.bin .and .W64 (.ptr 0 (o : Nat)) (.lit (16 - 1))).eval env).toNat < 1
    rw [ev, h0, BitVec.ofInt_natCast]
    have ho' := hl o ho
    refine and15_zero ?_
    rw [(h.frameB hf (i := o) (by omega)).2]
    omega

end

end ProverX64V3Clmul.KeccakGkr.RowsSums
