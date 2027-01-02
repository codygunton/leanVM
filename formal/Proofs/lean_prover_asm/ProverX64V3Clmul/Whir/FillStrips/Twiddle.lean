module

public import ProverX64V3Clmul.Whir.FillStrips.Held
public import ProverAsm.Commit.X64.TwiddleSpec
public import ProverAsm.Contract.Commit.Equiv

/-!
# The sparse transform's first pass: a block's twiddle, from the tables in memory

- `twd`: the twiddle of block `N` of step `s`, as a word. `tabWord`, `evWord`: a word of the byte tables, and of the rows' evaluations, with the bytes that hold them.
- `twS_eval`: **three words of the tables sum to it**, for a block below `2^24`. `row_eval`: **the words of the step's row** at the bits of the block's number do, for any.
-/

namespace ProverX64V3Clmul.Whir.FillStrips

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (toNat_ofNat_of toNat_off xor64)
open ProverX64V3Clmul.Whir.RunReplica (reg_sub)
open ProverAsm.Model.Ntt (AdditiveNtt)
open ProverAsm.Statement.Commit (nttEvals nttTables nttTable twiddleOf tableBytes)
open ProverAsm.Commit.X64 (evalStart evalStart_eq evalStart_mono evalStart_succ nttEvals_getD nttTables_getD length_flatMap_evalRow twiddleOf_bytes twiddleOf_evals)
open ProverAsm.Field.Lanes (k_add)

@[expose] public section

/-- **The twiddle of block `N` of step `s`.** -/
def twd (D : FillData) (s N : Nat) : BitVec 64 := ((AdditiveNtt.standard D.dim).twiddle (D.dim - 1 - s) N).lane.toBitVec

end

public section

variable {A : FillAt} {D : FillData} {c : Claim} {m : MachineData} {S s N : Nat}

theorem evals_len (D : Nat) : (nttEvals D).length = evalStart D D := length_flatMap_evalRow D D

section
variable [Kraken.Labels]

/-- **A word of the byte tables.** -/
theorem tabWord (h : Clm A D c m S) (hs : s < D.dim) {j : Nat} (hj : j < 768) {d : DataMem} (hd : ∀ q, Fixs A D q → d.get? q = m.dmem.get? q) :
    Reg (Fixs A D) (A.tb + BitVec.ofNat 64 (6144 * s + 8 * j)) 8 ∧
      WordAt d (A.tb + BitVec.ofNat 64 (6144 * s + 8 * j)) 8 ((nttTable D.dim s).getD j 0).lane.toBitVec.toNat := by
  have hk := h.inv.src.ntt.2.2
  have hl := ProverAsm.Contract.Commit.length_nttTables D.dim
  have hN := hk.1
  rw [hl] at hN
  have hr : Reg (Fixs A D) (A.tb + BitVec.ofNat 64 (6144 * s + 8 * j)) 8 := reg_sub hN (by omega) (by decide) fun q hq ↦
    .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by
      have e : tableBytes * D.dim = 8 * (768 * D.dim) := by show 6144 * D.dim = _; omega
      rw [e]; exact hq)))))))))
  refine ⟨hr, ?_⟩
  have := ChunkWalk.ks_word hk (i := 768 * s + j) (by rw [hl]; omega)
  rw [nttTables_getD _ _ _ hs hj, show 8 * (768 * s + j) = 6144 * s + 8 * j by omega] at this
  exact this.of_agree fun o ho ↦ hd _ (hr.2.2 o ho)

/-- **A word of the rows' evaluations**: entry `j` of row `s` past its first. -/
theorem evWord (h : Clm A D c m S) (hs : s < D.dim) {j : Nat} (hj : j < D.dim - 1 - s) {d : DataMem} (hd : ∀ q, Fixs A D q → d.get? q = m.dmem.get? q) :
    Reg (Fixs A D) (A.ev + BitVec.ofNat 64 (8 * (evalStart D.dim s + 1) + 8 * j)) 8 ∧
      WordAt d (A.ev + BitVec.ofNat 64 (8 * (evalStart D.dim s + 1) + 8 * j)) 8 ((nttEvals D.dim).getD (evalStart D.dim s + 1 + j) 0).lane.toBitVec.toNat := by
  have hk := h.inv.src.ntt.1.2
  have hl := evals_len D.dim
  have hN := hk.1
  have h1 := evalStart_mono D.dim (s + 1) D.dim hs
  rw [evalStart_succ] at h1
  have hr : Reg (Fixs A D) (A.ev + BitVec.ofNat 64 (8 * (evalStart D.dim s + 1) + 8 * j)) 8 := reg_sub hN (by omega) (by decide) fun q hq ↦
    .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))
  refine ⟨hr, ?_⟩
  have := ChunkWalk.ks_word hk (i := evalStart D.dim s + 1 + j) (by omega)
  rw [show 8 * (evalStart D.dim s + 1 + j) = 8 * (evalStart D.dim s + 1) + 8 * j by omega] at this
  exact this.of_agree fun o ho ↦ hd _ (hr.2.2 o ho)

/-- **The row's words past its first** are one range. -/
theorem evReg (h : Clm A D c m S) (hs : s < D.dim) (h0 : 0 < D.dim - 1 - s) : Reg (Fixs A D) (A.ev + BitVec.ofNat 64 (8 * (evalStart D.dim s + 1))) (8 * (D.dim - 1 - s)) := by
  have hk := h.inv.src.ntt.1.2
  have hl := evals_len D.dim
  have h1 := evalStart_mono D.dim (s + 1) D.dim hs
  rw [evalStart_succ] at h1
  exact reg_sub hk.1 (by omega) (by omega) fun q hq ↦ .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))

theorem dim63 (h : Clm A D c m S) : D.dim ≤ 63 := by have := h.inv.fit.dim; omega

/-- **Three words of the tables.** -/
theorem twS_eval (h : Clm A D c m S) (hs : s < D.dim) (hN : N < 2 ^ (D.dim - 1 - s)) (h24 : N < 2 ^ 24) {env : Env}
    (l0 : (Sym.load 22 0 8).eval env = ((nttTable D.dim s).getD (N % 256) 0).lane.toBitVec) (l1 : (Sym.load 23 0 8).eval env = ((nttTable D.dim s).getD (256 + N / 256 % 256) 0).lane.toBitVec)
    (l2 : (Sym.load 24 0 8).eval env = ((nttTable D.dim s).getD (512 + N / 65536) 0).lane.toBitVec) : twS.eval env = twd D s N := by
  have hd := dim63 h
  have e := twiddleOf_bytes D.dim (D.dim - 1 - s) N hd (by omega) hN h24
  rw [show D.dim - (D.dim - 1 - s) - 1 = s by omega, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, show N / 2 ^ 16 % 256 = N / 65536 by omega] at e
  unfold twd
  rw [← ProverAsm.Contract.Commit.Equiv.twiddleOf_eq _ _ _ hd (by omega) hN, e, k_add, k_add]
  show BinOp.apply .xor .W64 (BinOp.apply .xor .W64 _ _) _ = _
  rw [xor64, xor64, l0, l1, l2, BitVec.xor_comm (((nttTable D.dim s).getD (256 + N / 256 % 256) 0).lane.toBitVec)]

omit [Kraken.Labels] in
theorem zero_lane : (0 : K).lane.toBitVec = 0 := rfl

/-- **The words of the step's row** at the bits of `N`. -/
theorem row_eval (h : Clm A D c m S) (hs : s < D.dim) (hN : N < 2 ^ (D.dim - 1 - s)) {env : Env}
    (hl : ∀ j < D.dim - 1 - s, env.load 22 (8 * j) 8 = ((nttEvals D.dim).getD (evalStart D.dim s + 1 + j) 0).lane.toBitVec) :
    sumW env 22 (BitVec.ofNat 64 N) (List.range (D.dim - 1 - s)) = twd D s N := by
  have hd := dim63 h
  have e := twiddleOf_evals D.dim (D.dim - 1 - s) N hd (by omega) hN
  rw [show D.dim - (D.dim - 1 - s) - 1 = s by omega] at e
  unfold twd
  rw [← ProverAsm.Contract.Commit.Equiv.twiddleOf_eq _ _ _ hd (by omega) hN, ← e]
  suffices ∀ n ≤ D.dim - 1 - s, sumW env 22 (BitVec.ofNat 64 N) (List.range n) =
      ((List.range n).foldl (fun acc j ↦ if N.testBit j then acc + (nttEvals D.dim).getD (evalStart D.dim s + 1 + j) 0 else acc) (0 : K)).lane.toBitVec from this _ (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    rw [List.range_succ, sumW_append, ih (by omega), List.foldl_append, List.foldl_cons, List.foldl_nil]
    show _ ^^^ (bitW env 22 (BitVec.ofNat 64 N) n ^^^ 0) = _
    have hb : (BitVec.ofNat 64 N).getLsbD n = N.testBit n := by rw [BitVec.getLsbD_ofNat]; simp; omega
    rw [show bitW env 22 (BitVec.ofNat 64 N) n ^^^ 0 = bitW env 22 (BitVec.ofNat 64 N) n from BitVec.xor_zero, bitW, hb, hl n (by omega)]
    split
    · rw [k_add]
    · exact BitVec.xor_zero

end

end

end ProverX64V3Clmul.Whir.FillStrips
