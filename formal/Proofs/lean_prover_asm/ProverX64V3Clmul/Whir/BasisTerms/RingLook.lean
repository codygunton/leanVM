module

public import ProverX64V3Clmul.Whir.BasisTerms.RingFacts

/-!
# `Terms::lift`'s blocks: a row looked up in the byte tables

- `nshl`, `n32`: shifts, and the operations of `32` and `8` bits on a block's number of elements, `32` or `64`.
- `row_val`: the XOR of a table's entry for each of a row's `24` bytes is the ring's value. `idx_lt`: each index is in its table.
- `byte_load`, `byteOf_xor`: a byte of a load, and of a XOR.
-/

namespace ProverX64V3Clmul.Whir.BasisTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.ChunkWalk ProverX64V3Clmul.Whir.Kernels
open ProverAsm.Contract.Whir (lookupTables)
open ProverAsm.Model.Whir.StackOpen (RingWeight)
open ProverAsm.Statement.Whir (EsAt)

public section

theorem byteOf_xor (u v : BitVec 64) (i : Nat) : byteOf (u ^^^ v) i = byteOf u i ^^^ byteOf v i := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  simp only [byteOf, UInt8.toBitVec_xor, UInt8.toBitVec_ofNat', BitVec.getLsbD_xor, BitVec.getLsbD_ofNat, BitVec.toNat_xor, Nat.testBit_div_two_pow, Nat.testBit_xor]
  simp [ht]

variable [Kraken.Labels] {env : Env} {s t : Sym} {n x k : Nat}

omit [Kraken.Labels] in
/-- **A byte of a load** of a word. -/
theorem byte_load (env : Env) (r o : Nat) {i : Nat} (hi : i < 8) : byteOf (env.load r o 8) i = (env.mem0.get? (env.base r + BitVec.ofNat 64 (o + i))).getD 0 :=
  byteOf_load hi (Nat.le_refl 8)

theorem Nm.shl (h : Nm env s x) (hk : k < 64) (hlt : x * 2 ^ k < 2 ^ 64) : Nm env (Kernels.shl s k) (x * 2 ^ k) := ⟨shl_eval hk h.1, hlt⟩
theorem Nm.x3 (h : Nm env s x) (hlt : 3 * x < 2 ^ 64) : Nm env (Kernels.x3 s) (3 * x) := ⟨x3_eval h.1, hlt⟩

/-- **The small operations** on the number of a block's elements. -/
theorem n32 (h : s.eval env = BitVec.ofNat 64 n) (hn : n = 32 ∨ n = 64) :
    (Sym.bin .and .W32 s (.lit 7)).eval env = 0#64 ∧ (Sym.bin .and .W32 s (.lit 3)).eval env = 0#64 ∧ (Sym.un .trunc .W32 s).eval env = BitVec.ofNat 64 n ∧
      (Sym.bin .and .W32 (.un .trunc .W32 s) (.lit 120)).eval env = BitVec.ofNat 64 n ∧ (Sym.bin .and .W32 (.un .trunc .W32 s) (.lit 126)).eval env = BitVec.ofNat 64 n ∧
      (Sym.bin .shr .W32 (.un .trunc .W32 s) (.lit 2)).eval env = BitVec.ofNat 64 (n / 4) ∧ (Sym.bin .shr .W32 s (.lit 3)).eval env = BitVec.ofNat 64 (n / 8) ∧
      (Sym.un .trunc .W32 (Kernels.mul s 8)).eval env = BitVec.ofNat 64 (8 * n) ∧
      (Sym.bin .shl .W32 (Kernels.x3 (.bin .shr .W32 (.un .trunc .W32 s) (.lit 2))) (.lit 5)).eval env = BitVec.ofNat 64 (24 * n) := by
  simp only [Kernels.mul, Kernels.x3, add, Sym.eval, h]
  rcases hn with rfl | rfl <;> decide

theorem n32' (h : s.eval env = BitVec.ofNat 64 32) : (Sym.bin .and .W32 (.un .trunc .W32 s) (.lit 56)).eval env = BitVec.ofNat 64 32 := by
  simp only [Sym.eval, h]; decide

theorem ev8 (h : s.eval env = BitVec.ofNat 64 n) (hn : n = 32 ∨ n = 64) : (SBool.cmp .eq .W8 (.bin .and .W8 s (.lit 1)) (.lit 0)).eval env = true := by
  simp only [SBool.eval, Sym.eval, h]
  rcases hn with rfl | rfl <;> decide

theorem ev32_shr (h : s.eval env = BitVec.ofNat 64 n) (hn : n = 32 ∨ n = 64) :
    (SBool.cmp .eq .W32 (.bin .shr .W32 (.un .trunc .W32 s) (.lit 2)) (.lit 0)).eval env = false := by
  simp only [SBool.eval, Sym.eval, h]
  rcases hn with rfl | rfl <;> decide

theorem ev32_and (h : s.eval env = BitVec.ofNat 64 n) (hn : n = 32 ∨ n = 64) : (SBool.cmp .eq .W32 (.bin .and .W32 s (.lit 3)) (.lit 0)).eval env = true := by
  simp only [SBool.eval, Sym.eval, h]
  rcases hn with rfl | rfl <;> decide

/-- The smaller of a number and zero. -/
theorem ite_zero {c : Sym} (h : s.eval env = 0#64) : (Sym.ite (.not (.cmp .ult .W64 c s)) s c).eval env = 0#64 := by
  have e : (SBool.cmp .ult .W64 c s).eval env = false := by rw [ev_ult, h]; exact decide_eq_false (Nat.not_lt_zero _)
  show (if (!SBool.eval env (.cmp .ult .W64 c s)) = true then _ else _) = _
  rw [e]; exact h

/-! ## The look-up -/

theorem byteS_lt (r j : Nat) : ∃ b < 256, (byteS r j).eval env = BitVec.ofNat 64 b := by
  refine ⟨((byteS r j).eval env).toNat, ?_, (ofNat_toNat _).symm⟩
  show (UnOp.apply (.zext .W8) .W32 _).toNat < 256
  simp only [UnOp.apply, low, ext, Width.bits, BitVec.zeroExtend, BitVec.toNat_setWidth]
  omega

/-- **Each index is in its table.** -/
theorem idx_lt : ∀ q ∈ idxB 16, (q.1.eval env).toNat < q.2 := fun q hq ↦ by
  have H : ∀ r j, ((idxS r j).eval env).toNat < 766 := fun r j ↦ by
    obtain ⟨b, hb, e⟩ := byteS_lt (env := env) r j
    rw [idxS, x3_eval e, toNat_ofNat_of (by omega)]; omega
  rcases List.mem_append.mp hq with hq | hq <;> obtain ⟨j, -, rfl⟩ := List.mem_map.mp hq <;> exact H _ _

/-- A byte of a row, as the code loads it. -/
theorem byteS_eval {r j : Nat} {u : UInt8} (h : env.mem0.get? (env.base r + BitVec.ofNat 64 j) = some u) : (byteS r j).eval env = BitVec.ofNat 64 u.toNat := by
  have e : env.load r j 1 = BitVec.ofNat 64 u.toNat := by
    have e : (List.range 1).map (fun i ↦ (env.mem0.get? (env.base r + BitVec.ofNat 64 (j + i))).getD 0) = [u] := by
      rw [show List.range 1 = [0] from rfl, List.map_singleton, Nat.add_zero, h]; rfl
    rw [Env.load, ofBytes_natCast, BitVec.ofInt_natCast, e]
    congr 1
    simp [Nat.ofBytes]
  have hu := u.toNat_lt
  show UnOp.apply (.zext .W8) .W32 (env.load r j 1) = _
  rw [e]
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, low, ext, Width.bits, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem xo_sum {l : Nat} (f : Nat → Sym) (y : Nat → E) : ∀ (n : Nat) (z : Sym) (z' : E), (∀ j < n, (f j).eval env = limb (y j) l) → z.eval env = limb z' l →
    (((List.range n).map f).foldr xo z).eval env = limb ((∑ j ∈ Finset.range n, y j) + z') l
  | 0, z, z', _, hz => by simpa using hz
  | n + 1, z, z', hf, hz => by
    rw [List.range_succ, List.map_append, List.foldr_append, Finset.sum_range_succ, add_assoc]
    refine xo_sum f y n _ _ (fun j hj ↦ hf j (by omega)) ?_
    show BinOp.apply .xor .W64 ((f n).eval env) (z.eval env) = _
    rw [xor64, hf n (Nat.lt_succ_self n), hz, limb_add]

theorem entry_load {r q j b l : Nat} {w : Array E} (h : EsAt env.mem0 (env.base r) (lookupTables w)) (hj : j < w.size / 8) (hb : b < 256)
    (hq : (byteS q j).eval env = BitVec.ofNat 64 b) (hl : l < 3) : (Sym.loadx r (6216 * j + 8 * l) (mul (idxS q j) 8) 8).eval env = limb (tabE w j b) l := by
  show env.load r (6216 * j + 8 * l + ((mul (idxS q j) 8).eval env).toNat) 8 = _
  rw [idxS, mul_eval (x3_eval hq), toNat_ofNat_of (by omega), ← lookup_get w hj hb]
  refine load_word rfl ?_
  rw [show 6216 * j + 8 * l + 3 * b * 8 = 24 * (259 * j + b) + 8 * l by omega]
  exact es_word h (by rw [lookup_len]; omega) hl

/-- **A row's value**: the XOR of an entry for each byte is the ring's weight of the row. -/
theorem row_val {w : Array E} (hw : w.size = 192) (h0 : EsAt env.mem0 (env.base 13) (lookupTables (w.extract 0 128)))
    (h1 : EsAt env.mem0 (env.base 14) (lookupTables (w.extract 128 192))) {y : E} (hb : ∀ j < 16, (byteS 16 j).eval env = BitVec.ofNat 64 (byteE y j))
    (hb' : ∀ j < 8, (byteS 17 j).eval env = BitVec.ofNat 64 (byteE y (16 + j))) {l : Nat} (hl : l < 3) :
    (rowS l).eval env = limb ((⟨w, []⟩ : RingWeight).apply y) l := by
  have s0 : (w.extract 0 128).size / 8 = 16 := by simp [hw]
  have s1 : (w.extract 128 192).size / 8 = 8 := by simp [hw]
  have H : ∀ j < 8, (Sym.loadx 14 (6216 * j + 8 * l) (mul (idxS 17 j) 8) 8).eval env = limb (tabE w (16 + j) (byteE y (16 + j))) l := fun j hj ↦ by
    rw [entry_load h1 (by omega) (byteE_lt _ _) (hb' j hj) hl, tab_hi w hw hj]
  rw [apply_bytes, show 24 = 16 + 8 from rfl, Finset.sum_range_add, Finset.sum_range_succ _ 7]
  refine xo_sum (fun j ↦ Sym.loadx 13 (6216 * j + 8 * l) (mul (idxS 16 j) 8) 8) (fun j ↦ tabE w j (byteE y j)) 16 _ _ (fun j hj ↦ ?_)
    (xo_sum (fun j ↦ Sym.loadx 14 (6216 * j + 8 * l) (mul (idxS 17 j) 8) 8) (fun j ↦ tabE w (16 + j) (byteE y (16 + j))) 7 _ _ (fun j hj ↦ H j (by omega)) (H 7 (by decide)))
  rw [entry_load h0 (by omega) (byteE_lt _ _) (hb j hj) hl, tab_lo w hw hj]

end

end ProverX64V3Clmul.Whir.BasisTerms
