module

public import Elf.X64.Sym.Lemmas
public import Mathlib.Data.List.GetD
public import ProverAsm.Field.F192Lanes
public import ProverAsm.Runtime.LibcWitness.Heap
public import Bridge.ProverAsm.Statement.Whir.Layout
public import ProverAsm.Model.Whir.Induce.Dense

/-!
# Field elements in symbolic words

- `limb`, `byte_toBytes`: an element's limbs and its bytes in memory; `es_load`, `ks_load`: a walk's loads of an element's limbs and of a word.
- `zS`, `redV`, `redG`: a coefficient's reduction as the vector code and the scalar code compute it; `redV_eval`, `redG_eval`: it is `red`.
- `mulK_limb`: the limbs of an element times a word.
-/

namespace ProverX64V3Clmul.Whir.ChunkWalk

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Statement.Whir (EsAt)
open ProverAsm.Statement.Commit (KsAt)
open ProverAsm.Field.Lanes (lw0 lw1 lw2 red pl ph rp k_mul spill red_asm tabV tabV4 shuf_spill shuf_spill4)

@[expose] public section

/-- Limb `l` of an element, as a word. -/
def limb (x : E) (l : Nat) : BitVec 64 := if l = 0 then lw0 x else if l = 1 then lw1 x else lw2 x

/-- `2 h + h`, the first step of a reduction. -/
def zS (h : Sym) : Sym := .bin .xor .W64 (.bin .add .W64 h h) h

def shr60 (x : Sym) : Sym := .bin .shr .W64 x (.lit 60)

/-- The top nibble of `h` in both dwords of a lane (`vpshufd $238`), as the executor computes it. -/
def nibS (h : Sym) : Sym := .bin .or .W64 (.un .trunc .W32 (shr60 h)) (.bin .shl .W64 (.bin .shr .W64 (shr60 h) (.lit 32)) (.lit 32))

/-- **Lane `j` of a vector's reduction**: low words `lo`, high words `hs`, `sh` the table's lookup. -/
def redV (sh lo h : Sym) : Sym := .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 lo sh) (.bin .shl .W64 (zS h) (.lit 3))) (zS h)

/-- **The scalar reduction** of a third coefficient. -/
def redG (sh lo h : Sym) : Sym := .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 lo sh) (.bin .mul .W64 (zS h) (.lit 8))) (zS h)

/-- The lookup by the nibbles of `hs`, in a 128-bit register. -/
def sh2 (hs : List Sym) (j : Nat) : Sym := shufLaneSym tabV (hs.map shr60) j

/-- The lookup by the nibble of a third coefficient. -/
def shN (h : Sym) : Sym := shufLaneSym tabV [nibS h, nibS h] 0

end

public section

/-! ## Words -/

section words
variable {d : DataMem} {a : BitVec 64}

theorem wordBytes_get (w : UInt64) {i : Nat} (hi : i < 8) : (LeanVM.Protocol.KeccakHash.wordBytes w).getD i 0 = byteOf w.toBitVec i := by
  simp only [LeanVM.Protocol.KeccakHash.wordBytes, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
    Option.getD_some]
  apply UInt8.toNat_inj.mp
  have h8 : (8 * i).toUInt64.toNat = 8 * i := by
    show (8 * i) % 2 ^ 64 = _
    omega
  simp only [byteOf, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, h8, Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat',
    UInt64.toNat_toBitVec]
  rw [Nat.mod_eq_of_lt (show 8 * i < 64 by omega)]

theorem length_wordBytes (w : UInt64) : (LeanVM.Protocol.KeccakHash.wordBytes w).length = 8 := by
  simp [LeanVM.Protocol.KeccakHash.wordBytes]

/-- A byte of `K`'s. -/
theorem kBytes_get (y : K) {i : Nat} (hi : i < 8) : y.toBytes.getD i 0 = byteOf y.lane.toBitVec i := wordBytes_get _ hi

theorem length_kBytes (y : K) : y.toBytes.length = 8 := length_wordBytes _

theorem length_eBytes (x : E) : x.toBytes.length = 24 := by
  simp only [E.toBytes, List.length_append, length_kBytes]

/-- **A byte of an element** is one of a limb's. -/
theorem byte_toBytes (x : E) {i : Nat} (hi : i < 24) : x.toBytes.getD i 0 = byteOf (limb x (i / 8)) (i % 8) := by
  have e : x.toBytes = x.c0.toBytes ++ (x.c1.toBytes ++ x.c2.toBytes) := by simp only [E.toBytes, List.append_assoc]; rfl
  have h0 := length_kBytes x.c0
  have h1 := length_kBytes x.c1
  rw [e]
  rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ 16 ≤ i) with h | h | h
  · rw [List.getD_append _ _ _ _ (by omega), kBytes_get _ h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; rfl
  · rw [List.getD_append_right _ _ _ _ (by omega), h0, List.getD_append _ _ _ _ (by omega), kBytes_get _ (by omega), show i / 8 = 1 by omega,
      show i - 8 = i % 8 by omega]
    rfl
  · rw [List.getD_append_right _ _ _ _ (by omega), h0, List.getD_append_right _ _ _ _ (by omega), h1, kBytes_get _ (by omega),
      show i / 8 = 2 by omega, show i - 8 - 8 = i % 8 by omega]
    rfl

/-- Eight bytes are a word. -/
theorem wordAt_of_bytes {v : BitVec 64} (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf v i)) : WordAt d a 8 v.toNat :=
  LibcWitness.wordAt_of_byteOf fun i hi ↦ by
    have hi : i < 8 := by simpa using hi
    rw [h i hi]; simp

/-- **A byte of a word**, as a cut's known words have it. -/
theorem byte_of_word {n : Nat} {v : BitVec 64} (h : WordAt d a 8 n) (hv : v.toNat = n) {i : Nat} (hi : i < 8) :
    d.get? (a + BitVec.ofNat 64 i) = some (byteOf v i) := by
  rw [h.byte hi, byteOf, hv, Nat.pow_mul]

theorem flat_get (f : Nat → List UInt8) (k : Nat) (hf : ∀ i, (f i).length = k) (n : Nat) : ∀ (i : Nat), i < n → ∀ o < k,
    ((List.range n).flatMap f).getD (k * i + o) 0 = (f i).getD o 0 := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi o ho
    have hl : ((List.range n).flatMap f).length = k * n := by
      simp [List.length_flatMap, hf, Nat.mul_comm]
    rw [List.range_succ, List.flatMap_append]
    by_cases h : i < n
    · have : k * i + k ≤ k * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
      rw [List.getD_append _ _ _ _ (by omega)]; exact ih i h o ho
    · obtain rfl : i = n := by omega
      rw [List.getD_append_right _ _ _ _ (by omega), hl, Nat.add_sub_cancel_left]
      simp

theorem flatMap_eq_range {α : Type} (xs : List α) (dflt : α) (f : α → List UInt8) :
    xs.flatMap f = (List.range xs.length).flatMap fun i ↦ f (xs.getD i dflt) := by
  have h : xs = (List.range xs.length).map fun i ↦ xs.getD i dflt := by
    apply List.ext_getElem <;> simp
    intro i h; rw [List.getElem?_eq_getElem h]; rfl
  conv => lhs; rw [h]
  rw [List.flatMap_map]

/-- A byte of an array of elements. -/
theorem es_byte {xs : List E} (h : EsAt d a xs) {i o : Nat} (hi : i < xs.length) (ho : o < 24) :
    d.get? (a + BitVec.ofNat 64 (24 * i + o)) = some (byteOf (limb (xs.getD i 0) (o / 8)) (o % 8)) := by
  have hl : (xs.flatMap E.toBytes).length = 24 * xs.length := by simp [List.length_flatMap, length_eBytes, Nat.mul_comm]
  have hlt : 24 * i + o < (xs.flatMap E.toBytes).length := by
    have : 24 * i + 24 ≤ 24 * xs.length := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
    omega
  rw [h.2 _ hlt, ← List.getD_eq_getElem (d := 0)]
  rw [flatMap_eq_range xs 0, flat_get _ 24 (fun _ ↦ length_eBytes _) _ i hi o ho, byte_toBytes _ ho]

/-- **A limb of an array's element.** -/
theorem es_word {xs : List E} (h : EsAt d a xs) {i l : Nat} (hi : i < xs.length) (hl : l < 3) :
    WordAt d (a + BitVec.ofNat 64 (24 * i + 8 * l)) 8 (limb (xs.getD i 0) l).toNat := wordAt_of_bytes fun j hj ↦ by
  rw [add_ofNat_add, Nat.add_assoc, es_byte h hi (by omega), show (8 * l + j) / 8 = l by omega, show (8 * l + j) % 8 = j by omega]

/-- **A word of an array of `K`.** -/
theorem ks_word {xs : List K} (h : KsAt d a xs) {i : Nat} (hi : i < xs.length) :
    WordAt d (a + BitVec.ofNat 64 (8 * i)) 8 (xs.getD i 0).lane.toBitVec.toNat := wordAt_of_bytes fun j hj ↦ by
  have hl : (xs.flatMap K.toBytes).length = 8 * xs.length := by simp [List.length_flatMap, length_kBytes, Nat.mul_comm]
  have hlt : 8 * i + j < (xs.flatMap K.toBytes).length := by omega
  rw [add_ofNat_add, h.2 _ hlt, ← List.getD_eq_getElem (d := 0)]
  rw [flatMap_eq_range xs 0, flat_get _ 8 (fun _ ↦ length_kBytes _) _ i hi j hj, kBytes_get _ hj]

/-- **A walk's load of a word.** -/
theorem load_word [Kraken.Labels] {env : Env} {r off : Nat} {b v : BitVec 64} (hb : env.base r + BitVec.ofNat 64 off = b) (h : WordAt env.mem0 b 8 v.toNat) :
    env.load r off 8 = v := by
  rw [LibcWitness.load_of_wordAt (v := v.toNat) (hb ▸ h), BitVec.ofNat_toNat, BitVec.setWidth_eq]

end words

/-! ## Operations on words -/

theorem add64 (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by simp [BinOp.apply, low, ext]
theorem sub64 (x y : BitVec 64) : BinOp.apply .sub .W64 x y = x - y := by simp [BinOp.apply, low, ext]
theorem mul64 (x y : BitVec 64) : BinOp.apply .mul .W64 x y = x * y := by simp [BinOp.apply, low, ext]
theorem and64 (x y : BitVec 64) : BinOp.apply .and .W64 x y = x &&& y := by simp [BinOp.apply, low, ext]
theorem or64 (x y : BitVec 64) : BinOp.apply .or .W64 x y = x ||| y := by simp [BinOp.apply, low, ext]
theorem xor64 (x y : BitVec 64) : BinOp.apply .xor .W64 x y = x ^^^ y := by simp [BinOp.apply, low, ext]
theorem clmul64 (x y : BitVec 64) : BinOp.apply .clmul .W64 x y = pl x y := by simp [BinOp.apply, ext, pl]
theorem clmulhi64 (x y : BitVec 64) : BinOp.apply .clmulhi .W64 x y = ph x y := by simp [BinOp.apply, ext, ph]
theorem shr64 (x : BitVec 64) {n : Nat} (hn : n < 64) : BinOp.apply .shr .W64 x (BitVec.ofNat 64 n) = x >>> n := by
  simp [BinOp.apply, low, ext, shiftCount_lit .W64 n hn]
theorem shl64 (x : BitVec 64) {n : Nat} (hn : n < 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 n) = x <<< n := by
  simp [BinOp.apply, low, ext, shiftCount_lit .W64 n hn]
theorem mul8 (x : BitVec 64) : BinOp.apply .mul .W64 x (BitVec.ofNat 64 8) = x <<< 3 := by
  rw [mul64, BitVec.shiftLeft_eq_mul_twoPow]; rfl

section eval
variable [Kraken.Labels] {env : Env}

theorem ev_eq (a b : Sym) : (SBool.cmp .eq .W64 a b).eval env = decide (a.eval env = b.eval env) := by
  simp only [SBool.eval, CmpOp.apply, low_W64]
  exact beq_eq_decide _ _

theorem ev_ult (a b : Sym) : (SBool.cmp .ult .W64 a b).eval env = decide ((a.eval env).toNat < (b.eval env).toNat) := by
  simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult]

/-! ## The reduction -/

omit [Kraken.Labels] in
theorem nib_lt (x : BitVec 64) : (x >>> 60).toNat < 16 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  omega

theorem shr60_eval (x : Sym) : (shr60 x).eval env = x.eval env >>> 60 := shr64 _ (by decide)

theorem nib_eval {x : Sym} : (nibS x).eval env = x.eval env >>> 60 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [nibS, shr60, Sym.eval, UnOp.apply, BinOp.apply, low, ext, shiftCount_lit .W64 _ (show 60 < 64 by decide),
    shiftCount_lit .W64 _ (show 32 < 64 by decide), Width.bits, BitVec.setWidth_eq, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  by_cases h : i < 32
  · simp [h, hi]
  · simp [h, hi]
    congr 1
    omega

/-- **The table's lookup** by a mask of two lanes below `16`. -/
theorem shuf_at {lm : List Sym} (h : ∀ j < 2, ((vlaneAt lm j).eval env).toNat < 16) {j : Nat} (hj : j < 2) :
    (shufLaneSym tabV lm j).eval env = spill ((vlaneAt lm j).eval env) := by
  let M : BitVec 128 := BitVec.ofLanes .W128 .W64 (fun i ↦ (vlaneAt lm i.val).eval env) (by decide)
  have hl : ∀ k < 2, lane64 M k = (vlaneAt lm k).eval env := fun k hk ↦
    lane64_ofLanes .W128 _ (by decide) (j := k) (by simp only [AvxWidth.bits]; omega)
  exact shuf_spill (m := M) (fun k hk ↦ hl k (by omega)) hj (hl j hj) (h j hj)

/-- The same in a 256-bit register. -/
theorem shuf_at4 {lm : List Sym} (h : ∀ j < 4, ((vlaneAt lm j).eval env).toNat < 16) {j : Nat} (hj : j < 4) :
    (shufLaneSym tabV4 lm j).eval env = spill ((vlaneAt lm j).eval env) := by
  let M : BitVec 256 := BitVec.ofLanes .W256 .W64 (fun i ↦ (vlaneAt lm i.val).eval env) (by decide)
  have hl : ∀ k < 4, lane64 M k = (vlaneAt lm k).eval env := fun k hk ↦
    lane64_ofLanes .W256 _ (by decide) (j := k) (by simp only [AvxWidth.bits]; omega)
  exact shuf_spill4 (m := M) (fun k hk ↦ hl k (by omega)) hj (hl j hj) (h j hj)

theorem sh2_eval {h0 h1 : Sym} {j : Nat} (hj : j < 2) : (sh2 [h0, h1] j).eval env = spill (([h0, h1].getD j (.lit 0)).eval env >>> 60) := by
  have e : ∀ j < 2, (vlaneAt ([h0, h1].map shr60) j).eval env = ([h0, h1].getD j (.lit 0)).eval env >>> 60 := fun j hj ↦ by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> exact shr60_eval _
  rw [sh2, shuf_at (fun j hj ↦ by rw [e j hj]; exact nib_lt _) hj, e j hj]

theorem shN_eval (h : Sym) : (shN h).eval env = spill (h.eval env >>> 60) := by
  have e : ∀ j < 2, (vlaneAt [nibS h, nibS h] j).eval env = h.eval env >>> 60 := fun j hj ↦ by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> exact nib_eval
  rw [shN, shuf_at (fun j hj ↦ by rw [e j hj]; exact nib_lt _) (by decide), e 0 (by decide)]

/-- **The vector code's reduction.** -/
theorem redV_eval {sh lo h : Sym} (hs : sh.eval env = spill (h.eval env >>> 60)) : (redV sh lo h).eval env = red (lo.eval env) (h.eval env) := by
  simp only [redV, zS, Sym.eval, xor64, add64, shl64 _ (show 3 < 64 by decide), hs]
  rw [red_asm]
  ac_rfl

/-- **The scalar code's reduction.** -/
theorem redG_eval {sh lo h : Sym} (hs : sh.eval env = spill (h.eval env >>> 60)) : (redG sh lo h).eval env = red (lo.eval env) (h.eval env) := by
  simp only [redG, zS, Sym.eval, xor64, add64, mul8, hs]
  rw [red_asm]
  ac_rfl

end eval

/-! ## Products -/

/-- **The limbs of an element times a word.** -/
theorem mulK_limb (x : E) (y : K) {l : Nat} (hl : l < 3) : limb (x * ofK y) l = rp (limb x l) y.lane.toBitVec := by
  have h : x * ofK y = ⟨x.c0 * y + (x.c1 * 0 + x.c2 * 0), x.c0 * 0 + x.c1 * y + (x.c1 * 0 + x.c2 * 0) + x.c2 * 0,
      x.c0 * 0 + x.c1 * 0 + x.c2 * y + x.c2 * 0⟩ := rfl
  have h' : x * ofK y = ⟨x.c0 * y, x.c1 * y, x.c2 * y⟩ := by
    rw [h]; simp only [mul_zero, add_zero, zero_add]
  rw [h']
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;> exact k_mul _ _

theorem limb_zero (l : Nat) : limb 0 l = 0 := by
  unfold limb
  split
  · rfl
  · split <;> rfl

theorem limb_add (x y : E) (l : Nat) : limb (x + y) l = limb x l ^^^ limb y l := by
  unfold limb
  split
  · exact ProverAsm.Field.Lanes.k_add _ _
  · split <;> exact ProverAsm.Field.Lanes.k_add _ _

/-- **Elements with the same limbs are equal.** -/
theorem limb_ext {x y : E} (h : ∀ l < 3, limb x l = limb y l) : x = y := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  obtain ⟨⟨a0⟩, ⟨a1⟩, ⟨a2⟩⟩ := x
  obtain ⟨⟨b0⟩, ⟨b1⟩, ⟨b2⟩⟩ := y
  have h0 : a0.toBitVec = b0.toBitVec := h0
  have h1 : a1.toBitVec = b1.toBitVec := h1
  have h2 : a2.toBitVec = b2.toBitVec := h2
  rw [UInt64.eq_of_toBitVec_eq h0, UInt64.eq_of_toBitVec_eq h1, UInt64.eq_of_toBitVec_eq h2]

end

end ProverX64V3Clmul.Whir.ChunkWalk
