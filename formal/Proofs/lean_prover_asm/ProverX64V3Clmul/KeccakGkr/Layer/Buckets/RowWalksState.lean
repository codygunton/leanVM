module

public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.PayWalksState
public meta import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.PayWalksState

/-!
# The rows, run by the symbolic executor (x86-64): what its walks start from

The definitions and facts of `RowWalks` that do not mention its walks, so that the modules after it need
not wait for them.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Buckets

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.ProverPartClosure1
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd

@[expose] public section

/-- At `493`: the frame; the slot, the closure's words and the groups, which are only read. -/
def headT : Tp where
  f0 := 704
  sz := [72, 24, 48]
  ro := [1, 2, 3]
  aliases := [(.load 0 16 8, 1, 0), (.load 0 8 8, 2, 0), (.load 2 8 8, 3, 0)]

/-- At `530`: the frame. -/
def digT : Tp where
  f0 := 1280 + 3072

/-- At `597`, RCX at the high nibble's bounds, RDX the low nibble: two bounds of a bucket. -/
def bktT : Tp where
  f0 := 32
  sz := [4]
  ro := [1]
  aliases := [(adS (.reg .rcx) (.bin .mul .W64 (.reg .rdx) (.lit 2)), 1, 0)]
  vr := [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5]

/-- A 16-bit word, zero-extended. -/
def z16 (s : Sym) : Sym := .un (.zext .W16) .W32 s

/-- At `616`: a position in the order, and its payload. -/
def addT : Tp where
  f0 := 32
  sz := [2, 192]
  ro := [1]
  aliases := [(adS (.reg .rbx) (.reg .rdi), 1, 0),
    (adS (.reg .r13) (.bin .shl .W32 (adS (z16 (.load 1 0 2)) (.bin .mul .W64 (z16 (.load 1 0 2)) (.lit 2))) (.lit 6)), 2, 0)]
  vr := [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11]

/-- At `574`, R8 the low nibble's offset: its sum. -/
def sumT : Tp where
  f0 := 32
  sz := [192]
  aliases := [(adS (.ptr 0 0) (.reg .r8), 1, -1280)]
  vr := [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11]

/-- At `548`, RAX the high nibble: its sum. -/
def hiT : Tp where
  f0 := 32
  sz := [192]
  aliases := [(adS (.ptr 0 0) (.bin .shl .W64 (adS (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit 6)), 1, -7648)]
  vr := [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5]

/-- At `630`: the frame, and the digit's eight rows. -/
def foldT : Tp where
  f0 := frB
  sz := [1536]
  aliases := [(.load 0 448 8, 1, 0)]

/-- `nibbleRowsW`'s fold, for any sum `x` and zero `z`. -/
def nibG {α : Type} (x : α → α → α) (z : α) (sums : ℕ → α) : ℕ → α :=
  ([3, 2, 1, 0].foldl (fun (st : (ℕ → α) × (ℕ → α)) i ↦
      let acc := (List.range (2 ^ i)).foldl (fun acc y ↦ x acc (st.1 (2 ^ i + y))) z
      (fun y ↦ if y < 2 ^ i then x (st.1 y) (st.1 (2 ^ i + y)) else st.1 y, Function.update st.2 i acc)) (sums, fun _ ↦ z)).2

/-- Word `w` of row `i < 4` of the nibble array at the frame's offset `o`. -/
def nibS (o w i : ℕ) : Sym := nibG (.bin .xor .W64) (.lit 0) (fun l ↦ .load 0 (o + 192 * l + 8 * w) 8) i

end

set_option Elab.async false

public section

/-- The registers of the high nibble's sum, word `w` in lane `w % 4` of register `w / 4`, and those of a bucket's. -/
@[expose] def vA : List RegMm := [.mm5, .mm4, .mm3, .mm2, .mm1, .mm0]
@[expose] def vB : List RegMm := [.mm11, .mm10, .mm9, .mm8, .mm7, .mm6]

/-- Word `w` of the sum in the registers `l`. -/
@[expose] def vW (S : SState) (l : List RegMm) (w : Nat) : Sym := vlaneAt ((S.vreg (l.getD (w / 4) .mm0)).getD []) (w % 4)

/-- The registers `l` are known. -/
@[expose] def vKn (S : SState) (l : List RegMm) : Bool := l.all fun r ↦ (S.vreg r).isSome

/-- The registers that a walk keeps, but those of `l`. -/
@[expose] def keepBut (S : SState) (l : List Reg64) : Bool := S.reg .rsp == some (.ptr 0 0) && allRegs.all fun r ↦ r == .rsp || l.contains r || S.reg r == some (.reg r)

/-- Word `w` of the registers `l` at a walk's start. -/
@[expose] def vS (l : List RegMm) (w : Nat) : Sym := .vreg (l.getD (w / 4) .mm0) (w % 4)

@[expose] def xS (a b : Sym) : Sym := .bin .xor .W64 a b

/-- The minimum that `cmovb` picks. -/
@[expose] def minS (a b : Sym) : Sym := .ite (.cmp .ult .W64 a b) a b

/-- The ranges of the frame that the folds write. -/
@[expose] def flFold : List (Nat × Nat) := [(32, 224), (320, 448), (512, 672), (704, 1024), (1088, 7584)]

end

end ProverX64V3Clmul.KeccakGkr.Layer.Buckets
