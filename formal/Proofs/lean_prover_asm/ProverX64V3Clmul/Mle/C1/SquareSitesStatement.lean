module

public import ProverX64V3Clmul.Mle.C1.FrobeniusStatement
public import ProverAsm.FieldE.Equiv
public import Bridge.ProverAsm.Statement.Runtime.Basic
public import Bridge.Elf.X64.Spec.Mem
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearMleEval
public import Kraken.X64.Parser

/-!
# C1.08: the square, Frobenius and packed-scaling sites, the statement

`C108SquareFrobSites` and `C108PackedScalingSite`, with the programs of the squares (`quadSquare`, `fusedSquareFirst`, `fusedSquareLast`). The programs of the Frobenius maps are in `FrobeniusStatement`.
-/

namespace Deployment.C1
open NativeRustcX64 Kraken.X64 Kraken.X64.Parser ProverAsm.Runtime LeanVM.Parameters
open ProverAsm.FieldE (F192)

@[expose] public section

/-- C1.02, `gf2_64x3.rs::F192::square` in `keccak_gkr::prover::Quad::at`.
Assembly 64590–64650, at `.LBB228_569`. Two PDEP spreads per coefficient;
the high/low contributions from limbs 1 and 2 are XORed before the third reduction.
The following multiplications consume square limbs in RSI, RDI, RCX. -/
def quadSquare : Program := ⸨prog|
  movq 1680(%rsp), %r8
  movq 1688(%rsp), %rax
  movq 1696(%rsp), %rdi
  movabsq $6148914691236517205, %rbx
  pdepq %rbx, %r8, %rsi
  pdepq %rbx, %rax, %rcx
  movq %rax, %rdx
  xorq %r8, %rax
  shrq $32, %r8
  pdepq %rbx, %r8, %r10
  pdepq %rbx, %rdi, %r8
  vmovq %rdi, %xmm0
  shrq $32, %rdi
  pdepq %rbx, %rdi, %r9
  movq %r10, %rdi
  shrq $61, %rdi
  movq %r10, %r11
  shrq $60, %r11
  orq %rdi, %r11
  xorq %r10, %r11
  leaq (%r11,%r11), %rdi
  xorq %rsi, %rdi
  leaq (,%r11,8), %r10
  movq %r11, %rsi
  shlq $4, %rsi
  xorq %r10, %rsi
  xorq %rdi, %rsi
  xorq %r11, %rsi
  movq %r9, %rdi
  shrq $61, %rdi
  movq %r9, %r10
  shrq $60, %r10
  orq %rdi, %r10
  xorq %r9, %r10
  leaq (%r10,%r10), %rdi
  leaq (,%r10,8), %r11
  xorq %rdi, %r11
  movq %r10, %rdi
  shlq $4, %rdi
  xorq %r8, %rdi
  xorq %r11, %rdi
  vmovdqa 1680(%rsp), %xmm2
  shrq $32, %rdx
  pdepq %rbx, %rdx, %rdx
  xorq %r10, %rdi
  xorq %r8, %rcx
  xorq %r9, %rdx
  movq %rdx, %r8
  shrq $61, %r8
  movq %rdx, %r9
  shrq $60, %r9
  orq %r8, %r9
  xorq %rdx, %r9
  leaq (%r9,%r9), %rdx
  xorq %rcx, %rdx
  leaq (,%r9,8), %r8
  movq %r9, %rcx
  shlq $4, %rcx
  xorq %r8, %rcx
  xorq %rdx, %rcx
  xorq %r9, %rcx⸩

/-- Assembly 61665–61668 and 61723–61728 identify the distinct, fused
`challenge.square() + challenge` in the skipped-round fold. Exactly 64 consecutive
directives separate the start from the first consumer; no labels occur inside. -/
def fusedSquareFirst : Program := ⸨prog|
  movabsq $6148914691236517205, %r11
  pdepq %r11, %r8, %rdx
  movq %r8, %r10
  movq %rax, %rsi⸩

def fusedSquareLast : Program := ⸨prog|
  xorq %rcx, %r8
  xorq %r12, %r8
  xorq %r11, %r9
  xorq %r14, %rsi
  xorq %r9, %rsi
  xorq %rax, %rdi⸩

def fusedSquareAt (i : Nat) : Prop :=
  fusedSquareFirst.IsInfixAt ProverX64V3Clmul.KeccakGkr.ProverProveLayer.code i ∧
  fusedSquareLast.IsInfixAt ProverX64V3Clmul.KeccakGkr.ProverProveLayer.code (i + 58)

/-- C1.08, these non-CLMUL cuts occur in the pinned binaries; no absent slice can
make the preceding conditional statements count. P.02 supplies placement of the
enclosing bodies, and the caller handles live input/zero-guard/branch conditions.
The scalar fourth-power of interpolation constants uses folded constants.
`F192x4`/`F192x8` have no dedicated square/Frobenius method; this is not a proof
that every packed specialization lacks a square or Frobenius variant. -/
def C108SquareFrobSites [Host] : Prop :=
  ∃ i j q g f,
    invHintFrobenius.IsInfixAt ProverX64V3Clmul.Execute.ExecuteMem.code i ∧
    mulBacksolveFrobenius.IsInfixAt ProverX64V3Clmul.Execute.ExecuteMem.code j ∧
    quadSquare.IsInfixAt ProverX64V3Clmul.KeccakGkr.ProverProveLayer.code q ∧
    segInvHintFrobenius.IsInfixAt ProverX64V3Clmul.Execute.SegmentsSegment.code g ∧
    fusedSquareAt f ∧
    ∀ ke kq kg, Placed ProverX64V3Clmul.Execute.ExecuteMem.code ke →
      Placed ProverX64V3Clmul.KeccakGkr.ProverProveLayer.code kq →
      Placed ProverX64V3Clmul.Execute.SegmentsSegment.code kg →
      invHintFrobenius.IsInfixAt Host.prog (ke + i) ∧
      mulBacksolveFrobenius.IsInfixAt Host.prog (ke + j) ∧
      quadSquare.IsInfixAt Host.prog (kq + q) ∧
      segInvHintFrobenius.IsInfixAt Host.prog (kg + g) ∧
      ((ProverX64V3Clmul.KeccakGkr.ProverProveLayer.code.drop f).take 64).IsInfixAt
        Host.prog (kq + f)

/-- C1.02 packed mixed product and C1.08 live binding: `mle_eval`'s eight
base-field words per chunk multiply against eight independent extension weights.
Reuse `ProverX64V3Clmul.Mle.MleEval.dot_step` (`MleEval/Rows.lean`) for the
actual 92–129 cut (`DotAt.acc`/`AtFold.acc` specify the unreduced YMM1–3 accumulators)
and `.row_end` (`MleEval/RowLoop.lean`) for the reduced three-limb store.
The body admits the weights only from the real pointers and extents in `RowPre`.
The original 139–156 site is the final reduction; this extra placement includes
the multiply-XOR loop, which cannot be certified by the reduction alone. -/
def C108PackedScalingSite [Host] (k : Nat) : Prop :=
  let code := ProverX64V3Clmul.Field.MultilinearMleEval.code
  Placed code k → ((code.drop 92).take 37).IsInfixAt Host.prog (k + 92)

end

end Deployment.C1
