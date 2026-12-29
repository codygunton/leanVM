module

public import ProverAsm.FieldE.Equiv
public import Bridge.ProverAsm.Statement.Runtime.Basic
public import Bridge.Elf.X64.Spec.Mem
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Kraken.X64.Parser

/-!
# C1.02, the scalar Frobenius of the prover: the statements

The three pinned five-instruction sequences (`invHintFrobenius`, `mulBacksolveFrobenius`, `segInvHintFrobenius`), `frobeniusFactors`, `C102ScalarFrobenius` and `C102SegmentFrobenius`.
-/

namespace Deployment.C1
open NativeRustcX64 Kraken.X64 Kraken.X64.Parser ProverAsm.Runtime LeanVM.Parameters
open ProverAsm.FieldE (F192)

@[expose] public section

/-- C1.02, `F192::frobenius` twice, serial walking inverse-hint arm. Assembly
186599–186603, immediately after the zero guard in `.LBB484_217`.
The two simultaneously live factors are the inputs of the norm product. -/
def invHintFrobenius : Program := ⸨prog|
  movq %r14, %rax
  xorq %rbx, %rax
  vmovq %r15, %xmm0
  vpinsrq $1, %r14, %xmm0, %xmm1
  vpinsrq $1, %rax, %xmm0, %xmm2⸩

/-- C1.02, the same transform at serial MUL backsolve, assembly 191619–191623.
The two coefficients to combine are in RSI and RAX, rather than R14 and RBX. -/
def mulBacksolveFrobenius : Program := ⸨prog|
  movq %rsi, %rdx
  xorq %rax, %rdx
  vmovq %rdi, %xmm0
  vpinsrq $1, %rsi, %xmm0, %xmm1
  vpinsrq $1, %rdx, %xmm0, %xmm2⸩

/-- C1.02, `segments::segment`'s inverse-hint arm after the zero guard,
assembly 213121–213125. The later norm uses both of these factors. -/
def segInvHintFrobenius : Program := ⸨prog|
  movq %r12, %rax
  xorq %r14, %rax
  vmovq %r13, %xmm0
  vpinsrq $1, %r12, %xmm0, %xmm1
  vpinsrq $1, %rax, %xmm0, %xmm2⸩

def frobeniusFactors (a : F192) (m : MachineData) (hi₁ hi₂ : BitVec 64) : Prop :=
  let u := m.zmms.get512 .mm1
  let v := m.zmms.get512 .mm2
  (F192.mk (u.lane 64 0) (u.lane 64 1) hi₁).toE = E.frobenius a.toE ∧
  (F192.mk (v.lane 64 0) (v.lane 64 1) hi₂).toE = E.frobenius (E.frobenius a.toE)

/-- C1.02, scalar Frobenius in both receiver variants of the serial F192 inverse.
No nonzero condition is needed for this fragment; the guards/selectors are owed by
the executor when it consumes the cut. Limbs 2 of φ and φ² deliberately come from
different registers, so interchanging the factors fails the specification. -/
def C102ScalarFrobenius [Host] : Prop :=
  ∀ k i j (m : MachineData) (a : F192),
    Placed ProverX64V3Clmul.Execute.ExecuteMem.code k →
    invHintFrobenius.IsInfixAt ProverX64V3Clmul.Execute.ExecuteMem.code i →
    mulBacksolveFrobenius.IsInfixAt ProverX64V3Clmul.Execute.ExecuteMem.code j →
    ((reg m .r15 = a.c0 ∧ reg m .rbx = a.c1 ∧ reg m .r14 = a.c2) →
      Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + i + invHintFrobenius.length) ∧
        st.data.dmem = m.dmem ∧ frobeniusFactors a st.data (reg st.data .rax) (reg st.data .rbx))
        ⟨m, Host.addrOf (k + i)⟩) ∧
    ((reg m .rdi = a.c0 ∧ reg m .rax = a.c1 ∧ reg m .rsi = a.c2) →
      Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + j + mulBacksolveFrobenius.length) ∧
        st.data.dmem = m.dmem ∧ frobeniusFactors a st.data (reg st.data .rdx) (reg st.data .rax))
        ⟨m, Host.addrOf (k + j)⟩)

/-- C1.02, placed segment inverse-hint variant. The worker's held word arrives in
R13/R14/R12 and the φ² third limb reuses R14. This cut is separate from the serial
one; C6.13 supplies its actual taken arm and the held word. -/
def C102SegmentFrobenius [Host] : Prop :=
  ∀ k i (m : MachineData) (a : F192),
    Placed ProverX64V3Clmul.Execute.SegmentsSegment.code k →
    segInvHintFrobenius.IsInfixAt ProverX64V3Clmul.Execute.SegmentsSegment.code i →
    reg m .r13 = a.c0 → reg m .r14 = a.c1 → reg m .r12 = a.c2 →
    Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + i + segInvHintFrobenius.length) ∧
      st.data.dmem = m.dmem ∧ frobeniusFactors a st.data (reg st.data .rax) (reg st.data .r14))
      ⟨m, Host.addrOf (k + i)⟩

end

end Deployment.C1
