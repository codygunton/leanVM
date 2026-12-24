module

public import ProverAsm.FieldLanes64.Tactic
public import ProverAsm.FieldLanes64.Sites.E_122624

/-!
# `BusForm::scaled`'s three products, on Kraken's semantics

`BusForm::scaled` multiplies each coefficient, each product's coefficient and the constant by `w`, `F192 * F192`
inlined. `w` is in the operand registers of `x86_64::karatsuba` (XMM0 `[w0, w1]`, XMM2 `[w0 ^ w2, w1 ^ w2]`, XMM1
`[w2, w0 ^ w1]`) and `G_SPILL_256`'s first 16 bytes in XMM3 for the two loops; each product is proved by `field_e`:

- `prod1_spec`: the coefficients' loop, directives 41 to 79 of `BusFormScaled.code` (assembly lines 122480 to 122518);
- `prod2_spec`: the products' loop, directives 119 to 155 (lines 122559 to 122595). Its inputs are what the loop's
  loads leave: XMM7 holds `c2` in its low lane and XMM6 `c0 ^ c1` in its high lane, each other lane any value;
- the constant's product, directives 184 to 223 (lines 122624 to 122663), is `FieldLanes64.Sites.E_122624`'s.
-/

namespace ProverAsm.Bus.X64.Scaled

open Kraken.X64 Kraken.X64.Parser LeanVM.Parameters ProverAsm.Lanes ProverAsm.FieldE
  ProverAsm.FieldLanes64.Tactic

@[expose] public section

/-- The coefficients' product: `[xmm5, r8] ← [xmm4, rdx] · w`. -/
def prod1Prog : Program := ⸨prog|
  vpxor %xmm5, %xmm4, %xmm5
  vpinsrq $0, %rdx, %xmm5, %xmm6
  vmovq %rdx, %xmm7
  vpbroadcastq %xmm7, %xmm7
  vpxor %xmm4, %xmm7, %xmm7
  vpclmulqdq $0, %xmm0, %xmm4, %xmm8
  vpclmulqdq $17, %xmm0, %xmm4, %xmm4
  vpclmulqdq $0, %xmm2, %xmm7, %xmm9
  vpclmulqdq $17, %xmm2, %xmm7, %xmm7
  vpclmulqdq $0, %xmm1, %xmm6, %xmm6
  vpclmulqdq $17, %xmm1, %xmm5, %xmm5
  vpxor %xmm7, %xmm8, %xmm7
  vpxor %xmm7, %xmm4, %xmm10
  vpxor %xmm6, %xmm10, %xmm6
  vpxor %xmm7, %xmm5, %xmm5
  vpxor %xmm4, %xmm8, %xmm4
  vpxor %xmm4, %xmm9, %xmm4
  vpunpcklqdq %xmm5, %xmm6, %xmm7
  vpunpckhqdq %xmm5, %xmm6, %xmm5
  vpsrlq $60, %xmm5, %xmm6
  vpshufb %xmm6, %xmm3, %xmm6
  vpxor %xmm6, %xmm7, %xmm6
  vpaddq %xmm5, %xmm5, %xmm7
  vpxor %xmm5, %xmm7, %xmm5
  vpsllq $3, %xmm5, %xmm7
  vpxor %xmm7, %xmm6, %xmm6
  vpxor %xmm5, %xmm6, %xmm5
  vpsrlq $60, %xmm4, %xmm6
  vpshufd $238, %xmm6, %xmm6
  vpshufb %xmm6, %xmm3, %xmm6
  vpextrq $1, %xmm4, %rdx
  leaq (%rdx,%rdx), %rsi
  xorq %rdx, %rsi
  leaq (,%rsi,8), %rdx
  vmovq %xmm6, %rdi
  vmovq %xmm4, %r8
  xorq %rdi, %r8
  xorq %rdx, %r8
  xorq %rsi, %r8⸩

/-- The products' product: `[xmm6, r9] ← [xmm5, rsi] · w`. -/
def prod2Prog : Program := ⸨prog|
  vmovq %rsi, %xmm8
  vpbroadcastq %xmm8, %xmm8
  vpxor %xmm5, %xmm8, %xmm8
  vpclmulqdq $0, %xmm0, %xmm5, %xmm9
  vpclmulqdq $17, %xmm0, %xmm5, %xmm5
  vpclmulqdq $0, %xmm2, %xmm8, %xmm10
  vpclmulqdq $17, %xmm2, %xmm8, %xmm8
  vpclmulqdq $0, %xmm1, %xmm7, %xmm7
  vpclmulqdq $17, %xmm1, %xmm6, %xmm6
  vpxor %xmm9, %xmm8, %xmm8
  vpxor %xmm5, %xmm8, %xmm11
  vpxor %xmm7, %xmm11, %xmm7
  vpxor %xmm6, %xmm8, %xmm6
  vpxor %xmm5, %xmm9, %xmm5
  vpxor %xmm5, %xmm10, %xmm5
  vpunpcklqdq %xmm6, %xmm7, %xmm8
  vpunpckhqdq %xmm6, %xmm7, %xmm6
  vpsrlq $60, %xmm6, %xmm7
  vpshufb %xmm7, %xmm3, %xmm7
  vpxor %xmm7, %xmm8, %xmm7
  vpaddq %xmm6, %xmm6, %xmm8
  vpxor %xmm6, %xmm8, %xmm6
  vpsllq $3, %xmm6, %xmm8
  vpxor %xmm7, %xmm8, %xmm7
  vpxor %xmm6, %xmm7, %xmm6
  vpsrlq $60, %xmm5, %xmm7
  vpshufd $238, %xmm7, %xmm7
  vpshufb %xmm7, %xmm3, %xmm7
  vpextrq $1, %xmm5, %rsi
  leaq (%rsi,%rsi), %rdi
  xorq %rsi, %rdi
  leaq (,%rdi,8), %rsi
  vmovq %xmm7, %r8
  vmovq %xmm5, %r9
  xorq %r8, %r9
  xorq %rsi, %r9
  xorq %rdi, %r9⸩

theorem prod1_spec [Kraken.Labels] (n : Fin 39 → Nat) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop) (a b : F192)
    (h0 : s.zmms.get (⸨reg| %xmm4 ⸩) = pair a.c0 a.c1)
    (h1 : s.zmms.get (⸨reg| %xmm5 ⸩) = pair a.c0 a.c0)
    (h2 : s.regs.get (⸨reg| %rdx ⸩) = a.c2)
    (h3 : s.zmms.get (⸨reg| %xmm0 ⸩) = pair b.c0 b.c1)
    (h4 : s.zmms.get (⸨reg| %xmm2 ⸩) = pair (b.c0 ^^^ b.c2) (b.c1 ^^^ b.c2))
    (h5 : s.zmms.get (⸨reg| %xmm1 ⸩) = pair b.c2 (b.c0 ^^^ b.c1))
    (h6 : s.zmms.get (⸨reg| %xmm3 ⸩) = FieldE.gSpill)
    (hpost : ∀ (regs : Reg64s) (z : RegZmms) (st : StatusFlags),
      (∀ r : Reg64, r ≠ .r8 → r ≠ .rdi → r ≠ .rdx → r ≠ .rsi → regs.get64 r = s.regs.get64 r) →
      (∀ r : RegMm, r ≠ .mm4 → r ≠ .mm5 → r ≠ .mm6 → r ≠ .mm7 → r ≠ .mm8 → r ≠ .mm9 → r ≠ .mm10 →
        z.get512 r = s.zmms.get512 r) →
      F192.toE ⟨(z.get (⸨reg| %xmm5 ⸩)).lane 64 0, (z.get (⸨reg| %xmm5 ⸩)).lane 64 1,
        regs.get (⸨reg| %r8 ⸩)⟩ = a.toE * b.toE →
      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc)
        { s with regs, zmms := z, status := st }).All post) :
    (Directives.interp (List.zipWith Kraken.Sized.mk prod1Prog (List.ofFn n)) s pc ret).All post := by
  field_e prod1Prog hpost [h0, h1, h2, h3, h4, h5, h6]

theorem prod2_spec [Kraken.Labels] (n : Fin 37 → Nat) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop) (a b : F192) (x y : BitVec 64)
    (h0 : s.zmms.get (⸨reg| %xmm5 ⸩) = pair a.c0 a.c1)
    (h1 : s.zmms.get (⸨reg| %xmm7 ⸩) = pair a.c2 x)
    (h2 : s.zmms.get (⸨reg| %xmm6 ⸩) = pair y (a.c0 ^^^ a.c1))
    (h3 : s.regs.get (⸨reg| %rsi ⸩) = a.c2)
    (h4 : s.zmms.get (⸨reg| %xmm0 ⸩) = pair b.c0 b.c1)
    (h5 : s.zmms.get (⸨reg| %xmm2 ⸩) = pair (b.c0 ^^^ b.c2) (b.c1 ^^^ b.c2))
    (h6 : s.zmms.get (⸨reg| %xmm1 ⸩) = pair b.c2 (b.c0 ^^^ b.c1))
    (h7 : s.zmms.get (⸨reg| %xmm3 ⸩) = FieldE.gSpill)
    (hpost : ∀ (regs : Reg64s) (z : RegZmms) (st : StatusFlags),
      (∀ r : Reg64, r ≠ .r8 → r ≠ .r9 → r ≠ .rdi → r ≠ .rsi → regs.get64 r = s.regs.get64 r) →
      (∀ r : RegMm, r ≠ .mm5 → r ≠ .mm6 → r ≠ .mm7 → r ≠ .mm8 → r ≠ .mm9 → r ≠ .mm10 → r ≠ .mm11 →
        z.get512 r = s.zmms.get512 r) →
      F192.toE ⟨(z.get (⸨reg| %xmm6 ⸩)).lane 64 0, (z.get (⸨reg| %xmm6 ⸩)).lane 64 1,
        regs.get (⸨reg| %r9 ⸩)⟩ = a.toE * b.toE →
      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc)
        { s with regs, zmms := z, status := st }).All post) :
    (Directives.interp (List.zipWith Kraken.Sized.mk prod2Prog (List.ofFn n)) s pc ret).All post := by
  field_e prod2Prog hpost [h0, h1, h2, h3, h4, h5, h6, h7]

end

end ProverAsm.Bus.X64.Scaled
