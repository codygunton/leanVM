module

public import ProverAsm.Runtime.X64.Decoder.Disp
public import ProverAsm.P02CertSrc.LoadedNames
import ProverAsm.Heavy

/-!
# Instructions without a label

`quiet i`: no label in the operands, cheap for the kernel; `quiet_ok`: then `instrLabels i` is empty.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.Binary.X64 NativeRustc.ElfWitness NativeRustcX64
open Kraken.X64 (Operation)

@[expose] public section

/-- The displacement is a number. -/
def numA : AddrExpr → Bool
  | ⟨_, _, d, _⟩ => numK d

def numRm {w : Width} : RegOrMem w → Bool
  | .reg _ => true
  | .mem a => numA a

def numO {w : Width} : Operand w → Bool
  | .regOrMem a => numRm a
  | .imm i => numK i

def numC : ShiftCountExpr → Bool
  | .cl => true
  | .imm8 i => numK i

def numT : RelRegOrMem → Bool
  | .rel i => numK i
  | .reg _ => true
  | .mem a => numA a

def numV {w : AvxWidth} : AvxRegOrMem w → Bool
  | .avx _ => true
  | .mem a => numA a

/-- No label in the operands: directly for the frequent forms, by the labels for the others. -/
def quietR {w : Width} : Operation w → Bool
  | .mov d s | .add d s | .adc d s | .sub d s | .sbb d s | .cmp d s | .test d s | .and d s | .or d s | .xor d s => numRm d && numO s
  | .lea _ a => numA a
  | .movzx d s | .movsx d s => numRm d && numRm s
  | .push s => numO s
  | .pop d | .inc d | .dec d | .neg d | .not d | .setcc _ d => numRm d
  | .cmovcc _ _ s | .mulx _ _ s => numRm s
  | .shl d c | .shr d c | .sar d c | .rol d c | .ror d c | .shld d _ c | .shrd d _ c => numRm d && numC c
  | .jmp t | .call t => numT t
  | op => (operationLabels op).isEmpty

def quietV {w : AvxWidth} : AvxOperation w → Bool
  | .vpadd _ d s1 s2 | .vpsub _ d s1 s2 | .vpcmpeq _ d s1 s2 | .vpcmpgt _ d s1 s2 | .vpunpckl _ d s1 s2 | .vpunpckh _ d s1 s2 | .vunpcklp _ d s1 s2
  | .vunpckhp _ d s1 s2 | .vxorp _ d s1 s2 | .vandp _ d s1 s2 | .vshufp _ d s1 s2 _ | .vpand d s1 s2 | .vpandn d s1 s2 | .vpor d s1 s2
  | .vpxor d s1 s2 | .vpmuludq d s1 s2 | .vpshufb d s1 s2 | .vpblend _ d s1 s2 _ | .vblendp _ d s1 s2 _ | .vpalignr d s1 s2 _ | .vpclmulqdq d s1 s2 _ =>
    numV d && (numV s1 && numV s2)
  | .vmovups d s | .vmovaps d s | .vmovupd d s | .vmovapd d s | .vmovdqa d s | .vmovdqu d s | .vpshufd d s _ | .vpermq d s _ | .vpermpd d s _
  | .vpsll _ d s _ | .vpsrl _ d s _ | .vpsra _ d s _ | .vpsrldq d s _ | .vpbroadcast _ d s =>
    numV d && numV s
  | .vinserti128 d s1 s2 _ | .vinsertf128 d s1 s2 _ | .vperm2i128 d s1 s2 _ | .vperm2f128 d s1 s2 _ => numV d && (numV s1 && numV s2)
  | .vextracti128 d s _ | .vextractf128 d s _ => numV d && numV s
  | op => (memsV op).all numA

/-- **No label in the operands of the instruction.** -/
def quiet : Instr → Bool
  | .regular _ _ op => quietR op
  | .avx _ _ op => quietV op

end

public section

private theorem numK_ok {i : ConstExpr} (h : numK i = true) : exprLabels i = [] := by
  cases i with
  | int64 n => rfl
  | _ => cases h

private theorem numRm_ok {w : Width} {a : RegOrMem w} (h : numRm a = true) : rmLabels a = [] := by
  cases a with
  | reg r => rfl
  | mem a => exact numK_ok h

private theorem numO_ok {w : Width} {a : Operand w} (h : numO a = true) : opdLabels a = [] := by
  cases a with
  | regOrMem a => exact numRm_ok h
  | imm i => exact numK_ok h

private theorem numC_ok {c : ShiftCountExpr} (h : numC c = true) : cntLabels c = [] := by
  cases c with
  | cl => rfl
  | imm8 i => exact numK_ok h

private theorem numT_ok {t : RelRegOrMem} (h : numT t = true) : relLabels t = [] := by
  cases t with
  | rel i => exact numK_ok h
  | reg r => rfl
  | mem a => exact numK_ok h

private theorem app_nil {l l' : List Label} (h : l = [] ∧ l' = []) : l ++ l' = [] := by rw [h.1, h.2]; rfl

private theorem quietR_ok {w : Width} {op : Operation w} (h : quietR op = true) : operationLabels op = [] := by
  cases op
  all_goals first
    | exact List.isEmpty_iff.mp h
    | exact numRm_ok h
    | exact numO_ok h
    | exact numK_ok h
    | exact numT_ok h
    | exact app_nil ((Bool.and_eq_true_iff.mp h).imp numRm_ok numO_ok)
    | exact app_nil ((Bool.and_eq_true_iff.mp h).imp numRm_ok numRm_ok)
    | exact app_nil ((Bool.and_eq_true_iff.mp h).imp numRm_ok numC_ok)

private theorem all_one {a : AddrExpr} (h : (numA a && true) = true) : [a].all numA = true := h

private theorem all_two {a b : AddrExpr} (h : (numA a && numA b) = true) : [b, a].all numA = true := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  simp [h1, h2]

private theorem all_three {a b c : AddrExpr} (h : (numA a && (numA b && numA c)) = true) : [c, b, a].all numA = true := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.mp h2
  simp [h1, h2, h3]

private theorem and_tt {b : Bool} (h : b = true) : (b && true) = true := by rw [h]; rfl

private theorem and_drop {a b : Bool} (h : (a && (b && true)) = true) : (a && b) = true := by rwa [Bool.and_true] at h

private theorem quietV_ok {w : AvxWidth} {op : AvxOperation w} (h : quietV op = true) : (memsV op).all numA = true := by
  cases op
  all_goals first
    | exact h
    | ((repeat' (rename AvxRegOrMem _ => x; cases x)) <;> first
        | rfl
        | exact all_one h
        | exact all_one (and_tt h)
        | exact all_two h
        | exact all_two (and_drop h)
        | exact all_three h)

/-- **An instruction that `quiet` accepts has no label.** -/
theorem quiet_ok {i : Instr} (h : quiet i = true) : instrLabels i = [] := by
  cases i with
  | regular aw w op => exact quietR_ok h
  | avx aw w op => exact List.flatMap_eq_nil_iff.mpr fun a ha ↦ numK_ok (List.all_eq_true.mp (quietV_ok h) a ha)

end

#guard_axioms quiet_ok

end ProverAsm.Runtime.X64
