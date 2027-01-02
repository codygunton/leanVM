module

public import ProverX64V3Clmul.KeccakGkr.Layer.TablePass.Bcast
public import ProverX64V3Clmul.KeccakGkr.Layer.TablePass.Contract
public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Bits
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.KeccakGkr.Layer.TablePass.Contract
public meta import ProverX64V3Clmul.KeccakGkr.Layer.TablePass.Bcast
public meta import ProverX64V3Clmul.KeccakGkr.SlotSlices.Bits
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsClosure1
import ProverAsm.Heavy

/-!
# `RowMaps::rows` in the table's closure, symbolically (x86-64)

The inlined `RowMaps::rows` (directives 191 to 468) writes a block's two rows: for each run `p` of 32 positions and each group `h`, it transposes the group's bytes into the
frame (204 to 340), and for each word `k` sums the byte maps of the 32 input bytes (359 to 415) and puts the eight output bytes together as words (416 to 460). Here are the
symbolic runs, and what they compute:

- `split_sym`: the transpose moves bytes. `words_sym`: so do the last steps.
- `maps_sym`: an iteration of the byte maps adds two `vpshufb` lookups to each sum (`accL`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.TablePass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.SlotSlices (bnf wordsOk keepsR)
open ProverX64V3Clmul.KeccakGkr.ProverSumsClosure1

@[expose] public section

def jt : List (Nat × Nat) := jumpTable code

/-- A sum of two values, as an indexed address reads it. -/
def ad (a b : Sym) : Sym := .bin .add .W64 a b

/-- The register of the sum of output byte `r`. -/
def accReg (r : Nat) : RegMm := [RegMm.mm7, .mm6, .mm5, .mm4, .mm3, .mm2, .mm1, .mm0].getD r .mm0

/-- The eight sums' registers, their lanes as they are. -/
def withAcc (S : SState) : SState := (List.range 8).foldl (fun S r ↦ S.setVReg (accReg r) (mkLanes 8 (.vreg (accReg r)))) S

/-- A half of the transpose: region 0 is the frame below the transposed bytes, 1 the half's 512 of them, 2 the group's bytes, from the half's first, 64 apart. -/
def splitS : SState :=
  initRo [2] [360, 512, 2000] [] [] (alignFact 1 32 :: (List.range 9).map fun i ↦ alignFactAt 0 (72 + 32 * i) 32)
    [(.reg .rsp, 0, 8), (.reg .rdi, 2, 0), (ad (.reg .rsp) (.reg .r8), 1, -352)]

/-- The nibbles' mask, a lane. -/
def nibM : Nat := 0x0f0f0f0f0f0f0f0f

/-- An input byte's maps: region 0 is the frame's start, 1 the byte's 32 places in the transposed bytes, 2 its eight tables, 32 bytes each. -/
def mapsS : SState :=
  (withAcc (initRo [0, 1, 2] [360, 32, 256] [] [] [alignFact 1 32]
    [(.reg .rsp, 0, 8), (.reg .r9, 2, 240), (ad (.reg .rsp) (.reg .r10), 1, -352)])).setVReg .mm12 (mkLanes 4 fun _ ↦ .lit nibM)

/-- The words of the eight sums: region 0 is their 256 bytes of the row. -/
def wordsS : SState :=
  (withAcc (initRo [] [256] [] [] [] [(ad (.reg .rsi) (.bin .mul .W64 (.reg .r8) (.lit 12800)), 0, 0)])).setVReg .mm12 (mkLanes 4 fun _ ↦ .lit nibM)

/-- The sums set to zero. -/
def zeroS : SState := (initRo [] []).setVReg .mm12 (mkLanes 4 fun _ ↦ .lit nibM)

def regsS (kn : List (Reg64 × Sym)) : SState := initRo [] [] kn

/-- The low and the high nibbles of the input byte, and the table at `o`, in both halves. -/
def loL : List Sym := mkLanes 4 fun j ↦ .bin .and .W64 (.load 1 (8 * j) 8) (.lit nibM)
def hiL : List Sym := mkLanes 4 fun j ↦ .bin .and .W64 (.bin .and .W64 (.bin .shr .W64 (.load 1 (8 * j) 8) (.lit 4)) (.lit (wordMaskR 4))) (.lit nibM)
def tabL (o : Nat) : List Sym := mkLanes 4 fun j ↦ .load 2 (o + 8 * (j % 2)) 8

/-- **The sum of output byte `r` after an input byte**: the lookups of its nibbles added. -/
def accL (r : Nat) : List Sym :=
  zipL 4 (mkBin .xor .W64) (mkLanes 4 (shufLaneSym (tabL (32 * r + 16)) hiL))
    (zipL 4 (mkBin .xor .W64) (mkLanes 4 (shufLaneSym (tabL (32 * r)) loL)) (mkLanes 4 (.vreg (accReg r))))

/-- The state after an input byte's maps, and how the block ends. -/
def mapsE : SState := match execB ((ProverSumsClosure1.code.drop 359).take 57) mapsS with
  | some (S, _) => S
  | none => mapsS
def mapsC : SBool := .not (.cmp .eq .W64 (ad (.lit 32) (.reg .r10)) (.lit 1024))

/-- The label of the loop over the input bytes. -/
def mapsLbl : Label := ".LProverSumsClosure1_49"

end

sym_walk wRun := run code (jumpTable code) [198] 191 (regsS [])
sym_walk wGroup := run code (jumpTable code) [204] 198 (regsS [])
sym_walk wSplit := run code (jumpTable code) [204, 341] 204 splitS
sym_walk wMask := run code (jumpTable code) [347] 341 (initRo [0] [1] [] [(nibbleMask, 0)])
sym_walk wZero := run code (jumpTable code) [359] 347 zeroS
sym_walk wWords := run code (jumpTable code) [347, 461] 416 wordsS
sym_walk wNext0 := run code (jumpTable code) [198, 465] 461 (regsS [(.rdx, .lit 0)])
sym_walk wNext1 := run code (jumpTable code) [198, 465] 461 (regsS [(.rdx, .lit 1)])
sym_walk wEnd := run code (jumpTable code) [191, 469] 465 (regsS [])

public section

/-- **The transpose**: byte `n` of place `k` is byte `k` of entry `n`. -/
theorem split_sym : wordsOk wSplit.S0.mem 1 512 (fun q b ↦ (.load 2 (64 * (8 * (q % 4) + b / 8) + q / 4 / 8 * 8) 8, 8 * (q / 4 % 8) + b % 8)) = true := by
  heavy_decide

theorem split_writes : writesWithin wSplit.S0 [(0, 72, 104), (0, 168, 360), (1, 0, 512)] = true := by heavy_decide

/-- **The words**: byte `r` of word `n` is byte `n` of sum `r`. -/
theorem words_sym : wordsOk wWords.S0.mem 0 256 (fun q b ↦ (.vreg (accReg (b / 8)) (q / 8), 8 * (q % 8) + b % 8)) = true := by
  heavy_decide

theorem words_writes : writesWithin wWords.S0 [(0, 0, 256)] = true := by heavy_decide

/-- **The byte maps of an input byte.** -/
theorem maps_sym : ∀ r < 8, mapsE.vreg (accReg r) = some (accL r) := by heavy_decide

theorem maps_exec : execB ((ProverSumsClosure1.code.drop 359).take 57) mapsS = some (mapsE, .cond mapsC mapsLbl) := by heavy_decide

theorem maps_mask : mapsE.vreg .mm12 = some (mkLanes 4 fun _ ↦ .lit nibM) := by heavy_decide

theorem words_mask : wWords.S0.vreg .mm12 = some (mkLanes 4 fun _ ↦ .lit nibM) := by heavy_decide

/-- The registers that `RowMaps::rows` uses. -/
@[expose] def clob : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r13]

/-- The registers that each walk changes. -/
theorem keeps : keepsR wRun.S0 [.rcx, .rdx, .rsi] = true ∧ keepsR wGroup.S0 [.rdi, .r8] = true ∧ keepsR wSplit.S0 [.rdi, .r8] = true ∧
    keepsR wMask.S0 [.rsi, .rdi, .r8] = true ∧ keepsR wZero.S0 [.r9, .r10] = true ∧ keepsR mapsE [.r9, .r10] = true ∧ keepsR wWords.S0 [.rdi, .r8, .r9] = true ∧
    keepsR wNext0.S0 [.rdx, .rsi] = true ∧ keepsR wNext1.S0 [.rdx, .rsi] = true ∧ keepsR wEnd.S0 [.rax, .r13] = true := by
  heavy_decide

/-- The registers that they set. -/
theorem split_regs : wSplit.S0.reg .rdi = some (ad (.lit 16) (.reg .rdi)) ∧ wSplit.S0.reg .r8 = some (ad (.lit 512) (.reg .r8)) := by heavy_decide
theorem run_regs : wRun.S0.reg .rcx = some (ad (.reg .rbx) (.bin .shl .W64 (.reg .rax) (.lit 8))) ∧ wRun.S0.reg .rdx = some (.lit 0) ∧ wRun.S0.reg .rsi = some (.lit 0) := by
  heavy_decide
theorem group_regs : wGroup.S0.reg .rdi = some (ad (.reg .r13) (.bin .shl .W64 (.reg .rsi) (.lit 5))) ∧ wGroup.S0.reg .r8 = some (.lit 0) := by heavy_decide
theorem mask_regs : wMask.S0.reg .rsi = some (ad (.reg .rcx) (.bin .mul .W64 (.reg .rsi) (.lit 38400))) ∧ wMask.S0.reg .rdi = some (.reg .r15) ∧
    wMask.S0.reg .r8 = some (.lit 0) := by heavy_decide
theorem zero_regs : wZero.S0.reg .r9 = some (.reg .rdi) ∧ wZero.S0.reg .r10 = some (.lit 0) := by heavy_decide
theorem maps_regs : mapsE.reg .r9 = some (ad (.lit 768) (.reg .r9)) ∧ mapsE.reg .r10 = some (ad (.lit 32) (.reg .r10)) := by heavy_decide
theorem words_regs : wWords.S0.reg .rdi = some (ad (.lit 256) (.reg .rdi)) ∧ wWords.S0.reg .r8 = some (ad (.reg .r8) (.lit 1)) := by heavy_decide
theorem next_regs : wNext0.S0.reg .rdx = some (.lit 1) ∧ wNext0.S0.reg .rsi = some (.lit 1) := by heavy_decide
theorem end_regs : wEnd.S0.reg .rax = some (ad (.reg .rax) (.lit 1)) ∧ wEnd.S0.reg .r13 = some (ad (.lit 2048) (.reg .r13)) := by heavy_decide

/-- The sums start from zero, and the mask from its byte. -/
theorem zero_acc : ∀ r < 8, wZero.S0.vreg (accReg r) = some [.lit 0, .lit 0] := by heavy_decide
theorem zero_mask : wZero.S0.vreg .mm12 = some (mkLanes 4 fun _ ↦ .lit nibM) := by heavy_decide
theorem mask_lanes : wMask.S0.vreg .mm12 = some (mkLanes 4 fun _ ↦ rep8 (.un .trunc .W8 (.load 0 0 1))) := by heavy_decide

/-- What writes nothing. -/
theorem quiets : writesWithin wRun.S0 [] = true ∧ writesWithin wGroup.S0 [] = true ∧ writesWithin wMask.S0 [] = true ∧ writesWithin wZero.S0 [] = true ∧
    writesWithin wNext0.S0 [] = true ∧ writesWithin wNext1.S0 [] = true ∧ writesWithin wEnd.S0 [] = true := by heavy_decide

theorem maps_writes : mapsE.mem = [] := by heavy_decide

theorem maps_lbl : ProverSumsClosure1.code[359]? = some (.label mapsLbl) := by decide +kernel

/-- The nibbles' bits. -/
theorem nib_bits : (List.range 4).all (fun j ↦ (List.range 64).all fun i ↦ bnf (vlaneAt loL j) i == some (if i % 8 < 4 then [(.load 1 (8 * j) 8, i)] else []) &&
    bnf (vlaneAt hiL j) i == some (if i % 8 < 4 then [(.load 1 (8 * j) 8, i + 4)] else [])) = true := by
  heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Layer.TablePass
