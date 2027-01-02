module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.Net
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.Const
public import ProverX64V3Clmul.KeccakGkr.Layer.TablePass.MapRun
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.Net
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.Const
public meta import ProverX64V3Clmul.KeccakGkr.Layer.TablePass.MapWalks
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
import ProverAsm.Heavy

/-!
# The padding rows in `prove_layer`, the walks of a run of positions (x86-64)

`RowMaps::rows` for the group `0` of a block, inlined (directives `4682` to `4947`), does for each run `p` of `32` positions what `Layer.TablePass.MapWalks` has for the table's closure: it transposes the group's bytes into the frame (`paE`), and for each word sums the byte maps of the
`32` input bytes (`pmE`) and puts the eight output bytes together as words (`wPw`). Region `0` is the frame up to the transposed bytes' end.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.SlotSlices (wordsOk keepsR)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Layer.TablePass (ad accReg withAcc nibM accL)

@[expose] public section

/-- The frame's places that the transpose moves. -/
def paL : List Nat := [48, 80, 112, 176, 368, 400] ++ (List.range 32).map (11472 + 32 * ·)

def paS : SState := initRo [1, 2] [12496, 2048, 1] [] [(".LCPI228_39", 2)] (alF paL) [(.reg .rsp, 0, 16), (.reg .r13, 1, 1984), (ad (.lit 16) (.reg .r13), 1, 2000)]

/-- The state after the transpose. -/
def paE : SState := match run code jumpTargets [4830] 4682 paS with
  | some [lf] => lf.S
  | _ => paS

/-- The sums set to zero. -/
def pbS : SState := (initRo [] []).setVReg .mm12 (mkLanes 4 fun _ ↦ .lit nibM)

/-- An input byte's maps: region `1` is the byte's `32` places in the transposed bytes, `2` its eight tables. -/
def pmS : SState :=
  (withAcc (initRo [0, 1, 2] [12496, 32, 256] [] [] [alignFact 1 32] [(.reg .rsp, 0, 16), (.reg .rdi, 2, 240), (ad (.reg .rsp) (.reg .r8), 1, -11456)])).setVReg .mm12 (mkLanes 4 fun _ ↦ .lit nibM)

/-- The words of the eight sums: region `0` is their `256` bytes of the row. -/
def pwS : SState :=
  (withAcc (initRo [] [256] [] [] [] [(ad (.reg .rcx) (.bin .mul .W64 (.reg .rsi) (.lit 12800)), 0, 0)])).setVReg .mm12 (mkLanes 4 fun _ ↦ .lit nibM)

/-- The state after an input byte's maps, and how the block ends. -/
def pmE : SState := match execB ((code.drop 4842).take 57) pmS with
  | some (S, _) => S
  | none => pmS
def pmC : SBool := .not (.cmp .eq .W64 (ad (.lit 32) (.reg .r8)) (.lit 1024))

/-- The label of the loop over the input bytes. -/
def pmLbl : Label := ".LProverProveLayer_440"

end

sym_walk wPb := run code jumpTargets [4842] 4830 pbS
sym_walk wPw := run code jumpTargets [4830, 4944] 4899 pwS
sym_walk wPe := run code jumpTargets [4682, 4948] 4944 (initRo [] [])

public section

theorem pa_run : run code jumpTargets [4830] 4682 paS = some [⟨[], paE, .at 4830⟩] := by heavy_decide

/-- **The transpose**: byte `n` of place `t` is byte `t` of entry `n`. -/
theorem pa_sym : ((List.range 128).all fun q ↦ bitsAt paE 0 (11472 + 8 * q) fun b ↦ (.load 1 (64 * (8 * (q % 4) + b / 8) + q / 4 / 8 * 8) 8, 8 * (q / 4 % 8) + b % 8)) = true := by heavy_decide

theorem pa_writes : writesWithin paE [(0, 48, 144), (0, 176, 208), (0, 368, 432), (0, 11472, 12496)] = true := by heavy_decide

theorem pa_regs : paE.reg .rcx = some (ad (.reg .rbx) (.bin .shl .W64 (.reg .rax) (.lit 8))) ∧ paE.reg .rdx = some (.reg .r12) ∧ paE.reg .rsi = some (.lit 0) := by heavy_decide

theorem pa_mask : paE.vreg .mm12 = some (mkLanes 4 fun _ ↦ rep8 (.un .trunc .W8 (.load 2 0 1))) := by heavy_decide

/-- **The words**: byte `r` of word `n` is byte `n` of sum `r`. -/
theorem pw_sym : wordsOk wPw.S0.mem 0 256 (fun q b ↦ (.vreg (accReg (b / 8)) (q / 8), 8 * (q % 8) + b % 8)) = true := by heavy_decide

theorem pw_writes : writesWithin wPw.S0 [(0, 0, 256)] = true := by heavy_decide

theorem pw_regs : wPw.S0.reg .rsi = some (ad (.reg .rsi) (.lit 1)) ∧ wPw.S0.reg .rdx = some (ad (.lit 256) (.reg .rdx)) := by heavy_decide

theorem pw_mask : wPw.S0.vreg .mm12 = some (mkLanes 4 fun _ ↦ .lit nibM) := by heavy_decide

/-- **The byte maps of an input byte.** -/
theorem pm_sym : ∀ r < 8, pmE.vreg (accReg r) = some (accL r) := by heavy_decide

theorem pm_exec : execB ((code.drop 4842).take 57) pmS = some (pmE, .cond pmC pmLbl) := by heavy_decide

theorem pm_mask : pmE.vreg .mm12 = some (mkLanes 4 fun _ ↦ .lit nibM) := by heavy_decide

theorem pm_regs : pmE.reg .rdi = some (ad (.lit 768) (.reg .rdi)) ∧ pmE.reg .r8 = some (ad (.lit 32) (.reg .r8)) := by heavy_decide

theorem pm_writes : pmE.mem = [] := by heavy_decide

theorem pm_lbl : ProverX64V3Clmul.KeccakGkr.ProverProveLayer.code[4842]? = some (.label pmLbl) := by decide +kernel

theorem pb_acc : ∀ r < 8, wPb.S0.vreg (accReg r) = some [.lit 0, .lit 0] := by heavy_decide
theorem pb_mask : wPb.S0.vreg .mm12 = some (mkLanes 4 fun _ ↦ .lit nibM) := by heavy_decide
theorem pb_regs : wPb.S0.reg .rdi = some (.reg .rdx) ∧ wPb.S0.reg .r8 = some (.lit 0) := by heavy_decide

theorem pe_regs : wPe.S0.reg .rax = some (ad (.reg .rax) (.lit 1)) ∧ wPe.S0.reg .r13 = some (ad (.lit 2048) (.reg .r13)) := by heavy_decide

theorem p_quiet : writesWithin wPb.S0 [] = true ∧ writesWithin wPe.S0 [] = true := by heavy_decide

/-- The registers that each walk changes. -/
theorem p_keeps : keepsR paE [.rcx, .rdx, .rsi] = true ∧ keepsR wPb.S0 [.rdi, .r8] = true ∧ keepsR pmE [.rdi, .r8] = true ∧ keepsR wPw.S0 [.rsi, .rdi, .rdx] = true ∧ keepsR wPe.S0 [.rax, .r13] = true := by heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound
