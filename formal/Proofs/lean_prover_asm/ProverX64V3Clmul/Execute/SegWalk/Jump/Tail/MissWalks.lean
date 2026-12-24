module

public import ProverX64V3Clmul.Execute.SegWalk.ErrCall
public meta import ProverX64V3Clmul.Execute.SegWalk.ErrCall.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Jump` handler (x86-64), `tail`: the logarithms' misses, the walks

`jumpD`'s miss `.LBB520_1601` (10066) and `jumpF`'s `.LBB520_1132` (10111) store `NotAGPower`
(tag `3`, the value at `536(%rsp)`, the operand's name at `544`) at `528(%rsp)` (32 bytes) and call
`ExecError::new(192(%rsp), program, pc, 528(%rsp))`; after the call (10078, 10123) `jmp
.LBB520_1586`, the error exit (9580). `ErrCall`'s path with `fb = 32`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Jump.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Execute.SegWalk.ErrCall (afterErr exitErr)

set_option Elab.async false

sym_walk wMD := run code [] [] 10066 (ErrCall.entry 32 10066 10078).S
sym_walk wMF := run code [] [] 10111 (ErrCall.entry 32 10111 10123).S
sym_walk wXD := run code [(10078, 9580)] [9580] 10078 (afterErr 32 10078).S
sym_walk wXF := run code [(10123, 9580)] [9580] 10123 (afterErr 32 10123).S

public section

/-- `jumpD`'s miss: the call of `ExecError::new`, the fault at `528(%rsp)`. -/
theorem ok_MD : ErrCall.CallOk 32 10066 10078 528 wMD.S0 := by
  constructor <;> decide +kernel
theorem ok_MF : ErrCall.CallOk 32 10111 10123 528 wMF.S0 := by
  constructor <;> decide +kernel

/-- The tag `3` the walks store at `528(%rsp)`. -/
theorem ok_MD_tag : ∀ i < 4, findWrite 0 (536 + i) wMD.S0.mem = some (.lit 3, i) := by
  decide +kernel
theorem ok_MF_tag : ∀ i < 4, findWrite 0 (536 + i) wMF.S0.mem = some (.lit 3, i) := by
  decide +kernel

theorem ok_XD : edgeOk2 [] (afterErr 32 10078) (exitErr 32 9580) 1 wXD.S0 [] = true ∧
    (afterErr 32 10078).dirty.all (covered [] [] (afterErr 32 10078) (exitErr 32 9580)) = true ∧
    wXD.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel
theorem ok_XF : edgeOk2 [] (afterErr 32 10123) (exitErr 32 9580) 1 wXF.S0 [] = true ∧
    (afterErr 32 10123).dirty.all (covered [] [] (afterErr 32 10123) (exitErr 32 9580)) = true ∧
    wXF.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel

/-- The misses' exits: a walk to 9580. -/
theorem exitD : ErrCall.ExitOk 32 10078 9580 := .inr ⟨_, _, _, wXD, ok_XD⟩
theorem exitF : ErrCall.ExitOk 32 10123 9580 := .inr ⟨_, _, _, wXF, ok_XF⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Jump.Tail
