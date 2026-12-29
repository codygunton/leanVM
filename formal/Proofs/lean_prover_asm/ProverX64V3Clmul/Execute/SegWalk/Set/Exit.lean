module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Exits
public meta import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.HeadWalk
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Segment>`'s `Set` handler (x86-64): its error exit to the walk's

`.LBB520_1667` (10452) copies the error at `192(%rsp)` to the result: its first word from RAX,
its `u32` at `8` from the word at `64(%rsp)` (`ErrExitRegs`, `ErrRegsW`), the rest from the
frame's `204..296`; then it goes on to the walk's error exit (10251). `exit_10452`: it is
`ExitOk`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Set

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.Loop
open ProverX64V3Clmul.Execute.SegWalk.Arith (RegExitS res_regs get_of_wordAt byteOf_trunc32)

@[expose] public section

/-- The exit's jump: `.LBB520_1667`'s to `.LBB520_1616` (10463 to 10251). -/
def exitJt : List (Nat × Nat) := [(10463, 10251)]

end

set_option Elab.async false

sym_walk wx10452 := run code exitJt [10251] 10452 hSA

public section

theorem wx10452_leaves :
    run code exitJt [10251] 10452 hSA = some [⟨[], wx10452.S0, .at 10251⟩] := by
  rw [wx10452]

theorem wx10452_S0 : RegExitS wx10452.S0 .rax (.un .trunc .W32 (.load 0 72 8)) := by
  decide +kernel

variable [Host] {E : RunCfg} {k : Nat}

/-- **`.LBB520_1667` reaches the walk's error exit.** -/
theorem exit_10452 (hE : E.Ok) (hpl : Placed code k) : ExitOk E k 10452 [] := by
  obtain ⟨-, -, -, hww, hrsp, hr15⟩ := wx10452_S0
  refine exit_of_leaf hE hpl [] wx10452_leaves hrsp hr15 hww fun c s oc m m' hR h hregs hm ↦ ?_
  obtain ⟨h192, v, h200, h64⟩ := hregs
  rw [hR] at h192 h200 h64
  refine res_regs h hm wx10452_S0 h192 fun i hi ↦ ?_
  have hb0 : (c.env m [] [] 0).base 0 = c.R - 8#64 := Ctx.env_base c.loopRegs_frame
  have hm0 : (c.env m [] [] 0).mem0 = m.dmem := rfl
  have h64' : WordAt (c.env m [] [] 0).mem0 (c.R - 8#64 + BitVec.ofNat 64 72) 8 v := by
    rw [hm0, show (72 : Nat) = 64 + 8 from rfl, c.slot_eq]
    exact h64
  have hld : (c.env m [] [] 0).load 0 72 8 = BitVec.ofNat 64 v := LoopEnv.load_of_wordAt hb0 h64'
  have hv32 := lt_of_wordAt4 h200
  show some (Sym.byteOf (UnOp.apply .trunc .W32 ((c.env m [] [] 0).load 0 72 8)) i) = _
  rw [hld, byteOf_trunc32, get_of_wordAt h200 hi, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : v < 2 ^ 64), Nat.mod_eq_of_lt hv32]

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Set.exit_10452

end ProverX64V3Clmul.Execute.SegWalk.Set
