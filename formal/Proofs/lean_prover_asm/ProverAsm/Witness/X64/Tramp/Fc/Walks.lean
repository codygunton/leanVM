module

public import ProverAsm.Witness.X64.Tramp.Fc.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Div
public meta import ProverAsm.Witness.X64.Tramp.Fc.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessWitnessClosure0

/-!
# `from_committed`'s trampoline: the walks between its cuts

Each walk from a cut (`ProverAsm.Witness.X64.Tramp.Fc.Cuts`) to the next cuts, calls and stops,
checked by the kernel. The pieces proved by their contracts (the gather, the slice, the stream
copies, `linear`, χ and ι) have no walk. The two divisions of a round's end (`div`, which the
executor does not follow) are continued from the state `step_div` leaves (`wDiv64`, `wDiv32`).
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S
sym_walk w10 := run code (jumpTable code) cuts c10.i c10.S

/-! The prologue's edges: the entry to `c10`, `c10` to the head (`head0`). -/

theorem wEntry_within : writesWithin wEntry.S0 [(0, 0, 48)] = true := by decide +kernel
theorem wEntry_edge : edgeOkF 18 σ10 entry c10 4 wEntry.S0 [(0, 0, 48)] = true := by decide +kernel
theorem wEntry_cov : (entry.dirty ++ [(0, 0, 48)]).all (covered σ10 [] entry c10) = true := by
  decide +kernel

theorem w10_within : writesWithin w10.S1 [(4, 0, 1416)] = true := by decide +kernel
theorem w10_edge : edgeOkF 18 σH c10 head0 6 w10.S1 [(4, 0, 1416)] = true := by decide +kernel
theorem w10_cov : (c10.dirty ++ [(4, 0, 1416)]).all (covered σH [] c10 head0) = true := by
  decide +kernel
sym_walk wHead := run code (jumpTable code) cuts head.i head.S

/-! The inputs' allocation: the head's walk to the call of `calloc`. -/

theorem wHead_regs : wHead.S0.reg .rsp = some (.ptr 4 0) ∧ wHead.S0.reg .rdi = some (.lit 102400) ∧
    wHead.S0.reg .rsi = some (.lit 1) := by decide +kernel
theorem wHead_within : writesWithin wHead.S0 [(4, 0, 8)] = true := by decide +kernel
theorem wHead_call : callOk2 [] [(.rax, 32)] [] head c49 9 wHead.S0 [(4, 0, 8)] [] [] = true := by
  decide +kernel
theorem wHead_cov :
    (head.dirty ++ [(4, 0, 8)] ++ []).all (covered [] (exOf [(.rax, 32)] []) head c49) = true := by
  decide +kernel

sym_walk w49 := run code (jumpTable code) cuts c49.i c49.S

/-! The inputs' allocation's check: the walk from `c49` to the gather (`c52`), or to
`handle_error`. -/

theorem w49_within : writesWithin w49.S1 [(4, 40, 48)] = true := by decide +kernel
theorem w49_edge : edgeOkF 18 σ52 c49 c52 9 w49.S1 [(4, 40, 48)] = true := by decide +kernel
theorem w49_cov : (c49.dirty ++ [(4, 40, 48)]).all (covered σ52 [] c49 c52) = true := by
  decide +kernel
theorem w49_rsp : w49.S0.reg .rsp = some (.ptr 4 8) := by decide +kernel
theorem w49_rdi : w49.S0.reg .rdi = some (.lit 8) := by decide +kernel

sym_walk w120 := run code (jumpTable code) cuts c120.i c120.S
sym_walk w141 := run code (jumpTable code) cuts c141.i c141.S
sym_walk w147 := run code (jumpTable code) cuts c147.i c147.S

/-! The slot's read and the state's allocation (`w120`), `u`'s (`w141`), the check of `u`'s
(`w147`). -/

theorem w120_within : writesWithin w120.S1 [(4, 0, 8), (4, 56, 64), (4, 88, 104)] = true := by
  decide +kernel
theorem w120_call :
    callOk2 σ141 [(.rax, 33)] [] c120 c141 9 w120.S1 [(4, 0, 8), (4, 56, 64), (4, 88, 104)] [] [] =
      true := by decide +kernel
theorem w120_cov : (c120.dirty ++ [(4, 0, 8), (4, 56, 64), (4, 88, 104)] ++ []).all
    (covered σ141 (exOf [(.rax, 33)] []) c120 c141) = true := by decide +kernel
theorem w120_regs : w120.S0.reg .rsp = some (.ptr 4 8) ∧ w120.S1.reg .rsp = some (.ptr 4 0) ∧
    w120.S1.reg .rdi = some (.lit 102400) ∧ w120.S1.reg .rsi = some (.lit 1) := by decide +kernel

theorem w141_within : writesWithin w141.S1 [(4, 0, 8), (4, 48, 56)] = true := by decide +kernel
theorem w141_call :
    callOk2 [] [(.rax, 34)] [] c141 c147 9 w141.S1 [(4, 0, 8), (4, 48, 56)] [] [] = true := by
  decide +kernel
theorem w141_cov : (c141.dirty ++ [(4, 0, 8), (4, 48, 56)] ++ []).all
    (covered [] (exOf [(.rax, 34)] []) c141 c147) = true := by decide +kernel
theorem w141_regs : w141.S0.reg .rsp = some (.ptr 4 8) ∧ w141.S1.reg .rsp = some (.ptr 4 0) ∧
    w141.S1.reg .rdi = some (.lit 102400) ∧ w141.S1.reg .rsi = some (.lit 1) := by decide +kernel
theorem w141_rdi : w141.S0.reg .rdi = some (.lit 8) := by decide +kernel

theorem w147_within : writesWithin w147.S1 [(4, 32, 40)] = true := by decide +kernel
theorem w147_edge : edgeOkF 18 [] c147 c150 9 w147.S1 [(4, 32, 40)] = true := by decide +kernel
theorem w147_cov : (c147.dirty ++ [(4, 32, 40)]).all (covered [] [] c147 c150) = true := by
  decide +kernel
theorem w147_rsp : w147.S0.reg .rsp = some (.ptr 4 8) := by decide +kernel
theorem w147_rdi : w147.S0.reg .rdi = some (.lit 8) := by decide +kernel

sym_walk w653 := run code (jumpTable code) cuts c653.i c653.S

/-! After the slice: the task plus one into the frame. -/

theorem w653_within : writesWithin w653.S0 [(4, 176, 184)] = true := by decide +kernel
theorem w653_edge : edgeOkF 18 [] c653 c654 9 w653.S0 [(4, 176, 184)] = true := by decide +kernel
theorem w653_cov : (c653.dirty ++ [(4, 176, 184)]).all (covered [] [] c653 c654) = true := by
  decide +kernel

sym_walk w694 := run code (jumpTable code) cuts c694.i c694.S

/-! The first `lanes` call. -/

theorem w694_within : writesWithin w694.S0 [(4, 0, 8)] = true := by decide +kernel
theorem w694_call : callOk2 [] [] [] c694 c696 9 w694.S0 [(4, 0, 8)] [] [] = true := by
  decide +kernel
theorem w694_cov : (c694.dirty ++ [(4, 0, 8)] ++ []).all (covered [] (exOf [] []) c694 c696) =
    true := by decide +kernel
theorem w694_regs : w694.S0.reg .rsp = some (.ptr 4 0) ∧ w694.S0.reg .rdi = some (.var 33) := by
  decide +kernel

sym_walk w696 := run code (jumpTable code) cuts c696.i c696.S

/-! To the round loop. -/

theorem w696_within :
    writesWithin w696.S0 [(4, 104, 112), (4, 136, 144), (4, 184, 208), (4, 232, 240)] = true := by
  decide +kernel
theorem w696_edge : edgeOkF 18 σ725 c696 c725 9 w696.S0
    [(4, 104, 112), (4, 136, 144), (4, 184, 208), (4, 232, 240)] = true := by decide +kernel
theorem w696_cov : (c696.dirty ++ [(4, 104, 112), (4, 136, 144), (4, 184, 208), (4, 232, 240)]).all
    (covered σ725 [] c696 c725) = true := by decide +kernel

sym_walk w853 := run code (jumpTable code) cuts c853.i c853.S

/-! A round's end: on to the next round, or to the frees; the divisions' states. -/

theorem w853_within : writesWithin w853.S0 [(4, 104, 112), (4, 200, 208)] = true := by
  decide +kernel
theorem w853_edge27 : edgeOkF 18 [] c853 c27 9 w853.S0 [(4, 104, 112), (4, 200, 208)] = true := by
  decide +kernel
theorem w853_edge725 : edgeOkF 18 σNext c853 c725 9 w853.S0 [(4, 104, 112), (4, 200, 208)] =
    true := by decide +kernel
theorem w853_cov27 : (c853.dirty ++ [(4, 104, 112), (4, 200, 208)]).all (covered [] [] c853 c27) =
    true := by decide +kernel
theorem w853_cov725 : (c853.dirty ++ [(4, 104, 112), (4, 200, 208)]).all
    (covered σNext [] c853 c725) = true := by decide +kernel

sym_walk w879 := run code (jumpTable code) cuts c879.i c879.S

theorem w879_within : writesWithin w879.S0 [(4, 104, 112), (4, 200, 208)] = true := by
  decide +kernel
theorem w879_edge27 : edgeOkF 18 [] c879 c27 9 w879.S0 [(4, 104, 112), (4, 200, 208)] = true := by
  decide +kernel
theorem w879_edge725 : edgeOkF 18 σNext c879 c725 9 w879.S0 [(4, 104, 112), (4, 200, 208)] =
    true := by decide +kernel
theorem w879_cov27 : (c879.dirty ++ [(4, 104, 112), (4, 200, 208)]).all (covered [] [] c879 c27) =
    true := by decide +kernel
theorem w879_cov725 : (c879.dirty ++ [(4, 104, 112), (4, 200, 208)]).all
    (covered σNext [] c879 c725) = true := by decide +kernel

sym_walk w27 := run code (jumpTable code) cuts c27.i c27.S
sym_walk w35 := run code (jumpTable code) cuts c35.i c35.S
sym_walk w37 := run code (jumpTable code) cuts c37.i c37.S

/-! The three frees: `u`, the state, the inputs. -/

theorem w27_call : callOk2 [] [] [] c27 c35 9 w27.S0 [(4, 0, 8)] [] [] = true := by decide +kernel
theorem w27_chk : writesWithin w27.S0 [(4, 0, 8)] = true ∧ w27.S0.reg .rsp = some (.ptr 4 0) ∧
    w27.S0.reg .rdi = some (.var 34) ∧
    (c27.dirty ++ [(4, 0, 8)] ++ []).all (covered [] (exOf [] []) c27 c35) = true := by
  decide +kernel
theorem w35_call : callOk2 [] [] [] c35 c37 9 w35.S0 [(4, 0, 8)] [] [] = true := by decide +kernel
theorem w35_chk : writesWithin w35.S0 [(4, 0, 8)] = true ∧ w35.S0.reg .rsp = some (.ptr 4 0) ∧
    w35.S0.reg .rdi = some (.var 33) ∧
    (c35.dirty ++ [(4, 0, 8)] ++ []).all (covered [] (exOf [] []) c35 c37) = true := by
  decide +kernel
theorem w37_call : callOk2 [] [] [] c37 c39 9 w37.S0 [(4, 0, 8)] [] [] = true := by decide +kernel
theorem w37_chk : writesWithin w37.S0 [(4, 0, 8)] = true ∧ w37.S0.reg .rsp = some (.ptr 4 0) ∧
    w37.S0.reg .rdi = some (.var 32) ∧
    (c37.dirty ++ [(4, 0, 8)] ++ []).all (covered [] (exOf [] []) c37 c39) = true := by
  decide +kernel

sym_walk w39 := run code (jumpTable code) cuts c39.i c39.S

/-! A task's end: the next task's head, or the epilogue. -/

theorem w39_within : writesWithin w39.S0 [(4, 72, 80)] = true := by decide +kernel
theorem w39_edge44 : edgeOkF 18 σ39 c39 head 9 w39.S0 [(4, 72, 80)] = true := by decide +kernel
theorem w39_edge880 : edgeOkF 18 σ39 c39 c880 9 w39.S0 [(4, 72, 80)] = true := by decide +kernel
theorem w39_cov44 : (c39.dirty ++ [(4, 72, 80)]).all (covered σ39 [] c39 head) = true := by
  decide +kernel
theorem w39_cov880 : (c39.dirty ++ [(4, 72, 80)]).all (covered σ39 [] c39 c880) = true := by
  decide +kernel

sym_walk w880 := run code (jumpTable code) cuts c880.i c880.S

theorem w880_exit : exitOk 48 c880.toCut w880.S0 (.var 16) [] = true ∧
    writesWithin w880.S0 [] = true := by decide +kernel

/-- The state after a division of a round's end: RAX and RDX ghosts `47` and `48`. -/
def afterDiv (S : SState) : SState :=
  ((S.setReg .rax (some (.var 47))).setReg .rdx (some (.var 48))).setFlags unknownFlags

sym_walk wDiv64 := run code (jumpTable code) cuts 864 (afterDiv w853.S2)
sym_walk wDiv32 := run code (jumpTable code) cuts 871 (afterDiv w853.S1)

/-! A round's end's divisions: the dividend, the divisor and the high half at each, the
directives; after each, the edges to the next round and to the frees, and the `lanes` call. -/

theorem w853_div : w853.S1.reg .rax = some (.un .trunc .W32 (.var 38)) ∧
    w853.S1.reg .rcx = some (.var 37) ∧ w853.S1.reg .rdx = some (.lit 0) ∧
    w853.S2.reg .rax = some (.var 38) ∧ w853.S2.reg .rcx = some (.var 37) ∧
    w853.S2.reg .rdx = some (.lit 0) := by decide +kernel
theorem code_863 : code[863]? = some (divDir .W64 .rcx) := by decide +kernel
theorem code_870 : code[870]? = some (divDir .W32 .rcx) := by decide +kernel

theorem wDiv64_chk : writesWithin wDiv64.S0 [(4, 104, 112), (4, 200, 208)] = true ∧
    edgeOkF 18 [] c853 c27 9 wDiv64.S0 [(4, 104, 112), (4, 200, 208)] = true ∧
    edgeOkF 18 σNext c853 c725 9 wDiv64.S0 [(4, 104, 112), (4, 200, 208)] = true ∧
    (c853.dirty ++ [(4, 104, 112), (4, 200, 208)]).all (covered [] [] c853 c27) = true ∧
    (c853.dirty ++ [(4, 104, 112), (4, 200, 208)]).all (covered σNext [] c853 c725) = true := by
  decide +kernel
theorem wDiv64_call : writesWithin wDiv64.S1 [(4, 0, 8)] = true ∧
    callOk2 [] [] [] c853 c879 9 wDiv64.S1 [(4, 0, 8)] [] [] = true ∧
    (c853.dirty ++ [(4, 0, 8)] ++ []).all (covered [] (exOf [] []) c853 c879) = true ∧
    wDiv64.S1.reg .rsp = some (.ptr 4 0) ∧ wDiv64.S1.reg .rdi = some (.var 33) := by
  decide +kernel
theorem wDiv32_chk : writesWithin wDiv32.S0 [(4, 104, 112), (4, 200, 208)] = true ∧
    edgeOkF 18 [] c853 c27 9 wDiv32.S0 [(4, 104, 112), (4, 200, 208)] = true ∧
    edgeOkF 18 σNext c853 c725 9 wDiv32.S0 [(4, 104, 112), (4, 200, 208)] = true ∧
    (c853.dirty ++ [(4, 104, 112), (4, 200, 208)]).all (covered [] [] c853 c27) = true ∧
    (c853.dirty ++ [(4, 104, 112), (4, 200, 208)]).all (covered σNext [] c853 c725) = true := by
  decide +kernel
theorem wDiv32_call : writesWithin wDiv32.S1 [(4, 0, 8)] = true ∧
    callOk2 [] [] [] c853 c879 9 wDiv32.S1 [(4, 0, 8)] [] [] = true ∧
    (c853.dirty ++ [(4, 0, 8)] ++ []).all (covered [] (exOf [] []) c853 c879) = true ∧
    wDiv32.S1.reg .rsp = some (.ptr 4 0) ∧ wDiv32.S1.reg .rdi = some (.var 33) := by
  decide +kernel

end

end ProverAsm.Witness.X64.Tramp.Fc
