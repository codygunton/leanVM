module

public import Elf.X64.Sym.Cfg.At2

/-!
# The window functions of `verifier::keccak`: their code

`output_word_windows` and `input_word_windows` are used by their addresses only, as `weights_of`'s argument. Their code is written out here (`outputWindowsCode`, `inputWindowsCode`), with the cut of its walk.
-/

namespace ProverAsm.Verifier.X64

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-- `output_word_windows`, `input_word_windows` and their tables. -/
def outputWindowsLabel : Label := "_RNvNtCs2L9M1WNSt1a_8verifier6keccak19output_word_windows"
def inputWindowsLabel : Label := "_RNvNtCs2L9M1WNSt1a_8verifier6keccak18input_word_windows"
def outputWindowsTab : Label := "_RNvNtCs2L9M1WNSt1a_8verifier6keccak14OUTPUT_WINDOWS"
def inputWindowsTab : Label := "_RNvNtCs2L9M1WNSt1a_8verifier6keccak13INPUT_WINDOWS"

/-- The code of both: the function `sym` with the table `tab` of `n` words, its panics at the labels `l3` and `l4`. -/
def windowsCode (sym tab l3 l4 : Label) (n : Nat) : List Directive :=
  [.label sym,
  (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rdi .W64)) (.imm (.int64 (Int64.ofNat (n - 1))))))),
  (.instr (.regular .W64 .W64 (.jcc .a l3))),
  (.instr (.regular .W64 .W64 (.lea (.low .rax .W64) (.mk (some .rip) none (.sub (.label tab) .after_current_instruction) none)))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.mem (.mk (some (.reg .rax)) (some (.mk .rdi .W64)) (.int64 (Int64.ofNat (64 * n))) none))))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rsi .W64)) (.imm (.int64 3))))),
  (.instr (.regular .W64 .W64 (.jcc .nc l4))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .rdi .W64)) (.imm8 (.int64 6))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rdi .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .rsi .W64)))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .rcx .W64))))),
  (.instr (.regular .W64 .W64 .ret)),
  .label l4,
  (.instr (.regular .W64 .W64 (.lea (.low .rcx .W64) (.mk (some .rip) none (.sub (.label ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.101") .after_current_instruction) none)))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .rdx .W32)) (.imm (.int64 2))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .rdi .W32)) (.regOrMem (.reg (.low .rdi .W32)))))),
  (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label "_RNvNtNtCskADBYZwJmSU_4core5slice5index16slice_index_fail") .after_current_instruction))))),
  .label l3,
  (.instr (.regular .W64 .W64 (.lea (.low .rdx .W64) (.mk (some .rip) none (.sub (.label ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.100") .after_current_instruction) none)))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .rsi .W32)) (.imm (.int64 (Int64.ofNat n)))))),
  (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label "_RNvNtCskADBYZwJmSU_4core9panicking18panic_bounds_check") .after_current_instruction)))))]

def outputWindowsCode : List Directive := windowsCode outputWindowsLabel outputWindowsTab ".LKeccakOutputWordWindows_3" ".LKeccakOutputWordWindows_4" 36
def inputWindowsCode : List Directive := windowsCode inputWindowsLabel inputWindowsTab ".LKeccakInputWordWindows_3" ".LKeccakInputWordWindows_4" 27

/-- The entry's cut: the frame, and the table of `n` words; the word is below `n`. -/
def wcut (tab : Label) (n : Nat) : Cut2 := Cut2.entry 8 [] [(tab, 72 * n)] [] 0 [1] [(.var 5, n)]

end

end ProverAsm.Verifier.X64
