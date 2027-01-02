module

public import Elf.X64.Sym.Cfg.At2
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Verifier.KeccakInputWordWindows
public import Bridge.ProverX64V3Clmul.Code.Verifier.KeccakOutputWordWindows
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.At2
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.KeccakInputWordWindows
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.KeccakOutputWordWindows

/-!
# The window functions of `verifier::keccak`: their walks

`output_word_windows` and `input_word_windows` are used by their addresses only, as `weights_of`'s argument. Each has one cut, its entry (`wcut`), and one walk.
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

/-- The entry's cut: the frame, and the table of `n` words; the word is below `n`. -/
def wcut (tab : Label) (n : Nat) : Cut2 := Cut2.entry 8 [] [(tab, 72 * n)] [] 0 [1] [(.var 5, n)]

sym_walk wOut := run ProverX64V3Clmul.Verifier.KeccakOutputWordWindows.code (jumpTable ProverX64V3Clmul.Verifier.KeccakOutputWordWindows.code) [] 0 (wcut outputWindowsTab 36).S
sym_walk wIn := run ProverX64V3Clmul.Verifier.KeccakInputWordWindows.code (jumpTable ProverX64V3Clmul.Verifier.KeccakInputWordWindows.code) [] 0 (wcut inputWindowsTab 27).S

/-- The panics' conditions: the word is not below `n`; its number of windows is not below 3. -/
def hiC (n : Nat) : SBool := .and (.not (.cmp .ult .W64 (.var 5) (.lit (n - 1)))) (.not (.cmp .eq .W64 (.var 5) (.lit (n - 1))))
def lenS (n : Nat) : Sym := .loadx 1 (64 * n) (.bin .mul .W64 (.var 5) (.lit 8)) 8
def lenC (n : Nat) : SBool := .not (.cmp .ult .W64 (lenS n) (.lit 3))

end

public section

theorem out_exit : exitOk 8 (wcut outputWindowsTab 36).toCut wOut.S2 (.var 16) [(0, 0, 8)] = true := by decide +kernel
theorem out_rax : wOut.S2.reg .rax = some (.bin .add .W64 (.bin .shl .W64 (.var 5) (.lit 6)) (.label outputWindowsTab)) := by decide +kernel
theorem out_rdx : wOut.S2.reg .rdx = some (lenS 36) := by decide +kernel
theorem in_exit : exitOk 8 (wcut inputWindowsTab 27).toCut wIn.S2 (.var 16) [(0, 0, 8)] = true := by decide +kernel
theorem in_rax : wIn.S2.reg .rax = some (.bin .add .W64 (.bin .shl .W64 (.var 5) (.lit 6)) (.label inputWindowsTab)) := by decide +kernel
theorem in_rdx : wIn.S2.reg .rdx = some (lenS 27) := by decide +kernel

end

end ProverAsm.Verifier.X64
