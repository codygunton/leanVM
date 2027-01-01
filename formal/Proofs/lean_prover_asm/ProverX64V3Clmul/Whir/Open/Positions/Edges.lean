module

public import ProverX64V3Clmul.Whir.Open.Positions.Checks
import all ProverX64V3Clmul.Whir.Open.Positions.Checks
public import ProverX64V3Clmul.Whir.Open.HeapWalk.Grow
public import ProverX64V3Clmul.Ntt.Transpose.Contract
import ProverAsm.Heavy

/-!
# `CutTree::group_positions`: the edges' checks

`σI`: the ghosts of the next cut, from a path of the walk at `I`. `eI…`: the kernel's check that the path's state is the next cut's. `rI…`, `fI…`: a register, or a word that the path writes.
-/

namespace ProverX64V3Clmul.Whir.Open.Positions

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk

set_option Elab.async false

@[expose] public section

/-- A group's first leaf, and its end. -/
def lo : Sym := .bin .shl .W64 (.load 3 0 8) (.var 19)
def up : Sym := .bin .shl .W64 (.bin .add .W64 (.load 3 0 8) (.lit 1)) (.var 19)

/-- The leaves of the first group after its first one, as `saturating_sub` has them. -/
def dS : Sym := .ite (.cmp .ult .W64 (.var 27) (.bin .add .W64 (.var 26) (.lit 1))) (.lit 0) (.bin .sub .W64 (.var 27) (.bin .add .W64 (.var 26) (.lit 1)))

/-- The first capacity less one, and the block's bytes. -/
def mS : Sym := .ite (.not (.cmp .ult .W64 dS (.lit 4))) dS (.lit 3)
def zS : Sym := .bin .add .W64 (.bin .mul .W64 mS (.lit 8)) (.lit 8)

def nx : Sym := .bin .add .W64 (.var 32) (.lit 1)
def pl : Sym := .bin .add .W64 (.var 24) (.bin .mul .W64 (.var 25) (.lit 8))

theorem e0 : callC 128 [] [] c0 c12 w0.S0 [] [(0, 48, 72)] [(0, 48, 20), (0, 56, 21), (0, 64, 22)] = true := by decide +kernel
theorem r0a : w0.S0.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem r0b : w0.S0.reg .rdi = some (.ptr 0 48) := by decide +kernel
theorem r0c : w0.S0.reg .rsi = some (.var 4) := by decide +kernel
theorem r0d : w0.S0.reg .rcx = some (.var 2) := by decide +kernel
theorem r0e : w0.S0.reg .rdx = some (.var 3) := by decide +kernel
theorem e12 : edgeC 128 [(19, .bin .and .W32 (.var 4) (.lit 63))] c12 c17 w12.S1 = true := by decide +kernel
theorem e17 : edgeC 128 [(26, lo), (27, up), (28, .bin .add .W64 (.var 21) (.lit 8))] c17 c61 w17.S2 = true := by decide +kernel
theorem e61 : callC 128 [(33, mS), (35, zS)] [(.rax, 24)] c61 c89 w61.S1 [] [] = true := by decide +kernel
theorem r61a : w61.S1.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem r61b : w61.S1.reg .rdi = some zS := by decide +kernel
theorem r61c : c89.S.reg .rsp = some (.ptr 0 (8 : Nat)) := by decide +kernel
theorem e89a : edgeC 128 [] c89 c79 w89.S0 = true := by decide +kernel
theorem r79 : w79.S0.reg .rdi = some (.lit 8) := by decide +kernel
theorem e89 : edgeC 128 [] c89 c93 w89.S1 = true := by decide +kernel
theorem e93 : edgeC 128 [(23, .bin .add .W64 (.var 33) (.lit 1)), (25, .lit 1), (26, .bin .add .W64 (.var 26) (.lit 1)), (29, .bin .add .W64 (.var 21) (.bin .mul .W64 (.var 22) (.lit 8)))] c93 c110 w93.S0
    [(3, 0, 8)] = true := by decide +kernel
theorem f93 : ∀ t < 8, findWrite 3 (0 + t) w93.S0.mem = some (.var 26, t) := by decide +kernel
theorem e110a : edgeC 128 [] c110 c152 w110.S0 = true := by decide +kernel
theorem e110b : edgeC 128 [(30, .var 28)] c110 c133 w110.S0 = true := by decide +kernel
theorem e110c : edgeC 128 [(32, .var 26)] c110 c114 w110.S1 = true := by decide +kernel
theorem e114a : edgeC 128 [(26, nx), (31, pl)] c114 c106 w114.S0 = true := by decide +kernel
theorem e114b : callC 128 [] [] c114 c128 w114.S1 [] [(0, 8, 24)] [(0, 8, 23), (0, 16, 24)] = true := by decide +kernel
theorem r114a : w114.S1.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem r114b : w114.S1.reg .rdi = some (.ptr 0 8) := by decide +kernel
theorem r114c : w114.S1.reg .rsi = some (.var 25) := by decide +kernel
theorem r114d : w114.S1.reg .rdx = some (.ite (.cmp .ult .W64 (.var 27) nx) (.bin .add .W64 (.lit 0) (.lit 1)) (.bin .add .W64 (.bin .sub .W64 (.var 27) nx) (.lit 1))) := by decide +kernel
theorem r114e : w114.S1.reg .rcx = some (.lit 8) := by decide +kernel
theorem r114f : w114.S1.reg .r8 = some (.lit 8) := by decide +kernel
theorem k114a : ∀ i < 8, findWrite 0 (8 + i) w114.S1.mem = none := by decide +kernel
theorem k114b : ∀ i < 8, findWrite 0 (16 + i) w114.S1.mem = none := by decide +kernel
/-- `do_reserve_and_handle`'s label, as the code calls it. -/
theorem l114 : ProverX64V3Clmul.Ntt.Transpose.pcsReserveSym =
    "_RINvNvMs2_NtCsgFX3jaOk65H_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs1Q7I9Pn6ABD_14pcs_x86v3clmul" := by decide +kernel
theorem e128 : edgeC 128 [(26, nx), (31, pl)] c128 c106 w128.S0 = true := by decide +kernel
theorem e106 : edgeC 128 [(25, .bin .add .W64 (.var 25) (.lit 1))] c106 c110 w106.S0 [(3, 0, 8)] = true := by decide +kernel
theorem f106 : ∀ t < 8, findWrite 3 (0 + t) w106.S0.mem = some (.var 32, t) := by decide +kernel
theorem e133 : edgeC 128 [(32, lo), (27, up), (28, .bin .add .W64 (.lit 8) (.var 28))] c133 c114 w133.S0 = true := by decide +kernel
theorem e152 : tailOk 128 c152 w152.S0 [(3, 0, 24)] = true := by decide +kernel
theorem r152 : w152.S0.reg .rdi = some (.var 21) := by decide +kernel
theorem f152a : ∀ t < 8, findWrite 3 (0 + t) w152.S0.mem = some (.var 23, t) := by decide +kernel
theorem f152b : ∀ t < 8, findWrite 3 (8 + t) w152.S0.mem = some (.var 24, t) := by decide +kernel
theorem f152c : ∀ t < 8, findWrite 3 (16 + t) w152.S0.mem = some (.var 25, t) := by decide +kernel

end

end ProverX64V3Clmul.Whir.Open.Positions
