module

public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Prove.Exec.G0.Cuts
public meta import ProverAsm.Prove.Exec.G0.Cuts
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# `add_root` in `cpu::prove_execution` (B2.7, piece G3)

From the commit fragment's stop (directive 3673, assembly line 104003) to the OOD fragment's start (3677, line
104009): `ProverState::add_root(960(%rsp), 2688(%rsp))`, the commitment's root into the transcript; it returns to
3677. One walk, one call.

Region `0` is the frame (2952 bytes from ghost `17`, slot `o(%rsp)` at offset `o + 8`, as `G0`). The registers
and slots the commit fragment leaves and the OOD fragment reads (`proveCommitLoc`, `proveOodLoc`): RBP the word at
`1696(%rsp)` (ghost `26`), R13 `log_inv_rate`, the word at `136` (`23`), R14 the stack's length (`43`); `log_n` at
`120` (`41`) and the stack's buffer at `160` (`39`), the numbering of G2's ghosts.
-/

namespace ProverAsm.Prove.Exec.G3

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open ProverAsm.Prove.Exec (frameSize)
open ProverAsm.Prove.Exec.G0 (keepWords)

set_option Elab.async false

@[expose] public section

/-- The registers both fragments keep: RSP, RBP, R13, R14. -/
def keepR : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .var 26), (.r13, .var 23), (.r14, .var 43)]

/-- The slots: `log_inv_rate` (`136`), RBP's word (`1696`), `log_n` (`120`), the stack's buffer (`160`). -/
def slotW : List Write :=
  [⟨0, 144, 8, .var 23⟩, ⟨0, 1704, 8, .var 26⟩, ⟨0, 128, 8, .var 41⟩, ⟨0, 168, 8, .var 39⟩]

/-- A cut of G3: the frame, `keepR`, the pushes and `slotW`. -/
def mk (i : Nat) (ret : Nat := 0) : Cut2 where
  i := i
  ret := ret
  rs := [(17, frameSize + 8)]
  regs := keepR
  words := keepWords ++ slotW
  dirty := [(0, 0, 2944)]

/-- **The commit fragment's stop** (3673); `add_root` returns to 3677. -/
def c3673 : Cut2 := mk 3673 (ret := 3677)

/-- **The OOD fragment's start** (3677). -/
def c3677 : Cut2 := mk 3677

/-- G3 jumps nowhere. -/
def jt : List (Nat × Nat) := []

/-- The cuts of G3's walk. -/
def cuts : List Nat := [3677]

sym_walk w3673 := run code jt cuts c3673.i c3673.S

/-- **`add_root(960(%rsp), 2688(%rsp))`**: no result; it writes the `ProverState`'s 288 bytes (the state and the
proof's `Vec`); the walk writes the return slot. -/
theorem w3673_ok : w3673.S0.reg .rdi = some (.ptr 0 968) ∧ w3673.S0.reg .rsi = some (.ptr 0 2696) ∧
    w3673.S0.reg .rsp = some (.ptr 0 0) ∧
    callOk2 [] [] [] c3673 c3677 1 w3673.S0 [(0, 0, 8)] [(0, 968, 1256)] [] = true := by
  decide +kernel

/-- `add_root`'s call leaf covers its writes: the frame's dirty bytes, the return slot, the `ProverState`. -/
theorem c3673_cov : (c3673.dirty ++ [(0, 0, 8)] ++ [(0, 968, 1256)]).all (covered [] (exOf [] []) c3673 c3677) =
    true := by
  decide +kernel

end

end ProverAsm.Prove.Exec.G3
