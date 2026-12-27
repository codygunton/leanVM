module

public import ProverAsm.Transcript.X64Tier.Init.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Transcript.X64Tier.Init.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# `ProverState::new` inlined into `cpu::prove_execution`: the walks

- `w0` from `c0`: the seed's state at `480(%rsp)`, to the call of `duplex`;
- `wD` from `cD`: the state moved to `960(%rsp)`, the empty proof and openings, to the stop (3004).
-/

namespace ProverAsm.Transcript.X64Tier.Init

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

sym_walk w0 := run code jt cuts c0.i c0.S
sym_walk wD := run code jt cuts cD.i cD.S

/-! ## The first walk's facts -/

/-- `duplex`'s call leaf: its arguments, RSP the return slot, the callee-saved registers kept. -/
theorem w0_regs : w0.S0.reg .rdi = some (.ptr 0 1352) ∧ w0.S0.reg .rsi = some (.ptr 0 488) ∧
    w0.S0.reg .rsp = some (.ptr 0 0) ∧ w0.S0.reg .rbp = some (.ptr 1 (-184)) ∧
    ∀ q ∈ savedR, w0.S0.reg q.1 = some q.2 := by
  decide +kernel

/-- The seed's word `t` from the state's byte 32: a lane of the IV or of the public input, or zero. -/
def seedS (t : Nat) : Sym := if t < 8 then .var (20 + t) else .lit 0

/-- The seed's state at `480(%rsp)`: a zero tag, then its 25 lanes and its count. -/
theorem w0_seed : (∀ i < 8, findWrite 0 (480 + 8 + i) w0.S0.mem = some (.lit 0, i)) ∧
    ∀ t < 26, ∀ i < 8, findWrite 0 (512 + 8 * t + 8 + i) w0.S0.mem = some (seedS t, i) := by
  decide +kernel

/-- The words the code after the fragment reads: `(offset from RSP, value)`. -/
def slotS : List (Nat × Sym) :=
  [(896, .var 8), (904, .var 27), (912, .var 24), (1336, .var 25), (128, .var 26), (112, .ptr 0 1352),
    (144, .ptr 0 488)]

theorem w0_slots : ∀ w ∈ slotS, ∀ i < 8, findWrite 0 (w.1 + 8 + i) w0.S0.mem = some (w.2, i) := by
  decide +kernel

/-- What `w0` writes: the return slot and frame slots. -/
def lim0 : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 120, 128), (0, 136, 144), (0, 152, 160), (0, 488, 728), (0, 904, 928), (0, 1344, 1352)]

theorem w0_writes : writesWithin w0.S0 lim0 = true := by
  decide +kernel

/-! ## The second walk's facts -/

/-- The stop's leaf: RSP and the callee-saved registers kept. -/
theorem wD_regs : wD.S0.reg .rsp = some (.ptr 0 8) ∧ wD.S0.reg .rbp = some (.var Reg64.rbp.idx) ∧
    ∀ q ∈ savedR, wD.S0.reg q.1 = some q.2 := by
  decide +kernel

/-- The state's word `t` is copied from `480(%rsp)` to `960(%rsp)`. -/
theorem wD_state : ∀ t < 30, ∀ i < 8,
    findWrite 0 (960 + 8 * t + 8 + i) wD.S0.mem = some (.load 0 (488 + 8 * t) 8, i) := by
  decide +kernel

/-- The proof's and the openings' empty `Vec`s: `(offset from RSP, value)`. -/
def vecS : List (Nat × Nat) := [(1200, 0), (1208, 1), (1216, 0), (1224, 0), (1232, 8), (1240, 0)]

theorem wD_vecs : ∀ w ∈ vecS, ∀ i < 8, findWrite 0 (w.1 + 8 + i) wD.S0.mem = some (.lit w.2, i) := by
  decide +kernel

/-- What `wD` writes: the `ProverState`. -/
theorem wD_writes : writesWithin wD.S0 [(0, 968, 1256)] = true := by
  decide +kernel

end

end ProverAsm.Transcript.X64Tier.Init
