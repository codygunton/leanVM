module

public import ProverAsm.Witness.X64.Glue.Announce.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Witness.X64.Glue.Announce.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# The announce chain's walks between its cuts (`ProverAsm.Witness.X64.Glue.Announce.Cuts`), and their edges

One walk from each cut. `w0` calls the seed's `duplex`; `wD1` (from `cD1`) pushes the first scalar's lanes and calls
`do_reserve_and_handle`; `wR j` (from `cR j`) goes to scalar `j`'s push; `wM j` (from `cM j`) pushes the scalar and
goes to the next push or calls `do_reserve_and_handle` (`wM4`: the fifth scalar's `duplex`; `wM8`: the stop);
`wD2` (from `cD2`) as `wM j`. Each edge is checked by the kernel (`decide +kernel`).
-/

namespace ProverAsm.Witness.X64.Glue.Announce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-- The walks' writes: the dirty ranges and the slot. -/
def limW : List (Nat × Nat × Nat) := dirtyF ++ [(3, 0, 24)]

/-- The memory results of `do_reserve_and_handle` on the proof's `Vec`: its capacity (ghost 50) and block (21). -/
def resV : List (Nat × Nat × Nat) := [(0, 1208, 50), (0, 1216, 21)]

/-- The slot of scalar `j` as region 3's base: the block's `24 (j - 1)` bytes on. -/
def σS (j : Nat) : List (Nat × Sym) :=
  [(20, if j = 1 then .var 21 else .bin .add .W64 (.var 21) (.lit (24 * (j - 1))))]

sym_walk w0 := run code jt cuts c0.i c0.S
sym_walk wD1 := run code jt cuts cD1.i cD1.S
sym_walk wD2 := run code jt cuts cD2.i cD2.S

sym_walk wM1 := run code jt cuts (cM 1).i (cM 1).S
sym_walk wR1 := run code jt cuts (cR 1).i (cR 1).S
sym_walk wM2 := run code jt cuts (cM 2).i (cM 2).S
sym_walk wR2 := run code jt cuts (cR 2).i (cR 2).S
sym_walk wM3 := run code jt cuts (cM 3).i (cM 3).S
sym_walk wR3 := run code jt cuts (cR 3).i (cR 3).S
sym_walk wM4 := run code jt cuts (cM 4).i (cM 4).S
sym_walk wR4 := run code jt cuts (cR 4).i (cR 4).S
sym_walk wM5 := run code jt cuts (cM 5).i (cM 5).S
sym_walk wR5 := run code jt cuts (cR 5).i (cR 5).S
sym_walk wM6 := run code jt cuts (cM 6).i (cM 6).S
sym_walk wR6 := run code jt cuts (cR 6).i (cR 6).S
sym_walk wM7 := run code jt cuts (cM 7).i (cM 7).S
sym_walk wR7 := run code jt cuts (cR 7).i (cR 7).S
sym_walk wM8 := run code jt cuts (cM 8).i (cM 8).S
sym_walk wR8 := run code jt cuts (cR 8).i (cR 8).S

/-! ## The edges -/

theorem w0_call : callOk2 [] [] (stRes 480 64) c0 cD1r 3 w0.S0 limW [(0, 488, 728), (0, 1352, 1376)] [] = true := by
  decide +kernel
theorem wD1_call : callOk2 [] [] resV cD1 (cR 1) 3 wD1.S0 limW [(0, 1208, 1224)] [] = true := by
  decide +kernel
theorem wR1_edge : edgeOkF 18 (σS 1) (cR 1) (cM 1) 3 wR1.S0 limW = true := by
  decide +kernel
theorem wR2_edge : edgeOkF 18 (σS 2) (cR 2) (cM 2) 3 wR2.S0 limW = true := by
  decide +kernel
theorem wR3_edge : edgeOkF 18 (σS 3) (cR 3) (cM 3) 3 wR3.S0 limW = true := by
  decide +kernel
theorem wR4_edge : edgeOkF 18 (σS 4) (cR 4) (cM 4) 3 wR4.S0 limW = true := by
  decide +kernel
theorem wR5_edge : edgeOkF 18 (σS 5) (cR 5) (cM 5) 3 wR5.S0 limW = true := by
  decide +kernel
theorem wR6_edge : edgeOkF 18 (σS 6) (cR 6) (cM 6) 3 wR6.S0 limW = true := by
  decide +kernel
theorem wR7_edge : edgeOkF 18 (σS 7) (cR 7) (cM 7) 3 wR7.S0 limW = true := by
  decide +kernel
theorem wR8_edge : edgeOkF 18 (σS 8) (cR 8) (cM 8) 3 wR8.S0 limW = true := by
  decide +kernel
theorem wM1_call : callOk2 [] [] resV (cM 1) (cR 2) 3 wM1.S0 limW [(0, 1208, 1224), (3, 0, 24)] [] = true := by
  decide +kernel
theorem wM1_edge : edgeOkF 18 (σS 2) (cM 1) (cM 2) 3 wM1.S1 limW = true := by
  decide +kernel
theorem wM2_call : callOk2 [] [] resV (cM 2) (cR 3) 3 wM2.S0 limW [(0, 1208, 1224), (3, 0, 24)] [] = true := by
  decide +kernel
theorem wM2_edge : edgeOkF 18 (σS 3) (cM 2) (cM 3) 3 wM2.S1 limW = true := by
  decide +kernel
theorem wM3_call : callOk2 [] [] resV (cM 3) (cR 4) 3 wM3.S0 limW [(0, 1208, 1224), (3, 0, 24)] [] = true := by
  decide +kernel
theorem wM3_edge : edgeOkF 18 (σS 4) (cM 3) (cM 4) 3 wM3.S1 limW = true := by
  decide +kernel
theorem wM5_call : callOk2 [] [] resV (cM 5) (cR 6) 3 wM5.S0 limW [(0, 1208, 1224), (3, 0, 24)] [] = true := by
  decide +kernel
theorem wM5_edge : edgeOkF 18 (σS 6) (cM 5) (cM 6) 3 wM5.S1 limW = true := by
  decide +kernel
theorem wM6_call : callOk2 [] [] resV (cM 6) (cR 7) 3 wM6.S0 limW [(0, 1208, 1224), (3, 0, 24)] [] = true := by
  decide +kernel
theorem wM6_edge : edgeOkF 18 (σS 7) (cM 6) (cM 7) 3 wM6.S1 limW = true := by
  decide +kernel
theorem wM7_call : callOk2 [] [] resV (cM 7) (cR 8) 3 wM7.S0 limW [(0, 1208, 1224), (3, 0, 24)] [] = true := by
  decide +kernel
theorem wM7_edge : edgeOkF 18 (σS 8) (cM 7) (cM 8) 3 wM7.S1 limW = true := by
  decide +kernel
theorem wM4_call : callOk2 [] [] (stRes 960 94) (cM 4) cD2r 3 wM4.S0 limW [(0, 968, 1208), (0, 488, 512)] [] = true := by
  decide +kernel
theorem wD2_call : callOk2 [] [] resV cD2 (cR 5) 3 wD2.S0 limW [(0, 1208, 1224)] [] = true := by
  decide +kernel
theorem wD2_edge : edgeOkF 18 (σS 5) cD2 (cM 5) 3 wD2.S1 limW = true := by
  decide +kernel
theorem wM8_edge : edgeOkF 18 [] (cM 8) cE 3 wM8.S0 limW = true := by
  decide +kernel

/-! ## The leaves' facts -/

/-- The seed's lanes as the walk stores them: the IV's words (ghosts 34 to 37), the public input's (30 to 33),
zeros. -/
def seedSyms : List Sym := vars 34 4 ++ vars 30 4 ++ List.replicate 17 (.lit 0)

theorem w0_regs : w0.S0.reg .rsp = some (.ptr 0 0) ∧ w0.S0.reg .rdi = some (.ptr 0 1352) ∧
    w0.S0.reg .rsi = some (.ptr 0 488) := by decide +kernel

theorem w0_tag : ∀ t < 8, findWrite 0 (488 + 8 * 0 + t) (w0.S0.mem ++ w0.S0.known) = some ([Sym.lit 0].getD 0 (.lit 0), t) := by
  decide +kernel

theorem w0_lanes : ∀ i < seedSyms.length, ∀ t < 8,
    findWrite 0 (520 + 8 * i + t) (w0.S0.mem ++ w0.S0.known) = some (seedSyms.getD i (.lit 0), t) := by
  decide +kernel

theorem w0_count : ∀ t < 8, findWrite 0 (720 + 8 * 0 + t) (w0.S0.mem ++ w0.S0.known) = some ([Sym.lit 0].getD 0 (.lit 0), t) := by
  decide +kernel


/-! ## The calls' leaves -/

theorem w0_leaf : writesWithin w0.S0 limW = true := by decide +kernel

/-- The proof's `Vec` at a leaf: capacity `cap`, pointer `ptr`, length `len`. -/
abbrev VecLeaf (S : SState) (cap ptr : Sym) (len : Nat) : Prop :=
  ∀ t < 8, findWrite 0 (1208 + t) (S.mem ++ S.known) = some (cap, t) ∧
    findWrite 0 (1216 + t) (S.mem ++ S.known) = some (ptr, t) ∧
    findWrite 0 (1224 + t) (S.mem ++ S.known) = some (.lit len, t)

/-- The leaves that call `do_reserve_and_handle`: RSP the frame, RDI the proof's `Vec`, RSI its length, RDX `24`,
the writes within the frame and the slot, the `Vec`'s words. -/
abbrev ResLeaf (S : SState) (cap ptr : Sym) (len : Nat) : Prop :=
  writesWithin S limW = true ∧ S.reg .rsp = some (.ptr 0 0) ∧ S.reg .rdi = some (.ptr 0 1208) ∧
    S.reg .rsi = some (.lit len) ∧ S.reg .rdx = some (.lit 24) ∧ VecLeaf S cap ptr len

theorem wD1_res : ResLeaf wD1.S0 (.lit 0) (.lit 1) 0 := by decide +kernel
theorem wM1_res : ResLeaf wM1.S0 (.var 50) (.var 21) 24 := by decide +kernel
theorem wM2_res : ResLeaf wM2.S0 (.var 50) (.var 21) 48 := by decide +kernel
theorem wM3_res : ResLeaf wM3.S0 (.var 50) (.var 21) 72 := by decide +kernel
theorem wD2_res : ResLeaf wD2.S0 (.var 50) (.var 21) 96 := by decide +kernel
theorem wM5_res : ResLeaf wM5.S0 (.var 50) (.var 21) 120 := by decide +kernel
theorem wM6_res : ResLeaf wM6.S0 (.var 50) (.var 21) 144 := by decide +kernel
theorem wM7_res : ResLeaf wM7.S0 (.var 50) (.var 21) 168 := by decide +kernel

/-- The fifth scalar's `duplex`: RSP the frame, RDI the challenge's `480(%rsp)`, RSI the `ProverState`. -/
theorem wM4_leaf : writesWithin wM4.S0 limW = true ∧ wM4.S0.reg .rsp = some (.ptr 0 0) ∧
    wM4.S0.reg .rdi = some (.ptr 0 488) ∧ wM4.S0.reg .rsi = some (.ptr 0 968) := by decide +kernel

/-- The state at `960(%rsp)` at the fifth scalar's `duplex`: the first four scalars waiting. -/
theorem wM4_state : ∀ i < 30, ∀ t < 8, findWrite 0 (968 + 8 * i + t) (wM4.S0.mem ++ wM4.S0.known) =
    some ((stSyms (vars 65 3) (rateOf (scalars.take 4)) (vars 84 9) 4).getD i (.lit 0), t) := by
  decide +kernel

/-! ## The edges' leaves -/

theorem wEdge_within : writesWithin wR1.S0 limW = true ∧ writesWithin wR2.S0 limW = true ∧
    writesWithin wR3.S0 limW = true ∧ writesWithin wR4.S0 limW = true ∧ writesWithin wR5.S0 limW = true ∧
    writesWithin wR6.S0 limW = true ∧ writesWithin wR7.S0 limW = true ∧ writesWithin wR8.S0 limW = true ∧
    writesWithin wM1.S1 limW = true ∧ writesWithin wM2.S1 limW = true ∧ writesWithin wM3.S1 limW = true ∧
    writesWithin wM5.S1 limW = true ∧ writesWithin wM6.S1 limW = true ∧ writesWithin wM7.S1 limW = true ∧
    writesWithin wD2.S1 limW = true ∧ writesWithin wM8.S0 limW = true := by decide +kernel

/-! ## The slots -/

/-- Scalar `j`'s slot as a leaf of its push holds it: its word, two zero words. -/
abbrev SlotW (S : SState) (j : Nat) : Prop :=
  ∀ i < 3, ∀ t < 8, findWrite 3 (8 * i + t) (S.mem ++ S.known) = some ([Sym.var (21 + j), .lit 0, .lit 0].getD i (.lit 0), t)

theorem wM1_slot : SlotW wM1.S0 1 ∧ SlotW wM1.S1 1 := by decide +kernel
theorem wM2_slot : SlotW wM2.S0 2 ∧ SlotW wM2.S1 2 := by decide +kernel
theorem wM3_slot : SlotW wM3.S0 3 ∧ SlotW wM3.S1 3 := by decide +kernel
theorem wM4_slot : SlotW wM4.S0 4 := by decide +kernel
theorem wM5_slot : SlotW wM5.S0 5 ∧ SlotW wM5.S1 5 := by decide +kernel
theorem wM6_slot : SlotW wM6.S0 6 ∧ SlotW wM6.S1 6 := by decide +kernel
theorem wM7_slot : SlotW wM7.S0 7 ∧ SlotW wM7.S1 7 := by decide +kernel
theorem wM8_slot : SlotW wM8.S0 8 := by decide +kernel

end

end ProverAsm.Witness.X64.Glue.Announce
