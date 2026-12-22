module

public import ProverAsm.Whir.X64.Ring.Cuts
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Whir.X64.Ring.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Whir.StackOpenOpenBatchMixedWhirStacked

namespace ProverAsm.Whir.X64.Ring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked

set_option Elab.async false

@[expose] public section

sym_walk w0 := run code jt cuts c0.i c0.S
sym_walk wM := run code jt cuts cM.i cM.S
sym_walk wN := run code jt cuts cN.i cN.S
sym_walk wT := run code jt cuts cT.i cT.S
sym_walk wS := run code jt cuts cS.i cS.S
sym_walk wP := run code jt cuts cP.i cP.S
sym_walk wQ := run code jt cuts cQ.i cQ.S
sym_walk wJ := run code jt cuts cJ.i cJ.S
sym_walk wK := run code jt cuts cK.i cK.S
sym_walk wB := run code jt cuts cB.i cB.S

/-! ## The edge checks, each in the module of its walk -/

/-- **`malloc`'s call to `cM`** (`w0`'s one leaf): RAX its result (ghost 26), no memory result; the walk writes
the return slot. RSP the callees' return slot, RDI the states' buffer's `1560` bytes. -/
theorem w0_malloc_ok : callOk2 [] [(.rax, 26)] [] c0 cM 5 w0.S0 [(0, 0, 8)] [] [] = true ∧
    ([(0, 0, 8)] : List (Nat × Nat × Nat)).all (covered [] (exOf [(.rax, 26)] []) c0 cM) = true ∧
    writesWithin w0.S0 [(0, 0, 8)] = true ∧ w0.S0.reg .rsp = some (.ptr 0 0) ∧
    w0.S0.reg .rdi = some (.lit 1560) := by
  decide +kernel

/-- **`wM`'s leaves**: a null block jumps to `handle_error`'s call with RSP as at the start (`S0`); a block goes
to `cN` (`S1`), writing nothing, region 5 new. -/
theorem wM_ok : edgeOk2 [] cM cN 5 wM.S1 [] = true ∧ (cM.dirty ++ []).all (covered [] [] cM cN) = true ∧
    writesWithin wM.S1 [] = true ∧ wM.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- The writes of `wN`'s path to `__tls_get_addr`'s call: the return slot, the claims' end, the sizes, the states'
`Vec` and its buffer. -/
def limT : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 104, 112), (0, 160, 184), (0, 200, 208), (0, 240, 264)]

/-- **`__tls_get_addr`'s call to `cT`** (`wN`'s one leaf, through its PLT entry): no result; RDI the
`tls_index` of `IN_TASK`, RSP the callees' return slot. -/
theorem wN_ok : callOk2 [] [] [] cN cT 6 wN.S0 limT [] [] = true ∧
    (cN.dirty ++ limT ++ []).all (covered [] [] cN cT) = true ∧ writesWithin wN.S0 limT = true ∧
    wN.S0.reg .rsp = some (.ptr 0 0) ∧ wN.S0.reg .rdi = some (.label inTaskLd) := by
  decide +kernel

/-- **`wT`'s leaves**: the panics' calls (`S0` at 3866, `S2` at 3872) with RSP as at the start; the claim's own
fold at 177 (`S1`), when the slices' capacity is `2^64 - 1`; `memcpy` of the slices to `cS` (`S3`): no result,
the walk's writes in `dirtyC`, the callee's the slices' copy. RSP the callees' return slot, RDI `10280(%rsp)`,
RSI the slices' buffer (ghost 25), RDX `1536`. -/
theorem wT_ok : callOk2 [] [] [] cT cS 6 wT.S3 dirtyC [(0, 10288, 11824)] [] = true ∧
    (cT.dirty ++ dirtyC ++ [(0, 10288, 11824)]).all (covered [] [] cT cS) = true ∧
    writesWithin wT.S3 dirtyC = true ∧ wT.S3.reg .rsp = some (.ptr 0 0) ∧
    wT.S3.reg .rdi = some (.ptr 0 10288) ∧ wT.S3.reg .rsi = some (.var 25) ∧
    wT.S3.reg .rdx = some (.lit 1536) ∧ wT.S0.reg .rsp = some (.ptr 0 8) ∧ wT.S2.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

end

end ProverAsm.Whir.X64.Ring
