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

/-- **`wS`'s leaves**: an empty point jumps to the slices' second copy (`cJ`, `S0`), its copy's buffer `8`
(ghost 27); else `malloc` of `24 len` bytes for the point's copy to `cP` (`S1`): RAX the block (ghost 27), the walk
writes the return slot. -/
theorem wS_ok : edgeOk2 [(27, .lit 8)] cS cJ 6 wS.S0 [] = true ∧
    (cS.dirty ++ []).all (covered [(27, .lit 8)] [] cS cJ) = true ∧
    writesWithin wS.S0 [] = true ∧
    callOk2 [] [(.rax, 27)] [] cS cP 6 wS.S1 [(0, 0, 8)] [] [] = true ∧
    (cS.dirty ++ [(0, 0, 8)] ++ []).all (covered [] (exOf [(.rax, 27)] []) cS cP) = true ∧
    writesWithin wS.S1 [(0, 0, 8)] = true ∧ wS.S1.reg .rsp = some (.ptr 0 0) ∧ wS.S1.reg .rdi = some sz24 := by
  decide +kernel

/-- **`wP`'s leaves**: a null copy ends at `handle_error`'s call (`S0`); else `memcpy` of the point into its copy to
`cQ` (`S1`): no result, the walk writes the return slot. RDI the copy (ghost 27), RSI the point's buffer (ghost 22),
RDX `sz24`. -/
theorem wP_ok : callOk2 [] [] [] cP cQ 6 wP.S1 [(0, 0, 8)] [] [] = true ∧
    (cP.dirty ++ [(0, 0, 8)] ++ []).all (covered [] [] cP cQ) = true ∧
    writesWithin wP.S1 [(0, 0, 8)] = true ∧ wP.S1.reg .rsp = some (.ptr 0 0) ∧
    wP.S1.reg .rdi = some (.var 27) ∧ wP.S1.reg .rsi = some (.var 22) ∧ wP.S1.reg .rdx = some sz24 ∧
    wP.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- **`wQ`'s leaf**: to the slices' second copy (`cJ`), writing nothing. -/
theorem wQ_ok : edgeOk2 [] cQ cJ 6 wQ.S0 [] = true ∧ (cQ.dirty ++ []).all (covered [] [] cQ cJ) = true ∧
    writesWithin wQ.S0 [] = true := by
  decide +kernel

/-- **`wJ`'s leaf**: `memcpy` of the slices' copy at `10280(%rsp)` to `5248(%rsp)`, to `cK`: no result, the walk
writes the return slot, the callee the copy. -/
theorem wJ_ok : callOk2 [] [] [] cJ cK 6 wJ.S0 [(0, 0, 8)] [(0, 5256, 6792)] [] = true ∧
    (cJ.dirty ++ [(0, 0, 8)] ++ [(0, 5256, 6792)]).all (covered [] [] cJ cK) = true ∧
    writesWithin wJ.S0 [(0, 0, 8)] = true ∧ wJ.S0.reg .rsp = some (.ptr 0 0) ∧
    wJ.S0.reg .rdi = some (.ptr 0 5256) ∧ wJ.S0.reg .rsi = some (.ptr 0 10288) ∧
    wJ.S0.reg .rdx = some (.lit 1536) := by
  decide +kernel

/-- The writes of `wK`'s path to `memcpy` into the states' buffer: the return slot, the states' buffer at
`192(%rsp)`, the state's point's `Vec`. -/
def limK : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 200, 208), (5, 0, 24)]

/-- **`wK`'s leaf**: the states' `Vec` has room (index `0`, capacity `1`), so to `.LBB648_12` and `memcpy` of
the copy at `5248(%rsp)` to the state's slices (`states + 24`), to `cB`: no result. The frame's writes are
covered; those of region 5 are the born block's. -/
theorem wK_ok : callOk2 [] [] [] cK cB 6 wK.S0 limK [(5, 24, 1560)] [] = true ∧
    (cK.dirty ++ [(0, 0, 8), (0, 200, 208)]).all (covered [] [] cK cB) = true ∧
    writesWithin wK.S0 limK = true ∧ wK.S0.reg .rsp = some (.ptr 0 0) ∧
    wK.S0.reg .rdi = some (.ptr 5 24) ∧ wK.S0.reg .rsi = some (.ptr 0 5256) ∧
    wK.S0.reg .rdx = some (.lit 1536) := by
  decide +kernel

/-- **`wB`'s leaf**: the claims' loop ends (RBP the claims' end), to the samples' entry `cE`, the walk writing
the index and the states' length. -/
theorem wB_ok : edgeOk2 [] cB cE 6 wB.S0 [(0, 40, 48), (0, 256, 264)] = true ∧
    (cB.dirty ++ [(0, 40, 48), (0, 256, 264)]).all (covered [] [] cB cE) = true ∧
    writesWithin wB.S0 [(0, 40, 48), (0, 256, 264)] = true := by
  decide +kernel

end

end ProverAsm.Whir.X64.Ring
