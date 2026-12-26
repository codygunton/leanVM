module

public import ProverX64V3Clmul.Shim.ProveExec.G0.Cuts
public meta import ProverX64V3Clmul.Shim.ProveExec.G0.Cuts

/-!
# `cpu::prove_execution`'s `WitnessOutOfRange` exit: the cuts (B2.7, piece G1e)

The `layout_of` fragment's `Err` exit (`LayoutOfFragErr`) stands at the call of `drop_glue::<Layout>` (directive
`112`, assembly line 100354), the result already `Err(WitnessOutOfRange { log_committed: mu })`. The drop returns to
`113`; from there the code joins G0's drop tail: `.LBB325_2` (25) when `keccak_blocks`' capacity is not `0`, else
`.LBB325_3` (28), R14 the run again (`192(%rsp)`), R15 the unconstrained reads' length (ghost `20`, `0` here).

The cuts are G0's (`G0.mk`): region `0` the frame, `1` the result, `2` the run, `3` `keccak_blocks`' `Vec`, `4`
`free`'s GOT slot. At `112` RDI is the `Layout` at `2432(%rsp)` (region offset `2440`), RBX `keccak_blocks`' `Vec`,
R14 the result.
-/

namespace ProverX64V3Clmul.Shim.ProveExec.G1e

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Shim.ProveExec (frameSize)
open ProverX64V3Clmul.Shim.ProveExec.G0 (mk dRes c25 c28 jt)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

@[expose] public section

/-- **The call of `drop_glue::<Layout>`** (112): RDI the `Layout`, RBX `keccak_blocks`' `Vec`, R14 the result, R15
the unconstrained reads' length; it returns to 113. -/
def c112 : Cut2 :=
  mk 112 [(.rdi, .ptr 0 2440), (.rbx, .ptr 3 0), (.r14, .ptr 1 0), (.r15, .var 20)] dRes (ret := 113)

/-- **After the drop** (113). -/
def c113 : Cut2 := mk 113 [(.rbx, .ptr 3 0), (.r15, .var 20)] dRes

/-- The cuts of G1e's walks: its own and G0's tail's entries. -/
def cuts : List Nat := [25, 28, 112, 113]

sym_walk w112 := run code jt cuts c112.i c112.S
sym_walk w113 := run code jt cuts c113.i c113.S

/-! ## The edge checks -/

/-- `drop_glue::<Layout>` on the `Layout`: RDI `2432(%rsp)`. -/
theorem w112_rdi : w112.S0.reg .rdi = some (.ptr 0 2440) ∧ w112.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- **`drop_glue::<Layout>`'s call to 113.** -/
theorem w112_ok : callOk2 [] [] [] c112 c113 5 w112.S0 [(0, 0, 8)] [] [] = true := by
  decide +kernel

/-- The call writes only the return slot, and `c112`'s dirty ranges are `c113`'s. -/
theorem w112_wl : writesWithin w112.S0 [(0, 0, 8)] = true ∧
    (c112.dirty ++ [(0, 0, 8)] ++ []).all (covered [] (exOf [] []) c112 c113) = true := by
  decide +kernel

/-- **To `.LBB325_2`** (25), `keccak_blocks`' capacity not `0`, and **to `.LBB325_3`** (28). -/
theorem w113_edges : edgeOk2 [] c113 c25 5 w113.S0 [] = true ∧ edgeOk2 [] c113 c28 5 w113.S0 [] = true ∧
    (c113.dirty ++ []).all (covered [] [] c113 c25) = true ∧
    (c113.dirty ++ []).all (covered [] [] c113 c28) = true := by
  decide +kernel

end

end ProverX64V3Clmul.Shim.ProveExec.G1e
