module

public import ProverAsm.Layout.X64.Build.D3Cuts
public import ProverAsm.Layout.X64.Build.Walks3
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.D3Cuts
public meta import ProverAsm.Layout.X64.Build.Walks3
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# `write_committed`'s `run` dispatch (D3): its walk and edge checks

`wkD3` from `cD3`: `IN_TASK` set (else `panic_fmt`), then the serial `for_each` (to `c4`) or the pool path's head
(`cP3`). `leafD3Ok` checks every leaf: a stop call, an edge to `cP3`, or `for_each`'s call returning to `c4`, every
write in S3's ranges and every range of the source covered at the target.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-- **A leaf of a walk of D3 from `A`.** -/
def leafD3Ok (A : Cut2) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at j =>
    if stopSites.contains j then lf.S.reg .rsp == some (.ptr 0 8)
    else j == 1892 && edgeOk2 [] A cP3 rs3.length lf.S c3.dirty && (A.dirty ++ c3.dirty).all (covered [] [] A cP3)
  | .call l r =>
    l == forEachRunLabel && r == 2009 && lf.S.reg .rsp == some (.ptr 0 0) && lf.S.reg .rdi == some (.ptr 0 936) &&
      lf.S.reg .rsi == some (.lit 0) && lf.S.reg .rdx == some (.var 213) &&
      callOk2 [] [] [] A c4 rs3.length lf.S c3.dirty [] [] && (A.dirty ++ c3.dirty).all (covered [] [] A c4)
  | _ => false

sym_walk_shared wkD3 := run code jt cutsD3 cD3.i cD3.S

theorem wkD3_ok : leavesOk (run code jt cutsD3 cD3.i cD3.S) (leafD3Ok cD3) = true := by
  rw [wkD3]; decide +kernel

end

end ProverAsm.Layout.X64.Build
