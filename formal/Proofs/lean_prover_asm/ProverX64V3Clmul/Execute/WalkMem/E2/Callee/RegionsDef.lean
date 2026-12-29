module

public import ProverX64V3Clmul.Execute.WalkMem.E5.ReadDef
public import ProverX64V3Clmul.Execute.SegRun.Launch.KeepDef
public import Bridge.ProverX64V3Clmul.Code.Execute.HintsBoundedDlog
public import Bridge.ProverX64V3Clmul.Code.Execute.GPowFind
public import ProverAsm.Runtime.ClaimTls
public import ProverX64V3Clmul.Runtime.Register
public import Elf.X64.Sym.Cfg.NoNew
public import ProverX64V3Clmul.KeccakGkr.DropSkipBlock
public import Bridge.ProverX64V3Clmul.Code.Execute.HintsGPowClosure0
public import Bridge.ProverX64V3Clmul.Code.Execute.IndexNew
public import ProverAsm.Runtime.LibcWitness.Heap

/-!
# Part of `Regions` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.WalkMem.E2.Callee.Regions`:
`blocks_eq`, `base`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Callee

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- A `Mem`'s blocks but its g-power table's. -/
def _root_.ProverX64V3Clmul.Execute.WalkMem.MemHdrs.base (h : MemHdrs) (x : Mem GPow) :
    List Region :=
  h.pt.block 8 ++ pageRegs h.pg x.pages ++ ProverAsm.Runtime.HashTable.block 32 h.ctrl h.t.mask ++
    h.lv ++ h.rd.block 4

end

public section

theorem _root_.ProverX64V3Clmul.Execute.WalkMem.MemHdrs.blocks_eq (h : MemHdrs) (x : Mem GPow) :
    h.blocks x = h.base x ++ h.gh.blocks x.g := rfl

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Callee
