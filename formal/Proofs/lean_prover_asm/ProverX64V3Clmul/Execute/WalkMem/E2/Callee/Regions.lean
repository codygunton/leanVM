module

public import Bridge.ProverX64V3Clmul.Code.Execute.GPowFind
public import Bridge.ProverX64V3Clmul.Code.Execute.HintsBoundedDlog
public import Elf.X64.Sym.Cfg.Frame
public import ProverAsm.Model.Hints.ByG
public import ProverAsm.Model.Hints.GPow
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Runtime.LibcWitness.Heap
public import ProverX64V3Clmul.Calib.Run
public import ProverX64V3Clmul.Execute.WalkMem.Bridge
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Held
public import ProverX64V3Clmul.Execute.WalkMem.Callees
public import ProverX64V3Clmul.Execute.WalkMem.E5.Read
public import ProverX64V3Clmul.Execute.WalkMem.Fields
public import ProverX64V3Clmul.Execute.WalkMem.Handler
public import ProverX64V3Clmul.Execute.WalkMem.Leaf
public import ProverX64V3Clmul.Execute.WalkMem.MemCall
public import ProverX64V3Clmul.Execute.WalkMem.StepTrans
public import ProverX64V3Clmul.Field.Inv.Ops
public import ProverX64V3Clmul.Hints.Contract
public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.Pool.Basic
public import ProverX64V3Clmul.Pool.GPowers.Seed
public import ProverX64V3Clmul.Runtime.Common

/-!
# The `Mem`'s regions around a call on its g-power table (x86-64)

A call on the `Mem`'s g-power table (`GPow::log_miss`, `GPow::extend`, `heap_base::<Mem>`) changes
the table's 648 bytes at `ma + 48` and its blocks. What the bridges (`E2/Callee/Bridge.lean`) need
of the other regions:

- `MemHdrs.base`: the `Mem`'s blocks but the table's, so that `hm.blocks x = hm.base x ++ hm.gh.blocks x.g`;
- `handed_apart`: a block a call handed out is apart from a region of bytes it could not take;
- `Moved.apart`, `offTable_step`: the table's new blocks, and `TABLE`'s, apart from such a region;
- `MemHeld.gpow_off`: the bytes of the `Mem`'s other regions are not the table's.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Callee

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Hints

open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome)

open ProverX64V3Clmul.Execute.SegWalk (inRange_of_off not_both_off)

open ProverAsm.Model.Execute (Mem)

open ProverAsm.Model.Hints (GPow babyTable)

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

section

variable {n : Nat} {σ σ' : RtState} {m m' : MachineData}

end

/-! ## The `Mem`'s regions but the table -/

section

variable [Kraken.Labels] {σ : RtState} {d : DataMem} {ma : BitVec 64} {hm : MemHdrs}
  {x : Mem GPow} {tb : Option GPowHdr}

end

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Callee
