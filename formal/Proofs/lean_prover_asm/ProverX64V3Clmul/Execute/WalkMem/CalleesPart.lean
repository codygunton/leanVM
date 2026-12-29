module

public import ProverX64V3Clmul.Runtime.FailStopDef
public import ProverAsm.Runtime.X64.GrowOneCopies
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne4
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne7
public import ProverX64V3Clmul.Execute.WalkMem.CalleesDef

/-!
# Part of `Callees` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.WalkMem.Callees`:
`MemKept`, `MemCallPost`, `MemW`, `MemCallPre`, `memGrowLabel`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints

@[expose] public section

/-- `Mem::grow`. -/
def memGrowLabel : Label :=
  "_RNvMs9_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7executeNtB5_3Mem4grow"

/-- **A call on the `Mem` `x` at `ma`**, the runtime at `σ`, with `S` bytes of stack below RSP
(and the 8 at RSP): the runtime's precondition, the direction flag clear, RSP `8` modulo `16`; the
`Mem` in memory (`MemHeld`); the module's constants, `TABLE`'s closure and its vtable (as the
g-power table's callees ask them), the vtable's word off `TABLE`'s memory; the stack apart from the `Mem`'s regions and its links' empty
group. -/
structure MemCallPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (ma : BitVec 64)
    (hm : MemHdrs) (x : Mem GPow) (tb : Option GPowHdr) (m : MachineData) : Prop where
  rt : RtPre rt S σ m
  df : m.df = false
  align : (rspOf m).toNat % 16 = 8
  held : MemHeld σ m.dmem ma hm x tb
  consts : HintsConsts σ m S
  vtable : VtableAt m.dmem ∧ VtableOffStack σ m S
  constsOff : ConstsOffTable
  tableOff : TableOffStack m S ∧ TableBlocksOffStack tb m S
  vtableTable : OffTable tb [(addrOf vtableLabel + 32#64, 8)]
  stack : ∀ r ∈ memRegions ma hm x, Apart r.1 r.2 (rspOf m - BitVec.ofNat 64 S) (S + 8)
  emptyStack : hm.t.mask = 0 → Apart hm.ctrl 16 (rspOf m - BitVec.ofNat 64 S) (S + 8)

/-- What a call on the `Mem` writes beside the stack and the runtime's memory: the `Mem`'s bytes
and its blocks. -/
def MemW (ma : BitVec 64) (hm : MemHdrs) (x : Mem GPow) (p : BitVec 64) : Prop :=
  InRegions (memRegions ma hm x) p

/-- The `Mem`'s bytes no callee writes: the program (`728`), the hint's name (`744`, 16 bytes) and
the pc (`764`, `u32`) a conflict reports. -/
def MemKept (ma : BitVec 64) (m m' : MachineData) : Prop :=
  ∀ i, (728 ≤ i ∧ i < 736) ∨ (744 ≤ i ∧ i < 760) ∨ (764 ≤ i ∧ i < 768) →
    m'.dmem.get? (ma + BitVec.ofNat 64 i) = m.dmem.get? (ma + BitVec.ofNat 64 i)

/-- **A call on the `Mem`, returned**: the `Mem` `x'` in memory in the headers `hm'` and
`bounded_dlog`'s table `tb'` (`MemHeld`), the links' table empty only if it was, at the same static
group; memory changed only in the `Mem` and its blocks (`MemW`),
in `W` and in `TABLE`'s memory, and stays mapped but the runtime's own and the `Mem`'s old blocks; the `Mem`'s program and conflict site kept (`MemKept`); the runtime
owns only what it owned, what was unmapped and the `Mem`'s old blocks; the `Mem`'s blocks swapped
for `hm'`'s, `TABLE`'s if built and the new blocks `eb` (an error's), each new one handed out, none of
`TABLE`'s new ones an error's; the direction flag clear; and the call's own result `ret hm' m'`. -/
def MemCallPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (ma : BitVec 64)
    (hm : MemHdrs) (x : Mem GPow) (tb : Option GPowHdr) (x' : Mem GPow) (W : BitVec 64 → Prop)
    (eb : List Region) (ret : MemHdrs → MachineData → Prop) (m m' : MachineData) : Prop :=
  m'.df = false ∧ ∃ (σ' : RtState) (hm' : MemHdrs) (tb' : Option GPowHdr),
    RtPostRel rt S σ σ' (fun p ↦ MemW ma hm x p ∨ W p ∨ TableMem tb' p) (InRegions (hm.blocks x)) m m' ∧ MemKept ma m m' ∧
    (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions (hm.blocks x) p) ∧
    MemHeld σ' m'.dmem ma hm' x' tb' ∧ TableStep tb tb' ∧
    (hm'.t.mask = 0 → hm.t.mask = 0 ∧ hm'.ctrl = hm.ctrl) ∧
    LiveSwap σ σ' (hm.blocks x) (hm'.blocks x' ++ tableNew tb tb' ++ eb) ∧
    (∀ b ∈ hm'.blocks x' ++ eb, b ∈ hm.blocks x ∨
      Handed S σ σ' (InRegions (hm.blocks x)) m m' b.1 b.2) ∧
    (∀ b ∈ tableNew tb tb', Handed S σ σ' (InRegions (hm.blocks x)) m m' b.1 b.2 ∧ b ∉ eb) ∧
    ret hm' m'

end

end ProverX64V3Clmul.Execute.WalkMem
