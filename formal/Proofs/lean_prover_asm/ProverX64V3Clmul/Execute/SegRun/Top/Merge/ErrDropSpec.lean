module

public import ProverX64V3Clmul.Shim.Contracts
public import ProverX64V3Clmul.KeccakGkr.Blocks
public import ProverAsm.Model.End.Entry
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecErrorResult2

/-!
# `drop_glue::<Result<(), ExecError>>`'s contract, copied for the merge

The merge (`segments::run`, directives `3165`, `4793`) calls the drop of the errors of
`Mem::spread` and `Mem::conflict`. Its contract, `DropGlue.ExecResultDropSpec`, is package B-F's
(`DropGlue/Contract.lean`, b-cpuprove `4e64cd2e4e`), not yet on this line: the definitions below
are byte-identical to it (and `Shim.Drop.Within`, from `Shim/Drop/Run.lean`), so that the import
replaces this file. The proof, `execResultDrop_spec`, is on b-cpuprove's line
(`Merge/ErrDrop.lean`, prover-fv/b-segrun-errdrop).
-/

-- TEMPORARY: replaced by the import of DropGlue/Contract.lean at union 9

namespace ProverX64V3Clmul.Shim.Drop

open NativeRustcX64

public section

/-- The `n` bytes from `a` lie within the `m` from `b`. -/
@[expose] def Within (a : BitVec 64) (n : Nat) (b : BitVec 64) (m : Nat) : Prop :=
  b.toNat ≤ a.toNat ∧ a.toNat + n ≤ b.toNat + m

end

end ProverX64V3Clmul.Shim.Drop

namespace ProverX64V3Clmul.DropGlue

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverX64V3Clmul.KeccakGkr

@[expose] public section

/-! ## The contract -/

/-- **A drop glue's precondition**, the value's caller objects `objs` (the bytes it reads, the
value itself first), the blocks `bl` it frees, in order, at the addresses `addrs`, and the bytes it
reads in them `reads`: the runtime's precondition with `S` bytes of stack, the direction flag clear;
the objects data memory, apart from the runtime's memory, the stack and the GOT slots; the blocks
live, distinct, at `addrs`, none of their bytes in an object or on the stack; each read inside a
block. -/
def GluePre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (objs : List HeapBlock)
    (addrs : List (BitVec 64)) (reads : List HeapBlock) (bl : List HeapBlock) (m : MachineData) :
    Prop :=
  RtPre rt S σ m ∧ m.df = false ∧ Shim.CallerObjs σ m S objs ∧ (∀ o ∈ objs, GotApart o.1 o.2) ∧
    bl.map (·.1) = addrs ∧ bl.Nodup ∧ (∀ b ∈ bl, b ∈ σ.live ∧ 0 < b.2) ∧
    (∀ b ∈ bl, ∀ i < b.2, (∀ o ∈ objs, ¬ InRange o.1 o.2 (b.1 + BitVec.ofNat 64 i)) ∧
      ¬ scratchRet m S (b.1 + BitVec.ofNat 64 i)) ∧
    ∀ r ∈ reads, ∃ b ∈ bl, Shim.Drop.Within r.1 r.2 b.1 b.2

/-- **A drop glue's postcondition**: the runtime takes the blocks `bl` back, memory changing only in
its memory, the stack and the blocks, the live blocks without them, the direction flag clear. -/
def GluePost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (bl : List HeapBlock)
    (m m' : MachineData) : Prop :=
  ∃ σ', RtPost rt S σ σ' (InBlocks bl) m m' ∧ σ'.live = eraseAll bl σ.live ∧ m'.df = false

/-- **The contract of a drop glue at `entry`** whose value at RDI (the `size` bytes of it the drop
reads) frees the addresses
`free d a`, reading `reads d a` in its blocks, when `ok d a` holds. -/
def GlueSpec [Host] (entry : Label) (size : Nat) (ok : DataMem → BitVec 64 → Prop)
    (free : DataMem → BitVec 64 → List (BitVec 64)) (reads : DataMem → BitVec 64 → List HeapBlock)
    (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ bl, Spec (Kraken.label! entry)
    (fun m ↦ ok m.dmem (reg m .rdi) ∧
      GluePre rt S σ [(reg m .rdi, size)] (free m.dmem (reg m .rdi)) (reads m.dmem (reg m .rdi)) bl m)
    (GluePost rt S σ bl)

/-! ## Layouts: the addresses a drop frees, and what it reads -/

/-- Word `k` of the value at `a`, as an address. -/
def ptrOf (d : DataMem) (a : BitVec 64) (k : Nat) : BitVec 64 := BitVec.ofNat 64 (fieldOf d a k)

/-- The `Vec` at `a`'s buffer, unless its capacity is `0`. -/
def vecFree (d : DataMem) (a : BitVec 64) : List (BitVec 64) :=
  if fieldOf d a 0 = 0 then [] else [ptrOf d a 1]

/-- `Result<(), ExecError>`: `Ok` the word `2 ^ 64 - 1` at `0`; an `ExecError`'s `site`
`String` at `0`, then its fault's: `Fault::Witness` (tag `5`, the `u32` at `24`) owns a `String` at
`32`. -/
def execResultFree (d : DataMem) (a : BitVec 64) : List (BitVec 64) :=
  if fieldOf d a 0 = 2 ^ 64 - 1 then [] else
    vecFree d a ++ (if wordOf d (a + 24#64) 4 = 5 then vecFree d (a + 32#64) else [])


variable [Host]

def ExecResultDropSpec := GlueSpec ProverX64V3Clmul.Execute.ExecuteExecErrorResult2.entryLabel 48
  (fun _ _ ↦ True) execResultFree fun _ _ ↦ []

end

end ProverX64V3Clmul.DropGlue
