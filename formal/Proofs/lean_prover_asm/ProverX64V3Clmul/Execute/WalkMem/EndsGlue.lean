module

public import ProverX64V3Clmul.Shim.Contracts
public import ProverX64V3Clmul.KeccakGkr.Blocks
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowSetRowSet

/-!
# `drop_glue::<RowSet>`'s contract, as `walk::<Mem>`'s write-back takes it

The write-back (`.LBB484_1081`) drops the `RowSet` placeholder it took out of the `Run`. Its
contract is package B-F's `DropGlue.RowSetDropSpec` (`DropGlue/Contract.lean`, b-dropglue), which
this branch does not import. `RowSetDropSpec` here is that statement word for word: `GlueSpec` at
the drop's entry, the `RowSet`'s 184 bytes, `RowSetOk` (each `Rows`' chunks within their
capacity), the addresses it frees `rowSetFree` and the bytes it reads in its blocks `rowSetReads`;
its return an `RtPost` writing `InBlocks bl`, the live blocks `eraseAll bl`. Each definition below
is its namesake's in `DropGlue`, so the two statements unfold to one another.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Glue

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverX64V3Clmul.KeccakGkr

@[expose] public section

/-- The `n` bytes from `a` lie within the `m` from `b` (`Shim.Drop.Within`). -/
def Within (a : BitVec 64) (n : Nat) (b : BitVec 64) (m : Nat) : Prop :=
  b.toNat ≤ a.toNat ∧ a.toNat + n ≤ b.toNat + m

/-- **A drop glue's precondition** (`DropGlue.GluePre`). -/
def GluePre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (objs : List HeapBlock)
    (addrs : List (BitVec 64)) (reads : List HeapBlock) (bl : List HeapBlock) (m : MachineData) :
    Prop :=
  RtPre rt S σ m ∧ m.df = false ∧ Shim.CallerObjs σ m S objs ∧ (∀ o ∈ objs, GotApart o.1 o.2) ∧
    bl.map (·.1) = addrs ∧ bl.Nodup ∧ (∀ b ∈ bl, b ∈ σ.live ∧ 0 < b.2) ∧
    (∀ b ∈ bl, ∀ i < b.2, (∀ o ∈ objs, ¬ InRange o.1 o.2 (b.1 + BitVec.ofNat 64 i)) ∧
      ¬ scratchRet m S (b.1 + BitVec.ofNat 64 i)) ∧
    ∀ r ∈ reads, ∃ b ∈ bl, Within r.1 r.2 b.1 b.2

/-- **A drop glue's postcondition** (`DropGlue.GluePost`). -/
def GluePost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (bl : List HeapBlock)
    (m m' : MachineData) : Prop :=
  ∃ σ', RtPost rt S σ σ' (InBlocks bl) m m' ∧ σ'.live = eraseAll bl σ.live ∧ m'.df = false

/-- **The contract of a drop glue at `entry`** (`DropGlue.GlueSpec`). -/
def GlueSpec [Host] (entry : Label) (size : Nat) (ok : DataMem → BitVec 64 → Prop)
    (free : DataMem → BitVec 64 → List (BitVec 64)) (reads : DataMem → BitVec 64 → List HeapBlock)
    (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ bl, Spec (Kraken.label! entry)
    (fun m ↦ ok m.dmem (reg m .rdi) ∧
      GluePre rt S σ [(reg m .rdi, size)] (free m.dmem (reg m .rdi)) (reads m.dmem (reg m .rdi)) bl m)
    (GluePost rt S σ bl)

/-- **The contract of a drop glue at `entry` with the hole left alone** (`DropGlue.GlueSpecH`). -/
def GlueSpecH [Host] (entry : Label) (size : Nat) (ok : DataMem → BitVec 64 → Prop)
    (free : DataMem → BitVec 64 → List (BitVec 64)) (reads : DataMem → BitVec 64 → List HeapBlock)
    (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ bl, Spec (Kraken.label! entry)
    (fun m ↦ ok m.dmem (reg m .rdi) ∧
      GluePre rt S σ [(reg m .rdi, size)] (free m.dmem (reg m .rdi)) (reads m.dmem (reg m .rdi)) bl m)
    (fun m m' ↦ GluePost rt S σ bl m m' ∧ HoleKept m m')

/-- Word `k` of the value at `a`, as an address. -/
def ptrOf (d : DataMem) (a : BitVec 64) (k : Nat) : BitVec 64 := BitVec.ofNat 64 (fieldOf d a k)

/-- The `Vec` at `a`'s buffer, unless its capacity is `0`. -/
def vecFree (d : DataMem) (a : BitVec 64) : List (BitVec 64) :=
  if fieldOf d a 0 = 0 then [] else [ptrOf d a 1]

/-- The `n` elements of `size` bytes from `p`, each's addresses `f`, in order. -/
def arrayFree (size : Nat) (p : BitVec 64) (n : Nat) (f : BitVec 64 → List (BitVec 64)) :
    List (BitVec 64) :=
  (List.range n).flatMap fun j ↦ f (p + BitVec.ofNat 64 (size * j))

/-- A `Vec<Vec<T>>` at `a`: each inner `Vec`'s buffer, then the outer's. -/
def vecVecFree (d : DataMem) (a : BitVec 64) : List (BitVec 64) :=
  arrayFree 24 (ptrOf d a 1) (fieldOf d a 2) (vecFree d) ++ vecFree d a

/-- What a `Vec<Vec<T>>`'s drop reads in its blocks: the outer buffer's `len` headers. -/
def vecVecReads (d : DataMem) (a : BitVec 64) : List HeapBlock :=
  if fieldOf d a 2 = 0 then [] else [(ptrOf d a 1, 24 * fieldOf d a 2)]

/-- A `Vec` at `a` holds no more than its capacity. -/
def VecOk (d : DataMem) (a : BitVec 64) : Prop := fieldOf d a 2 ≤ fieldOf d a 0

/-- `k` values of `stride` bytes from `a`, each's addresses `f`. -/
def fieldsFree (stride k : Nat) (a : BitVec 64) (f : BitVec 64 → List (BitVec 64)) :
    List (BitVec 64) :=
  arrayFree stride a k f

/-- `k` values of `stride` bytes from `a`, each's reads `f`. -/
def fieldsReads (stride k : Nat) (a : BitVec 64) (f : BitVec 64 → List HeapBlock) : List HeapBlock :=
  (List.range k).flatMap fun j ↦ f (a + BitVec.ofNat 64 (stride * j))

/-- `Rows<T>`: the chunks'. -/
def rowsFree (d : DataMem) (a : BitVec 64) : List (BitVec 64) := vecVecFree d a

/-- `RowSet`: its six `Rows`, 32 bytes apart. -/
def rowSetFree (d : DataMem) (a : BitVec 64) : List (BitVec 64) := fieldsFree 32 6 a (rowsFree d)

def rowSetReads (d : DataMem) (a : BitVec 64) : List HeapBlock := fieldsReads 32 6 a (vecVecReads d)

/-- `k` values of `stride` bytes from `a`, each a `Vec<Vec<T>>` first, each `VecOk`. -/
def FieldsOk (stride k : Nat) (d : DataMem) (a : BitVec 64) : Prop :=
  ∀ j < k, VecOk d (a + BitVec.ofNat 64 (stride * j))

/-- Each of a `RowSet`'s six `Rows` within its chunks' capacity. -/
def RowSetOk (d : DataMem) (a : BitVec 64) : Prop := FieldsOk 32 6 d a

/-- **`drop_glue::<RowSet>`'s contract** (`DropGlue.RowSetDropSpec`). -/
def RowSetDropSpec [Host] := GlueSpec ProverX64V3Clmul.Execute.TraceRowSetRowSet.entryLabel 184
  RowSetOk rowSetFree rowSetReads

/-- **`drop_glue::<RowSet>`'s contract with the hole left alone** (`DropGlue.RowSetDropSpecH`), as
`walk::<Segment>`'s write-back needs it to leave the hole alone. -/
def RowSetDropSpecH [Host] := GlueSpecH ProverX64V3Clmul.Execute.TraceRowSetRowSet.entryLabel 184
  RowSetOk rowSetFree rowSetReads

end

/-- **A `RowSet` of six empty `Rows`** (each's capacity and length `0`) owns no block: its drop
frees nothing, reads nothing in a block, and each `Rows` is within its capacity. -/
public theorem rowSet_empty {d : DataMem} {a : BitVec 64}
    (hz : ∀ j < 6, fieldOf d (a + BitVec.ofNat 64 (32 * j)) 0 = 0 ∧
      fieldOf d (a + BitVec.ofNat 64 (32 * j)) 2 = 0) :
    rowSetFree d a = [] ∧ rowSetReads d a = [] ∧ RowSetOk d a := by
  refine ⟨?_, ?_, fun j hj ↦ ?_⟩
  · unfold rowSetFree fieldsFree arrayFree
    rw [List.flatMap_eq_nil_iff]
    intro j hj
    obtain ⟨h0, h2⟩ := hz j (List.mem_range.mp hj)
    simp [rowsFree, vecVecFree, arrayFree, vecFree, h0, h2]
  · unfold rowSetReads fieldsReads
    rw [List.flatMap_eq_nil_iff]
    intro j hj
    obtain ⟨-, h2⟩ := hz j (List.mem_range.mp hj)
    simp [vecVecReads, h2]
  · obtain ⟨h0, h2⟩ := hz j hj
    unfold VecOk
    omega

end ProverX64V3Clmul.Execute.WalkMem.Glue
