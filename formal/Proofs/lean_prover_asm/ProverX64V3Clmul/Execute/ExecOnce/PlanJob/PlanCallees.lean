module

public import ProverAsm.Runtime.AllocCallee
public import ProverAsm.Runtime.HashTable
public import ProverAsm.Model.End.WitnessName
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteFoldClosure0
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceDrowGrowOne

/-!
# The two allocating callees of `Plan::new`'s numbering: their contracts in a claim

`next` (`ExecutePlanNext`) numbers the hints of a task. For a new stream name it calls

- `RawVec<Vec<Drow>>::grow_one`, the linker's one copy for elements of 24 bytes aligned to 8, on the names' `Vec`
  (`GrowOneFn`);
- the `reserve_rehash` of the names' `FastMap<&str, u32>` (`StrRehashFn`), whose new table is
  `fallible_with_capacity`'s.

Both run while other claims run, so each is stated as the walk of a function that a claim calls (`AllocFn`): it reads and writes
only the bytes `R` and `W`, its stack, the runtime's GOT slots and its blocks `cs`, with a fixed number of segment ends.
What it leaves of the caller's bytes is `AllocFn.call`'s (`Framed`), so the postconditions speak only of the object, of the
blocks and of the direction flag. A producer pads its walk at the entry (`AllocGo.pad`) where it calls the allocator fewer times.

`FnPre` is what both ask of the entry. The caller gives `W` as the object's bytes alone.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Runtime.HashTable (RawTable RawTableAtBy ctrlDeleted)
open ProverAsm.Model.End (StrRefAt ReadsIn)

@[expose] public section

/-! ## The names' map -/

/-- `Fold`'s step (`execute.rs:34`): the 128-bit product of the state xored with the input by `0x9e3779b97f4a7c15`, its
halves xored. -/
def foldStep (h x : Nat) : Nat :=
  let p := (h ^^^ x) % 2 ^ 64 * 0x9e3779b97f4a7c15
  p % 2 ^ 64 ^^^ p / 2 ^ 64

/-- **`Fold`'s hash of a `&str`** (`impl Hash for str`): each byte, then `0xff`. -/
def strFoldHash (s : String) : Nat :=
  foldStep (s.toUTF8.toList.foldl (fun h b ↦ foldStep h b.toNat) 0) 0xff

/-- **A `FastMap<&str, u32>`'s entry of 24 bytes at `a`**: the key's `&str`, its bytes among `N`, and the value, a `u32` at
`16`. -/
def strEntryIn (N : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (k : String) (v : Nat) : Prop :=
  (StrRefAt d a k ∧ WordAt d (a + 16#64) 4 v) ∧ ∃ p : BitVec 64, WordAt d a 8 p.toNat ∧ ReadsIn N p k.utf8ByteSize

/-- The constant pool of the names' `reserve_rehash`. -/
def strPools : List (Label × List UInt8) := [(".LCPI273_0", List.replicate 16 ctrlDeleted)]

/-- No control byte of a table is `DELETED`: the names' map is only inserted into. -/
def NoDeleted {K V : Type} (t : RawTable K V) : Prop := t.count (some ctrlDeleted) = 0

/-! ## A function that a claim calls -/

section
variable [Kraken.Labels]

/-- **The runtime's GOT slots that a claim may read**, as a function finds them at its entry: each holds its function, off the
function's stack. (`__tls_get_addr`'s is no byte of a claim's: `HeapGot`.) -/
def HeapSeen (m : MachineData) (S : Nat) : Prop :=
  ∀ l ∈ runtimeSyms, l ≠ "__tls_get_addr" → WordAt m.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat ∧
    NoWrap (gotAddr l) 8 ∧ ∀ q, InRange (gotAddr l) 8 q → ¬ scratchRet m S q

/-- **The entry `m` of a function that a claim calls**, with `S` bytes of stack, the bytes `R` that it reads, the bytes `W` that it
also writes, and the blocks `cs` that it may free or move: `R` and `W` are data memory off the stack, `W` off `R` and off
the GOT slots; the blocks are data memory off all of these, and apart (`HeldOk`). -/
structure FnPre (S : Nat) (R W : BitVec 64 → Prop) (cs : List Region) (m : MachineData) : Prop where
  stack : StackOk m S
  align : (rspOf m).toNat % 16 = 8
  df : m.df = false
  got : HeapSeen m S
  own : ∀ q, R q ∨ W q → (m.dmem.get? q).isSome ∧ ¬ scratchRet m S q
  sep : ∀ q, W q → ¬ R q ∧ GotApart q 1
  held : HeldOk S R W m cs

/-- **The blocks `cs` at a return**: data memory that does not wrap around, each ending below `2 ^ 64`. That they are off the caller's
bytes is `Framed.off`. -/
def BlocksIn (d : DataMem) (cs : List Region) : Prop :=
  ∀ b ∈ cs, b.1 ≠ 0 ∧ 0 < b.2 ∧ Mapped d b.1 b.2 ∧ NoWrap b.1 b.2 ∧ b.1.toNat + b.2 < 2 ^ 64

/-! ## `grow_one` -/

/-- The label of the copy of `grow_one` for the names' `Vec`. -/
def growLabel : Label := ProverX64V3Clmul.Execute.TraceDrowGrowOne.entryLabel

/-- **`grow_one`'s precondition** on the `RawVec` at RDI, its capacity and its pointer `h`, for elements of 24 bytes: its 16 bytes are
`W`'s, its block is `cs`, and the new capacity's bytes with the alignment are at most `2 ^ 63` (`Layout::array`). -/
structure GrowPre (S : Nat) (h : VecHdr) (R W : BitVec 64 → Prop) (cs : List Region) (m : MachineData) : Prop where
  fn : FnPre S R W cs m
  cap : WordAt m.dmem (reg m .rdi) 8 h.cap.toNat
  ptr : WordAt m.dmem (reg m .rdi + 8#64) 8 h.ptr.toNat
  noWrap : NoWrap (reg m .rdi) 16
  wr : ∀ q, InRange (reg m .rdi) 16 q → W q
  block : cs = h.block 24
  fits : 24 * max (2 * h.cap.toNat) 4 + 8 ≤ 2 ^ 63

/-- **`grow_one`'s postcondition**: the `RawVec` has twice the capacity, at least 4, in the block `cs'`, aligned to 8, which starts
with the old block's bytes. -/
def GrowPost (h : VecHdr) (m : MachineData) (cs' : List Region) (m' : MachineData) : Prop :=
  m'.df = false ∧ ∃ h' : VecHdr, cs' = h'.block 24 ∧ h'.cap.toNat = max (2 * h.cap.toNat) 4 ∧
    WordAt m'.dmem (reg m .rdi) 8 h'.cap.toNat ∧ WordAt m'.dmem (reg m .rdi + 8#64) 8 h'.ptr.toNat ∧
    h'.ptr.toNat % 8 = 0 ∧ BlocksIn m'.dmem cs' ∧ BytesAt m'.dmem h'.ptr (bytesOf m.dmem h.ptr (24 * h.cap.toNat))

/-! ## `reserve_rehash` -/

/-- The label of the names' `reserve_rehash`. -/
def strRehashLabel : Label := ProverX64V3Clmul.Execute.ExecuteFoldClosure0.entryLabel

/-- **`reserve_rehash`'s precondition** on the names' map at RDI, the table `t` at `ctrl` that holds `mp`, the keys' bytes among `N`: its
32 bytes are `W`'s, its block is `cs`; the keys' bytes, the constant pool and the empty table's group are `R`'s. The table has no
room left and no `DELETED` byte, so the copy resizes; it has fewer than `2 ^ 32` entries, so no size overflows. -/
structure RehashPre (S : Nat) (N : BitVec 64 → Prop) (ctrl : BitVec 64) (t : RawTable String Nat) (mp : String → Option Nat)
    (R W : BitVec 64 → Prop) (cs : List Region) (m : MachineData) : Prop where
  fn : FnPre S R W cs m
  tbl : RawTableAtBy 24 (strEntryIn N) m.dmem (reg m .rdi) ctrl t
  rep : t.Rep strFoldHash mp
  full : t.growth = 0
  noDel : NoDeleted t
  few : t.items < 2 ^ 32
  noWrap : NoWrap (reg m .rdi) 32
  wr : ∀ q, InRange (reg m .rdi) 32 q → W q
  block : cs = HashTable.block 24 ctrl t.mask
  names : ∀ q, N q → R q
  empty : t.mask = 0 → NoWrap ctrl 16 ∧ ∀ q, InRange ctrl 16 q → R q
  pools : HashTable.PoolsAt m.dmem strPools
  poolsR : ∀ b ∈ HashTable.poolRegions strPools, NoWrap b.1 b.2 ∧ ∀ q, InRange b.1 b.2 q → R q

/-- **`reserve_rehash`'s postcondition**: the map at RDI is a table `t'` in the block `cs'` that holds `mp`, with room for one more entry and
no `DELETED` byte. -/
def RehashPost (N : BitVec 64 → Prop) (mp : String → Option Nat) (m : MachineData) (cs' : List Region) (m' : MachineData) : Prop :=
  m'.df = false ∧ ∃ (ctrl' : BitVec 64) (t' : RawTable String Nat), cs' = HashTable.block 24 ctrl' t'.mask ∧
    RawTableAtBy 24 (strEntryIn N) m'.dmem (reg m .rdi) ctrl' t' ∧ t'.Rep strFoldHash mp ∧ 1 ≤ t'.growth ∧ NoDeleted t' ∧
    3 ≤ t'.mask ∧ BlocksIn m'.dmem cs'

end

/-! ## The two interfaces -/

/-- **`grow_one` in a claim**, with `S` bytes of stack: one segment end, the call of `malloc` or of `realloc`. -/
def GrowOneFn [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (stop : MachineState → Prop) : Prop :=
  ∀ h, AllocFn rt S tb stop 1 (Kraken.label! growLabel) (GrowPre S h) (GrowPost h)

/-- **`reserve_rehash` in a claim**, with `S` bytes of stack: two segment ends, the calls of `malloc` and of `free`. -/
def StrRehashFn [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (stop : MachineState → Prop) : Prop :=
  ∀ N ctrl t mp, AllocFn rt S tb stop 2 (Kraken.label! strRehashLabel) (RehashPre S N ctrl t mp) (RehashPost N mp)

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
