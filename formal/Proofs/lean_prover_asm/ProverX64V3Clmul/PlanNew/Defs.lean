module

public import ProverAsm.Model.Execute.Plan
public import ProverAsm.Runtime.HashTable
public import Bridge.ProverAsm.Statement.RawVec

/-!
# `Plan::new`'s job: the model's numbering in memory (x86-64)

`Plan::new` (`crates/prover/lean_vm_core/src/cpu/execute.rs`) numbers its hint lists' witness
streams in parallel, `parallel::map_collect` of one part per run of `LISTS = 1024` lists (the model's
`numberTask`, `ProverAsm.Model.Execute`). The job's machine code is three functions of the pinned
prover: the shim (`call_once`, `ExecutePlanShim`), the loop over the claim's tasks (`for_each`'s
closure with the user closure inlined, `ExecutePlanClosure0`) and the iterator it collects the hints'
numbers from (`Map<FlatMap<…>>::next`, `ExecutePlanNext`), which keeps a `FastMap<&str, u32>` from a
stream's name to its number and grows it through `reserve_rehash` (`ExecuteFoldClosure0`).

This module states what they compute, in memory:

- `foldHashStr`: `Fold`'s hash of a `&str` (each byte folded in, then `0xff`);
- the index's table: hashbrown's `RawTable` of 24-byte entries, a name's bytes as the key, its
  pointer, length and number (`encIdx`), `IdxRel` the names' numbering it holds;
- `HintAt`, `ListsAt`: the hint lists the job reads (an `RHint`'s tag and, for a witness hint, its
  name's `String`); `NamesAt`: the names' `Vec<(&str, usize)>`; `PartAt`: a task's 56-byte result,
  the names, the hints' numbers and whether one prints;
- `PlanRehashSpec`: the `(&str, u32)` copy of `reserve_rehash`'s contract (`RehashSpecFor`'s pre-
  and postcondition over the entries `planIdxE`, the names' bytes in the hint memory, apart from what
  the call writes, `HintsApart`), a hypothesis of this package (its walk is open);
- `planGrowSym`: the `grow_one` the names' `Vec` grows by, `RawVec<Vec<Drow>>`'s (24-byte elements,
  aligned to 8, as `(&str, usize)`).
-/

namespace ProverX64V3Clmul.PlanNew

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.HashTable ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.RawVec ProverAsm.Model.Execute

@[expose] public section

/-! ## `Fold`'s hash of a name -/

/-- `Fold`'s multiplier. -/
def foldK : Nat := 0x9e3779b97f4a7c15

/-- `Fold`'s step: the 128-bit product with `foldK`, its halves xored (`mulx`, `xor`). -/
def foldMul (x : Nat) : Nat :=
  let p := x % 2 ^ 64 * foldK
  (p % 2 ^ 64) ^^^ (p / 2 ^ 64)

/-- **`Fold`'s hash of a `&str`** (`Hash for str`): each byte xored in and folded, then the `0xff`
terminator. -/
def foldHashStr (bs : List UInt8) : Nat :=
  foldMul (bs.foldl (fun h b ↦ foldMul (h ^^^ b.toNat)) 0 ^^^ 0xff)

/-! ## The index's table -/

/-- A name's bytes. -/
def nameBytes (n : String) : List UInt8 := n.toUTF8.data.toList

/-- `x`'s 8 bytes, little-endian. -/
def u64Bytes (x : Nat) : List UInt8 := (List.range 8).map fun i ↦ UInt8.ofNat (x / 256 ^ i)

/-- The little-endian number of bytes. -/
def leNat (bs : List UInt8) : Nat := bs.foldr (fun b acc ↦ b.toNat + 256 * acc) 0

/-- An index entry's value: the name's pointer, then the stream's number (a `u32`) and 4 bytes of
padding. -/
abbrev IdxVal := BitVec 64 × Vector UInt8 8

/-- The stream's number of an entry. -/
def IdxVal.num (v : IdxVal) : Nat := leNat (v.2.toList.take 4)

/-- An entry's 24 bytes, its key the name's bytes: the `&str` (pointer, length), the number and
the padding. -/
def encIdx (k : List UInt8) (v : IdxVal) : List UInt8 := u64Bytes v.1.toNat ++ u64Bytes k.length ++ v.2.toList

/-- `RawTable<(&str, u32)>::reserve_rehash::<make_hasher<&str, u32, BuildHasherDefault<Fold>>>`,
ingested as `ProverX64V3Clmul.Execute.ExecuteFoldClosure0`. -/
def planRehashLabel : Label :=
  "_RINvMs6_NtCs3BTM885nGDo_9hashbrown3rawINtB6_8RawTableTRemEE14reserve_rehashNCINvNtB8_3map11make_hasherBQ_mINtNtCskADBYZwJmSU_4core4hash18BuildHasherDefaultNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7execute4FoldEE0EB2z_"

/-- **An index entry at `b`** in memory `d`, the hint memory `HM`: its 24 bytes (`encIdx`), and the
name's bytes at its pointer, not wrapping around and in `HM` (the copy hashes the key by reading
them through the pointer). -/
def planIdxE (HM : BitVec 64 → Prop) (d : DataMem) (b : BitVec 64) (k : List UInt8) (v : IdxVal) :
    Prop :=
  BytesAt d b (encIdx k v) ∧ BytesAt d v.1 k ∧ NoWrap v.1 k.length ∧
    ∀ i < k.length, HM (v.1 + BitVec.ofNat 64 i)

/-- The index's `reserve_rehash`'s constant pool, `.LCPI273_0`: sixteen `DELETED` bytes. -/
def planRehashPools : List (Label × List UInt8) := [(".LCPI273_0", List.replicate 16 ctrlDeleted)]

/-- **The hint memory apart from what `reserve_rehash` writes**, the runtime at `σ`, the call's `S`
bytes of stack at `m`: no byte of `HM` the runtime's, in a live block (the old table's and the new
one's among them), the header's at RDI, the call's stack or a GOT slot's. -/
def HintsApart [Kraken.Labels] (HM : BitVec 64 → Prop) (σ : RtState) (S : Nat) (m : MachineData) :
    Prop :=
  ∀ q, HM q → ¬ σ.own q ∧ (∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) ∧ ¬ InRange (reg m .rdi) 32 q ∧
    ¬ scratchRet m S q ∧ GotApart q 1

/-- **The index's `reserve_rehash` contract**: one more entry, for the 24-byte entries of
`(&str, u32)` hashed by `Fold`, each name's bytes in the hint memory `HM` (`planIdxE`), apart from
what the call writes (`HintsApart`): `RehashSpecFor`'s pre- and postcondition with that one more
fact at the entry, which `RehashSpecFor`'s `extra` cannot state (it sees neither the runtime's state
nor the stack). A hypothesis of this package: the copy's walk is open. -/
def PlanRehashSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ (HM : BitVec 64 → Prop) σ ctrl (t : RawTable (List UInt8) IdxVal) mp,
    SpecOrStop (Kraken.label! planRehashLabel)
      (fun m ↦ TablePre 24 (planIdxE HM) foldHashStr planRehashPools (fun _ ↦ True) rt S σ ctrl t mp m ∧
        HintsApart HM σ S m)
      (TablePost 24 (planIdxE HM) foldHashStr 1 rt S σ ctrl t mp)

/-- `RawVec<Vec<trace::Drow>>::grow_one`: the names' `Vec<(&str, usize)>` grows by it (the same
24-byte elements aligned to 8). -/
def planGrowSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VecNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5trace4DrowEE8grow_oneB18_"

/-! ## The hints -/

/-- An `RHint`'s tag (`isa::RHint`'s order). -/
def hintTag : RHint → Nat
  | .frameAddress .. => 0
  | .allocFrames .. => 1
  | .alloc .. => 2
  | .allocDyn .. => 3
  | .allocArm .. => 4
  | .cellAddress .. => 5
  | .witnessStack .. => 6
  | .witnessHeap .. => 7
  | .log2Ceil .. => 8
  | .bitDecompose .. => 9
  | .bitDecomposeExp .. => 10
  | .digitDecomposeExp .. => 11
  | .windowsExp .. => 12
  | .fieldLimbs .. => 13
  | .inverse .. => 14
  | .print .. => 15

/-- **The hint at `p` is `h`**, 40 bytes: its tag; a witness hint's name a `String` (pointer at
`24`, length at `32`) whose bytes are the name's, at `sp h`. -/
structure HintAt (d : DataMem) (p : BitVec 64) (sp : BitVec 64) (h : RHint) : Prop where
  tag : WordAt d p 4 (hintTag h)
  mapped : Mapped d p 40
  name : ∀ n, h.streamName = some n →
    WordAt d (p + 24#64) 8 sp.toNat ∧ WordAt d (p + 32#64) 8 (nameBytes n).length ∧
      BytesAt d sp (nameBytes n) ∧ NoWrap sp (nameBytes n).length

/-- **The hint lists at `lp`**, 32 bytes each: list `j`'s hints' slice at `hp j` (pointer at `0`,
length at `8`), its hint `i` at `hp j + 40 i`, its name's bytes at `sp j i`. -/
structure ListsAt (d : DataMem) (lp : BitVec 64) (hp : Nat → BitVec 64) (sp : Nat → Nat → BitVec 64)
    (L : List (List RHint)) : Prop where
  nw : NoWrap lp (32 * L.length)
  ptr : ∀ j < L.length, WordAt d (lp + BitVec.ofNat 64 (32 * j)) 8 (hp j).toNat
  len : ∀ j (hj : j < L.length), WordAt d (lp + BitVec.ofNat 64 (32 * j + 8)) 8 L[j].length
  hnw : ∀ j (hj : j < L.length), NoWrap (hp j) (40 * L[j].length)
  hint : ∀ j (hj : j < L.length) i (hi : i < L[j].length),
    HintAt d (hp j + BitVec.ofNat 64 (40 * i)) (sp j i) L[j][i]

/-! ## The names and a task's part -/

/-- **The names' `Vec<(&str, usize)>` at `a`**, capacity and pointer `h`: name `i`'s `&str` at
`h.ptr + 24 i` (pointer `np i`, length), its pops at `+ 16`; the name's bytes at `np i`. -/
structure NamesAt (d : DataMem) (a : BitVec 64) (h : VecHdr) (np : Nat → BitVec 64)
    (names : List (String × Nat)) : Prop where
  hdr : VecHdrAt d a h names.length
  str : ∀ i (hi : i < names.length),
    WordAt d (h.ptr + BitVec.ofNat 64 (24 * i)) 8 (np i).toNat ∧
      WordAt d (h.ptr + BitVec.ofNat 64 (24 * i + 8)) 8 (nameBytes names[i].1).length ∧
      WordAt d (h.ptr + BitVec.ofNat 64 (24 * i + 16)) 8 names[i].2 ∧
      BytesAt d (np i) (nameBytes names[i].1)

/-- **The index holds the names' numbering**: a key is a name's bytes exactly when the map holds
it, with that name's pointer and its number. -/
def IdxRel (names : List (String × Nat)) (np : Nat → BitVec 64) (mp : List UInt8 → Option IdxVal) :
    Prop :=
  (∀ i (hi : i < names.length), ∃ v, mp (nameBytes names[i].1) = some v ∧ v.1 = np i ∧ v.num = i) ∧
    ∀ k v, mp k = some v → ∃ i, ∃ hi : i < names.length, nameBytes names[i].1 = k

/-- **A task's part at `a`** (56 bytes, `(Vec<(&str, usize)>, Vec<u32>, bool)`): the names at `a`
(their buffer `hn`), the hints' numbers at `a + 24` (`u32`s, buffer `hi`), whether one prints at
`a + 48`. -/
structure PartAt (d : DataMem) (a : BitVec 64) (hn hi : VecHdr) (np : Nat → BitVec 64)
    (part : List (String × Nat) × List Nat × Bool) : Prop where
  names : NamesAt d a hn np part.1
  ids : VecHdrAt d (a + 24#64) hi part.2.1.length
  id : ∀ k (hk : k < part.2.1.length), WordAt d (hi.ptr + BitVec.ofNat 64 (4 * k)) 4 part.2.1[k]
  printing : d.get? (a + 48#64) = some (if part.2.2 then 1 else 0)

/-- **Task `t`'s run**: the lists from `1024 t` to `min (1024 (t + 1)) n`, their hints in order. -/
def taskHints (L : List (List RHint)) (t : Nat) : List RHint :=
  ((L.drop (t * listsPerTask)).take listsPerTask).flatten

/-- **Task `t`'s part**: the model's numbering of its run's hints. -/
def part (L : List (List RHint)) (t : Nat) : List (String × Nat) × List Nat × Bool :=
  numberTask (taskHints L t)

end

end ProverX64V3Clmul.PlanNew
