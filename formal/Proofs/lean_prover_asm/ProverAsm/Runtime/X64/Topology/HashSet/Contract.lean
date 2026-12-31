module

public import ProverAsm.Runtime.X64.Topology.Big
public import ProverAsm.Runtime.X64.Topology.Effect
public import ProverAsm.Model.HashTable.Rehash

/-!
# The contracts of the hash set of `TOPOLOGY`'s setup

`perf_cores` counts the physical cores with a `HashSet<String>`. These are the contracts of the code it calls for it,
and of the `Vec<usize>` it reads the CPU list into. They are free of content: nothing is said of a hash, and of the
table only what memory safety, the end of its probes and the drop of its strings need.

- `SipWriteSpec`, `HashOneSpec`: `Hasher::write` and `hash_one` read the string and write their own stack (and the
  hasher). They call no function of the runtime. Any value of the hasher is allowed.
- `GrowUsizeSpec`, `ReserveUsizeSpec`: `finish_grow` and `do_reserve_and_handle` of the crate `parallel`, whose
  elements are 8 bytes.
- `SetRehashSpec`: `reserve_rehash`, for a full table without `DELETED` bytes. `perf_cores` only inserts, and calls it
  when `growth_left` is `0`, so its rehash in place is dead code.

`SetOk` is the shape of a table that only inserts have filled; `setStrs` is the list of its strings, which
`reserve_rehash` keeps up to a permutation: `perf_cores` frees their blocks at its end.
-/

namespace ProverAsm.Runtime.Topo

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.HashTable

@[expose] public section

/-- **The `n` bytes at `a` that a call only reads**: data memory, not wrapping, off the call's stack. -/
def ReadOk (S : Nat) (m : MachineData) (a : BitVec 64) (n : Nat) : Prop :=
  Mapped m.dmem a n ∧ NoWrap a n ∧ ∀ i < n, ¬ scratchRet m S (a + BitVec.ofNat 64 i)

/-! ## The hasher -/

/-- `<SipHasher13 as Hasher>::write`, the copy of the crate `parallel`. -/
def sipWriteLabel : Label :=
  "_RNvXs3_NtNtCskADBYZwJmSU_4core4hash3sipINtB5_6HasherNtB5_11Sip13RoundsENtB7_6Hasher5writeCsbEINLP2WzYj_8parallel"

/-- **`Hasher::write(self, p, n)`** (RDI, RSI, RDX): it reads the `n` bytes at `p` and writes the hasher's 72 bytes. -/
def SipWriteSpec [Host] (S : Nat) : Prop :=
  Spec (Kraken.label! sipWriteLabel)
    (fun m ↦ StackOk m S ∧ m.df = false ∧ ReadOk S m (reg m .rdi) 72 ∧
      ReadOk S m (reg m .rsi) (reg m .rdx).toNat ∧
      ∀ i < (reg m .rdx).toNat, ¬ InRange (reg m .rdi) 72 (reg m .rsi + BitVec.ofNat 64 i))
    (fun m m' ↦ Saved m m' ∧
      SameOutside m.dmem m'.dmem (fun p ↦ scratch m S p ∨ InRange (reg m .rdi) 72 p) ∧ m'.df = false)

/-- `<RandomState as BuildHasher>::hash_one::<&String>`. -/
def hashOneLabel : Label :=
  "_RINvYNtNtNtCs8ZKwes1zzDd_3std4hash6random11RandomStateNtNtCskADBYZwJmSU_4core4hash11BuildHasher8hash_oneRNtNtCsgFX3jaOk65H_5alloc6string6StringECsbEINLP2WzYj_8parallel"

/-- The hasher's initial state (`.rodata`, 32 bytes). Its value does not matter. -/
def sipInitLabel : Label := ".LCPI573_0"

/-- **`hash_one(k0, k1, p, n)`** (RDI, RSI, RDX, RCX), the keys and the string: RAX is any word. -/
def HashOneSpec [Host] (S : Nat) : Prop :=
  Spec (Kraken.label! hashOneLabel)
    (fun m ↦ StackOk m S ∧ m.df = false ∧ ReadOk S m (reg m .rdx) (reg m .rcx).toNat ∧
      ReadOk S m (Kraken.label! sipInitLabel).toBitVec 32)
    (fun m m' ↦ NoEffectPost S m m' ∧ m'.df = false)

/-! ## The `Vec<usize>` -/

/-- `RawVecInner::finish_grow`, the copy of the crate `parallel`. -/
def growUsizeLabel : Label :=
  "_RNvMs5_NtCsgFX3jaOk65H_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsbEINLP2WzYj_8parallel"

/-- The heap block of `cap` words at `p`: none if `cap` is `0`. -/
abbrev wordsBlk (p : BitVec 64) (cap : Nat) : List Blk := bufBlk p (8 * cap)

/-- **`finish_grow(out, cap, p, n)`** (RDI, RSI, RDX, RCX), for elements of 8 bytes and `n > 0`: `out` holds `1` and
the old block stays, or `out` holds `0` and the address of a block of `n` words that replaces it. After the `1` is the
layout's alignment, or `0` where `n` is `2 ^ 60` or more. -/
def GrowUsizeSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! growUsizeLabel)
    (fun m ↦ CallOk rt S σ (wordsBlk (reg m .rdx) (reg m .rsi).toNat) m ∧ OutOk σ S m (reg m .rdi) 24 ∧
      (∀ i < 24, ¬ InBlks (wordsBlk (reg m .rdx) (reg m .rsi).toNat) (reg m .rdi + BitVec.ofNat 64 i)) ∧
      0 < (reg m .rcx).toNat)
    (fun m m' ↦ ∃ σ', (Eff rt S σ σ' (InRange (reg m .rdi) 24) (wordsBlk (reg m .rdx) (reg m .rsi).toNat)
          (wordsBlk (reg m .rdx) (reg m .rsi).toNat) m m' ∧ WordAt m'.dmem (reg m .rdi) 8 1 ∧
          ∃ a : BitVec 64, WordAt m'.dmem (reg m .rdi + 8#64) 8 a.toNat ∧ (a = 0 → 2 ^ 60 ≤ (reg m .rcx).toNat)) ∨
      ∃ q : BitVec 64, Eff rt S σ σ' (InRange (reg m .rdi) 24) (wordsBlk (reg m .rdx) (reg m .rsi).toNat)
          (wordsBlk q (reg m .rcx).toNat) m m' ∧ WordAt m'.dmem (reg m .rdi) 8 0 ∧
        WordAt m'.dmem (reg m .rdi + 8#64) 8 q.toNat)

/-- `RawVecInner::reserve::do_reserve_and_handle`, the copy of the crate `parallel`. -/
def reserveUsizeLabel : Label :=
  "_RINvNvMs2_NtCsgFX3jaOk65H_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsbEINLP2WzYj_8parallel"

/-- **`do_reserve_and_handle(v, len, add)`** (RDI, RSI, RDX) on the `RawVec<usize>` at `v`, its capacity `cap` and its
address `p`: afterwards it has room for `len + add` words. Its only caller asks for the CPUs of a range from RBP to R13. -/
def ReserveUsizeSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ (p : BitVec 64) cap, TopoOrStop (Kraken.label! reserveUsizeLabel)
    (fun m ↦ CallOk rt S σ (wordsBlk p cap) m ∧ OutOk σ S m (reg m .rdi) 16 ∧
      (∀ i < 16, ¬ InBlks (wordsBlk p cap) (reg m .rdi + BitVec.ofNat 64 i)) ∧
      WordAt m.dmem (reg m .rdi) 8 cap ∧ WordAt m.dmem (reg m .rdi + 8#64) 8 p.toNat ∧ (reg m .rsi).toNat ≤ cap ∧
      (reg m .rdx).toNat ≤ (reg m .r13).toNat - (reg m .rbp).toNat + 1)
    (fun m m' ↦ ∃ σ' q cap', Eff rt S σ σ' (InRange (reg m .rdi) 16) (wordsBlk p cap) (wordsBlk q cap') m m' ∧
      WordAt m'.dmem (reg m .rdi) 8 cap' ∧ WordAt m'.dmem (reg m .rdi + 8#64) 8 q.toNat ∧
      (reg m .rsi).toNat + (reg m .rdx).toNat ≤ cap' ∧ cap ≤ cap' ∧ 0 < cap')

/-! ## The table -/

/-- A `String`'s words: its capacity, address and length. -/
structure Str where
  cap : Nat
  ptr : BitVec 64
  len : Nat

/-- The values of a `HashSet<String>`'s table: bucket `i`'s key is its string. -/
abbrev SetTab := RawTable Str Unit

/-- A bucket's 24 bytes: the string. -/
def strE (d : DataMem) (b : BitVec 64) (k : Str) (_ : Unit) : Prop := VecAt d b k.ptr k.cap k.len

/-- **Memory `d` holds the set `t` at `a`**, its control bytes at `ctrl`: the four words `ctrl`, `bucket_mask`,
`growth_left`, `items`, the control bytes and the strings of the full buckets. -/
abbrev SetAt (d : DataMem) (a ctrl : BitVec 64) (t : SetTab) : Prop := RawTableAtBy 24 strE d a ctrl t

/-- **What `reserve_rehash` finds of the set `t` at `a`**: its four words, and the rest of `SetAt` if it has a block. The
empty table's control bytes are a static that the function does not read. -/
structure SetIn (d : DataMem) (a ctrl : BitVec 64) (t : SetTab) : Prop where
  ptr : WordAt d a 8 ctrl.toNat
  mask : WordAt d (a + 8#64) 8 t.mask
  growth : WordAt d (a + 16#64) 8 t.growth
  items : WordAt d (a + 24#64) 8 t.items
  tab : t.mask ≠ 0 → SetAt d a ctrl t

theorem SetAt.setIn {d : DataMem} {a ctrl : BitVec 64} {t : SetTab} (h : SetAt d a ctrl t) : SetIn d a ctrl t :=
  ⟨h.ptr, h.mask, h.growth, h.items, fun _ ↦ h⟩

/-- The strings of the full buckets, in the buckets' order. -/
def setStrs (t : SetTab) : List Str := t.fullList.map t.key

/-- **A table that only inserts have filled**: its buckets a power of two, at least 4 but for the empty table; the
trailing control bytes mirror the first ones (`Shape`); no byte `DELETED`; `items` counts the full buckets, and with
`growth_left` it makes the capacity. So a probe always ends: a bucket is `EMPTY`. -/
structure SetOk (t : SetTab) : Prop where
  shape : t.Shape
  small : t.mask = 0 ∨ 3 ≤ t.mask
  noDel : ∀ i ≤ t.mask, t.ctrl i ≠ ctrlDeleted
  items : t.items = t.count none
  growth : t.growth + t.items = capOf t.mask

/-- The table's heap block: none for the empty table, whose control bytes are a static. -/
abbrev setBlk (ctrl : BitVec 64) (t : SetTab) : List Blk := HashTable.block 24 ctrl t.mask

/-- `RawTable<(String, ())>::reserve_rehash`, with one entry more asked for. -/
def setRehashLabel : Label :=
  "_RINvMs6_NtCs3BTM885nGDo_9hashbrown3rawINtB6_8RawTableTNtNtCsgFX3jaOk65H_5alloc6string6StringuEE14reserve_rehashNCINvNtB8_3map11make_hasherBQ_uNtNtNtCs8ZKwes1zzDd_3std4hash6random11RandomStateE0ECsbEINLP2WzYj_8parallel"

/-- **The entry of `reserve_rehash(a, k0, k1)`** (RDI, RSI, RDX), the set `t` at `a`: it is full (`growth_left` is
`0`), its block live, its header the caller's; each string's bytes and the hasher's constant are the caller's too,
apart from the block. -/
def SetRehashPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (ctrl : BitVec 64) (t : SetTab)
    (m : MachineData) : Prop :=
  CallOk rt S σ (setBlk ctrl t) m ∧ OutOk σ S m (reg m .rdi) 32 ∧
    (∀ i < 32, ¬ InBlks (setBlk ctrl t) (reg m .rdi + BitVec.ofNat 64 i)) ∧
    SetIn m.dmem (reg m .rdi) ctrl t ∧ SetOk t ∧ t.growth = 0 ∧
    (∀ s ∈ setStrs t, CallerBytes σ S m s.ptr s.len ∧
      ∀ i < s.len, ¬ InBlks (setBlk ctrl t) (s.ptr + BitVec.ofNat 64 i)) ∧
    CallerBytes σ S m (Kraken.label! sipInitLabel).toBitVec 32 ∧
    ∀ i < 32, ¬ InBlks (setBlk ctrl t) ((Kraken.label! sipInitLabel).toBitVec + BitVec.ofNat 64 i)

/-- **Its return**: the set at `a` is a table `t'` with the same strings and room for one more, its new block in place
of the old one. -/
def SetRehashPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (ctrl : BitVec 64) (t : SetTab)
    (m m' : MachineData) : Prop :=
  ∃ σ' ctrl' t', Eff rt S σ σ' (InRange (reg m .rdi) 32) (setBlk ctrl t) (setBlk ctrl' t') m m' ∧
    SetAt m'.dmem (reg m .rdi) ctrl' t' ∧ SetOk t' ∧ 1 ≤ t'.growth ∧ (setStrs t').Perm (setStrs t)

/-- **`reserve_rehash` of the set of strings.** Its stops are the capacity's overflow and a failed allocation. -/
def SetRehashSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ ctrl t, TopoOrStop (Kraken.label! setRehashLabel) (SetRehashPre rt S σ ctrl t) (SetRehashPost rt S σ ctrl t)

end

end ProverAsm.Runtime.Topo
