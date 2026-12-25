module

public import Bridge.ProverAsm.Statement.Runtime

/-!
# What the setups of `TOPOLOGY` and `POOL` and `hashmap_random_keys` read of the image

A copy of group F's trusted text (`b-u9b-f1-held` at `fadd246086`:
`Runtime/Libc.lean`, `Runtime/Tls.lean` and `Runtime/Pool.lean`), so that `ExecOnce/EntrySetup.lean` can prove these facts of an entry before that
text is here. No statement reads this file. It goes when the text comes. Two clauses differ from the copy: `TopoImage` and
`SpawnHooksIndex` name std's private statics by the lists of the two setups' contracts, `topoStatics` and `spawnStatics`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- `std::sys::random::linux::hashmap_random_keys`'s label in the pinned prover. -/
def hashmapRandomKeysLabel : Label :=
  "_RNvNtNtNtCs8ZKwes1zzDd_3std3sys6random5linux19hashmap_random_keys"

/-- The statics `hashmap_random_keys` writes, in the pinned prover's `.data`: `getrandom::DEVICE`
(a `OnceLock<File>`, 8 bytes), `GETRANDOM_AVAILABLE` and `GRND_INSECURE_AVAILABLE` (an `AtomicBool`
each). -/
def getrandomStatics [Kraken.Labels] : List (BitVec 64 × Nat) :=
  [((Kraken.label! "_RNvNvNtNtNtCs8ZKwes1zzDd_3std3sys6random5linux9getrandom6DEVICE").toBitVec, 8),
    ((Kraken.label! "_RNvNvNtNtNtCs8ZKwes1zzDd_3std3sys6random5linux9getrandom19GETRANDOM_AVAILABLE.0").toBitVec, 1),
    ((Kraken.label! "_RNvNvNtNtNtCs8ZKwes1zzDd_3std3sys6random5linux9getrandom23GRND_INSECURE_AVAILABLE.0").toBitVec, 1)]

/-- `core::io::error::os_functions::OS_FUNCTIONS` (8 bytes, `.data`): the table of the OS error
functions, which `hashmap_random_keys` sets to std's (`hrkOsTable`) on its read-failure path. -/
def hrkOsFunctions : Label := "_RNvNtNtNtCskADBYZwJmSU_4core2io5error12os_functions12OS_FUNCTIONS"
/-- std's OS-error table (`.data.rel.ro`), whose word at `16` is `is_interrupted`, which the read-failure
path calls after setting `OS_FUNCTIONS` to it. -/
def hrkOsTable : Label := ".Lanon.d74135bdccc798679365a46b1d65ca28.71"
def hrkIsInterrupted : Label := "_RNvNtNtNtNtCs8ZKwes1zzDd_3std3sys2io5error4unix14is_interrupted"

/-- **What `hashmap_random_keys` writes** besides the stack and the runtime's memory: `getrandom`'s statics
and `OS_FUNCTIONS`. -/
def hrkWrites [Kraken.Labels] : List (BitVec 64 × Nat) :=
  getrandomStatics ++ [((Kraken.label! hrkOsFunctions).toBitVec, 8)]

/-- The bytes `hrkWrites` names mapped, not wrapping, off the stack `S` and none of the runtime's memory. -/
def HrkStatics [Kraken.Labels] (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  ∀ r ∈ hrkWrites, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧
    ∀ i < r.2, ¬ scratchRet m S (r.1 + BitVec.ofNat 64 i) ∧ ¬ σ.own (r.1 + BitVec.ofNat 64 i)

/-- The C library's functions `hashmap_random_keys` calls through a GOT slot (`syscall`, for the
`getrandom` system call when the C library has no `getrandom`, is also one of `runtimeSyms`). -/
def hrkLibcSyms : List Label := ["getrandom", "__errno_location", "read", "syscall"]

/-- The vtable that `OnceLock<File>::initialize` for `getrandom::DEVICE` hands to `Once::call`, and its
closure (`call_mut`, at `32`). -/
def hrkDeviceVtable : Label := ".Lanon.d74135bdccc798679365a46b1d65ca28.10"
def hrkDeviceClosure : Label :=
  "_RNCINvMs0_NtNtCs8ZKwes1zzDd_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockNtNtBc_2fs4FileE10initializeNCNvNtNtNtBc_3sys6random5linux9getrandom0NtNtNtCskADBYZwJmSU_4core2io5error5ErrorE0E0Bc_"

/-- The targets of the jump on `errno - 1` after `getrandom` fails (`.LJTI1119_0`), for `errno` up to `38`:
`EPERM` and `ENOSYS` to `/dev/urandom`, `EINTR` again, `EAGAIN`, `EINVAL`, and the panic for the others. -/
def hrkJump (i : Nat) : Label :=
  if i = 0 ∨ i = 37 then ".LLinuxHashmapRandomKeys_26"
  else if i = 3 then ".LLinuxHashmapRandomKeys_12"
  else if i = 10 then ".LLinuxHashmapRandomKeys_24"
  else if i = 21 then ".LLinuxHashmapRandomKeys_8"
  else ".LLinuxHashmapRandomKeys_10"

/-- The targets of the same jump after the system call fails (`.LJTI1119_1`). -/
def hrkJumpSys (i : Nat) : Label :=
  if i = 0 ∨ i = 37 then ".LLinuxHashmapRandomKeys_26"
  else if i = 3 then ".LLinuxHashmapRandomKeys_16"
  else if i = 10 then ".LLinuxHashmapRandomKeys_24"
  else if i = 21 then ".LLinuxHashmapRandomKeys_19"
  else ".LLinuxHashmapRandomKeys_10"

/-- The jump table of `n` entries at `t`: entry `i` is an `i32` whose sign extension is the offset of `target i` from
the table. -/
def JumpTab [Kraken.Labels] (d : DataMem) (t : Label) (n : Nat) (target : Nat → Label) : Prop :=
  ∀ i < n, ∃ v : BitVec 32,
    WordAt d ((Kraken.label! t).toBitVec + BitVec.ofNat 64 (4 * i)) 4 v.toNat ∧
      (Kraken.label! t).toBitVec + v.signExtend 64 = (Kraken.label! (target i)).toBitVec

/-- The jump table of 38 entries at `t`, one of `hashmap_random_keys`' two. -/
def JumpAt [Kraken.Labels] (d : DataMem) (t : Label) (target : Nat → Label) : Prop := JumpTab d t 38 target

/-- The other bytes the code only reads: `open64`'s GOT slot (`File::open_c`), the two jump tables, and the
constant of `DEVICE`'s initializer's `vpshufb`. -/
def hrkImageReads [Kraken.Labels] : List (BitVec 64 × Nat) :=
  [(gotAddr "open64", 8), ((Kraken.label! ".LJTI1119_0").toBitVec, 152),
    ((Kraken.label! ".LJTI1119_1").toBitVec, 152), ((Kraken.label! ".LCPI1124_0").toBitVec, 16)]

/-- std's error for a path with a NUL byte, whose address `DEVICE`'s closure returns after it poisons the `Once`
word. -/
def hrkPathError : Label := ".Lanon.d74135bdccc798679365a46b1d65ca28.74"

/-- **The rest of what the code reads at the entry `m` of `hashmap_random_keys`**, none of which depends on the
runtime: RSP `8` modulo `16` (System V; the code stores 16 aligned bytes in its frame and calls `Once::call`); the
statics it writes (`hrkWrites`) apart from the runtime's GOT slots, which `HrkPost` keeps; `open64`'s GOT slot
holding the function, the two jump tables their targets, and the constant and std's OS-error
table data memory (the constant's value does not matter; `RandomInit` gives the table's word at `16`); and the
error of a path with a NUL byte (`hrkPathError`) not at the address `0`, which the code reads as success. -/
def HrkImage [Kraken.Labels] (m : MachineData) : Prop :=
  (rspOf m).toNat % 16 = 8 ∧ (∀ w ∈ hrkWrites, GotApart w.1 w.2) ∧
    WordAt m.dmem (gotAddr "open64") 8 (Kraken.label! "open64").toBitVec.toNat ∧
    JumpAt m.dmem ".LJTI1119_0" hrkJump ∧ JumpAt m.dmem ".LJTI1119_1" hrkJumpSys ∧
    Mapped m.dmem (Kraken.label! ".LCPI1124_0").toBitVec 16 ∧
    Mapped m.dmem (Kraken.label! hrkOsTable).toBitVec 24 ∧ (Kraken.label! hrkPathError).toBitVec ≠ 0

/-- The bytes `hashmap_random_keys` and its callees only read, besides the stack and the runtime's memory:
the `call_mut` word of `hrkDeviceVtable`, std's OS-error table `hrkOsTable` (24 bytes), the GOT slots of
`hrkLibcSyms`, and `hrkImageReads`. -/
def hrkReads [Kraken.Labels] : List (BitVec 64 × Nat) :=
  [((Kraken.label! hrkDeviceVtable).toBitVec + 32#64, 8), ((Kraken.label! hrkOsTable).toBitVec, 24)] ++
    hrkLibcSyms.map (fun l ↦ (gotAddr l, 8)) ++ hrkImageReads

/-- The bytes `hashmap_random_keys` and its callees read or write besides the stack and the runtime's
memory: what it writes (`hrkWrites`: the three statics, `DEVICE`'s full 8 bytes among them, and
`OS_FUNCTIONS`) and what it only reads (`hrkReads`). -/
def hrkRegions [Kraken.Labels] : List (BitVec 64 × Nat) := hrkWrites ++ hrkReads

/-- **`hashmap_random_keys`'s entry state**, with the runtime at `σ` and `S` bytes of stack: the statics
valid (`RandomStatics`); the `call_mut` word of `hrkDeviceVtable` holding `hrkDeviceClosure`; the word of
`hrkOsTable` at `16` holding `is_interrupted`; the GOT slot of each of `hrkLibcSyms` holding the function
the loader binds; the regions it writes (`hrkWrites`) pairwise apart and apart from every region it reads
(`hrkReads`; the read-only regions need not be apart from each other: the slots' own layout is the
loader's, `LoaderImage`), and the regions `hrkRegions` none wrapping, none on the stack or the
runtime's memory; and what else the code reads of the image, with RSP aligned (`HrkImage`). Facts of the initial image, the loader and the earlier calls, not of the kernel. At a
NEXT call: `RandomStatics` from the last call's `HrkPost` (at the process's first call, the image's bytes);
the read-only words are not in `hrkWrites` and
apart from it, so the last call kept them; the stack and ownership clauses are the next caller's. -/
def RandomInit [Kraken.Labels] (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  RandomStatics m.dmem ∧
    WordAt m.dmem ((Kraken.label! hrkDeviceVtable).toBitVec + 32#64) 8
      (Kraken.label! hrkDeviceClosure).toBitVec.toNat ∧
    WordAt m.dmem ((Kraken.label! hrkOsTable).toBitVec + 16#64) 8 (Kraken.label! hrkIsInterrupted).toBitVec.toNat ∧
    (∀ l ∈ hrkLibcSyms, WordAt m.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat) ∧
    hrkWrites.Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) ∧
    (∀ w ∈ hrkWrites, ∀ r ∈ hrkReads, Apart w.1 w.2 r.1 r.2) ∧
    (∀ r ∈ hrkRegions, NoWrap r.1 r.2 ∧
      ∀ i < r.2, ¬ scratchRet m S (r.1 + BitVec.ofNat 64 i) ∧ ¬ σ.own (r.1 + BitVec.ofNat 64 i)) ∧ HrkImage m

/-- The `tls_index` of the local-dynamic access to `RandomState::new`'s thread-local `KEYS` (a
`Cell<(u64, u64)>` with its state byte, 24 bytes) in the pinned prover: the `…KEYS…@TLSLD`
operand, RDI at `LocalKey::with`'s `callq __tls_get_addr@PLT`. -/
def keysTlsIndexLabel : Label :=
  "_RNvNCNKNvNvMNtNtCs8ZKwes1zzDd_3std4hash6randomNtBa_11RandomState3new4KEYS0s_023___RUST_STD_INTERNAL_VAL@TLSLD"

/-- The `Once::call` vtable that `OnceLock<Topology>::initialize` passes (`.data.rel.ro`). -/
def topoOnceVtableLabel : Label := ".Lanon.607ba1a7bd7acfc380732952602b524f.10"

/-- The closure in that vtable's `call_mut` slot: `call_once_force`'s closure around
`default_topology`. -/
def topoOnceClosureLabel : Label :=
  "_RNCINvMs0_NtNtCs8ZKwes1zzDd_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockNtNtCsbEINLP2WzYj_8parallel8topology8TopologyE10initializeNCINvB1a_11get_or_initNvB1I_16default_topologyE0zE0E0B1K_"

/-- The C library's functions that `TOPOLOGY`'s setup calls through a GOT slot, besides `runtimeSyms`, `hrkLibcSyms`
and `open64` (`HrkImage`). -/
def topoLibcSyms : List Label := ["sched_getaffinity", "sysconf", "close", "lseek64", "fstat64", "stat64"]

/-- The mount point of cgroup v2, `/sys/fs/cgroup`, and the two of a v1 `cpu` hierarchy that std tries first. -/
def topoMountLabels : List Label :=
  [".Lanon.d74135bdccc798679365a46b1d65ca28.482", ".Lanon.d74135bdccc798679365a46b1d65ca28.131",
    ".Lanon.d74135bdccc798679365a46b1d65ca28.132"]

/-- The table of the three functions that give a cgroup v1 mount point (`.data.rel.ro`), and what it holds. -/
def topoMountTable : Label := ".Lanon.d74135bdccc798679365a46b1d65ca28.479"
def topoMountFns : List Label :=
  ["_RNvYNCNvNtNtNtNtCs8ZKwes1zzDd_3std3sys6thread4unix7cgroups8quota_v10INtNtNtCskADBYZwJmSU_4core3ops8function6FnOnceTRNtNtBe_4path4PathEE9call_onceBe_",
    "_RNvYNCNvNtNtNtNtCs8ZKwes1zzDd_3std3sys6thread4unix7cgroups8quota_v1s_0INtNtNtCskADBYZwJmSU_4core3ops8function6FnOnceTRNtNtBe_4path4PathEE9call_onceBe_",
    "_RNvNtNtNtNtCs8ZKwes1zzDd_3std3sys6thread4unix7cgroups15find_mountpoint"]

/-- The template of `/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list`, which `core::fmt::write` parses:
a literal of `27` bytes, an argument, a literal of `30` bytes, the end. -/
def topoTemplateLabel : Label := ".Lanon.607ba1a7bd7acfc380732952602b524f.46"
def topoTemplate : List UInt8 :=
  [27, 47, 115, 121, 115, 47, 100, 101, 118, 105, 99, 101, 115, 47, 115, 121, 115, 116, 101, 109, 47, 99, 112, 117, 47,
    99, 112, 117, 192, 30, 47, 116, 111, 112, 111, 108, 111, 103, 121, 47, 116, 104, 114, 101, 97, 100, 95, 115, 105,
    98, 108, 105, 110, 103, 115, 95, 108, 105, 115, 116, 0]

/-- The empty `HashSet`: the control bytes' address, then three words `0` (the mask, the room left, the count). -/
def topoEmptySet : Label := ".Lanon.607ba1a7bd7acfc380732952602b524f.15"

/-- The constants and strings `perf_cores` itself reads, with their sizes. -/
def topoImageOwn : List (Label × Nat) :=
  [(".LCPI584_0", 16), (".LCPI584_1", 16), (".LCPI584_2", 16), (".LCPI584_3", 16), (".LCPI584_4", 16),
    (".LCPI584_5", 16), (".LCPI584_6", 16), (".LCPI584_7", 16), (".LCPI584_9", 32), (".LCPI584_10", 16),
    (".LCPI584_11", 16), (".LCPI584_12", 32), (".LCPI584_13", 8), (".LCPI584_14", 8), (".LCPI584_15", 8),
    (".LCPI584_16", 8), (".LCPI584_17", 16), (".LCPI584_18", 1),
    (".Lanon.d74135bdccc798679365a46b1d65ca28.478", 17), (".Lanon.d74135bdccc798679365a46b1d65ca28.90", 3),
    (".Lanon.d74135bdccc798679365a46b1d65ca28.480", 16), (".Lanon.d74135bdccc798679365a46b1d65ca28.481", 17),
    (".Lanon.d74135bdccc798679365a46b1d65ca28.482", 14), (".Lanon.d74135bdccc798679365a46b1d65ca28.483", 18),
    (".Lanon.607ba1a7bd7acfc380732952602b524f.45", 24), (".Lanon.607ba1a7bd7acfc380732952602b524f.30", 17),
    (".Lanon.607ba1a7bd7acfc380732952602b524f.31", 18), (topoEmptySet, 32), (topoTemplateLabel, 61), (topoMountTable, 24)]

/-- `String`'s table of `fmt::Write` functions, and `write_str`, its word at `24`, which `core::fmt::write` calls. -/
def topoStrWriteTable : Label := ".Lanon.5b0891c04f682e9f79adc2d5f0bf2573.38"
def topoWriteStr : Label :=
  "_RNvXsZ_NtCsgFX3jaOk65H_5alloc6stringNtB5_6StringNtNtCskADBYZwJmSU_4core3fmt5Write9write_str"

/-- The strings whose bytes matter: the empty path that `statx` gets with an open descriptor, `/proc/self/mountinfo`,
the two names that `find_mountpoint` compares a line's fields with, `Cpus_allowed_list:`, which `perf_cores` finds at
the start of a line (its last byte is ASCII, so the rest of the line is UTF-8 too), and `cpu.cfs_quota_us` and
`cpu.cfs_period_us`, the file names that `quota_v1` appends to a path (they hold no `/`, so its loop over the parent
directories ends). -/
def topoStrings : List (Label × List UInt8) :=
  [(".Lanon.d74135bdccc798679365a46b1d65ca28.126", [0]),
    (".Lanon.d74135bdccc798679365a46b1d65ca28.476",
      [47, 112, 114, 111, 99, 47, 115, 101, 108, 102, 47, 109, 111, 117, 110, 116, 105, 110, 102, 111]),
    (".Lanon.d74135bdccc798679365a46b1d65ca28.477", [99, 103, 114, 111, 117, 112]),
    (".Lanon.d74135bdccc798679365a46b1d65ca28.90", [99, 112, 117]),
    (".Lanon.607ba1a7bd7acfc380732952602b524f.31",
      [67, 112, 117, 115, 95, 97, 108, 108, 111, 119, 101, 100, 95, 108, 105, 115, 116, 58]),
    (".Lanon.d74135bdccc798679365a46b1d65ca28.480",
      [99, 112, 117, 46, 99, 102, 115, 95, 113, 117, 111, 116, 97, 95, 117, 115]),
    (".Lanon.d74135bdccc798679365a46b1d65ca28.481",
      [99, 112, 117, 46, 99, 102, 115, 95, 112, 101, 114, 105, 111, 100, 95, 117, 115])]

/-- `core::str`'s table of the length of a UTF-8 sequence by its first byte (`0`: none starts so). -/
def topoUtf8Widths : List UInt8 :=
  List.replicate 128 1 ++ List.replicate 66 0 ++ List.replicate 30 2 ++ List.replicate 16 3 ++ List.replicate 5 4 ++
    List.replicate 11 0

/-- The 100 pairs of decimal digits, `00` to `99`. -/
def topoDigits : List UInt8 :=
  (List.range 100).flatMap fun i ↦ [UInt8.ofNat (48 + i / 10), UInt8.ofNat (48 + i % 10)]

/-- The constants, strings, tables and constant error messages its callees read. Of a constant message only its
address matters but for the first, whose kind `std::sys::fs::exists` reads. -/
def topoImageCallees : List (Label × Nat) :=
  [(".Lanon.d74135bdccc798679365a46b1d65ca28.131", 18), (".Lanon.d74135bdccc798679365a46b1d65ca28.132", 26),
    (".Lanon.d74135bdccc798679365a46b1d65ca28.476", 20), (".Lanon.d74135bdccc798679365a46b1d65ca28.477", 6),
    (".Lanon.d74135bdccc798679365a46b1d65ca28.215", 1), (".Lanon.d74135bdccc798679365a46b1d65ca28.126", 1),
    (".LCPI1115_0", 16), (".LCPI1115_1", 16), (".LCPI1115_2", 16), (".LCPI1115_3", 16), (".LCPI1115_4", 16),
    (".LCPI1125_0", 16), (".LCPI1110_0", 16), (".LCPI1117_0", 16), (".LCPI114_0", 16), (".LCPI859_0", 16),
    (".LCPI55_0", 16), (".LCPI572_0", 16), (".LCPI573_0", 32),
    (".Lswitch.table._RNvNtNtNtNtCs8ZKwes1zzDd_3std3sys2io5error4unix17decode_error_kind", 122),
    (".Lanon.0f363c1c2085502831f1e7e323c26323.194", 200), (".Lanon.0f363c1c2085502831f1e7e323c26323.199", 256),
    (topoStrWriteTable, 48),
    ("_RNvNtNtNtCskADBYZwJmSU_4core7unicode12unicode_data11white_space14WHITESPACE_MAP", 256),
    (".LJTI1108_0", 16), (".LJTI977_0", 24),
    (".Lanon.d74135bdccc798679365a46b1d65ca28.74", 24)]

/-- The vector constants whose values matter: the byte searches of `find_mountpoint` (the line feed and the space of a
line of `/proc/self/mountinfo`), of `memchr_aligned`, of `SplitInternal::next_back` and of the setup's other callees;
and what an insert into the hash set subtracts from its room left and count (`.LCPI584_17`: `0` and `-1`). Each is two
words of 8 bytes. -/
def topoVectors : List (Label × Nat × Nat) :=
  [(".LCPI1115_0", 0xf5f5f5f5f5f5f5f5, 0xf5f5f5f5f5f5f5f5), (".LCPI1115_1", 0, 0x0a0a0a0a0a0a0a0a),
    (".LCPI1115_2", 0x0101010101010101, 0x0101010101010101), (".LCPI1115_3", 0xdfdfdfdfdfdfdfdf, 0xdfdfdfdfdfdfdfdf),
    (".LCPI1115_4", 0, 0x2020202020202020), (".LCPI114_0", 0x0101010101010100, 0x0101010101010100),
    (".LCPI1117_0", 0x0101010101010100, 0x0101010101010100), (".LCPI1125_0", 0x0101010101010100, 0x0101010101010100),
    (".LCPI1110_0", 0x0101010101010100, 0x0101010101010100), (".LCPI859_0", 0x0101010101010100, 0x0101010101010100),
    (".LCPI55_0", 0x0101010101010100, 0x0101010101010100), (".LCPI584_17", 0, 0xffffffffffffffff)]

/-- **The bytes `TOPOLOGY`'s setup only reads**, besides `hashmap_random_keys`' (`hrkReads`), the stack and the
runtime's memory: the GOT slots of `topoLibcSyms` and of `statx` (a weak symbol: the slot may hold `0`), `KEYS`'
`tls_index`, and the read-only data. -/
def topoImageReads [Kraken.Labels] : List (BitVec 64 × Nat) :=
  (topoLibcSyms ++ ["statx"]).map (fun l ↦ (gotAddr l, 8)) ++ [((Kraken.label! keysTlsIndexLabel).toBitVec, 16)] ++
    (topoImageOwn ++ topoImageCallees).map (fun r ↦ ((Kraken.label! r.1).toBitVec, r.2))

/-- The labels whose addresses are multiples of `16`: `vmovdqa` reads them. -/
def topoAligned16 : List Label :=
  [".LCPI584_0", ".LCPI584_1", ".LCPI584_3", ".LCPI584_4", ".LCPI584_5", ".LCPI584_17", ".LCPI1125_0", ".LCPI1110_0",
    ".LCPI1117_0", ".LCPI114_0", ".LCPI859_0", ".LCPI55_0", ".LCPI572_0"]

/-- std's constant `io::Error` messages the setup's code returns or drops: an error holds the message's address, whose
low two bits are its tag, so they must be `0`. -/
def topoMessages : List Label :=
  [".Lanon.d74135bdccc798679365a46b1d65ca28.74", ".Lanon.d74135bdccc798679365a46b1d65ca28.54",
    ".Lanon.d74135bdccc798679365a46b1d65ca28.446", ".Lanon.d74135bdccc798679365a46b1d65ca28.4"]

/-- **What `TOPOLOGY`'s setup reads of the loaded image**, at its entry `m`, with `S` bytes of stack, the runtime at `σ`
and the thread's block of thread-local storage at `tb`:
- each region of `topoImageReads` data memory that does not wrap around, off the stack and the return address, none of
  it the runtime's, and none of it a byte that the setup writes: `TOPOLOGY`, `KEYS`, `hrkWrites`, `topoStatics`;
- the GOT slots of `topoLibcSyms` holding the functions the loader binds, and `statx`'s holding it or `0`;
- the offset in `KEYS`' `tls_index` `0` (a local-dynamic access: `__tls_get_addr` gives the module's block);
- the addresses' alignments;
- the values that the code's safety, the end of a loop or a callee's contract needs: `from_utf8`'s table of the lengths
  of UTF-8 sequences, the formatter's 100 pairs of decimal digits, the mount points have a letter after their first `/`,
  the strings of `topoStrings`, the vector constants of `topoVectors`, the table of mount functions, the template, the
  word of `String`'s table that the formatter calls, the empty set's three words, the OS-error table's second word, and
  the jump tables of `std::sys::fs::exists` and of `Component`'s equality.
All are facts of the image and the loader. -/
def TopoImage [Kraken.Labels] (S : Nat) (σ : RtState) (tb : BitVec 64) (m : MachineData) : Prop :=
  (∀ r ∈ topoImageReads, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧ ∀ p, InRange r.1 r.2 p →
    ¬ scratchRet m S p ∧ ¬ σ.own p ∧ ¬ InRange (addrOf topologyLabel) 24 p ∧ ¬ InRange (keysCell tb) keysBytes p ∧
      ¬ InStatics (topoStatics tb) p ∧ ∀ w ∈ hrkWrites, ¬ InRange w.1 w.2 p) ∧
    (∀ l ∈ topoLibcSyms, WordAt m.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat) ∧
    (WordAt m.dmem (gotAddr "statx") 8 (Kraken.label! "statx").toBitVec.toNat ∨ WordAt m.dmem (gotAddr "statx") 8 0) ∧
    WordAt m.dmem ((Kraken.label! keysTlsIndexLabel).toBitVec + 8#64) 8 0 ∧
    (∀ l ∈ topoAligned16, (Kraken.label! l).toBitVec.toNat % 16 = 0) ∧
    (Kraken.label! ".LCPI584_9").toBitVec.toNat % 32 = 0 ∧
    (∀ l ∈ topoMessages, (Kraken.label! l).toBitVec.toNat % 4 = 0) ∧
    (∀ l ∈ topoMountLabels, m.dmem.get? ((Kraken.label! l).toBitVec + 1#64) = some 115) ∧
    (∀ i (h : i < topoMountFns.length),
      WordAt m.dmem ((Kraken.label! topoMountTable).toBitVec + BitVec.ofNat 64 (8 * i)) 8
        (Kraken.label! topoMountFns[i]).toBitVec.toNat) ∧
    BytesAt m.dmem (Kraken.label! topoTemplateLabel).toBitVec topoTemplate ∧
    BytesAt m.dmem (Kraken.label! ".Lanon.0f363c1c2085502831f1e7e323c26323.199").toBitVec topoUtf8Widths ∧
    BytesAt m.dmem (Kraken.label! ".Lanon.0f363c1c2085502831f1e7e323c26323.194").toBitVec topoDigits ∧
    (∀ s ∈ topoStrings, BytesAt m.dmem (Kraken.label! s.1).toBitVec s.2) ∧
    (∀ v ∈ topoVectors, WordAt m.dmem (Kraken.label! v.1).toBitVec 8 v.2.1 ∧
      WordAt m.dmem ((Kraken.label! v.1).toBitVec + 8#64) 8 v.2.2) ∧
    WordAt m.dmem ((Kraken.label! topoStrWriteTable).toBitVec + 24#64) 8 (Kraken.label! topoWriteStr).toBitVec.toNat ∧
    (∀ i < 3, WordAt m.dmem ((Kraken.label! topoEmptySet).toBitVec + BitVec.ofNat 64 (8 * (i + 1))) 8 0) ∧
    WordAt m.dmem ((Kraken.label! hrkOsTable).toBitVec + 8#64) 8
      (Kraken.label! "_RNvNtNtNtNtCs8ZKwes1zzDd_3std3sys2io5error4unix17decode_error_kind").toBitVec.toNat ∧
    JumpTab m.dmem ".LJTI1108_0" 4
      (fun i ↦ [".LFsExists_3", ".LFsExists_4", ".LFsExists_2", ".LFsExists_5"].getD i "") ∧
    JumpTab m.dmem ".LJTI977_0" 6 (fun i ↦ [".LPathComponentEq_3", ".LPathComponentEq_12", ".LPathComponentEq_11",
      ".LPathComponentEq_3", ".LPathComponentEq_12", ".LPathComponentEq_11"].getD i "")

/-- The `tls_index` of the local-dynamic access to `SPAWN_HOOKS`: the `…SPAWN_HOOKS…@TLSLD` operand. -/
def spawnHooksTlsIndexLabel : Label :=
  "_RNvNCNKNvNtNtCs8ZKwes1zzDd_3std6thread9spawnhook11SPAWN_HOOKS0023___RUST_STD_INTERNAL_VAL@TLSLD"

/-- **`SPAWN_HOOKS`' `tls_index` at the entry `m` of a setup that spawns**: 16 bytes of data memory that do not wrap
around, the offset word `0` (a local-dynamic access: `__tls_get_addr` gives the module's block), off the stack and
the return address, none of the runtime's, and none of the bytes the setup writes. The loaded image's. -/
def SpawnHooksIndex [Kraken.Labels] (S : Nat) (σ : RtState) (tb : BitVec 64) (m : MachineData) : Prop :=
  Mapped m.dmem (addrOf spawnHooksTlsIndexLabel) 16 ∧ NoWrap (addrOf spawnHooksTlsIndexLabel) 16 ∧
    WordAt m.dmem (addrOf spawnHooksTlsIndexLabel + 8#64) 8 0 ∧
    ∀ q, InRange (addrOf spawnHooksTlsIndexLabel) 16 q →
      ¬ scratchRet m S q ∧ ¬ σ.own q ∧ ¬ InStatics (spawnStatics tb) q ∧ ¬ InRange (addrOf poolLabel) 16 q

end

end ProverAsm.Runtime
