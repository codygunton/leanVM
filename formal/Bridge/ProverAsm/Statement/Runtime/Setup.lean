module

public import Bridge.ProverAsm.Statement.Runtime.Pool
public import Bridge.ProverAsm.Statement.Runtime.SetupEnds

/-!
# The setups of `TOPOLOGY` and of the pool

The contracts of the two `OnceLock::initialize` calls that the first dispatch of a process makes (`TopologyInitSpec`, `PoolInitSpec`), and what they read of
the loaded image: constants, jump tables, vtables and GOT slots. The code reads these bytes, so the contracts ask for them. No proof of the prover gives them:
they are facts of the linked image and the loader, premises of the end statement.
-/

namespace ProverAsm.Runtime

open NativeRustcX64
open ProverX64V3Clmul.DispKit (Trace BackFrom)

@[expose] public section

/-- The labels of `getrandom::DEVICE`, `GETRANDOM_AVAILABLE` and `GRND_INSECURE_AVAILABLE`. -/
def hrkDevice : Label := "_RNvNvNtNtNtCs8ZKwes1zzDd_3std3sys6random5linux9getrandom6DEVICE"
def hrkAvail : Label := "_RNvNvNtNtNtCs8ZKwes1zzDd_3std3sys6random5linux9getrandom19GETRANDOM_AVAILABLE.0"
def hrkInsecure : Label :=
  "_RNvNvNtNtNtCs8ZKwes1zzDd_3std3sys6random5linux9getrandom23GRND_INSECURE_AVAILABLE.0"

/-- **`hashmap_random_keys`'s statics hold valid values**, for this call and for any next one:
- `GETRANDOM_AVAILABLE` and `GRND_INSECURE_AVAILABLE` each a `bool` (`0` or `1`; std starts them at `1`);
- `DEVICE` (a `OnceLock<File>`, 8 bytes: the `Once` word, then a descriptor, an `i32`) either not opened,
  its word `3` (the image's value), or opened by an earlier call, its word `0`. Never the word `1`
  (another thread opening it, outside the sequential view) nor the poisoned `2`. The descriptor's value is
  not constrained, and what it names (a file, a pipe, nothing) is the kernel's state, OUTSIDE the modeled
  memory: no clause here or in `RtPost` says it is `/dev/urandom` or even open. The contract's progress
  assumption (A2) covers every read on it, whatever it names.
`OS_FUNCTIONS` needs no value: the read-failure path compares it with `hrkOsTable`, writes `hrkOsTable` if
it differs, and reads it only after that; it is in `hrkWrites`, as that path can go on to a normal return
(an `EINTR` retried).
It speaks of a view in which each lookup of the environment, spawn or draw of random keys by another thread has not begun, or has ended. In the real bytes
`ENV_LOCK` can count other readers, and `DEVICE`'s `Once` word can be `1`, at the entry or at a return (`TCB-runtime.md`: ENV-READERS, STD-RANDOM). -/
def RandomStatics [Kraken.Labels] (d : DataMem) : Prop :=
  (∃ b ≤ 1, WordAt d (Kraken.label! hrkAvail).toBitVec 1 b) ∧
    (∃ b ≤ 1, WordAt d (Kraken.label! hrkInsecure).toBitVec 1 b) ∧
    (WordAt d (Kraken.label! hrkDevice).toBitVec 4 3 ∨ WordAt d (Kraken.label! hrkDevice).toBitVec 4 0)

/-! ## What the setups read of the image -/

/-- **The GOT slot of `l` holds the function** that the loader binds: 8 bytes of data memory. -/
def SlotBound [Kraken.Labels] (m : MachineData) (l : Label) : Prop :=
  WordAt m.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat

/-- **The GOT slot of the weak symbol `l` holds `0`**: the C library has no such function. -/
def SlotMissing [Kraken.Labels] (m : MachineData) (l : Label) : Prop := WordAt m.dmem (gotAddr l) 8 0

/-- **The GOT slot of a weak symbol `l`**: it holds the function, or `0`. The code tests the slot's word before each
call, and calls through it only when it is not `0`, so then it holds the function. -/
def WeakSlot [Kraken.Labels] (m : MachineData) (l : Label) : Prop := SlotBound m l ∨ SlotMissing m l

/-- The `tls_index` of the local-dynamic access to `RandomState::new`'s thread-local `KEYS` (a
`Cell<(u64, u64)>` with its state byte, 24 bytes) in the pinned prover: the `…KEYS…@TLSLD`
operand, RDI at `LocalKey::with`'s `callq __tls_get_addr@PLT`. -/
def keysTlsIndexLabel : Label :=
  "_RNvNCNKNvNvMNtNtCs8ZKwes1zzDd_3std4hash6randomNtBa_11RandomState3new4KEYS0s_023___RUST_STD_INTERNAL_VAL@TLSLD"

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

/-- The C library's functions `hashmap_random_keys` calls through a GOT slot, besides `open64` (`HrkImage`), the weak
`getrandom` (`WeakSlot`), and `syscall`, for the `getrandom` system call when the C library has no `getrandom`, which
is one of `runtimeSyms`. They are not in `runtimeSyms`: only the setups' contracts ask for these slots. -/
def hrkLibcSyms : List Label := ["__errno_location", "read"]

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
statics it writes (`hrkWrites`) apart from the runtime's GOT slots, which its postcondition keeps; `open64`'s GOT slot
holding the function, the two jump tables their targets, and the constant and std's OS-error
table data memory (the constant's value does not matter; `RandomInit` gives the table's word at `16`); and the
error of a path with a NUL byte (`hrkPathError`) not at the address `0`, which the code reads as success. -/
def HrkImage [Kraken.Labels] (m : MachineData) : Prop :=
  (rspOf m).toNat % 16 = 8 ∧ (∀ w ∈ hrkWrites, GotApart w.1 w.2) ∧
    SlotBound m "open64" ∧
    JumpAt m.dmem ".LJTI1119_0" hrkJump ∧ JumpAt m.dmem ".LJTI1119_1" hrkJumpSys ∧
    Mapped m.dmem (Kraken.label! ".LCPI1124_0").toBitVec 16 ∧
    Mapped m.dmem (Kraken.label! hrkOsTable).toBitVec 24 ∧ (Kraken.label! hrkPathError).toBitVec ≠ 0

/-- The bytes `hashmap_random_keys` and its callees only read, besides the stack and the runtime's memory:
the `call_mut` word of `hrkDeviceVtable`, std's OS-error table `hrkOsTable` (24 bytes), the GOT slots of
`hrkLibcSyms` and of `getrandom`, and `hrkImageReads`. `syscall`'s slot is `RtPre`'s. -/
def hrkReads [Kraken.Labels] : List (BitVec 64 × Nat) :=
  [((Kraken.label! hrkDeviceVtable).toBitVec + 32#64, 8), ((Kraken.label! hrkOsTable).toBitVec, 24)] ++
    (hrkLibcSyms ++ ["getrandom"]).map (fun l ↦ (gotAddr l, 8)) ++ hrkImageReads

/-- The bytes `hashmap_random_keys` and its callees read or write besides the stack and the runtime's
memory: what it writes (`hrkWrites`: the three statics, `DEVICE`'s full 8 bytes among them, and
`OS_FUNCTIONS`) and what it only reads (`hrkReads`). -/
def hrkRegions [Kraken.Labels] : List (BitVec 64 × Nat) := hrkWrites ++ hrkReads

/-- **`hashmap_random_keys`'s entry state**, with the runtime at `σ` and `S` bytes of stack: the statics
valid (`RandomStatics`); the `call_mut` word of `hrkDeviceVtable` holding `hrkDeviceClosure`; the word of
`hrkOsTable` at `16` holding `is_interrupted`; the GOT slot of each of `hrkLibcSyms` holding the function
the loader binds, and `getrandom`'s holding it or `0` (`WeakSlot`); the regions it writes (`hrkWrites`)
pairwise apart and apart from every region it reads
(`hrkReads`; the read-only regions need not be apart from each other: the slots' own layout is the
loader's), and the regions `hrkRegions` none wrapping, none on the stack or the
runtime's memory; and what else the code reads of the image, with RSP aligned (`HrkImage`). Facts of the initial image, the loader and the earlier calls, not of the kernel. At a
NEXT call: `RandomStatics` from the last call's postcondition (at the process's first call, the image's bytes);
the read-only words are not in `hrkWrites` and
apart from it, so the last call kept them; the stack and ownership clauses are the next caller's. -/
def RandomInit [Kraken.Labels] (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  RandomStatics m.dmem ∧
    WordAt m.dmem ((Kraken.label! hrkDeviceVtable).toBitVec + 32#64) 8
      (Kraken.label! hrkDeviceClosure).toBitVec.toNat ∧
    WordAt m.dmem ((Kraken.label! hrkOsTable).toBitVec + 16#64) 8 (Kraken.label! hrkIsInterrupted).toBitVec.toNat ∧
    ((∀ l ∈ hrkLibcSyms, SlotBound m l) ∧ WeakSlot m "getrandom") ∧
    hrkWrites.Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) ∧
    (∀ w ∈ hrkWrites, ∀ r ∈ hrkReads, Apart w.1 w.2 r.1 r.2) ∧
    (∀ r ∈ hrkRegions, NoWrap r.1 r.2 ∧
      ∀ i < r.2, ¬ scratchRet m S (r.1 + BitVec.ofNat 64 i) ∧ ¬ σ.own (r.1 + BitVec.ofNat 64 i)) ∧ HrkImage m

/-- **The vtable word that `Once::call` reads for a setup**, at the setup's entry `m`: the vtable at `vt` holds the closure `cl` at `32`, in data memory that does not
wrap around, off the stack and the return address, not the runtime's and off the `Once` word. -/
def OnceVtable [Kraken.Labels] (S : Nat) (σ : RtState) (vt cl : Label) (word : BitVec 64) (m : MachineData) : Prop :=
  WordAt m.dmem (addrOf vt + 32#64) 8 (Kraken.label! cl).toBitVec.toNat ∧ NoWrap (addrOf vt + 32#64) 8 ∧
    ∀ p, InRange (addrOf vt + 32#64) 8 p → ¬ scratchRet m S p ∧ ¬ σ.own p ∧ ¬ InRange word 4 p

/-- The `Once::call` vtable that `OnceLock<Topology>::initialize` passes (`.data.rel.ro`). -/
def topoOnceVtableLabel : Label := ".Lanon.607ba1a7bd7acfc380732952602b524f.10"

/-- The closure in that vtable's `call_mut` slot: `call_once_force`'s closure around
`default_topology`. -/
def topoOnceClosureLabel : Label :=
  "_RNCINvMs0_NtNtCs8ZKwes1zzDd_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockNtNtCsbEINLP2WzYj_8parallel8topology8TopologyE10initializeNCINvB1a_11get_or_initNvB1I_16default_topologyE0zE0E0B1K_"

/-- The key of std's thread-local destructors' guard, the first 8 bytes of `enable`'s `DTORS`: `0`, or the key the
first thread to need it made (`LazyKey::lazy_init`). A new worker sets it before its first wait. -/
def dtorsKeyLabel : Label :=
  "_RNvNvNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local5guard3key6enable5DTORS"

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
  it the runtime's, and none of it a byte that the setup writes: `TOPOLOGY` and `topoStatics`;
- the GOT slots of `topoLibcSyms` holding the functions the loader binds, and `statx`'s holding it or `0`
  (`WeakSlot`);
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
    ¬ scratchRet m S p ∧ ¬ σ.own p ∧ ¬ InRange (addrOf topologyLabel) 24 p ∧ ¬ InStatics (topoStatics tb) p) ∧
    (∀ l ∈ topoLibcSyms, SlotBound m l) ∧
    WeakSlot m "statx" ∧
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

/-- The `Once::call` vtable that `OnceLock<&Pool>::initialize` passes (`.data.rel.ro`). -/
def poolOnceVtableLabel : Label := ".Lanon.607ba1a7bd7acfc380732952602b524f.12"

/-- The closure in that vtable's `call_mut` slot: `call_once_force`'s closure around the pool's
setup. -/
def poolOnceClosureLabel : Label :=
  "_RNCINvMs0_NtNtCs8ZKwes1zzDd_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockRNtCsbEINLP2WzYj_8parallel4PoolE10initializeNCINvB1a_11get_or_initNCNvB1J_4pool0E0zE0E0B1J_"

/-- **The statics `POOL`'s setup reads and keeps, apart from what it writes first**, at its entry `m`, with `S` bytes
of stack and the runtime at `σ`. The setup pushes its frames, and `Once::call` sets `POOL`'s `Once` word, before the
closure loads `TOPOLOGY`; the closure stores the pool's address in `POOL`'s first word; and `GLOBAL_PANIC_COUNT` is
still `0` at the return (`PoolAt`'s `NoPanic`). So:
- `TOPOLOGY`'s 20 bytes do not wrap around and are off the stack, the return address and `POOL`'s 12 bytes, none of them the runtime's;
- `POOL`'s 12 bytes are none of the runtime's;
- `GLOBAL_PANIC_COUNT`'s 8 bytes are off the stack and the return address, none of the runtime's and off `POOL`'s
  12 bytes. -/
def PoolInitSep [Kraken.Labels] (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  NoWrap (addrOf topologyLabel) topoBytes ∧
    (∀ q, InRange (addrOf topologyLabel) topoBytes q →
      ¬ scratchRet m S q ∧ ¬ σ.own q ∧ ¬ InRange (addrOf poolLabel) poolStaticBytes q) ∧
    (∀ q, InRange (addrOf poolLabel) poolStaticBytes q → ¬ σ.own q) ∧
    ∀ q, InRange (addrOf globalPanicCountLabel) 8 q →
      ¬ scratchRet m S q ∧ ¬ σ.own q ∧ ¬ InRange (addrOf poolLabel) poolStaticBytes q

/-- **`SPAWN_HOOKS`' `tls_index` at the entry `m` of a setup that spawns**: 16 bytes of data memory that do not wrap
around, the offset word `0` (a local-dynamic access: `__tls_get_addr` gives the module's block), off the stack and
the return address, none of the runtime's, and none of the bytes the setup writes. The loaded image's. -/
def SpawnHooksIndex [Kraken.Labels] (S : Nat) (σ : RtState) (tb : BitVec 64) (m : MachineData) : Prop :=
  Mapped m.dmem (addrOf spawnHooksTlsIndexLabel) 16 ∧ NoWrap (addrOf spawnHooksTlsIndexLabel) 16 ∧
    WordAt m.dmem (addrOf spawnHooksTlsIndexLabel + 8#64) 8 0 ∧
    ∀ q, InRange (addrOf spawnHooksTlsIndexLabel) 16 q →
      ¬ scratchRet m S q ∧ ¬ σ.own q ∧ ¬ InStatics (spawnStatics tb) q ∧ ¬ InRange (addrOf poolLabel) 16 q

/-- The C library's functions that `POOL`'s setup calls through a GOT slot when it spawns, besides `runtimeSyms` and
`__errno_location` (`OnceErrnoSlot`): `getenv` and `strlen` look up `RUST_MIN_STACK`, `dlsym` the least stack size. -/
def poolLibcSyms : List Label :=
  ["getenv", "strlen", "dlsym", "sysconf", "pthread_attr_init", "pthread_attr_setstacksize", "pthread_attr_destroy",
    "pthread_create", "pthread_detach"]

/-- The C library's functions that a new worker's start calls through a GOT slot, besides `runtimeSyms`: its name, its
handle and the key of the thread-local destructors' guard. The sequential view puts the start inside the setup. -/
def workerLibcSyms : List Label :=
  ["pthread_setspecific", "pthread_self", "pthread_setname_np", "pthread_key_create", "pthread_key_delete"]

/-- **The GOT slots that a setup that spawns reads**, at its entry `m`, with `S` bytes of stack and the runtime at `σ`:
each holds the function the loader binds (`SlotBound`), does not wrap around, and is off the stack and the return
address, none of the runtime's, and none of the bytes the setup writes. The loaded image's and the loader's. -/
def PoolSlots [Kraken.Labels] (S : Nat) (σ : RtState) (tb : BitVec 64) (m : MachineData) : Prop :=
  ∀ l ∈ poolLibcSyms ++ workerLibcSyms, SlotBound m l ∧ NoWrap (gotAddr l) 8 ∧
    ∀ q, InRange (gotAddr l) 8 q →
      ¬ scratchRet m S q ∧ ¬ σ.own q ∧ ¬ InStatics (spawnStatics tb) q ∧ ¬ InRange (addrOf poolLabel) 16 q

/-- The template of a worker's name, `parallel-{}`: the literal's length and bytes, an argument, the end. -/
def poolNameTemplate : List UInt8 := [9, 112, 97, 114, 97, 108, 108, 101, 108, 45, 192, 0]

def poolNameTemplateLabel : Label := ".Lanon.607ba1a7bd7acfc380732952602b524f.26"

/-- The name `__pthread_get_minstack` that the setup asks `dlsym` for, with its end. -/
def minStackName : List UInt8 :=
  [95, 95, 112, 116, 104, 114, 101, 97, 100, 95, 103, 101, 116, 95, 109, 105, 110, 115, 116, 97, 99, 107, 0]

def minStackNameLabel : Label := ".Lanon.d74135bdccc798679365a46b1d65ca28.539"

/-- The read-only constants that a setup that spawns and its callees read, with their sizes: two vectors (of the
values nothing is asked), the name's template, `dlsym`'s name, the pairs of decimal digits, the lengths of UTF-8
sequences, and the first four words of `String`'s table of `fmt::Write` functions. -/
def poolConsts : List (Label × Nat) :=
  [(".LCPI593_0", 16), (".LCPI1071_0", 16), (poolNameTemplateLabel, 12), (minStackNameLabel, 23),
    (".Lanon.0f363c1c2085502831f1e7e323c26323.194", 200), (".Lanon.0f363c1c2085502831f1e7e323c26323.199", 256),
    (topoStrWriteTable, 32)]

/-- **What a setup that spawns reads of the loaded image**, at its entry `m`, with `S` bytes of stack and the runtime
at `σ`: each region of `poolConsts` data memory that does not wrap around, off the stack and the return address, none
of the runtime's, and none of the bytes the setup writes; the bytes of the template, of `dlsym`'s name and of the two
tables, and the word of `String`'s table that the formatter calls; `.LCPI1071_0` at a multiple of `16` (`vmovdqa`
reads it); and std's error for a path with a NUL byte at a multiple of `4`: the code tests the address's low two bits,
and calls through it when they are `1`. All are facts of the image and the loader. -/
def PoolImage [Kraken.Labels] (S : Nat) (σ : RtState) (tb : BitVec 64) (m : MachineData) : Prop :=
  (∀ r ∈ poolConsts, Mapped m.dmem (addrOf r.1) r.2 ∧ NoWrap (addrOf r.1) r.2 ∧ ∀ q, InRange (addrOf r.1) r.2 q →
    ¬ scratchRet m S q ∧ ¬ σ.own q ∧ ¬ InStatics (spawnStatics tb) q ∧ ¬ InRange (addrOf poolLabel) 16 q) ∧
    BytesAt m.dmem (addrOf poolNameTemplateLabel) poolNameTemplate ∧
    BytesAt m.dmem (addrOf minStackNameLabel) minStackName ∧
    BytesAt m.dmem (addrOf ".Lanon.0f363c1c2085502831f1e7e323c26323.194") topoDigits ∧
    BytesAt m.dmem (addrOf ".Lanon.0f363c1c2085502831f1e7e323c26323.199") topoUtf8Widths ∧
    WordAt m.dmem (addrOf topoStrWriteTable + 24#64) 8 (addrOf topoWriteStr).toNat ∧
    (addrOf ".LCPI1071_0").toNat % 16 = 0 ∧ (addrOf hrkPathError).toNat % 4 = 0

/-- What a new worker's start reads of the loaded image besides `poolConsts`, `SPAWN_HOOKS`' `tls_index` and the slots
of `PoolSlots`: two `tls_index`es, the
two vtables, and `__errno_location`'s GOT slot. The sequential view puts the start inside the setup. -/
def workerConsts [Kraken.Labels] : List (BitVec 64 × Nat) :=
  [(addrOf currentTlsIndexLabel, 16), (addrOf workerIdTlsIndexLabel, 16),
    (addrOf startVtableLabel, 32), (addrOf handleVtableLabel, 40), (gotAddr "__errno_location", 8)]

/-- **What a new worker's start reads of the loaded image**, at the setup's entry `m`, with `S` bytes of stack and the
runtime at `σ`: each region of `workerConsts` data memory that does not wrap around, off the stack and the return
address, none of the runtime's, and none of the bytes the setup writes; the offset words of the two `tls_index`es `0`
(local-dynamic accesses); the vtables' words that the code calls; `__errno_location`'s slot holding the function,
which a worker calls after a failed futex wait; these regions, `SPAWN_HOOKS`' `tls_index` and the slots of
`workerLibcSyms` apart from the runtime's GOT slots (a worker's own instructions may not read `__tls_get_addr`'s); and
the word `DTORS`, which the threads share, at a multiple of `8`. All are facts of the image and the loader. -/
def WorkerImage [Kraken.Labels] (S : Nat) (σ : RtState) (tb : BitVec 64) (m : MachineData) : Prop :=
  (∀ r ∈ workerConsts, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q →
    ¬ scratchRet m S q ∧ ¬ σ.own q ∧ ¬ InStatics (spawnStatics tb) q ∧ ¬ InRange (addrOf poolLabel) 16 q) ∧
    WordAt m.dmem (addrOf currentTlsIndexLabel + 8#64) 8 0 ∧ WordAt m.dmem (addrOf workerIdTlsIndexLabel + 8#64) 8 0 ∧
    WordAt m.dmem (addrOf startVtableLabel + 24#64) 8 (addrOf startCallLabel).toNat ∧
    WordAt m.dmem (addrOf handleVtableLabel + 32#64) 8 (addrOf handleClosureLabel).toNat ∧
    SlotBound m "__errno_location" ∧
    (∀ r ∈ workerConsts ++ (addrOf spawnHooksTlsIndexLabel, 16) :: workerLibcSyms.map (fun l ↦ (gotAddr l, 8)),
      GotApart r.1 r.2) ∧
    (addrOf dtorsKeyLabel).toNat % 8 = 0

/-- **The statics of std whose values `TOPOLOGY`'s setup keeps** (`StdUsable`) and that it does not write: the stored stack
size `MIN`, `min_stack_size`'s `DLSYM`, and `SPAWN_HOOKS` in the block of thread-local storage at `tb`. -/
def topoKeptStatics [Kraken.Labels] (tb : BitVec 64) : List (BitVec 64 × Nat) :=
  [(addrOf spawnMinLabel, 8), (addrOf minStackDlsymLabel, 8), (spawnHooksCell tb, 16)]

/-! ## The ends of `TOPOLOGY`'s setup that are no return -/

/-- `EINTR` in `errno`, at `e`. -/
def Hrk.Interrupted (d : DataMem) (e : BitVec 64) : Prop := wordOf d e 4 = 4

/-- `-1` with `EINTR`. -/
def Hrk.FailedIntr (e : BitVec 64) (m' : MachineData) : Prop := reg m' .rax = -1#64 ∧ Hrk.Interrupted m'.dmem e

/-- **The result `m` of a call of `l` asks for the same call again**: `-1` with `EINTR`, and for `getrandom` also a count of `0`. std makes the call again. -/
def Hrk.Asks (e : BitVec 64) (l : Label) (m : MachineData) : Prop :=
  ((l = "getrandom" ∨ l = "syscall") ∧ (Hrk.FailedIntr e m ∨ reg m .rax = 0)) ∨ (l = "read" ∧ Hrk.FailedIntr e m) ∨
    (l = "open64" ∧ (reg m .rax).setWidth 32 = -1#32 ∧ Hrk.Interrupted m.dmem e)

/-- **The functions of the C library by which `TOPOLOGY`'s setup asks the system.** -/
def topoRequests : List Label := topoLibcSyms ++ ["read", "open64", "getrandom", "syscall", "statx"]

/-- **What an instance that speaks of a linked file owes for its library.** That the program has no code at an entry, `HostLib.off` says; that each call has an answer is `HostLib.Live`. -/
structure TextOk [Host] : Prop where
  /-- Each function of the C library that the statements name is an entry of it: no contract asks the program to have its code. -/
  entries : ∀ l ∈ "abort" :: (runtimeSyms ++ threadSyms ++ poolLibcSyms ++ topoRequests), Host.library.entry (Kraken.label! l)
  /-- `abort` does not come back: its one answer is the state at its entry. -/
  aborts : ∀ s t, s.pc = Kraken.label! "abort" → Host.library.ans s t → t = s

/-- **`__errno_location`, called from the state `m`, returns `e`**: if the machine enters it with the registers, the stack and the memory of `m`, each run comes back to `m`'s return address with RAX `e`.
The first return is not asked for: where the code after the return address comes to it again on every run, a later RAX could be named too. -/
def ErrnoFrom [Host] (m : MachineData) (e : BitVec 64) : Prop :=
  Eventually (step1 Host.exe) (fun st ↦ BackFrom m st ∧ reg st.data .rax = e) ⟨m, Kraken.label! "__errno_location"⟩

/-- **A request without an answer.** At `st` the machine enters one of `topoRequests`, `syscall` only with the number of `getrandom` (318) or `statx` (332) in RDI, so that a wait on a futex is not meant, and there is an execution from here in which

- no later place is a return of this call; or
- after each place there is one more return to this address, at this RSP, with a result that asks for the same call again (`EINTR`, or `getrandom` with a count of `0`). So std makes the
  request again for ever. `errno` is read at the address that `__errno_location` returns if it is called in the place of this request. -/
def Unanswered [Host] (st : MachineState) : Prop :=
  ∃ l ∈ topoRequests, st.pc = Kraken.label! l ∧ (l = "syscall" → reg st.data .rdi = 318#64 ∨ reg st.data .rdi = 332#64) ∧ ∃ t : Nat → MachineState, Trace t ∧ t 0 = st ∧
    ((∀ j, 0 < j → ¬ BackFrom st.data (t j)) ∨
      ∃ e, ErrnoFrom st.data e ∧ ∀ N, ∃ j, N ≤ j ∧ BackFrom st.data (t j) ∧ Hrk.Asks e l (t j).data)

/-- `std::sys::thread::unix::cgroups::find_mountpoint`, which searches `/proc/self/mountinfo`. -/
def Topo.findMountLabel : Label := "_RNvNtNtNtNtCs8ZKwes1zzDd_3std3sys6thread4unix7cgroups15find_mountpoint"

/-- `Path::_starts_with`, of the path in RDI and RSI and the start in RDX and RCX. -/
def Topo.PathFwd.startsWithLabel : Label := "_RNvMs16_NtCs8ZKwes1zzDd_3std4pathNtB6_4Path12__starts_with"

/-- **The ends of `TOPOLOGY`'s setup that are no return.** The last three are the runs that need not end:

- `stop`: a stop in `Stp`; the contract has the stop entries there (`AtStop`);
- `request`: a request to the system without an answer (`Unanswered`);
- `mounts`: the machine enters `find_mountpoint`, and there is an execution from here that after each place enters `read` once more for this search: a file without an end. Each of these calls returns to directive 155 of
  `find_mountpoint`, the place after its own call of `read`, and is made with the 656 bytes of this call's frame on the stack. A later call of the same function at the same stack height would count as well. The kernel's `/proc/self/mountinfo` ends;
- `mount`: std tests whether a cgroup's path starts with a mount point that has no name in it, only `/` and `.` bytes, such as `/`. Where a cgroup v1 `cpu` hierarchy is mounted there, std can take the parent
  of the path for ever (`cgroups::quota_v1` in `library/std/src/sys/thread/unix.rs`): `/` is its own parent and starts with `/`. A run that comes to this test counts as ended here, also if it would return.

Nothing is claimed of what follows an end. -/
inductive TopologyInitEnd [Host] (Stp : MachineState → Prop) (st : MachineState) : Prop
  | stop (at_ : Stp st)
  | request (no : Unanswered st)
  | mounts (at_ : st.pc = Kraken.label! Topo.findMountLabel) {k : Nat} (code : Host.prog[k]? = some (.label Topo.findMountLabel)) (t : Nat → MachineState) (run : Trace t) (start : t 0 = st)
      (reads : ∀ N, ∃ j, N ≤ j ∧ (t j).pc = Kraken.label! "read" ∧ retOf (t j).data = Host.addrOf (k + 155) ∧ rspOf (t j).data + 656#64 = rspOf st.data)
  | mount (at_ : st.pc = Kraken.label! Topo.PathFwd.startsWithLabel)
      (noName : ∀ i < (reg st.data .rcx).toNat, ∃ c, st.data.dmem.get? (reg st.data .rdx + BitVec.ofNat 64 i) = some c ∧ (c = 47 ∨ c = 46))

/-! ## The contracts -/

/-- **`TOPOLOGY`'s setup**, on the dispatcher, whose block of thread-local storage is `σ.tls 0`, the block `tb` that
`__tls_get_addr` gives it (`TlsGetAddrSpec`): called with `TOPOLOGY` data memory that
does not wrap around, off the scratch stack and the return address, apart from the runtime's GOT slots, not the runtime's, and either not initialized
(its `Once` word is the image's `3`) or complete with a valid count, with std's statics in place (`StaticsReady`, `StdUsable`, `RandomStatics` in `RandomInit`), these and `TOPOLOGY`
off what `hashmap_random_keys` only reads (`hrkReads`: the setup writes them before it reads those), the statics whose values it
keeps off all that it writes (`topoKeptStatics`), the constants and slots of the image that it reads (`OnceVtable`, `RandomInit`,
`TopoImage`), with
`__errno_location`'s GOT slot in place, which `Once::call` loads (`OnceErrnoSlot`), the direction flag clear and RSP `8` modulo `16`. It reads the C
library, the files and the environment (all in the runtime's memory) and writes the 24 bytes of
`TOPOLOGY` and `topoStatics`, statics it does not take (`NoGift`), leaving the hole alone (`HoleKept`), the blocks it leaves live
taken from the runtime (`NewFromRt`), std's statics usable; then
`num_threads()` is some `T ≥ 1`. **TopoNoWrap**: the sum of the two counts does not wrap, `T < 2 ^ 64`. The setup of the pool needs it: it adds the counts modulo `2 ^ 64`, and stores the
sum as the array's length. The pinned initializer stores a literal `0` as the second count (234654), so the sum is one word. These facts about the statics are hypotheses: they are the program's
memory, not the runtime's, so the runtime's invariant cannot state them.

Or it comes to an end of `TopologyInitEnd`: a stop entry, as it allocates and can panic; a request to the system without an answer; a search in `/proc/self/mountinfo` that reads for
ever; or a cgroup mount point without a name. At these ends nothing more is claimed. -/
def TopologyInitSpec [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) : Prop :=
  ∀ σ m, (RtPre rt S σ m ∧ σ.tls 0 = tb ∧ Mapped m.dmem (addrOf topologyLabel) 24 ∧
      NoWrap (addrOf topologyLabel) 24 ∧
      (∀ p, InRange (addrOf topologyLabel) 24 p → ¬ scratchRet m S p ∧ ¬ σ.own p ∧ ∀ r ∈ hrkReads, ¬ InRange r.1 r.2 p) ∧
      GotApart (addrOf topologyLabel) 24 ∧
      (WordAt m.dmem (addrOf topologyLabel + 16#64) 4 3 ∨ ∃ T < 2 ^ 64, TopologyAt T m.dmem) ∧
      StaticsReady S σ (topoStatics (σ.tls 0))
        (fun p ↦ InRange (addrOf topologyLabel) 24 p ∨ ∃ r ∈ hrkReads, InRange r.1 r.2 p) m ∧
      StaticsReady S σ (topoKeptStatics (σ.tls 0))
        (fun p ↦ InRange (addrOf topologyLabel) 24 p ∨ InStatics (topoStatics (σ.tls 0)) p) m ∧ StdUsable (σ.tls 0) m.dmem ∧
      OnceVtable S σ topoOnceVtableLabel topoOnceClosureLabel (addrOf topologyLabel + 16#64) m ∧ RandomInit S σ m ∧ TopoImage S σ (σ.tls 0) m ∧
      OnceErrnoSlot S m ∧ Apart (addrOf topologyLabel) 24 (gotAddr "__errno_location") 8 ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8) →
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ∃ σ' T, RtPost rt S σ σ'
        (fun p ↦ InRange (addrOf topologyLabel) 24 p ∨ InStatics (topoStatics (σ.tls 0)) p) m st.data ∧
      NoGift σ σ' m ∧ KeepsLive σ σ' ∧ TopologyAt T st.data.dmem ∧ T < 2 ^ 64 ∧ HoleKept m st.data ∧ NewFromRt σ σ' m ∧ StdUsable (σ.tls 0) st.data.dmem ∧ RandomStatics st.data.dmem) ∨
      TopologyInitEnd AtStop st) ⟨m, Kraken.label! topologyInitLabel⟩

/-- **The pool's setup**, on the dispatcher, whose block of thread-local storage `σ.tls 0` is the `tb` that `__tls_get_addr`
gives it and whose `WORKER_ID` is data memory, not the runtime's and none of `startStatics`: called while `POOL` is data memory and not initialized, with
`num_threads()` `T`, it creates the pool and its `T - 1` worker threads, in memory taken from the
runtime's or unmapped, which the runtime no longer owns, which is apart from the scratch stack
and the return address, and writes the 16 bytes of `POOL` and, with two threads or more, `spawnStatics`, statics it does not take (`NoGift`),
leaving the hole alone (`HoleKept`);
then the pool is at some `p` divisible by 128, between two dispatches, `Pool::entry` closed, its blocks live heap blocks the runtime handed
out (`PoolLive`: the `Pool`, the workers' array and each worker's thread block, started or not), and each
worker's thread has its block of thread-local storage with its `SCRATCH` (at `@DTPOFF` `off`) as
`.tdata` holds it (`WorkersFresh`:
the C library copies `.tdata` into a thread's block when it creates the thread), and each worker that has started by then holds its
index in its `WORKER_ID` (`WorkerIdsSet`). The blocks it adds to the live ones
come from the runtime (`NewFromRt`), so none holds a byte of the dispatcher's thread-local storage.

Or it comes to one of seven named ends (`PoolInitEnd`), for the setup entered at this call: a failed allocation; no thread was made; an error for a thread's
attributes; no thread id left; a new thread that could not make or set its key; no memory to record a destructor; or too many threads in `TOPOLOGY`. The end is the point where the code has seen it.
What follows is not stated here; by reading, none of them returns to the caller. The postcondition asks for `POOL`'s bytes, and since `TOPOLOGY` and `POOL` are the program's, not the runtime's
memory, nothing keeps `POOL` from being reset. For the same reason the facts about
`POOL` are hypotheses: data memory that does not wrap around, off the scratch stack and the return
address, apart from the GOT slots; and, no pool worker yet (`σ.tls i = 0`), with two threads or more `__cxa_thread_atexit_impl` linked (`CxaThreadAtexitLinked`: else std lists
`SPAWN_HOOKS`' destructor in a thread-local of the dispatcher that is not in `spawnStatics`), `off` the
`@DTPOFF` of `SCRATCH` (`ScratchDtpoff`), std's statics in place
(`StaticsReady`, `StdUsable`), none of them in
`POOL`, `TOPOLOGY` or `GLOBAL_PANIC_COUNT`; and, as the setup calls `Once::call`, `__errno_location`'s GOT slot in place
(`OnceErrnoSlot`), the image's constants and slots that it, its callees and a worker's start read (`OnceVtable`, `SpawnHooksIndex`, `PoolSlots`, `PoolImage`, `WorkerImage`),
`TOPOLOGY` and `GLOBAL_PANIC_COUNT` off what it writes (`PoolInitSep`), the direction flag clear and RSP `8` modulo `16`. That the runtime owns none of these statics after the setup, so that a dispatch can ask it
(`WorkerMem`), follows: `NoGift`. -/
def PoolInitSpec [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (off : Nat) : Prop :=
  ∀ σ T m,
    (RtPre rt S σ m ∧ σ.tls 0 = tb ∧ (∀ i, 0 < i → σ.tls i = 0) ∧
      (∀ q, InRange (tb + addrOf workerIdDtpoffLabel) 8 q → (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ∀ l ∈ startStatics, ¬ InRange (addrOf l.1) l.2 q) ∧
      TopologyAt T m.dmem ∧ T < 2 ^ 64 ∧ PoolUninit m.dmem ∧ NoPanic m.dmem ∧ PoolInitSep S σ m ∧
      OnceVtable S σ poolOnceVtableLabel poolOnceClosureLabel (addrOf poolLabel + 8#64) m ∧
      Mapped m.dmem (addrOf poolLabel) 16 ∧ NoWrap (addrOf poolLabel) 16 ∧
      (∀ p, InRange (addrOf poolLabel) 16 p → ¬ scratchRet m S p ∧ ¬ σ.own p) ∧
      GotApart (addrOf poolLabel) 16 ∧
      (2 ≤ T → CxaThreadAtexitLinked ∧ ScratchDtpoff off ∧ StdUsable (σ.tls 0) m.dmem ∧ StaticsReady S σ (spawnStatics (σ.tls 0)) (fun p ↦ InRange (addrOf poolLabel) 16 p ∨
        InRange (addrOf topologyLabel) 24 p ∨ InRange (addrOf globalPanicCountLabel) 8 p ∨
          InRange (addrOf poolOnceVtableLabel + 32#64) 8 p) m ∧
        SpawnHooksIndex S σ (σ.tls 0) m ∧ PoolSlots S σ (σ.tls 0) m ∧ PoolImage S σ (σ.tls 0) m ∧ WorkerImage S σ (σ.tls 0) m) ∧
      OnceErrnoSlot S m ∧ Apart (addrOf poolLabel) 16 (gotAddr "__errno_location") 8 ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8) →
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ (fun m' ↦ ∃ σ' p wp, RtPost rt S { σ with tls := σ'.tls, thr := σ'.thr } σ'
        (fun p ↦ InRange (addrOf poolLabel) 16 p ∨ (2 ≤ T ∧ InStatics (spawnStatics (σ.tls 0)) p)) m m' ∧
      σ'.tls 0 = σ.tls 0 ∧
      NoGift σ σ' m ∧ KeepsLive σ σ' ∧ PoolAt p wp T m'.dmem ∧ p.toNat % 128 = 0 ∧
      (∃ v, entryClosed ≤ v ∧ WordAt m'.dmem (p + BitVec.ofNat 64 poolEntry) 8 v) ∧ (2 ≤ T → StdUsable (σ.tls 0) m'.dmem) ∧
      (∀ q, PoolMem p wp T m'.dmem q ∨ (∃ i, 0 < i ∧ i < T ∧ InRange (σ'.thr i) threadBytes q) →
        (σ.own q ∨ (m.dmem.get? q).isNone) ∧ ¬ σ'.own q ∧ ¬ scratchRet m S q) ∧
      PoolLive σ' p wp T m'.dmem ∧ WorkersFresh S σ σ' p wp T σ'.tls off m m' ∧ WorkerIdsSet T wp σ'.tls m'.dmem ∧
      (StartApart σ' T σ'.tls ∧ ∀ i, 0 < i → i < T → σ'.tls i ≠ 0) ∧ HoleKept m m' ∧
      NewFromRt σ σ' m) st.data) ∨
      PoolInitEnd ⟨m, Kraken.label! poolInitLabel⟩ st) ⟨m, Kraken.label! poolInitLabel⟩

end

end ProverAsm.Runtime
