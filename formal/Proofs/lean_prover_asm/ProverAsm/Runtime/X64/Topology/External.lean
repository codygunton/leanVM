module

public import Bridge.ProverAsm.Statement.Runtime.Alloc
public import ProverAsm.Runtime.X64.Hrk.Contract
public import ProverAsm.Runtime.X64.CallRule

/-!
# What `TOPOLOGY`'s setup takes of the C library and the kernel

`parallel::topology::perf_cores` and its callees are code of the pinned prover, proved in this directory. What no proof
about that code can give is stated here, one definition per external function. None is an axiom: each is a hypothesis of the setup's proof, and none is
proved here of a real library. `getrandom`, `syscall` number `318` and `__errno_location` are in `Hrk/Contract.lean`.

1. **The calls** (`TopoLibc`): each returns and writes only its buffer. std repeats none of them, so nothing is said of
   progress. `sysconf`'s result, the thread count where `sched_getaffinity` fails, is any word.
2. **`/proc/self/mountinfo`** (`MountInfo`): std reads this file only on a host whose `/proc/self/cgroup` names a cgroup
   v1 `cpu` controller that is at neither of the two usual places. The file is a finite string, consumed by the reads;
   its lines have the kernel's form; and a cgroup v1 `cpu` line's mount point is not the root (`MountPointOk`). That the
   two loops of std end is not assumed: it is proved, from the length of what is left to read and of the path.
-/

namespace ProverAsm.Runtime.Topo

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk

@[expose] public section

/-! ## The calls -/

/-- The return of a call that std does not repeat, with the write set `G`. -/
def OncePost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (G : BitVec 64 → Prop) (m m' : MachineData) :
    Prop :=
  (∃ σ', RtPost rt S σ σ' G m m' ∧ NoGift σ σ' m ∧ σ'.live = σ.live ∧ HoleKept m m') ∧ m'.df = false

/-- A string of the caller's at `a` that ends in a zero byte. -/
def CStrAt (σ : RtState) (S : Nat) (m : MachineData) (a : BitVec 64) : Prop :=
  ∃ n, CallerBytes σ S m a (n + 1) ∧ m.dmem.get? (a + BitVec.ofNat 64 n) = some 0

/-- **`sched_getaffinity(pid, size, mask)`** (EDI, RSI, RDX): writes at most the `size` bytes of the mask. EAX is any
value. -/
def SchedGetaffinitySpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "sched_getaffinity")
    (fun m ↦ CallPre rt S σ m ∧ CallerBytes σ S m (reg m .rdx) (reg m .rsi).toNat ∧
      GotApart (reg m .rdx) (reg m .rsi).toNat)
    (fun m m' ↦ OncePost rt S σ (InRange (reg m .rdx) (reg m .rsi).toNat) m m')

/-- **`sysconf(_SC_NPROCESSORS_ONLN)`** (EDI `84`): any result. -/
def SysconfSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "sysconf") (fun m ↦ CallPre rt S σ m ∧ (reg m .rdi).toNat = 84)
    (fun m m' ↦ OncePost rt S σ (fun _ ↦ False) m m')

/-- **`lseek64(fd, offset, whence)`**: any result. -/
def Lseek64Spec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "lseek64") (CallPre rt S σ) (OncePost rt S σ fun _ ↦ False)

/-- **`close(fd)`**: any result. -/
def CloseSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "close") (CallPre rt S σ) (OncePost rt S σ fun _ ↦ False)

/-- **`fstat64(fd, buf)`** (EDI, RSI): writes at most the 144 bytes of a `struct stat64`. -/
def Fstat64Spec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "fstat64")
    (fun m ↦ CallPre rt S σ m ∧ CallerBytes σ S m (reg m .rsi) 144 ∧ GotApart (reg m .rsi) 144)
    (fun m m' ↦ OncePost rt S σ (InRange (reg m .rsi) 144) m m')

/-- **`stat64(path, buf)`** (RDI, RSI): writes at most the 144 bytes of a `struct stat64`. -/
def Stat64Spec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "stat64")
    (fun m ↦ CallPre rt S σ m ∧ CStrAt σ S m (reg m .rdi) ∧ CallerBytes σ S m (reg m .rsi) 144 ∧
      GotApart (reg m .rsi) 144)
    (fun m m' ↦ OncePost rt S σ (InRange (reg m .rsi) 144) m m')

/-- The path at `p` and the buffer at `b` of a `statx`: a string and 256 bytes, or both null (std's test whether the
kernel has the call). -/
def StatxArgs [Kraken.Labels] (σ : RtState) (S : Nat) (m : MachineData) (p b : BitVec 64) : Prop :=
  (CStrAt σ S m p ∧ CallerBytes σ S m b 256 ∧ GotApart b 256) ∨ (p = 0 ∧ b = 0)

/-- **`statx(fd, path, flags, mask, buf)`** (EDI, RSI, EDX, ECX, R8): writes at most the 256 bytes of a `struct statx`,
and nothing for a null buffer. It is a weak symbol: the contract speaks only of a C library that has the function, whose
address is then not `0` and is in the GOT slot (`Linked`, as for `getrandom`). `errno`, 4 bytes at `e`, stays data memory: std
calls the function twice with one answer of `__errno_location`. -/
def StatxSpec [Host] (rt : Runtime) (S : Nat) (e : BitVec 64) : Prop :=
  ∀ σ, Spec (Kraken.label! "statx")
    (fun m ↦ Linked m "statx" ∧ CallPre rt S σ m ∧ StatxArgs σ S m (reg m .rsi) (reg m .r8))
    (fun m m' ↦ OncePost rt S σ (fun p ↦ reg m .r8 ≠ 0 ∧ InRange (reg m .r8) 256 p) m m' ∧ (Mapped m.dmem e 4 → Mapped m'.dmem e 4))

/-- **`syscall(SYS_statx, fd, path, flags, mask, buf)`** (RDI `332`, RSI, RDX, RCX, R8, R9): the same, for a C library
without `statx`. -/
def StatxSyscallSpec [Host] (rt : Runtime) (S : Nat) (e : BitVec 64) : Prop :=
  ∀ σ, Spec (Kraken.label! "syscall")
    (fun m ↦ CallPre rt S σ m ∧ (reg m .rdi).toNat = 332 ∧ StatxArgs σ S m (reg m .rdx) (reg m .r9))
    (fun m m' ↦ OncePost rt S σ (fun p ↦ reg m .r9 ≠ 0 ∧ InRange (reg m .r9) 256 p) m m' ∧ (Mapped m.dmem e 4 → Mapped m'.dmem e 4))

/-- **`read(fd, buf, len)`** (EDI, RSI, RDX), for a nonempty buffer and any descriptor: a file, a pipe or none. It is the contract
`ReadSpec` of `hashmap_random_keys` at every length. -/
def ReadAnySpec [Host] {rt : Runtime} (R : Retries rt) (S : Nat) (e : BitVec 64) : Prop :=
  ∀ σ, Spec (Kraken.label! "read")
    (fun m ↦ CallPre rt S σ m ∧ 0 < (reg m .rdx).toNat ∧ CallerBytes σ S m (reg m .rsi) (reg m .rdx).toNat)
    (fun m m' ↦ IoPost R S σ (InRange (reg m .rsi) (reg m .rdx).toNat) (FailedIntr e) m m' ∧
      CountOk (reg m .rdx).toNat m')

/-- **`open64(path, flags, mode)`** (RDI, ESI, EDX): the path a string of the caller's that ends in a zero byte. The call
writes nothing of the caller's. EAX is `-1` or a descriptor, any other value. It is `Open64Spec` for every path. -/
def OpenAnySpec [Host] {rt : Runtime} (R : Retries rt) (S : Nat) (e : BitVec 64) : Prop :=
  ∀ σ, Spec (Kraken.label! "open64")
    (fun m ↦ CallPre rt S σ m ∧ ∃ n, CallerBytes σ S m (reg m .rdi) (n + 1) ∧
      m.dmem.get? (reg m .rdi + BitVec.ofNat 64 n) = some 0)
    (fun m m' ↦ IoPost R S σ (fun _ ↦ False)
      (fun m' ↦ (reg m' .rax).setWidth 32 = -1#32 ∧ Interrupted m'.dmem e) m m')

/-- What opening and reading a file takes of the C library, `errno` at `e`. -/
structure IoLibc [Host] {rt : Runtime} (R : Retries rt) (S : Nat) (e : BitVec 64) : Prop where
  errno : ErrnoLocationSpec rt S e
  read : ReadAnySpec R S e
  open64 : OpenAnySpec R S e

/-- What the setup takes of the C library and the kernel, besides `HrkLibc`. -/
structure TopoLibc [Host] (rt : Runtime) (S : Nat) (e : BitVec 64) : Prop where
  affinity : SchedGetaffinitySpec rt S
  sysconf : SysconfSpec rt S
  lseek64 : Lseek64Spec rt S
  close : CloseSpec rt S
  fstat64 : Fstat64Spec rt S
  stat64 : Stat64Spec rt S
  statx : StatxSpec rt S e
  statxSys : StatxSyscallSpec rt S e

/-! ## `/proc/self/mountinfo` -/

/-- The parts of `bs` between the bytes `c`. -/
def splitByte (c : UInt8) (bs : List UInt8) : List (List UInt8) :=
  bs.foldr (fun b r ↦ if b = c then [] :: r else match r with
    | [] => [[b]]
    | x :: xs => (b :: x) :: xs) [[]]

/-- A line's fields, separated by spaces. The kernel writes a space of a path as `\040`. -/
def fields (l : List UInt8) : List (List UInt8) := splitByte 32 l

/-- **A line that names a cgroup v1 hierarchy with the `cpu` controller**: file system type `cgroup`, the third field
from the end, and `cpu` among the super block's options, the last field. -/
def CgroupCpuLine (l : List UInt8) : Prop :=
  8 ≤ (fields l).length ∧ (fields l).reverse[2]? = some "cgroup".toUTF8.toList ∧
    ∃ o, (fields l).reverse[0]? = some o ∧ "cpu".toUTF8.toList ∈ splitByte 44 o

/-- **The mount point is below the root**: the line's fifth field has a byte other than `/` and `.`. -/
def MountPointOk (l : List UInt8) : Prop := ∃ f, (fields l)[4]? = some f ∧ ∃ b ∈ f, b ≠ 47 ∧ b ≠ 46

/-- **A line as the kernel writes it**: it starts with a digit (the mount's number) and ends in a byte above the space,
so that trimming it changes nothing. -/
def LineOk (l : List UInt8) : Prop := (∃ b ∈ l.head?, 48 ≤ b ∧ b ≤ 57) ∧ ∃ b ∈ l.getLast?, 32 < b ∧ b < 127

/-- **The content of `/proc/self/mountinfo`**: every line of the kernel's form, and a cgroup v1 `cpu` line's mount point
below the root. -/
def MountInfoOk (bs : List UInt8) : Prop :=
  ∀ l ∈ splitByte 10 bs, l ≠ [] → LineOk l ∧ (CgroupCpuLine l → MountPointOk l)

/-- The path std opens. -/
def mountInfoPath : List UInt8 := "/proc/self/mountinfo".toUTF8.toList ++ [0]

/-- **An open `/proc/self/mountinfo`**: `Rest σ d fd bs`, from the runtime's state `σ` in memory `d`, the reads of the
descriptor `fd` give the bytes `bs`, then the end of the file. Like the C library's data, the kernel's file position is
counted as the runtime's: writes outside the runtime's memory leave it. -/
structure MountInfo (rt : Runtime) where
  Rest : RtState → DataMem → BitVec 32 → List UInt8 → Prop
  frame : ∀ σ d d' fd bs, Rest σ d fd bs → (∀ p, σ.own p → d'.get? p = d.get? p) → Rest σ d' fd bs

/-- **`open64` of `/proc/self/mountinfo`**: a failure, or a descriptor from which a finite content of the kernel's form
is read. -/
def MountInfoOpenSpec [Host] {rt : Runtime} (R : Retries rt) (M : MountInfo rt) (S : Nat) (e : BitVec 64) : Prop :=
  ∀ σ, Spec (Kraken.label! "open64")
    (fun m ↦ CallPre rt S σ m ∧ CallerBytes σ S m (reg m .rdi) mountInfoPath.length ∧
      BytesAt m.dmem (reg m .rdi) mountInfoPath)
    (fun m m' ↦ (∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ NoGift σ σ' m ∧ σ'.live = σ.live ∧ HoleKept m m' ∧
      ((reg m' .rax).setWidth 32 = -1#32 ∧ Interrupted m'.dmem e → ∀ n, R.Left σ m.dmem n → ∃ n' < n,
        R.Left σ' m'.dmem n') ∧
      ((reg m' .rax).setWidth 32 ≠ -1#32 → ∃ bs, MountInfoOk bs ∧ M.Rest σ' m'.dmem ((reg m' .rax).setWidth 32) bs)) ∧
      m'.df = false)

/-- **`read` of `/proc/self/mountinfo`**: a failure, which leaves the rest as it is, or the next `c` bytes of the rest,
at most the count asked, which is not `0`. A count of `0` is given only at the end of the file. -/
def MountInfoReadSpec [Host] {rt : Runtime} (R : Retries rt) (M : MountInfo rt) (S : Nat) (e : BitVec 64) : Prop :=
  ∀ σ bs, Spec (Kraken.label! "read")
    (fun m ↦ CallPre rt S σ m ∧ 0 < (reg m .rdx).toNat ∧ CallerBytes σ S m (reg m .rsi) (reg m .rdx).toNat ∧
      M.Rest σ m.dmem ((reg m .rdi).setWidth 32) bs)
    (fun m m' ↦ (∃ σ', RtPost rt S σ σ' (InRange (reg m .rsi) (reg m .rdx).toNat) m m' ∧ NoGift σ σ' m ∧
      σ'.live = σ.live ∧ HoleKept m m' ∧
      (FailedIntr e m' → ∀ n, R.Left σ m.dmem n → ∃ n' < n, R.Left σ' m'.dmem n') ∧
      ((reg m' .rax = -1#64 ∧ M.Rest σ' m'.dmem ((reg m .rdi).setWidth 32) bs) ∨
        ((reg m' .rax).toNat ≤ (reg m .rdx).toNat ∧ (reg m' .rax).toNat ≤ bs.length ∧ (reg m' .rax = 0#64 → bs = []) ∧
          BytesAt m'.dmem (reg m .rsi) (bs.take (reg m' .rax).toNat) ∧
          M.Rest σ' m'.dmem ((reg m .rdi).setWidth 32) (bs.drop (reg m' .rax).toNat)))) ∧ m'.df = false)

/-- **`malloc` reads no file**: `MallocSpec`, and the rest of an open `/proc/self/mountinfo` is left. -/
def MallocKeepsSpec [Host] {rt : Runtime} (M : MountInfo rt) (S : Nat) : Prop :=
  ∀ σ fd bs, Spec (Kraken.label! "malloc")
    (fun m ↦ RtPre rt S σ m ∧ 0 < (reg m .rdi).toNat ∧ CallRule m ∧ M.Rest σ m.dmem fd bs)
    (fun m m' ↦ (∃ σ', Allocated rt S σ σ' m m' (reg m' .rax) (reg m .rdi).toNat
      (MallocAligned (reg m .rdi).toNat) ∧ M.Rest σ' m'.dmem fd bs) ∧ m'.df = false)

/-- **`realloc` reads no file**: `ReallocSpec`, and the rest of an open `/proc/self/mountinfo` is left. -/
def ReallocKeepsSpec [Host] {rt : Runtime} (M : MountInfo rt) (S : Nat) : Prop :=
  ∀ σ n0 fd bs, Spec (Kraken.label! "realloc")
    (fun m ↦ RtPre rt S σ m ∧ (reg m .rdi, n0) ∈ σ.live ∧ Mapped m.dmem (reg m .rdi) n0 ∧
      NoWrap (reg m .rdi) n0 ∧ (∀ i < n0, ¬ scratchRet m S (reg m .rdi + BitVec.ofNat 64 i)) ∧
      0 < (reg m .rsi).toNat ∧ CallRule m ∧ M.Rest σ m.dmem fd bs)
    (fun m m' ↦ let p := reg m .rdi; let n := (reg m .rsi).toNat; let q := reg m' .rax
      (∃ σ', ((q = 0 ∧ RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live) ∨
        (q ≠ 0 ∧ RtPostRel rt S σ σ' (InRange p n0) (InRange p n0) m m' ∧ Handed S σ σ' (InRange p n0) m m' q n ∧
          MallocAligned n q ∧ BytesAt m'.dmem q (bytesOf m.dmem p (min n0 n)) ∧
          σ'.live = (q, n) :: σ.live.erase (p, n0))) ∧ HoleKept m m' ∧ M.Rest σ' m'.dmem fd bs) ∧ m'.df = false)

/-- What std's search for a cgroup v1 mount takes of the kernel and the C library, besides `HrkLibc`. -/
structure MountInfoLibc [Host] {rt : Runtime} (R : Retries rt) (M : MountInfo rt) (S : Nat) (e : BitVec 64) :
    Prop where
  open64 : MountInfoOpenSpec R M S e
  read : MountInfoReadSpec R M S e
  malloc : MallocKeepsSpec M S
  realloc : ReallocKeepsSpec M S

/-! ## An ordinary host, and the host that is left out -/

/-- The root and a cgroup v1 `cpu` hierarchy at its usual place, as the kernel writes them. -/
def mountInfoOrdinary : List UInt8 :=
  ("25 1 8:2 / / rw,relatime shared:1 - ext4 /dev/sda2 rw\n" ++
    "36 25 0:31 / /sys/fs/cgroup/cpu,cpuacct rw,nosuid,nodev,noexec,relatime shared:15 - cgroup cgroup rw,cpu,cpuacct\n"
    ).toUTF8.toList

/-- The same hierarchy mounted over the root. -/
def mountInfoRoot : List UInt8 := "36 25 0:31 / / rw,relatime shared:15 - cgroup cgroup rw,cpu,cpuacct\n".toUTF8.toList

instance (l : List UInt8) : Decidable (MountPointOk l) :=
  match h : (fields l)[4]? with
  | none => .isFalse fun ⟨_, h', _⟩ ↦ by rw [h] at h'; exact nomatch h'
  | some f => if hb : ∃ b ∈ f, b ≠ 47 ∧ b ≠ 46 then .isTrue ⟨f, h, hb⟩
    else .isFalse fun ⟨_, h', hb'⟩ ↦ hb (by rw [h] at h'; exact Option.some.inj h' ▸ hb')

end

public section

/-- **An ordinary host meets the assumption.** -/
theorem mountInfoOrdinary_ok : MountInfoOk mountInfoOrdinary := by
  have hs : splitByte 10 mountInfoOrdinary =
      ["25 1 8:2 / / rw,relatime shared:1 - ext4 /dev/sda2 rw".toUTF8.toList,
        ("36 25 0:31 / /sys/fs/cgroup/cpu,cpuacct rw,nosuid,nodev,noexec,relatime shared:15 - cgroup cgroup " ++
          "rw,cpu,cpuacct").toUTF8.toList, []] := by decide +kernel
  intro l hl h0
  rw [hs] at hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · refine ⟨⟨⟨50, by decide +kernel, by decide⟩, 119, by decide +kernel, by decide⟩, fun ⟨_, h, _⟩ ↦ ?_⟩
    exact absurd h (by decide +kernel)
  · exact ⟨⟨⟨51, by decide +kernel, by decide⟩, 116, by decide +kernel, by decide⟩, fun _ ↦ by decide +kernel⟩
  · exact absurd rfl h0

/-- **The assumption is not empty**: a cgroup v1 `cpu` hierarchy mounted over the root does not meet it. -/
theorem mountInfoRoot_not_ok : ¬ MountInfoOk mountInfoRoot := fun h ↦ by
  have hl : "36 25 0:31 / / rw,relatime shared:15 - cgroup cgroup rw,cpu,cpuacct".toUTF8.toList ∈
      splitByte 10 mountInfoRoot := by decide +kernel
  have hc : CgroupCpuLine "36 25 0:31 / / rw,relatime shared:15 - cgroup cgroup rw,cpu,cpuacct".toUTF8.toList :=
    ⟨by decide +kernel, by decide +kernel, "rw,cpu,cpuacct".toUTF8.toList, by decide +kernel, by decide +kernel⟩
  exact absurd ((h _ hl (by decide +kernel)).2 hc) (by decide +kernel)

end

end ProverAsm.Runtime.Topo
