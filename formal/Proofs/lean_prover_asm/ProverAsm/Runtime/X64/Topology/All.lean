module

public import ProverAsm.Runtime.X64.Fmt.Spec
public import ProverAsm.Runtime.X64.Hrk.Main
public import ProverAsm.Runtime.X64.OnceCall
public import ProverAsm.Runtime.X64.RustAlloc
public import ProverAsm.Runtime.X64.Spawn.CStrFromVec
public import ProverAsm.Runtime.X64.Spawn.GrowBytes
public import ProverAsm.Runtime.X64.Topology.HashSet.FinishGrow
public import ProverAsm.Runtime.X64.Topology.HashSet.HashOne
public import ProverAsm.Runtime.X64.Topology.HashSet.RehashSetup
public import ProverAsm.Runtime.X64.Topology.HashSet.Reserve
public import ProverAsm.Runtime.X64.Topology.HashSet.Write
public import ProverAsm.Runtime.X64.Topology.Inner.GrowAlloc
public import ProverAsm.Runtime.X64.Topology.Inner.Quota
public import ProverAsm.Runtime.X64.Topology.Inner.ReadStr
public import ProverAsm.Runtime.X64.Topology.Mount.All
public import ProverAsm.Runtime.X64.Topology.Mount.Const
public import ProverAsm.Runtime.X64.Topology.PathBack.Next
public import ProverAsm.Runtime.X64.Topology.PathBack.Pop
public import ProverAsm.Runtime.X64.Topology.PathBack.Slow
public import ProverAsm.Runtime.X64.Topology.PerfCores.Cgroup.Utf8
public import ProverAsm.Runtime.X64.Topology.PerfCores.Siblings.FormatProof
public import ProverAsm.Runtime.X64.Topology.PerfCores.Spec
public import ProverAsm.Runtime.X64.Topology.Read.ProbeFile
public import ProverAsm.Runtime.X64.Topology.Read.ProbeRef
public import ProverAsm.Runtime.X64.Topology.Read.ReadStr
public import ProverAsm.Runtime.X64.Topology.Read.ReadToEnd
public import ProverAsm.Runtime.X64.Topology.Stat.BufferCapacity
public import ProverAsm.Runtime.X64.Topology.Stat.CStrNew
public import ProverAsm.Runtime.X64.Topology.Stat.CStrOpen
public import ProverAsm.Runtime.X64.Topology.Stat.CStrStat
public import ProverAsm.Runtime.X64.Topology.Stat.DecodeKind
public import ProverAsm.Runtime.X64.Topology.Stat.Exists
public import ProverAsm.Runtime.X64.Topology.Stat.Metadata
public import ProverAsm.Runtime.X64.Topology.Stat.TryStatx
public import ProverAsm.Runtime.X64.Topology.Str.TrimParallel
public import ProverAsm.Runtime.X64.Topology.Top.Init

/-!
# `TOPOLOGY`'s setup, with its callees' code (x86-64)

**`topology_init_ends`** gives the setup's ends with no hypothesis on pinned code left but the code's addresses
(`SetupCode`): `SetupLibc` is the C library's and the kernel's.

The stack, `Sc` bytes for each function of the C library:

| Function | Its frame and its callees' |
|---|---|
| `CString::_from_vec_unchecked` | `64 +` (`finish_grow`: `48 + Sc`) |
| `CString::new` | `80 + 112 + Sc` |
| `run_with_cstr_allocating` for `open` | `80 + 192 + Sc` |
| `try_statx` | `304 + Sc` |
| `run_with_cstr_allocating` for `stat` | `256 + 304 + Sc` |
| `fs::metadata` | `608 + 560 + Sc` |
| `fs::exists` | `224 + 1168 + Sc` |
| `buffer_capacity_required` | `208 + 304 + Sc` |
| `default_read_to_end` | `144 +` (`small_probe_read`: `96 + 144 + Sc`) |
| `File::read_to_string` | `96 + 512 + Sc` |
| `cgroups::quota_v1`'s reader | `496 + 608 + Sc` |
| `fs::read_to_string` | `560 + 304 + Sc` |
| `find_mountpoint` | `1384 + Sc` |
| `hashmap_random_keys` | `832 + Sc` |
| `format_inner` | `400 + Sc`, at least `416` |
| `perf_cores` | `832 +` the largest, `1392 + Sc` |
| `TOPOLOGY`'s setup | `176 + 2224 + Sc` |
-/

namespace ProverAsm.Runtime.Topo

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime

@[expose] public section

/-- **The code** of `TOPOLOGY`'s setup and its callees, each at some address. -/
structure SetupCode [Host] : Prop where
  init : ∃ k, NativeRustcX64.Placed Init.codeI k
  closure : ∃ k, NativeRustcX64.Placed Init.codeC k
  core : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Pool.TopologyPerfCores.code k
  mount : Mount.MountCode
  format : X64.Fmt.FmtPlaced
  alloc : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code k
  once : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code k
  keys : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k
  error : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Isa.ErrorError.code k
  device : ∃ k, NativeRustcX64.Placed DeviceInit.code k
  fromVec : ∃ k, NativeRustcX64.Placed CStringFromVec.code k
  cstrNew : ∃ k, NativeRustcX64.Placed CStringNew.code k
  cstrOpen : ∃ k, NativeRustcX64.Placed CStrOpen.code k
  cstrStat : ∃ k, NativeRustcX64.Placed CStrStat.code k
  statx : ∃ k, NativeRustcX64.Placed TryStatx.code k
  metadata : ∃ k, NativeRustcX64.Placed FsMetadata.code k
  kind : ∃ k, NativeRustcX64.Placed DecodeErrorKind.code k
  fsExists : ∃ k, NativeRustcX64.Placed FsExists.code k
  capacity : ∃ k, NativeRustcX64.Placed BufferCapacity.code k
  probeRef : ∃ k, NativeRustcX64.Placed SmallProbeRef.code k
  probeFile : ∃ k, NativeRustcX64.Placed SmallProbeFile.code k
  toEnd : ∃ k, NativeRustcX64.Placed ReadToEnd.code k
  fileRead : ∃ k, NativeRustcX64.Placed FileReadToString.code k
  readInner : ∃ k, NativeRustcX64.Placed ReadToStringInner.code k
  quota : ∃ k, NativeRustcX64.Placed CgroupQuotaV1.code k
  mount0 : ∃ k, NativeRustcX64.Placed CgroupMount0.code k
  mount1 : ∃ k, NativeRustcX64.Placed CgroupMount1.code k
  nextBack : ∃ k, NativeRustcX64.Placed PathNextBack.code k
  boundary : ∃ k, NativeRustcX64.Placed OsStrBoundary.code k
  pop : ∃ k, NativeRustcX64.Placed PathBufPop.code k
  trim : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Std.TrimMatchesIsWhitespace.code k
  hashOne : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Std.StringString2.code k
  hashWrite : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Std.HasherWrite.code k
  rehash : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Std.MakeHasherClosure0.code k
  reserveUsize : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal3.code k
  growUsize : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow3.code k

/-- **What the setup takes of the C library and the kernel**, `S` bytes of stack for each function, `errno` at `e` and
the thread's block at `tb`. `file` is the hypothesis on `/proc/self/mountinfo`. Nothing here proves a field for a real library. -/
structure SetupLibc [Host] {rt : Runtime} (R : Retries rt) (M : MountInfo rt) (S : Nat) (tb e : BitVec 64) :
    Prop where
  /-- `__errno_location`, `read` and `open64`. -/
  hrk : IoLibc R S e
  /-- The functions of `hashmap_random_keys`: `getrandom`, its system call, and `read` and `open64` of `/dev/urandom`. -/
  keys : ∃ V, HrkLibc R S e V
  /-- `sched_getaffinity`, `sysconf`, `lseek64`, `close`, `fstat64`, `stat64`, `statx` and its system call. -/
  libc : TopoLibc rt S e
  file : MountInfoLibc R M S e
  malloc : MallocSpec rt S
  realloc : ReallocSpec rt S
  memalign : PosixMemalignSpec rt S
  free : FreeSpec rt S
  memcpy : MemcpySpec S
  memset : MemsetSpec S
  bcmp : BcmpSpec S
  tls : TlsGetAddrSpec rt S tb
  plt : PltJmp "__tls_get_addr"
  df : DfKept

end

public section

section
variable [Host] {rt : Runtime} {S S' : Nat}

theorem oncePost_up {σ : RtState} {G : BitVec 64 → Prop} {m m' : MachineData} (hs : StackOk m S') (hle : S ≤ S')
    (h : OncePost rt S σ G m m') : OncePost rt S' σ G m m' :=
  let ⟨⟨σ', a, b⟩, c⟩ := h
  ⟨⟨σ', RtPost.up hs hle a, b⟩, c⟩

theorem affinity_up (h : SchedGetaffinitySpec rt S) (hle : S ≤ S') : SchedGetaffinitySpec rt S' := fun σ ↦
  Spec.weaken (h σ) (fun _ ⟨a, b, c⟩ ↦ ⟨callPre_down hle a, callerBytes_down a.1.1 hle b, c⟩)
    fun _ _ hm ↦ oncePost_up hm.1.1.1 hle

theorem sysconf_up (h : SysconfSpec rt S) (hle : S ≤ S') : SysconfSpec rt S' := fun σ ↦
  Spec.weaken (h σ) (fun _ ⟨a, b⟩ ↦ ⟨callPre_down hle a, b⟩)
    fun _ _ hm ↦ oncePost_up hm.1.1.1 hle

theorem lseek_up (h : Lseek64Spec rt S) (hle : S ≤ S') : Lseek64Spec rt S' := fun σ ↦
  Spec.weaken (h σ) (fun _ a ↦ callPre_down hle a) fun _ _ hm ↦ oncePost_up hm.1.1 hle

theorem fstat_up (h : Fstat64Spec rt S) (hle : S ≤ S') : Fstat64Spec rt S' := fun σ ↦
  Spec.weaken (h σ) (fun _ ⟨a, b, c⟩ ↦ ⟨callPre_down hle a, callerBytes_down a.1.1 hle b, c⟩)
    fun _ _ hm ↦ oncePost_up hm.1.1.1 hle

theorem stat_up (h : Stat64Spec rt S) (hle : S ≤ S') : Stat64Spec rt S' := fun σ ↦
  Spec.weaken (h σ) (fun _ ⟨a, ⟨n, b, b0⟩, c, d⟩ ↦
      ⟨callPre_down hle a, ⟨n, callerBytes_down a.1.1 hle b, b0⟩, callerBytes_down a.1.1 hle c, d⟩)
    fun _ _ hm ↦ oncePost_up hm.1.1.1 hle

end

section
variable [Host] {rt : Runtime} {R : Retries rt} {M : MountInfo rt} {S Sc : Nat} {tb e : BitVec 64}

theorem SetupLibc.mount (hL : SetupLibc R M Sc tb e) : Mount.MountLibc R M Sc e :=
  { file := hL.file, errno := hL.hrk.errno, close := hL.libc.close, malloc := hL.malloc, free := hL.free,
    memcpy := hL.memcpy, bcmp := hL.bcmp, df := hL.df }

/-! ## The files -/

theorem reserve_all (hC : SetupCode) (hL : SetupLibc R M Sc tb e) (hS : 144 + Sc ≤ S) : ReserveStdSpec rt S :=
  let ⟨_, h1⟩ := hC.mount.reserve
  let ⟨_, h2⟩ := hC.mount.grow
  Reserve.reserve_spec (S0 := 80 + Sc) h1 (FinishGrow.finishGrow_spec h2 hL.malloc hL.realloc (Nat.le_refl _))
    (by omega)

theorem open_all (hC : SetupCode) (hL : SetupLibc R M Sc tb e) (hS : 80 + Sc ≤ S) : OpenCSpec rt S tb :=
  let ⟨_, h1⟩ := hC.mount.openC
  let ⟨_, h2⟩ := hC.mount.intr
  Stat.OpenC.open_c_spec h1 h2 hL.hrk hS

theorem cstr_new_all (hC : SetupCode) (hL : SetupLibc R M Sc tb e) (hS : 192 + Sc ≤ S) : CStrNewSpec rt S := by
  obtain ⟨_, h1⟩ := hC.cstrNew
  obtain ⟨_, h2⟩ := hC.fromVec
  obtain ⟨_, h3⟩ := hC.format.grow
  have hg : Spawn.GrowBytesSpec rt (48 + Sc) := Spawn.GrowBytes.grow_bytes_spec h3 hL.malloc hL.realloc (Nat.le_refl _)
  have hv : Spawn.CStrFromVecSpec rt (112 + Sc) :=
    Spawn.CStrFromVec.cstr_from_vec_spec h2 (hL.realloc.up (by omega)) hg (by omega)
  exact Stat.CStrNew.cstr_new_spec h1 (hL.malloc.up (by omega)) (hL.memcpy.up (by omega)) hv (by omega)

theorem cstr_open_all (hC : SetupCode) (hL : SetupLibc R M Sc tb e) (hS : 272 + Sc ≤ S) : CStrOpenSpec rt S tb :=
  let ⟨_, h⟩ := hC.cstrOpen
  Stat.CStrOpen.cstr_open_spec (S0 := 192 + Sc) h (cstr_new_all hC hL (Nat.le_refl _)) (open_all hC hL (by omega))
    (hL.free.up (by omega)) (by omega)

theorem statx_all (hC : SetupCode) (hL : SetupLibc R M Sc tb e) (hS : 304 + Sc ≤ S) : TryStatxOsSpec rt S tb :=
  let ⟨_, h⟩ := hC.statx
  Stat.TryStatx.try_statx_spec h hL.hrk.errno hL.libc.statx hL.libc.statxSys hS

theorem exists_all (hC : SetupCode) (hL : SetupLibc R M Sc tb e) (hS : 1392 + Sc ≤ S) : FsExistsSpec rt S tb := by
  obtain ⟨_, h1⟩ := hC.cstrStat
  obtain ⟨_, h2⟩ := hC.metadata
  obtain ⟨_, h3⟩ := hC.kind
  obtain ⟨_, h4⟩ := hC.fsExists
  have hc : CStrStatSpec rt (560 + Sc) tb := Stat.CStrStat.cstr_stat_spec (S0 := 304 + Sc) h1
    (cstr_new_all hC hL (by omega)) (errno_up hL.hrk.errno (by omega)) (stat_up hL.libc.stat64 (by omega))
    (statx_all hC hL (Nat.le_refl _)) (hL.free.up (by omega)) (by omega)
  have hm : MetadataSpec rt (1168 + Sc) tb := Stat.Metadata.metadata_spec h2 (hL.memcpy.up (by omega))
    (errno_up hL.hrk.errno (by omega)) (stat_up hL.libc.stat64 (by omega)) (statx_all hC hL (by omega)) hc (by omega)
  exact Stat.Exists.fs_exists_spec h4 hm (Stat.DecodeKind.decode_kind_spec h3) (by omega)

theorem capacity_all (hC : SetupCode) (hL : SetupLibc R M Sc tb e) (hS : 512 + Sc ≤ S) :
    BufferCapacitySpec rt S tb :=
  let ⟨_, h⟩ := hC.capacity
  Stat.BufferCapacity.buffer_capacity_spec (S0 := 304 + Sc) h (statx_all hC hL (Nat.le_refl _))
    (errno_up hL.hrk.errno (by omega)) (fstat_up hL.libc.fstat64 (by omega)) (lseek_up hL.libc.lseek64 (by omega))
    (by omega)

theorem to_end_all (hC : SetupCode) (hL : SetupLibc R M Sc tb e) (hS : 384 + Sc ≤ S) : Read.ToEndSpec rt S := by
  obtain ⟨_, h1⟩ := hC.toEnd
  obtain ⟨_, h2⟩ := hC.mount.intr
  obtain ⟨_, h3⟩ := hC.probeRef
  obtain ⟨_, h4⟩ := hC.mount.grow
  exact Read.ToEnd.toEnd_spec (Sg := 80 + Sc) (Sp := 240 + Sc) h1 h2 hL.hrk.read hL.hrk.errno
    (FinishGrow.finishGrow_spec h4 hL.malloc hL.realloc (Nat.le_refl _))
    (Read.ProbeRef.probe_spec (Sr := 144 + Sc) h3 h2 hL.hrk.read hL.hrk.errno hL.memcpy
      (reserve_all hC hL (Nat.le_refl _)) (by omega) (by omega)) (by omega) (by omega) (by omega)

theorem grow_all (hC : SetupCode) (hL : SetupLibc R M Sc tb e) (hS : 48 + Sc ≤ S) : GrowAllocSpec rt S :=
  let ⟨_, h⟩ := hC.format.grow
  Inner.Grow.grow_alloc_spec h hL.malloc hL.realloc hS

theorem file_read_all (hC : SetupCode) (hL : SetupLibc R M Sc tb e) (hS : 608 + Sc ≤ S) : FileReadSpec rt S tb :=
  let ⟨_, h1⟩ := hC.fileRead
  let ⟨_, h2⟩ := hC.mount.utf8
  ReadStr.fileRead_spec (Sb := 512 + Sc) (Sg := 48 + Sc) (Se := 384 + Sc) (Su := 24) h1
    (capacity_all hC hL (Nat.le_refl _)) (grow_all hC hL (Nat.le_refl _)) (to_end_all hC hL (Nat.le_refl _))
    (ProverX64V3Clmul.Shim.Start.FromUtf8.fromUtf8_spec h2) (Nat.le_refl _) (by omega) (by omega) (by omega) (by omega)

theorem pop_any (hC : SetupCode) (hS : 376 ≤ S) : PathBack.PopSpec rt S := by
  obtain ⟨_, h1⟩ := hC.mount.parse
  obtain ⟨_, h2⟩ := hC.mount.asPath
  obtain ⟨_, h3⟩ := hC.nextBack
  obtain ⟨_, h4⟩ := hC.boundary
  obtain ⟨_, h5⟩ := hC.pop
  obtain ⟨_, h6⟩ := hC.mount.utf8
  have hp := PathBack.Parse.parse_spec h1 (Nat.le_refl 8)
  exact PathBack.Pop.pop_spec (S0 := 200) h5 (PathBack.Next.next_spec (S0 := 8) h3 hp (by decide))
    (PathBack.AsPath.asPath_mem (S0 := 8) h2 hp (by decide))
    (PathBack.Slow.slow_spec (S0 := 24) h4 (PathBack.Slow.utf8Mem
      (ProverX64V3Clmul.Shim.Start.FromUtf8.fromUtf8_spec h6) (Nat.le_refl 24)) (by decide)) (by omega)

theorem quota_read_all (hC : SetupCode) (hL : SetupLibc R M Sc tb e) (hS : 1104 + Sc ≤ S) :
    QuotaReadSpec rt S tb := by
  obtain ⟨_, h1⟩ := hC.quota
  obtain ⟨_, h2⟩ := hC.mount.trim
  have hle : 496 + (608 + Sc) ≤ S := by omega
  exact Inner.Quota.quota_read_spec
    (s := ⟨608 + Sc, 608 + Sc, 608 + Sc, 608 + Sc, 608 + Sc, 608 + Sc, 608 + Sc, 608 + Sc⟩) h1
    { res := ⟨reserve_all hC hL (by dsimp only; omega), hle⟩
      mem := ⟨hL.memcpy.up (by dsimp only; omega), hle⟩
      opn := ⟨open_all hC hL (by dsimp only; omega), hle⟩
      cstr := ⟨cstr_open_all hC hL (by dsimp only; omega), hle⟩
      pop := ⟨pop_any hC (by dsimp only; omega), hle⟩
      read := ⟨file_read_all hC hL (Nat.le_refl _), hle⟩
      close := ⟨close_up hL.libc.close (by dsimp only; omega), hle⟩
      trim := ⟨Trim.trim_spec h2 (by dsimp only; omega), hle⟩ } (by omega)

theorem read_str_all (hC : SetupCode) (hL : SetupLibc R M Sc tb e) (hS : 864 + Sc ≤ S) : ReadStrSpec rt S tb := by
  obtain ⟨_, h1⟩ := hC.readInner
  obtain ⟨_, h2⟩ := hC.mount.intr
  obtain ⟨_, h3⟩ := hC.mount.grow
  obtain ⟨_, h4⟩ := hC.probeFile
  obtain ⟨_, h5⟩ := hC.mount.utf8
  have h0 : 560 + Sc ≤ S := by omega
  have hle : 560 + (304 + Sc) ≤ S := by omega
  exact Inner.ReadFs.read_str_spec (Rt := R) (e := e)
    (s := ⟨Sc, 304 + Sc, 304 + Sc, 304 + Sc, Sc, Sc, Sc, 304 + Sc, 304 + Sc, 304 + Sc, 304 + Sc, Sc, Sc⟩) h1 h2
    { mem := ⟨hL.memcpy, h0⟩
      opn := ⟨open_all hC hL (by dsimp only; omega), hle⟩
      cstr := ⟨cstr_open_all hC hL (by dsimp only; omega), hle⟩
      statx := ⟨(statx_all hC hL (Nat.le_refl _)).weaken, hle⟩
      fstat := ⟨hL.libc.fstat64, h0⟩
      errno := ⟨hL.hrk.errno, h0⟩
      read := ⟨hL.hrk.read, h0⟩
      grow := ⟨grow_all hC hL (by dsimp only; omega), hle⟩
      fing := ⟨FinishGrow.finishGrow_spec h3 hL.malloc hL.realloc (by dsimp only; omega), hle⟩
      probe := ⟨Read.ProbeFile.probeFile_spec (Read.ProbeFile.probe_spec (Sr := 144 + Sc) h4 h2 hL.hrk.read
        hL.hrk.errno hL.memcpy (reserve_all hC hL (Nat.le_refl _)) (by dsimp only; omega) (by dsimp only; omega)), hle⟩
      utf8 := ⟨ProverX64V3Clmul.Shim.Start.FromUtf8.fromUtf8_spec h5, by dsimp only; omega, hle⟩
      free := ⟨hL.free, h0⟩
      close := ⟨hL.libc.close, h0⟩ } (by omega)

/-! ## `perf_cores` and the setup -/

theorem quota_all (hC : SetupCode) (hL : SetupLibc R M Sc tb e) (hS : 1392 + Sc ≤ S) :
    PerfCores.QuotaDeps rt S tb := by
  obtain ⟨_, h1⟩ := hC.mount0
  obtain ⟨_, h2⟩ := hC.mount1
  obtain ⟨_, h3⟩ := hC.mount.next
  obtain ⟨_, h4⟩ := hC.mount.eq
  obtain ⟨_, h5⟩ := hC.mount.starts
  obtain ⟨_, h6⟩ := hC.mount.memchr
  have hle : Sc ≤ S := by omega
  have hnext : PathFwd.NextSpec (32 + Sc) :=
    PathNext.next_spec h3 (h3.label (j := 0) rfl) (Nat.le_add_right _ _)
  have heq : PathFwd.EqSpec (32 + Sc) :=
    ComponentEq.eq_spec h4 (h4.label (j := 0) rfl) hL.df hL.bcmp (Nat.le_refl _)
  exact
    { malloc := hL.malloc.up hle
      free := hL.free.up hle
      memcpy := hL.memcpy.up hle
      close := close_up hL.libc.close hle
      reserve := reserve_all hC hL (by omega)
      fsExists := exists_all hC hL hS
      openC := open_all hC hL (by omega)
      cstrOpen := cstr_open_all hC hL (by omega)
      fileRead := file_read_all hC hL (by omega)
      quotaRead := quota_read_all hC hL (by omega)
      mount0 := Mount.mount0_spec h1
      mount1 := Mount.mount1_spec h2
      findMount := Mount.find_mount_all hC.mount hL.mount (by omega)
      pop := pop_any hC (by omega)
      startsWith := StartsWith.starts_with_spec (S' := 32 + Sc) ⟨hnext, heq, by omega, by omega⟩ h5
        (h5.label (j := 0) rfl) rt
      memchr := Memchr.memchr_spec h6 }

theorem siblings_all (hC : SetupCode) (hL : SetupLibc R M Sc tb e) (hS : 1392 + Sc ≤ S) :
    PerfCores.Siblings.Calls rt S tb := by
  obtain ⟨_, h1⟩ := hC.trim
  obtain ⟨_, h2⟩ := hC.alloc
  obtain ⟨_, h3⟩ := hC.hashOne
  obtain ⟨_, h4⟩ := hC.hashWrite
  obtain ⟨_, h5⟩ := hC.rehash
  have hle : Sc ≤ S := by omega
  have hash : ∀ {S}, 104 ≤ S → HashOneSpec S := fun h ↦
    HashSet.HashOne.hash_one_spec (S0 := 8) h3 (HashSet.Write.sip_write_spec h4 (Nat.le_refl _)) (by omega)
  exact
    { format := cpu_format_spec hC.format hL.malloc hL.realloc hL.memcpy (by omega) (by omega)
      read := read_str_all hC hL (by omega)
      trim := TrimPar.trim_spec_parallel h1 (by omega)
      alloc := X64.RustAlloc.rust_alloc_spec h2 (hL.malloc.up hle) hL.memalign (by omega)
      memcpy := hL.memcpy.up hle
      hash := hash (by omega)
      rehash := HashSet.Rehash.set_rehash_spec (S0 := 104 + Sc) h5 (hL.malloc.up (by omega)) (hL.memset.up (by omega))
        (hL.free.up (by omega)) (hash (by omega)) (by omega)
      bcmp := hL.bcmp.up hle
      free := hL.free.up hle
      df := hL.df }

/-- **`perf_cores`' callees**, `1392` bytes of stack besides the C library's `Sc`. -/
theorem core_deps (hC : SetupCode) (hL : SetupLibc R M Sc tb e) (hS : 1392 + Sc ≤ S) :
    PerfCores.CoreDeps rt S tb e := by
  obtain ⟨_, h1⟩ := hC.keys
  obtain ⟨_, h2⟩ := hC.error
  obtain ⟨_, h3⟩ := hC.device
  obtain ⟨_, h4⟩ := hC.mount.openC
  obtain ⟨_, h5⟩ := hC.mount.intr
  obtain ⟨_, h6⟩ := hC.once
  obtain ⟨_, h7⟩ := hC.mount.utf8
  obtain ⟨_, h8⟩ := hC.reserveUsize
  obtain ⟨_, h9⟩ := hC.growUsize
  obtain ⟨_, hV⟩ := hL.keys
  have hle : Sc ≤ S := by omega
  exact
    { quota := quota_all hC hL hS
      calls := siblings_all hC hL hS
      errno := errno_up hL.hrk.errno hle
      sysconf := sysconf_up hL.libc.sysconf hle
      affinity := affinity_up hL.libc.affinity hle
      tls := hL.tls.up hle
      plt := hL.plt
      realloc := hL.realloc.up hle
      keys := randomKeys_spec (by omega) h1 h2 h3 h4 h5 h6 hV
      capacity := capacity_all hC hL (by omega)
      toEnd := to_end_all hC hL (by omega)
      utf8 := PerfCores.utf8_tag_spec h7
      reserve := HashSet.Reserve.reserve_usize_spec (S0 := 32 + Sc) h8
        (HashSet.Grow.grow_usize_spec h9 hL.malloc hL.realloc (Nat.le_refl _)) (by omega) }

/-- **`TOPOLOGY`'s setup ends at its return or at one of eight stops** (`topoStops`), with the direction flag clear at the return and
`2400` bytes of stack besides the C library's `Sc`. `ht0`: the linker does not place `TOPOLOGY` at address `0`. -/
theorem topology_init_ends (hC : SetupCode) (hL : SetupLibc R M Sc tb e) (hS : 2400 + Sc ≤ S)
    (ht0 : addrOf topologyLabel ≠ 0) : TopologyInitDfIn TopoStop rt S tb := by
  obtain ⟨_, h1⟩ := hC.init
  obtain ⟨_, h2⟩ := hC.closure
  obtain ⟨_, h3⟩ := hC.core
  obtain ⟨_, h4⟩ := hC.once
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hS
  rw [show 2400 + Sc + c = 2224 + Sc + c + 176 by omega]
  exact Init.topologyInit_df h1 h2 (OnceWalk.onceCall_spec h4)
    (PerfCores.perf_cores_spec (S' := 1392 + Sc) h3 (core_deps hC hL (Nat.le_refl _)) (by omega)
      (by rw [show PerfCores.fsz = 832 from rfl]; omega)) ht0

/-- **`TOPOLOGY`'s setup meets the trusted contract**, under the same premises. -/
theorem topology_init_all (hC : SetupCode) (hL : SetupLibc R M Sc tb e) (hS : 2400 + Sc ≤ S)
    (ht0 : addrOf topologyLabel ≠ 0) : TopologyInitSpec rt S tb :=
  (topology_init_ends hC hL hS ht0).init.spec

end

#guard_axioms core_deps
#guard_axioms topology_init_ends
#guard_axioms topology_init_all

end

end ProverAsm.Runtime.Topo
