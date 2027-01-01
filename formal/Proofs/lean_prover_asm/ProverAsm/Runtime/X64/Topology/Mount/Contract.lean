module

public import ProverAsm.Runtime.X64.BcmpDf
public import ProverX64V3Clmul.Shim.StartK.FromUtf8
public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.Contract
public import ProverAsm.Runtime.X64.Topology.IoContract
public import ProverAsm.Runtime.X64.Topology.PathFwd.Contract
public import ProverX64V3Clmul.Shim.Start.Callees

/-!
# The contract of `find_mountpoint`

`std::sys::thread::unix::cgroups::find_mountpoint` reads `/proc/self/mountinfo` line by line until a line names a cgroup
v1 `cpu` hierarchy that the group's path is in, and returns its mount point and the rest of the path.

What its caller needs of the content: the mount point has a byte other than `/` and `.` (`PathOrd`), or the loop of
`quota_v1` over the path's parents need not end. That comes from `MountInfoOk` (`Topology/External.lean`), a
hypothesis on the kernel; so does the end of the loop over the lines, as the file is finite.

`Deps` bundles what the proof takes: the C library and the kernel (`MountInfoLibc`), and the contracts of pinned code,
each with its proof's name. The callees that leave the runtime alone are asked for every runtime, so that the rest of the
open file is kept through them: `MountInfo.with` is the runtime with that rest as part of its state.
-/

namespace ProverAsm.Runtime.Topo

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk

@[expose] public section

/-- `std::sys::thread::unix::cgroups::find_mountpoint`. -/
def findMountLabel : Label := "_RNvNtNtNtNtCs8ZKwes1zzDd_3std3sys6thread4unix7cgroups15find_mountpoint"

/-- What `find_mountpoint` writes: its result and `OS_FUNCTIONS`. -/
def FindMountG [Kraken.Labels] (m : MachineData) (q : BitVec 64) : Prop := InRange (reg m .rdi) 40 q ∨ OsfG q

/-- **`find_mountpoint(out, p, n)`** (RDI, RSI, RDX) for the path of `n` bytes at `p`: none, the word at `out` `-2`; or
a `String` of `k` bytes, the mount point, with a byte other than `/` and `.`, and at `24` a part of the path. -/
def FindMountSpec [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) : Prop :=
  ∀ σ, TopoOrStop (Kraken.label! findMountLabel)
    (fun m ↦ IoOk rt S σ tb [] m ∧ OutN σ S tb m (reg m .rdi) 40 ∧
      CallerBytes σ S m (reg m .rsi) (reg m .rdx).toNat)
    (fun m m' ↦ ∃ σ',
      (Eff rt S σ σ' (FindMountG m) [] [] m m' ∧ WordAt m'.dmem (reg m .rdi) 8 (2 ^ 64 - 2)) ∨
      ∃ q k i j, Eff rt S σ σ' (FindMountG m) [] (bufBlk q k) m m' ∧ k < 2 ^ 64 - 2 ∧
        VecAt m'.dmem (reg m .rdi) q k k ∧ PathBack.PathOrd m'.dmem q k ∧ i ≤ j ∧ j ≤ (reg m .rdx).toNat ∧
        WordAt m'.dmem (reg m .rdi + 24#64) 8 (reg m .rsi + BitVec.ofNat 64 i).toNat ∧
        WordAt m'.dmem (reg m .rdi + 32#64) 8 (j - i))

/-! ## The open file as part of the runtime's state -/

/-- **The runtime with an open `/proc/self/mountinfo`**: `bs` is left to read from `fd`. -/
def MountInfo.with {rt : Runtime} (M : MountInfo rt) (fd : BitVec 32) (bs : List UInt8) : Runtime where
  budget := rt.budget
  current := rt.current
  pre := rt.pre
  Inv σ d := rt.Inv σ d ∧ M.Rest σ d fd bs
  inv_frame σ d d' h he := ⟨rt.inv_frame σ d d' h.1 he, M.frame σ d d' fd bs h.2 he⟩
  inv_rec σ d h := rt.inv_rec σ d h.1
  inv_tls σ σ' d h h' := rt.inv_tls σ σ' d h.1 h'.1

/-! ## The callees -/

/-- **`open_c` of `/proc/self/mountinfo`**: `OpenCSpec` for the one path, with what `MountInfoOpenSpec` says of the
descriptor. Proved by `open_mount_spec` (`Mount/All.lean`). -/
def OpenMountSpec [Host] {rt : Runtime} (M : MountInfo rt) (S : Nat) (tb : BitVec 64) : Prop :=
  ∀ σ, TopoOrStop (Kraken.label! openCLabel)
    (fun m ↦ IoOk rt S σ tb [] m ∧ OutN σ S tb m (reg m .rdi) 16 ∧ OptsOk σ S tb m (reg m .rdx) (reg m .rdi) ∧
      CallerBytes σ S m (reg m .rsi) mountInfoPath.length ∧ OffNamed tb (reg m .rsi) mountInfoPath.length ∧
      BytesAt m.dmem (reg m .rsi) mountInfoPath)
    (fun m m' ↦ ∃ σ', Eff rt S σ σ' (fun p ↦ InRange (reg m .rdi) 16 p ∨ OsfG p) [] [] m m' ∧
      ((WordAt m'.dmem (reg m .rdi) 4 1 ∧
          ∃ v, IoErrOk v ∧ WordAt m'.dmem (reg m .rdi + BitVec.ofNat 64 8) 8 v.toNat) ∨
        (WordAt m'.dmem (reg m .rdi) 4 0 ∧ ∃ (fd : BitVec 32) (bs : List UInt8),
          WordAt m'.dmem (reg m .rdi + BitVec.ofNat 64 4) 4 fd.toNat ∧ MountInfoOk bs ∧ M.Rest σ' m'.dmem fd bs)))

/-- **`is_interrupted(code)`** (EDI): AL is whether the code is `EINTR`. Proof: `intr_ok` (`Hrk/Steps.lean`). -/
def IntrSpec [Host] : Prop :=
  Spec (Kraken.label! hrkIsInterrupted) (fun m ↦ StackOk m 0)
    (fun m m' ↦ m'.dmem = m.dmem ∧ (∀ r, calleeSaved r = true → r ≠ .rsp → reg m' r = reg m r) ∧ m'.df = m.df ∧
      ((reg m' .rax).setWidth 8 = 0#8 ↔ (reg m .rdi).setWidth 32 ≠ 4#32))

/-- **What the proof of `find_mountpoint` takes**, with `S` bytes of stack for each callee and `errno` at `e`. -/
structure MountDeps [Host] {rt : Runtime} (R : Retries rt) (M : MountInfo rt) (S : Nat) (tb e : BitVec 64) : Prop where
  /-- The kernel and the C library, on this file: a hypothesis, which nothing here proves. -/
  file : MountInfoLibc R M S e
  errno : ErrnoLocationSpec rt S e
  close : CloseSpec rt S
  malloc : MallocSpec rt S
  free : FreeSpec rt S
  memcpy : MemcpySpec rt S
  bcmp : BcmpSpecDf S
  /-- Pinned code. -/
  opens : OpenMountSpec M S tb
  intr : IntrSpec
  /-- `reserve_spec` on `MountInfo.with`, whose `malloc` and `realloc` are `file`'s. -/
  reserve : ∀ fd bs, ReserveStdSpec (M.with fd bs) S
  utf8 : ProverX64V3Clmul.Shim.StartK.FromUtf8Spec S
  trim : ∀ rt', TrimSpec trimStdLabel rt' S
  memchr : ∀ rt', MemchrSpec rt' S
  done : ∀ rt', SplitDoneSpec rt' S
  back : ∀ rt', SplitBackSpec rt' S
  strip : ∀ rt', PathFwd.StripPrefixSpec rt' S
  starts : ∀ rt', PathFwd.StartsWithSpec rt' S
  toVec : ToVecSpec rt S

end

public section

/-- `malloc` on the runtime with the open file. -/
theorem malloc_with [Host] {rt : Runtime} {M : MountInfo rt} {S : Nat} (h : MallocKeepsSpec M S) (fd : BitVec 32)
    (bs : List UInt8) : MallocSpec (M.with fd bs) S := fun σ m ⟨h1, h2, h3⟩ ↦ by
  refine (h σ fd bs m ⟨⟨h1.1, h1.2.1.1, h1.2.2⟩, h2, h3.df, h1.2.1.2⟩).mono fun st ⟨p1, p2, ⟨σ', ha, hr⟩, p3⟩ ↦
    ⟨p1, p2, ⟨σ', ⟨⟨ha.1.1, ⟨ha.1.2.1, hr⟩, ha.1.2.2⟩, ha.2.1, ha.2.2⟩⟩, p3⟩

/-- `realloc` on the runtime with the open file. -/
theorem realloc_with [Host] {rt : Runtime} {M : MountInfo rt} {S : Nat} (h : ReallocKeepsSpec M S) (fd : BitVec 32)
    (bs : List UInt8) : ReallocSpec (M.with fd bs) S := fun σ n0 m ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ by
  refine (h σ n0 fd bs m ⟨⟨h1.1, h1.2.1.1, h1.2.2⟩, h2, h3, h4, h5, h6, h7.df, h1.2.1.2⟩).mono
    fun st ⟨p1, p2, ⟨σ', hc, hh, hr⟩, p3⟩ ↦ ⟨p1, p2, ⟨σ', ?_, hh⟩, p3⟩
  rcases hc with ⟨h0, hp, hl⟩ | ⟨h0, hp, hc⟩
  · exact .inl ⟨h0, ⟨hp.1, ⟨hp.2.1, hr⟩, hp.2.2⟩, hl⟩
  · exact .inr ⟨h0, ⟨hp.1, ⟨hp.2.1, hr⟩, hp.2.2⟩, hc⟩

end

end ProverAsm.Runtime.Topo
