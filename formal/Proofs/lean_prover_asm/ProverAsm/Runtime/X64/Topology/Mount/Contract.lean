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

Nothing is asked of the file: a mount point may have no name in it, and the file need not end. The search for ever is an end of the setup (`TopologyInitEnd.mounts`).

`MountDeps` bundles what the proof takes: the C library's functions, and the contracts of pinned code, each with its proof's name.
-/

namespace ProverAsm.Runtime.Topo

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk

@[expose] public section

/-- What `find_mountpoint` writes: its result and `OS_FUNCTIONS`. -/
def FindMountG [Kraken.Labels] (m : MachineData) (q : BitVec 64) : Prop := InRange (reg m .rdi) 40 q ∨ OsfG q

/-- **`find_mountpoint(out, p, n)`** (RDI, RSI, RDX) for the path of `n` bytes at `p`: none, the word at `out` `-2`; or
a `String` of `k` bytes, the mount point, and at `24` a part of the path. -/
def FindMountSpec [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) : Prop :=
  ∀ σ, TopoOrOut rt (Kraken.label! findMountLabel)
    (fun m ↦ IoOk rt S σ tb [] m ∧ OutN σ S tb m (reg m .rdi) 40 ∧
      CallerBytes σ S m (reg m .rsi) (reg m .rdx).toNat)
    (fun m m' ↦ ∃ σ',
      (Eff rt S σ σ' (FindMountG m) [] [] m m' ∧ WordAt m'.dmem (reg m .rdi) 8 (2 ^ 64 - 2)) ∨
      ∃ q k i j, Eff rt S σ σ' (FindMountG m) [] (bufBlk q k) m m' ∧ k < 2 ^ 64 - 2 ∧
        VecAt m'.dmem (reg m .rdi) q k k ∧ i ≤ j ∧ j ≤ (reg m .rdx).toNat ∧
        WordAt m'.dmem (reg m .rdi + 24#64) 8 (reg m .rsi + BitVec.ofNat 64 i).toNat ∧
        WordAt m'.dmem (reg m .rdi + 32#64) 8 (j - i))

/-! ## The callees -/

/-- **`is_interrupted(code)`** (EDI): AL is whether the code is `EINTR`. Proof: `intr_ok` (`Hrk/Steps.lean`). -/
def IntrSpec [Host] : Prop :=
  Spec (Kraken.label! hrkIsInterrupted) (fun m ↦ StackOk m 0)
    (fun m m' ↦ m'.dmem = m.dmem ∧ (∀ r, calleeSaved r = true → r ≠ .rsp → reg m' r = reg m r) ∧ m'.df = m.df ∧
      ((reg m' .rax).setWidth 8 = 0#8 ↔ (reg m .rdi).setWidth 32 ≠ 4#32))

/-- **What the proof of `find_mountpoint` takes**, with `S` bytes of stack for each callee and `errno` at `e`. -/
structure MountDeps [Host] (rt : Runtime) (S : Nat) (tb e : BitVec 64) : Prop where
  read : ReadAnySpec rt S e
  errno : ErrnoLocationSpec rt S e
  close : CloseSpec rt S
  malloc : MallocSpec rt S
  free : FreeSpec rt S
  memcpy : MemcpySpec rt S
  bcmp : BcmpSpecDf S
  /-- Pinned code. -/
  opens : OpenCSpec rt S tb
  intr : IntrSpec
  reserve : ReserveStdSpec rt S
  utf8 : ProverX64V3Clmul.Shim.StartK.FromUtf8Spec S
  trim : TrimSpec trimStdLabel rt S
  memchr : MemchrSpec rt S
  done : SplitDoneSpec rt S
  back : SplitBackSpec rt S
  strip : PathFwd.StripPrefixSpec rt S
  starts : PathFwd.StartsWithSpec rt S
  toVec : ToVecSpec rt S

end

end ProverAsm.Runtime.Topo
