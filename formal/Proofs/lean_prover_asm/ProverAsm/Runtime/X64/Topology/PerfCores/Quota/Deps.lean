module

public import ProverAsm.Runtime.X64.Topology.Mount.Const
public import ProverAsm.Runtime.X64.Topology.Mount.Contract
public import ProverAsm.Runtime.X64.Topology.PerfCores.Quota.Path
public import ProverAsm.Runtime.X64.Topology.Str.Contract

/-!
# `perf_cores`: what the quota's segment takes

`QuotaDeps`: the contracts of the functions it calls, each with `S` bytes of stack. `cstOrd` is the one fact of the
image besides those of `PerfCores/State.lean`: the mount point `/sys/fs/cgroup` has a byte other than `/` and `.`.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.Mount
open ProverAsm.Runtime.Topo.PathBack (PopSpec PathOrd bt)
open ProverAsm.Runtime.Topo.PathFwd (StartsWithSpec)

@[expose] public section

/-- **The callees of the quota's segment.** -/
structure QuotaDeps [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) : Prop where
  /-- The C library's. -/
  malloc : MallocSpec rt S
  /-- The C library's. -/
  free : FreeSpec rt S
  /-- The C library's. -/
  memcpy : MemcpySpec S
  /-- The C library's. -/
  close : CloseSpec rt S
  /-- Producer: `reserve_spec` (`Read/Reserve.lean`). -/
  reserve : ReserveStdSpec rt S
  /-- Producer: `fs_exists_spec` (`Stat/Exists.lean`). -/
  fsExists : FsExistsSpec rt S tb
  /-- Producer: `Topology/Stat`. -/
  openC : OpenCSpec rt S tb
  /-- Producer: `Topology/Stat`. -/
  cstrOpen : CStrOpenSpec rt S tb
  /-- Producer: `fileRead_spec` (`Read/ReadStr.lean`). -/
  fileRead : FileReadSpec rt S tb
  /-- Producer: `Topology/Inner`. -/
  quotaRead : QuotaReadSpec rt S tb
  /-- Producer: `mount0_spec` (`Mount/Const.lean`). -/
  mount0 : MountConstSpec mount0Label mount0Str 18 rt S
  /-- Producer: `mount1_spec` (`Mount/Const.lean`). -/
  mount1 : MountConstSpec mount1Label mount1Str 26 rt S
  /-- Producer: `Topology/Mount`. -/
  findMount : FindMountSpec rt S tb
  /-- Producer: `pop_spec` (`PathBack/Pop.lean`). -/
  pop : PopSpec rt S
  /-- Producer: `starts_with_spec` (`PathFwd/StartsWith.lean`). -/
  startsWith : StartsWithSpec rt S
  /-- Producer: `Topology/Str`. -/
  memchr : MemchrSpec rt S

/-- The mount point of cgroup v2, `/sys/fs/cgroup`. -/
abbrev cgroupDir : Label := ".Lanon.d74135bdccc798679365a46b1d65ca28.482"

end

public section

/-- The mount point of cgroup v2 has a byte other than `/` and `.`. -/
theorem Ent.cstOrd [Kraken.Labels] {rt : Runtime} {S d : Nat} {σ0 σ : RtState} {tb : BitVec 64} {R L : List Blk}
    {m0 m : MachineData} {ex : List (Nat × BitVec 64)} (he : Ent rt S σ0 tb m0) (hC : Cr rt S σ0 tb R m0 d σ L ex m) :
    PathOrd m.dmem (Kraken.label! cgroupDir).toBitVec 14 := by
  have h2 : bt m.dmem ((Kraken.label! cgroupDir).toBitVec + BitVec.ofNat 64 1) = 115 := by
    unfold bt
    rw [he.img_get hC.body (own_img (l := cgroupDir) (n := 14) (by simp [topoImageOwn])) (i := 1) (Nat.succ_lt_succ
      (Nat.succ_pos 12))]
    exact congrArg (fun x : Option UInt8 ↦ (x.getD 0).toNat) (he.img.2.2.2.2.2.2.2.1 cgroupDir (by
      simp [topoMountLabels]))
  refine ⟨1, by decide, ?_⟩
  rw [h2]
  exact ⟨by decide, by decide⟩

end

end ProverAsm.Runtime.Topo.PerfCores
