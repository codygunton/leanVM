module

public import ProverAsm.Runtime.X64.AllocStop
public import Bridge.ProverAsm.Statement.Runtime.Basic
public import Bridge.Elf.X64.Basic
public import Bridge.ProverX64V3Clmul.Code.Isa.LinuxHashmapRandomKeys
public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public import Bridge.ProverX64V3Clmul.Code.Runtime.CStringNew
public import Bridge.ProverX64V3Clmul.Code.Runtime.FindMountpoint
public import Bridge.ProverX64V3Clmul.Code.Runtime.PathBufPop
public import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveStd
public import Bridge.ProverX64V3Clmul.Code.Runtime.ToVecU8
public import Bridge.ProverX64V3Clmul.Code.Std.AllocGlobal3
public import Bridge.ProverX64V3Clmul.Code.Std.MakeHasherClosure0

/-!
# The calls of a stop entry that `TOPOLOGY`'s setup can reach (x86-64)

The trusted contract `TopologyInitSpec` lets the setup stop at each of the 42 entries of `stopEntries`. The pinned code of the setup and of the functions that it calls has calls of eight of them. Two of these calls
are never reached: `Option::unwrap_failed` in the closure of `Once::call`, and `panic` in the two directions of `Components`' iterator. The other six entries are `topoStops`.

`TopoCall` lists the calls that the setup can reach, and `TopoStop` says that the machine has just made one of them (`TopoCall.At`), with what the walk knows of its cause (`TopoCall.Why`):

- a failed allocation: RDI is not `0` at `raw_vec::handle_error`;
- a size that no allocation can have: then the data memory has a range of `2 ^ 61` bytes (`BigRange`), or the kernel's list of CPUs has a range of `2 ^ 56` or more (`BigCpuRange`).

The proofs of these functions have their stops in `TopoStop`, so the other calls and the other 36 entries are no end of the setup.

`TopoOrStop` is `SpecOrStop` with these stops. `TopoStop.stopIn` gives the form of `SpecOrStopIn`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- **The entries of `stopEntries` at which the setup may stop.** `TopoCall` has the places of the calls. -/
def topoStops : List Label := [
    "_RNvNtCsgFX3jaOk65H_5alloc5alloc18handle_alloc_error",
    "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec17capacity_overflow",
    "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error",
    "_RNvNtCskADBYZwJmSU_4core9panicking9panic_fmt",
    "_RNvNtCskADBYZwJmSU_4core6result13unwrap_failed",
    "_RNvNtNtCskADBYZwJmSU_4core5slice5index16slice_index_fail"]

/-- **A range of `2 ^ 61` bytes of data memory.** No x86-64 process has one: its addresses are below `2 ^ 56`. -/
def BigRange (d : DataMem) : Prop := ∃ a : BitVec 64, Mapped d a (2 ^ 61) ∧ NoWrap a (2 ^ 61)

/-- **A range `a-b` of the kernel's list of CPUs with `2 ^ 56` CPUs or more**, where `perf_cores` has `a` in RBP and `b` in R13. -/
def BigCpuRange (m : MachineData) : Prop := 2 ^ 56 ≤ (reg m .r13).toNat - (reg m .rbp).toNat

/-- **The calls of a stop entry that the setup can reach.** -/
inductive TopoCall
  /-- `do_reserve_and_handle` in std: the sum of the lengths overflows. -/
  | reserveSum
  /-- `do_reserve_and_handle` in std: `finish_grow` failed. -/
  | reserveGrow
  /-- `do_reserve_and_handle` for the `Vec<usize>` of CPUs: the sum of the lengths overflows. -/
  | cpusSum
  /-- `do_reserve_and_handle` for the `Vec<usize>` of CPUs: `finish_grow` failed. -/
  | cpusGrow
  /-- `<[u8]>::to_vec`: no memory. -/
  | toVec
  /-- `CString::new` of a path: its length and one more is no size of an allocation. -/
  | pathSize
  /-- `CString::new` of a path: no memory. -/
  | pathCopy
  /-- `find_mountpoint`: no memory for the line of `/proc/self/mountinfo`. -/
  | mountLine
  /-- `reserve_rehash` of the set of sibling lists: the new table is too large. -/
  | setSize
  /-- `reserve_rehash` of the set of sibling lists: no memory. -/
  | setTable
  /-- `PathBuf::pop`: the cut is in a character. -/
  | popCut
  /-- `hashmap_random_keys`: `getrandom` failed with an error that std does not answer by the device. -/
  | keysError
  /-- `hashmap_random_keys`: the fallback device gives no bytes. -/
  | keysDevice
  /-- `perf_cores`: no memory for the copy of a sibling list. -/
  | siblings
  /-- `perf_cores`: a range of `2 ^ 64` CPUs. -/
  | cpuRange
  /-- `perf_cores`: no memory for the text of `/proc/self/cgroup`. -/
  | cgroupText
  /-- `perf_cores`: a line of `/proc/self/cgroup` has an empty path. -/
  | emptyPath
  /-- `perf_cores`, the quota of cgroup v2: no memory for the path. -/
  | quota2Path
  /-- `perf_cores`, the quota of cgroup v1: no memory for the path. -/
  | quota1Path
  /-- `perf_cores`, the quota of cgroup v2: no memory for the mount point. -/
  | quota2Mount
  /-- `perf_cores`, the quota of cgroup v1: no memory for the mount point. -/
  | quota1Mount
  /-- `perf_cores`: no memory for the copy of a cgroup's path. -/
  | cgroupPath

/-- **Where the call is**: the code of the function, the directive after the call, and the entry that it calls. -/
def TopoCall.place : TopoCall → List Directive × Nat × Label
  | .reserveSum => (ProverX64V3Clmul.Runtime.ReserveStd.code, 39, rawVecHandleErrorLabel)
  | .reserveGrow => (ProverX64V3Clmul.Runtime.ReserveStd.code, 43, rawVecHandleErrorLabel)
  | .cpusSum => (ProverX64V3Clmul.Std.AllocGlobal3.code, 31, rawVecHandleErrorLabel)
  | .cpusGrow => (ProverX64V3Clmul.Std.AllocGlobal3.code, 35, rawVecHandleErrorLabel)
  | .toVec => (ProverX64V3Clmul.Runtime.ToVecU8.code, 39, rawVecHandleErrorLabel)
  | .pathSize => (ProverX64V3Clmul.Runtime.CStringNew.code, 98, "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec17capacity_overflow")
  | .pathCopy => (ProverX64V3Clmul.Runtime.CStringNew.code, 102, rawVecHandleErrorLabel)
  | .mountLine => (ProverX64V3Clmul.Runtime.FindMountpoint.code, 757, rawVecHandleErrorLabel)
  | .setSize => (ProverX64V3Clmul.Std.MakeHasherClosure0.code, 99, "_RNvNtCskADBYZwJmSU_4core9panicking9panic_fmt")
  | .setTable => (ProverX64V3Clmul.Std.MakeHasherClosure0.code, 406, handleAllocErrorLabel)
  | .popCut => (ProverX64V3Clmul.Runtime.PathBufPop.code, 72, "_RNvNtCskADBYZwJmSU_4core9panicking9panic_fmt")
  | .keysError => (ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code, 182, "_RNvNtCskADBYZwJmSU_4core9panicking9panic_fmt")
  | .keysDevice => (ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code, 202, "_RNvNtCskADBYZwJmSU_4core6result13unwrap_failed")
  | .siblings => (ProverX64V3Clmul.Pool.TopologyPerfCores.code, 2601, rawVecHandleErrorLabel)
  | .cpuRange => (ProverX64V3Clmul.Pool.TopologyPerfCores.code, 2697, "_RNvNtCskADBYZwJmSU_4core9panicking9panic_fmt")
  | .cgroupText => (ProverX64V3Clmul.Pool.TopologyPerfCores.code, 2733, rawVecHandleErrorLabel)
  | .emptyPath => (ProverX64V3Clmul.Pool.TopologyPerfCores.code, 2740, "_RNvNtNtCskADBYZwJmSU_4core5slice5index16slice_index_fail")
  | .quota2Path => (ProverX64V3Clmul.Pool.TopologyPerfCores.code, 2745, rawVecHandleErrorLabel)
  | .quota1Path => (ProverX64V3Clmul.Pool.TopologyPerfCores.code, 2750, rawVecHandleErrorLabel)
  | .quota2Mount => (ProverX64V3Clmul.Pool.TopologyPerfCores.code, 2755, rawVecHandleErrorLabel)
  | .quota1Mount => (ProverX64V3Clmul.Pool.TopologyPerfCores.code, 2760, rawVecHandleErrorLabel)
  | .cgroupPath => (ProverX64V3Clmul.Pool.TopologyPerfCores.code, 2765, rawVecHandleErrorLabel)

/-- **The machine has just made this call**: it is at the entry, and the return address is the one after the call in a placed copy of the code. -/
def TopoCall.At [Host] (c : TopoCall) (st : MachineState) : Prop :=
  st.pc = Kraken.label! c.place.2.2 ∧ ∃ k, NativeRustcX64.Placed c.place.1 k ∧ retOf st.data = Host.addrOf (k + c.place.2.1)

/-- **What the walk knows at the call**: a call for a failed allocation has a layout's alignment in RDI, not `0`; a call for a size that is too large has a range of data memory, or of CPUs, that no machine has. -/
def TopoCall.Why : TopoCall → MachineData → Prop
  | .reserveSum, m | .pathSize, m | .setSize, m => BigRange m.dmem
  | .reserveGrow, m => reg m .rdi ≠ 0 ∨ BigRange m.dmem
  | .cpusSum, m => BigRange m.dmem ∨ BigCpuRange m
  | .cpusGrow, m => reg m .rdi ≠ 0 ∨ BigRange m.dmem ∨ BigCpuRange m
  | .cpuRange, m => BigCpuRange m
  | .toVec, m | .pathCopy, m | .mountLine, m | .siblings, m | .cgroupText, m | .quota2Path, m | .quota1Path, m | .quota2Mount, m
  | .quota1Mount, m | .cgroupPath, m => reg m .rdi ≠ 0
  | .setTable, _ | .popCut, _ | .keysError, _ | .keysDevice, _ | .emptyPath, _ => True

/-- **The machine is at a stop of the setup**: it has just made one of the calls of `TopoCall`. Or it is at a failed allocation in `format!` or in `CString::_from_vec_unchecked`, whose contracts do not name the call. -/
def TopoStop [Host] (st : MachineState) : Prop := (∃ c : TopoCall, c.At st ∧ c.Why st.data) ∨ AllocStop st

/-- **The calls that are left where no size is too large**: a failed allocation, whose layout has an alignment in RDI and not `0`; a
kernel that gives no random bytes; a line of `/proc/self/cgroup` with an empty path. -/
def TopoCall.Real : TopoCall → MachineData → Prop
  | .reserveGrow, m | .cpusGrow, m | .toVec, m | .pathCopy, m | .mountLine, m | .siblings, m | .cgroupText, m | .quota2Path, m
  | .quota1Path, m | .quota2Mount, m | .quota1Mount, m | .cgroupPath, m => reg m .rdi ≠ 0
  | .setTable, _ | .popCut, _ | .keysError, _ | .keysDevice, _ | .emptyPath, _ => True
  | .reserveSum, _ | .cpusSum, _ | .pathSize, _ | .setSize, _ | .cpuRange, _ => False

/-- The calls whose sizes come from the kernel's list of CPUs. -/
def cpuCalls : List TopoCall := [.cpusSum, .cpusGrow, .cpuRange]

/-- **A named end of the setup, where no size is too large.** -/
def TopoEnd [Host] (st : MachineState) : Prop := (∃ c : TopoCall, c.At st ∧ c.Real st.data) ∨ AllocStop st

/-- The entries of these ends. `capacity_overflow` is not one of them. -/
def topoEnds : List Label :=
  [handleAllocErrorLabel, rawVecHandleErrorLabel, "_RNvNtCskADBYZwJmSU_4core9panicking9panic_fmt",
    "_RNvNtCskADBYZwJmSU_4core6result13unwrap_failed", "_RNvNtNtCskADBYZwJmSU_4core5slice5index16slice_index_fail"]

/-- **A contract whose run may stop at one of these calls**: `SpecOrStop` with `TopoStop`. -/
def TopoOrStop [Host] (entry : Int64) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ TopoStop st) ⟨m, entry⟩

end

public section

theorem topoStops_sub : ∀ l ∈ topoStops, l ∈ stopEntries := by decide +kernel

theorem TopoCall.entry_mem (c : TopoCall) : c.place.2.2 ∈ topoStops := by
  cases c <;> simp [TopoCall.place, topoStops, rawVecHandleErrorLabel, handleAllocErrorLabel]

/-- A failed allocation is one of these stops. -/
theorem _root_.ProverAsm.Runtime.AllocStop.topo [Host] {st : MachineState} (h : AllocStop st) : TopoStop st := .inr h

/-- **A stop is at one of the six entries.** -/
theorem TopoStop.entry [Host] {st : MachineState} (h : TopoStop st) : ∃ l ∈ topoStops, st.pc = Kraken.label! l := by
  rcases h with ⟨c, h, -⟩ | h | h
  · exact ⟨_, c.entry_mem, h.1⟩
  · exact ⟨handleAllocErrorLabel, by decide, h⟩
  · exact ⟨rawVecHandleErrorLabel, by decide, h.1⟩

theorem TopoStop.stop [Host] {st : MachineState} (h : TopoStop st) : AtStop st :=
  let ⟨l, hl, e⟩ := h.entry
  ⟨l, topoStops_sub l hl, e⟩

/-- **A stop at a call**, from the walk to it. -/
theorem TopoStop.of_call [Host] {st : MachineState} (c : TopoCall) {k : Nat} (hp : NativeRustcX64.Placed c.place.1 k)
    (h : st.pc = Kraken.label! c.place.2.2 ∧ retOf st.data = Host.addrOf (k + c.place.2.1)) (hw : c.Why st.data) : TopoStop st :=
  .inl ⟨c, ⟨h.1, k, hp, h.2⟩, hw⟩

/-- **A stop where no size is too large**: the data memory has no range of `2 ^ 61` bytes, and the kernel's list no range of `2 ^ 56` CPUs. -/
theorem TopoStop.real [Host] {st : MachineState} (h : TopoStop st) (h1 : ¬ BigRange st.data.dmem)
    (h2 : ∀ c ∈ cpuCalls, c.At st → ¬ BigCpuRange st.data) : TopoEnd st := by
  rcases h with ⟨c, ha, hw⟩ | h
  · refine .inl ⟨c, ha, ?_⟩
    have h3 := h2 c
    cases c <;> first
      | trivial
      | exact hw
      | exact h1 hw
      | exact hw.resolve_right h1
      | exact h3 (by simp [cpuCalls]) ha hw
      | exact hw.elim h1 (h3 (by simp [cpuCalls]) ha)
      | exact hw.resolve_right fun h ↦ h.elim h1 (h3 (by simp [cpuCalls]) ha)
  · exact .inr h

/-- Such an end is at one of five entries. -/
theorem TopoEnd.entry [Host] {st : MachineState} (h : TopoEnd st) : ∃ l ∈ topoEnds, st.pc = Kraken.label! l := by
  rcases h with ⟨c, h, hr⟩ | h | h
  · refine ⟨_, ?_, h.1⟩
    cases c <;> first
      | exact hr.elim
      | simp [TopoCall.place, topoEnds]
  · exact ⟨handleAllocErrorLabel, by decide, h⟩
  · exact ⟨rawVecHandleErrorLabel, by decide, h.1⟩

theorem topoEnds_sub : ∀ l ∈ topoEnds, l ∈ stopEntries := by decide +kernel

/-- A register that holds the constant `1` is not `0`. -/
theorem one_ne {x : BitVec 64} (h : x = 1#64) : x ≠ 0 := fun h0 ↦ absurd (h.symm.trans h0) (by decide)

theorem TopoStop.done [Host] {Q : MachineState → Prop} {st : MachineState} (h : TopoStop st) :
    Eventually (step1 Host.exe) (fun st ↦ Q st ∨ TopoStop st) st :=
  .done _ (.inr h)

/-- A mapped range of `2 ^ 61` bytes or more. -/
theorem BigRange.of {d : DataMem} {a : BitVec 64} {n : Nat} (hn : 2 ^ 61 ≤ n) (hm : Mapped d a n) (hw : NoWrap a n) : BigRange d :=
  ⟨a, fun i hi ↦ hm i (Nat.lt_of_lt_of_le hi hn), Nat.le_trans (Nat.add_le_add_left hn _) hw⟩

variable [Host] {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}

/-- A call whose run may stop, from a state at its entry. -/
theorem TopoOrStop.call {st : MachineState} (h : TopoOrStop entry P Q) (hpc : st.pc = entry) (hP : P st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf st.data ∧ rspOf st'.data = rspOf st.data + 8#64 ∧
      Q st.data st'.data) ∨ TopoStop st') st := by
  obtain ⟨m, pc⟩ := st
  subst hpc
  exact h m hP

theorem TopoOrStop.stopIn (h : TopoOrStop entry P Q) : SpecOrStopIn TopoStop entry P Q := fun m hm ↦
  (h m hm).mono fun _ h ↦ h.imp_right fun h ↦ ⟨h.stop, h⟩

theorem TopoOrStop.orStop (h : TopoOrStop entry P Q) : SpecOrStop entry P Q := fun m hm ↦ (h m hm).mono fun _ h ↦ h.imp_right (·.stop)

end

end ProverAsm.Runtime
