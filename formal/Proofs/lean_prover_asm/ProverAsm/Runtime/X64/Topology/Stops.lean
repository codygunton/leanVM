module

public import ProverAsm.Runtime.X64.AllocStop
public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# The stop entries that `TOPOLOGY`'s setup can reach (x86-64)

The trusted contract `TopologyInitSpec` lets the setup stop at each of the 42 entries of `stopEntries`. The pinned code of the setup and of the functions that it calls has calls of eight of them. Two of these calls
are never reached: `Option::unwrap_failed` in the closure of `Once::call`, and `panic` in the two directions of `Components`' iterator. The other six entries are `topoStops`. The proofs of these
functions have their stops in `TopoStop`, so the other 36 entries are no end of the setup.

`TopoOrStop` is `SpecOrStop` with these stops. `TopoStop.stopIn` gives the form of `SpecOrStopIn`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- **The entries of `stopEntries` at which the setup may stop**, with the places of the calls:

- `handle_alloc_error`, `raw_vec::handle_error`: a failed allocation, or a size that no allocation can have;
- `raw_vec::capacity_overflow`: `CString::new` of a path of `2 ^ 63 - 1` bytes or more;
- `panic_fmt`: `hashmap_random_keys` without random bytes, `reserve_rehash` of a set that is too large, `PathBuf::pop`, and `perf_cores`;
- `Result::unwrap_failed`: `hashmap_random_keys`, whose fallback device gives no bytes;
- `slice_index_fail`: `perf_cores`, for a line of `/proc/self/cgroup` with an empty path, and the two loops that read a file into a `Vec`. -/
def topoStops : List Label := [
    "_RNvNtCsgFX3jaOk65H_5alloc5alloc18handle_alloc_error",
    "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec17capacity_overflow",
    "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error",
    "_RNvNtCskADBYZwJmSU_4core9panicking9panic_fmt",
    "_RNvNtCskADBYZwJmSU_4core6result13unwrap_failed",
    "_RNvNtNtCskADBYZwJmSU_4core5slice5index16slice_index_fail"]

/-- The machine is at one of these entries. -/
def TopoStop [Kraken.Labels] (st : MachineState) : Prop := ∃ l ∈ topoStops, st.pc = Kraken.label! l

/-- **A contract whose run may stop at one of these entries**: `SpecOrStop` with `TopoStop`. -/
def TopoOrStop [Host] (entry : Int64) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ TopoStop st) ⟨m, entry⟩

end

public section

theorem topoStops_sub : ∀ l ∈ topoStops, l ∈ stopEntries := by decide +kernel

theorem TopoStop.stop [Kraken.Labels] {st : MachineState} (h : TopoStop st) : AtStop st :=
  let ⟨l, hl, e⟩ := h
  ⟨l, topoStops_sub l hl, e⟩

/-- A failed allocation is one of these stops. -/
theorem _root_.ProverAsm.Runtime.AllocStop.topo [Kraken.Labels] {st : MachineState} (h : AllocStop st) : TopoStop st :=
  h.elim (fun h ↦ ⟨handleAllocErrorLabel, by decide, h⟩) fun h ↦ ⟨rawVecHandleErrorLabel, by decide, h.1⟩

theorem TopoStop.done [Host] {Q : MachineState → Prop} {st : MachineState} {l : Label} (hl : l ∈ topoStops)
    (h : st.pc = Kraken.label! l) : Eventually (step1 Host.exe) (fun st ↦ Q st ∨ TopoStop st) st :=
  .done _ (.inr ⟨l, hl, h⟩)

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
