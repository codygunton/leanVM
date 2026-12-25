module

public import ProverAsm.Witness.LayoutBuild
public import ProverX64V3Clmul.Runtime.PoolSiteOf

/-!
# `TlsLayout` can hold

`TlsLayout` (`ProverX64V3Clmul.Runtime.PoolSiteOf`) is the static layout that `PoolSite`'s producers
take: the statics not wrapping around, `IN_TASK` apart from them and from `WORKER_ID`, and the statics,
`IN_TASK` and `WORKER_ID` apart from the runtime's GOT slots and from every worker's `SCRATCH` cell.
`TlsLayout.of_layout` checks it on the synthetic labels `labelsB` (`Witness.LayoutBuild`): the GOT
slots at `0` to `104`, `GLOBAL_PANIC_COUNT` at `0x1000`, `TOPOLOGY` at `0x2000`, `POOL` at `0x3000`;
two workers, with blocks of thread-local storage at `0x37000` and `0x47000` (`tbsB`) and `SCRATCH` at
`@DTPOFF` `0x100`; `IN_TASK` at `0x37000 + 0x2000` and `WORKER_ID` at `0x37000 - 0x31000`, the
dispatcher's block plus the labels' `@DTPOFF`s, as `PoolReady` places them. `labelsB` places
`finish`'s vtables (`fixVt`, `cntVt`) at `0`, as every label it does not list, so their `call`
slots are at `40`.
-/

@[expose] public section

namespace ProverAsm.Witness.PoolSiteLayout

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Witness.LayoutBuild

/-- Worker `i`'s block of thread-local storage: `0x37000 + 0x10000 i`. -/
def tbsB (i : Nat) : BitVec 64 := BitVec.ofNat 64 (0x37000 + 0x10000 * i)

/-- `IN_TASK` in the dispatcher's block. -/
theorem it_B : tbsB 0 + addrOf inTaskDtpoffLabel = (0x39000 : BitVec 64) := by
  rw [addr_dtp]
  decide

/-- `WORKER_ID` in the dispatcher's block. -/
theorem cell_B : tbsB 0 + addrOf workerIdDtpoffLabel = (0x6000 : BitVec 64) := by
  decide +kernel

/-- `finish`'s vtables in `labelsB`: unlisted, at `0`. -/
theorem addr_fixVtB : addrOf fixVt = (0 : BitVec 64) := by decide +kernel
theorem addr_cntVtB : addrOf cntVt = (0 : BitVec 64) := by decide +kernel

/-- **`TlsLayout` holds on `labelsB`**, for two workers. -/
theorem TlsLayout.of_layout :
    TlsLayout 2 (tbsB 0 + addrOf inTaskDtpoffLabel) (tbsB 0 + addrOf workerIdDtpoffLabel) tbsB 0x100 := by
  rw [it_B, cell_B]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [addr_topology]
    unfold NoWrap
    decide
  · rw [addr_pool]
    unfold NoWrap
    decide
  · rw [addr_gpc]
    unfold NoWrap
    decide
  · intro h
    unfold ProverX64V3Clmul.Runtime.Statics at h
    rw [addr_topology, addr_pool, addr_gpc] at h
    rcases h with h | h | h <;>
      exact ProverAsm.Runtime.not_both_of_apart (by unfold Apart; decide) (by unfold NoWrap; decide) (by unfold NoWrap; decide)
        h (ProverAsm.Runtime.inRange_self (n := 1) (by decide))
  · intro h
    exact ProverAsm.Runtime.not_both_of_apart (by unfold Apart; decide) (by unfold NoWrap; decide) (by unfold NoWrap; decide)
      h (ProverAsm.Runtime.inRange_self (n := 1) (by decide))
  · rw [addr_topology]
    exact ProverAsm.Witness.Commit.gotApart_at gotAddr_B (by decide) (by decide) (Or.inl (by decide))
  · rw [addr_pool]
    exact ProverAsm.Witness.Commit.gotApart_at gotAddr_B (by decide) (by decide) (Or.inl (by decide))
  · rw [addr_gpc]
    exact ProverAsm.Witness.Commit.gotApart_at gotAddr_B (by decide) (by decide) (Or.inl (by decide))
  · exact ProverAsm.Witness.Commit.gotApart_at gotAddr_B (by decide) (by decide) (Or.inl (by decide))
  · exact ProverAsm.Witness.Commit.gotApart_at gotAddr_B (by decide) (by decide) (Or.inl (by decide))
  · intro q hq i hi hc
    unfold ProverX64V3Clmul.Runtime.Statics at hq
    rw [addr_topology, addr_pool, addr_gpc] at hq
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases hq with (h | h | h) | h | h <;>
      exact ProverAsm.Runtime.not_both_of_apart (by unfold Apart; decide) (by unfold NoWrap; decide)
        (by unfold NoWrap; decide) h hc
  · intro q hq
    rw [addr_fixVtB, addr_cntVtB] at hq
    refine ⟨fun hit ↦ ?_, fun i hi hc ↦ ?_⟩
    · rcases hq with h | h <;>
        exact ProverAsm.Runtime.not_both_of_apart (by unfold Apart; decide) (by unfold NoWrap; decide)
          (by unfold NoWrap; decide) h hit
    · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rcases hq with h | h <;>
        exact ProverAsm.Runtime.not_both_of_apart (by unfold Apart; decide) (by unfold NoWrap; decide)
          (by unfold NoWrap; decide) h hc

end ProverAsm.Witness.PoolSiteLayout
