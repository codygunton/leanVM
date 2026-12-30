module

public import ProverAsm.Witness.CallPlace
public import ProverAsm.Witness.EntryProve
public import ProverAsm.Witness.LibHost
public import ProverAsm.Contract.Prove.LayoutPlaced
public import ProverAsm.Contract.Prove.ProveToOod
public import ProverX64V3Clmul.Execute.ExecOnce.ExecLoadedOf
import ProverAsm.Witness.LinkPlaced
import ProverAsm.Heavy

/-!
# The linked facts of a whole call, on a host with windows

For each host with the addresses of `HostFacts`, and with a window for each label of `callLabels`:

- `build_run_link`, `exec_link`, `tables_pos`: the objects that the build's threads read are apart, and three objects are
  not at the address `0`;
- `layout_secs`: three sections of a checked layout have the addresses of three labels.
-/

namespace ProverAsm.Witness.CallHost

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.CallLabels
open ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceHost

public section

/-! ## The addresses -/

section
variable [Kraken.Labels] {G C : Label → Nat}

/-- The address of a label as a number: a multiple of 16, not `0`. -/
theorem at_window (hW : CallWindows) {l : Label} (hl : l ∈ callLabels) :
    (addrOf l).toNat % 8 = 0 ∧ 0 < (addrOf l).toNat := by
  have hn := call_few
  have hx : callLabels.idxOf l < callLabels.length := List.idxOf_lt_length_of_mem hl
  rw [hW l hl, BitVec.toNat_ofNat]
  unfold idxAddr
  omega

theorem ne_zero (hW : CallWindows) {l : Label} (hl : l ∈ callLabels) : addrOf l ≠ 0 := fun h ↦ by
  have := (at_window hW hl).2
  rw [h] at this
  exact absurd this (by decide)

/-- **`BuildRunLink`** holds. -/
theorem build_run_link (hF : HostFacts G C) (hW : CallWindows) : BuildRunLink := ⟨build_link hF, ne_zero hW path_mem⟩

/-- **`ExecLink`** holds. -/
theorem exec_link (hW : CallWindows) : ProverX64V3Clmul.Execute.ExecOnce.ExecLink :=
  ⟨ne_zero hW path_mem, (at_window hW table_mem).1, (at_window hW table_mem).2⟩

/-- `TABLES` is not at the address `0`. -/
theorem tables_pos (hW : CallWindows) : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0 := ne_zero hW tables_mem

theorem label_at (hF : HostFacts G C) {l : Label} (hl : l ∈ proveLabels) :
    Kraken.label! l = Int64.ofNat (idxAddr proveLabels l) :=
  Int64.toBitVec_inj.1 (hF.data l hl)

/-- **`LayoutSecs`** holds: the sections are the windows of the three labels. -/
theorem layout_secs (hF : HostFacts G C) : ∃ szs secs p q v, LayoutSecs szs secs p q v := by
  have hn := hF.few
  have lt : ∀ {l}, l ∈ proveLabels → 0 < idxAddr proveLabels l ∧ idxAddr proveLabels l + 0x4000 < 2 ^ 64 := fun hl ↦ by
    have := List.idxOf_lt_length_of_mem hl
    unfold idxAddr
    omega
  have h1 := idxAddr_apart prefix_mem head_mem three_ne.1
  have h2 := idxAddr_apart prefix_mem write_mem three_ne.2.1
  have h3 := idxAddr_apart head_mem write_mem three_ne.2.2
  have mk : ∀ secs, flatSecsOk seqSizes secs 0 = true →
      sec (idxAddr proveLabels ProverAsm.Bus.X64.LayoutTables.inPrefixLabel) ∈ secs →
      sec (idxAddr proveLabels ProverAsm.Statement.Bus.keccakHeadLabel) ∈ secs →
      sec (idxAddr proveLabels ProverAsm.Runtime.strWriteVtLabel) ∈ secs →
      ∃ szs secs p q v, LayoutSecs szs secs p q v := fun secs h hp hq hv ↦
    ⟨seqSizes, secs, _, _, _, h, hp, hq, hv, label_at hF prefix_mem, label_at hF head_mem, label_at hF write_mem,
      (lt prefix_mem).1, (lt head_mem).1, show 288 ≤ 0x4000 by decide, show 32 ≤ 0x4000 by decide⟩
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · exact mk _ (three_ok h1 h3 (lt write_mem).2) (by simp) (by simp) (by simp)
  · exact mk _ (three_ok h2 h3 (lt head_mem).2) (by simp) (by simp) (by simp)
  · omega
  · exact mk _ (three_ok h2 h1 (lt head_mem).2) (by simp) (by simp) (by simp)
  · exact mk _ (three_ok h1 h2 (lt write_mem).2) (by simp) (by simp) (by simp)
  · omega
  · exact mk _ (three_ok h3 h2 (lt prefix_mem).2) (by simp) (by simp) (by simp)
  · exact mk _ (three_ok h3 h1 (lt prefix_mem).2) (by simp) (by simp) (by simp)

end

end

#guard_axioms build_run_link
#guard_axioms exec_link
#guard_axioms layout_secs

end ProverAsm.Witness.CallHost
