module

public import ProverAsm.Witness.CallLabels
public import ProverAsm.Witness.EntryProve
public import ProverAsm.Witness.LibHost
public import ProverAsm.Contract.Prove.LayoutPlaced
public import ProverAsm.Contract.Prove.ProveToOod
public import ProverX64V3Clmul.Execute.ExecOnce.ExecLoadedOf
public import Elf.X64.DfHost
import ProverAsm.Witness.LinkPlaced
import ProverAsm.Heavy

/-!
# The linked facts of a whole call, on a host with windows

For each host with the addresses of `HostFacts`, and with a window for each label of `callLabels`:

- `build_run_link`, `exec_link`, `tables_pos`: the objects that the build's threads read are apart, and three objects are
  not at the address `0`;
- `layout_secs`: three sections of a checked layout have the addresses of three labels.

`place_noDf`: the program of `libHost` has no `cld` and no `std` if its functions and its library have none.
-/

namespace ProverAsm.Witness.CallHost

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.CallLabels
open ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceHost

public section

theorem call_few : callLabels.length ≤ 4096 := by decide +kernel

theorem path_mem : hrkPathError ∈ callLabels := by decide +kernel

theorem table_mem : ProverX64V3Clmul.Hints.tableLabel ∈ callLabels := by decide +kernel

theorem tables_mem : ProverAsm.Statement.Build.X64.gPowTablesLabel ∈ callLabels := by decide +kernel

/-! ## Three sections -/

/-- A section of one window at `a`. -/
@[expose] def sec (a : Nat) : FlatSec Instr ConstExpr := ⟨a, [.nops 0x4000], [], 0x4000⟩

/-- Three windows, one after the other, are a checked layout. -/
theorem three_ok {a b c : Nat} (h1 : a + 0x4000 ≤ b) (h2 : b + 0x4000 ≤ c) (h3 : c + 0x4000 < 2 ^ 64) :
    flatSecsOk seqSizes [sec a, sec b, sec c] 0 = true := by
  have hs : ∀ k, progByteSize seqSizes [(.nops 0x4000 : Directive)] k = 0x4000 := fun _ ↦ rfl
  simp only [flatSecsOk, sec, hs, h1, h2, h3, decide_true, Bool.and_self]

theorem prefix_mem : ProverAsm.Bus.X64.LayoutTables.inPrefixLabel ∈ proveLabels := by decide +kernel

theorem head_mem : ProverAsm.Statement.Bus.keccakHeadLabel ∈ proveLabels := by decide +kernel

theorem write_mem : ProverAsm.Runtime.strWriteVtLabel ∈ proveLabels := by decide +kernel

/-! ## The addresses -/

section
variable [Kraken.Labels] {G C : Label → Nat}

/-- **Each label of `callLabels` has its window.** -/
@[expose] def CallWindows : Prop := ∀ l ∈ callLabels, addrOf l = BitVec.ofNat 64 (idxAddr callLabels l)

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
  have h1 := idxAddr_apart prefix_mem head_mem (by decide +kernel)
  have h2 := idxAddr_apart prefix_mem write_mem (by decide +kernel)
  have h3 := idxAddr_apart head_mem write_mem (by decide +kernel)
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

/-! ## No `cld`, no `std` -/

theorem windows_noDf : ∀ seen L : List Label, (windows seen L).all noDf = true
  | _, [] => rfl
  | seen, l :: L => by
    rw [windows_cons, List.all_append, windows_noDf (l :: seen) L, Bool.and_true]
    split <;> rfl

theorem joined_noDf : ∀ {fs : List Fn}, (fs.all fun f ↦ f.code.all noDf) = true → (joined fs).all noDf = true
  | [], _ => rfl
  | f :: fs, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [joined_cons, List.all_append, h.1, joined_noDf h.2]
    rfl

theorem place_noDf {fs : List Fn} {L : List Label} {lib : Program} (h : (fs.all fun f ↦ f.code.all noDf) = true)
    (hl : lib.all noDf = true) : (placeProg fs L ++ lib).all noDf = true := by
  have hn : ∀ n, noDf (.nops n) = true := fun _ ↦ rfl
  unfold placeProg
  rw [List.all_append, List.all_append, joined_noDf h, List.all_cons, hn, windows_noDf, hl]
  rfl

end

#guard_axioms build_run_link
#guard_axioms exec_link
#guard_axioms layout_secs
#guard_axioms place_noDf

end ProverAsm.Witness.CallHost
