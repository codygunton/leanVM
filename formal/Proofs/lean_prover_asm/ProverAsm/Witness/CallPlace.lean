module

public import ProverAsm.Witness.CallLabels
public import ProverAsm.Witness.LibHost
public import ProverAsm.Contract.Prove.LayoutPlaced
public import ProverX64V3Clmul.Hints.Contract
public import Elf.X64.DfHost
import ProverAsm.Heavy
public meta import ProverAsm.Witness.CallLabels
public meta import ProverAsm.Witness.ImageProveFits

/-!
# The finite checks of a host for a whole call

The checks on the labels and on the program that `CallHost.lean` and the generated host use, in a module of their own:
`callLabels` has the labels that the linked facts name, three windows are a checked layout, and the program of `libHost`
has no `cld` and no `std` if its functions and its library have none.
-/

namespace ProverAsm.Witness.CallHost

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.CallLabels
open ProverAsm.Witness.ImageWindows ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceHost

public section

/-- **Each label of `callLabels` has its window.** -/
@[expose] def CallWindows [Kraken.Labels] : Prop := ∀ l ∈ callLabels, addrOf l = BitVec.ofNat 64 (idxAddr callLabels l)

theorem call_few : callLabels.length ≤ 4096 := by heavy_decide

theorem path_mem : hrkPathError ∈ callLabels := by heavy_decide

theorem table_mem : ProverX64V3Clmul.Hints.tableLabel ∈ callLabels := by heavy_decide

theorem tables_mem : ProverAsm.Statement.Build.X64.gPowTablesLabel ∈ callLabels := by heavy_decide

/-! ## Three sections -/

/-- A section of one window at `a`. -/
@[expose] def sec (a : Nat) : FlatSec Instr ConstExpr := ⟨a, [.nops 0x4000], [], 0x4000⟩

/-- For each size `n`, so that no step unfolds a big number. -/
theorem nops_size (n k : Nat) : progByteSize seqSizes [(.nops n : Directive)] k = n := by
  simp only [progByteSize, sumIdx, Sizes.size, Nat.zero_add]

/-- Three windows, one after the other, are a checked layout. -/
theorem three_ok {a b c : Nat} (h1 : a + 0x4000 ≤ b) (h2 : b + 0x4000 ≤ c) (h3 : c + 0x4000 < 2 ^ 64) :
    flatSecsOk seqSizes [sec a, sec b, sec c] 0 = true := by
  simp only [flatSecsOk, sec, nops_size, h1, h2, h3, decide_true, Bool.and_self]

theorem prefix_mem : ProverAsm.Bus.X64.LayoutTables.inPrefixLabel ∈ proveLabels := by heavy_decide

theorem head_mem : ProverAsm.Statement.Bus.keccakHeadLabel ∈ proveLabels := by heavy_decide

theorem write_mem : ProverAsm.Runtime.strWriteVtLabel ∈ proveLabels := by heavy_decide

theorem three_ne : ProverAsm.Bus.X64.LayoutTables.inPrefixLabel ≠ ProverAsm.Statement.Bus.keccakHeadLabel ∧
    ProverAsm.Bus.X64.LayoutTables.inPrefixLabel ≠ ProverAsm.Runtime.strWriteVtLabel ∧
    ProverAsm.Statement.Bus.keccakHeadLabel ≠ ProverAsm.Runtime.strWriteVtLabel := by heavy_decide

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

#guard_axioms place_noDf

end ProverAsm.Witness.CallHost
