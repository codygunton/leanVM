module

public import Bridge.ProverAsm.StatementX64.Image
public import Elf.X64.Sym.Run
public import ProverAsm.Witness.Commit
public import ProverAsm.Heavy

/-!
# `EntryImg`'s witness: the labels

The labels `labelsI` of `ProverAsm.Witness.EntryImg` (that module's docstring) and the facts about them that need
no table: the `tls_index`es, the GOT slots and the two `@DTPOFF`s. The tables' facts are split by group, one
declaration per named list, so that each kernel check stays small (`EntryImg/Ro*.lean`, `EntryImg/Relro.lean`).
-/

@[expose] public section

namespace ProverAsm.Witness.EntryImg

open NativeRustcX64 NativeRustcX64.BinaryBridge XmssAsm.Witness ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.X64 ProverAsm.Statement.TranscriptTier ProverAsm.Witness.Commit

/-! ## The labels -/

/-- The statics' labels, in `proverData`'s order. -/
def dataLabels : List Label := proverData.map (·.1)

/-- The relocated tables' labels. -/
def relroLabels : List Label := proverRelro.map (·.1)

/-- Each label's address (the module's docstring). -/
def labelAt (l : Label) : Int64 :=
  if l ∈ dataLabels then Int64.ofNat (0x2100000 + 0x400 * dataLabels.idxOf l)
  else if l ∈ tlsIndexSyms then Int64.ofNat (0x2200000 + 16 * tlsIndexSyms.idxOf l)
  else if l = inTaskDtpoffLabel then 0x60
  else if l = keysDtpoffLabel then 0x80
  else if l ∈ gotLabels then Int64.ofNat (0x4000000 + 8 * gotLabels.idxOf l)
  else if l ∈ relroLabels then 0x2000000
  else 0x1000000

/-- The witness's labels. -/
scoped instance (priority := high) labelsI : Kraken.Labels := ⟨fun l ↦ some (labelAt l)⟩

/-- A read-only table at the read-only window: its label at `0x1000000`, its bytes fitting the window. -/
abbrev RoAt (t : Label × List UInt8) : Prop :=
  addrOf t.1 = BitVec.ofNat 64 0x1000000 ∧ t.2.length ≤ 0x1000000

/-- A relocated table at the relocated window: its label at `0x2000000`, its bytes fitting the window. -/
abbrev RelAt (t : Label × List RelroItem) : Prop :=
  addrOf t.1 = BitVec.ofNat 64 0x2000000 ∧ (t.2.map RelroItem.size).sum ≤ 0x100000

theorem tls_at : ∀ l ∈ tlsIndexSyms, 0x2200000 ≤ (addrOf l).toNat ∧ (addrOf l).toNat + 16 ≤ 0x2200090 := by
  decide +kernel

theorem got_at : ∀ l ∈ runtimeSyms, 0x4000000 ≤ (gotAddr l).toNat ∧ (gotAddr l).toNat + 8 ≤ 0x4000068 := by
  decide +kernel

theorem inTask_at : addrOf inTaskDtpoffLabel = BitVec.ofNat 64 0x60 := by decide +kernel

theorem keys_at : (Kraken.label! keysDtpoffLabel).toBitVec = BitVec.ofNat 64 0x80 := by decide +kernel

end ProverAsm.Witness.EntryImg

end
