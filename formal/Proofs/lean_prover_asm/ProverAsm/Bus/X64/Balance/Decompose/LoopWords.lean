module

public import ProverAsm.Bus.X64.Balance.Forms.Join
public import ProverAsm.Bus.X64.Balance.Decompose.Enter
public import ProverAsm.Transcript.X64Tier.ObserveSite.Calls
import ProverAsm.Bus.X64.LayoutTables.Kit
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The words of the sides' loop in memory

- `headWs s`: the words of the loop's head at side `s`, beside those that each cut keeps.
- `cutG_word`: a ghost read off the memory is the word that the function's cut names.
- `E_words`, `value_words`: a scalar of three words.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Bus.X64.Balance.Decompose (wordsBytes)
open ProverAsm.Transcript.X64Tier.ObserveSite (limbX limbX_byte)
open LeanVM.Parameters

@[expose] public section

/-- The words of the loop's head at side `s`. -/
def headWs (s : Nat) : List Write := loopW ++ [slotW 224 (.lit (64 * s)), slotW 1088 (.lit s)]

end

public section

theorem headWs_framed : ∀ s < 3, framed (headWs s) = true := by decide +kernel

theorem cD_words (s : Nat) : (cD s).words = baseW ++ headWs s := List.append_assoc _ _ _

/-- **A scalar's bytes are those of its three words.** -/
theorem E_words (x : E) : x.toBytes = wordsBytes [limbX x 0, limbX x 1, limbX x 2] := by
  simp only [wordsBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, E.toBytes, K.toBytes, limbX]
  have e : ∀ u : UInt64, u.toBitVec.toNat.toUInt64 = u := fun u ↦ UInt64.ofNat_toNat
  rw [e, e, e, List.append_assoc]
  rfl

theorem value_word {d : DataMem} {p : BitVec 64} {x : E} (h : BytesAt d p x.toBytes) {t : Nat} (ht : t < 3) : word d (off p (8 * t)) = limbX x t := by
  refine ProverAsm.Commit.X64.word_of_bytes fun i hi ↦ ?_
  have hl : 8 * t + i < x.toBytes.length := by rw [ProverAsm.Bus.X64.LayoutTables.E_toBytes_length]; omega
  have h1 := h (8 * t + i) hl
  have h2 := limbX_byte x t ht i hi
  rw [List.getElem?_eq_getElem hl] at h2
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, h1, h2]

section
variable [Kraken.Labels] {c : Call} {d : MachineData} {W : List Write}

omit [Kraken.Labels] in
theorem bf_slot (m0 : MachineData) (o : Nat) : rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 (o + 8) = bf m0 o := by
  rw [bf, Nat.add_comm o 8, BitVec.ofNat_add]
  show rspOf m0 - 2464#64 + (8#64 + _) = rspOf m0 - 2456#64 + _
  generalize BitVec.ofNat 64 o = y
  bv_omega

/-- **A ghost read off the memory.** -/
theorem cutG_at (hW : framed W = true) {o j : Nat} (hw : slotW o (.var j) ∈ W) : cutG W (here c.m0 d) j = word d.dmem (bf c.m0 o) := by
  have h := List.all_eq_true.mp hW _ hw
  simp only [slotW, Bool.and_eq_true, beq_iff_eq] at h
  unfold cutG
  rw [h.2.2]
  show word d.dmem (rspOf c.m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 (o + 8)) = _
  rw [bf_slot]

/-- **A ghost of a word that the cut names.** -/
theorem cutG_word (hW : framed W = true) {o j v : Nat} (hw : slotW o (.var j) ∈ W) (h : FW c d o v) (hv : v < 2 ^ 64) : (cutG W (here c.m0 d) j).toNat = v := by
  rw [cutG_at hW hw, ProverAsm.Bus.X64.word_of_usizeAt (ProverAsm.Bus.X64.usizeAt_of_wordAt h hv), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]

theorem cutG_ptr (hW : framed W = true) {o j : Nat} {x : BitVec 64} (hw : slotW o (.var j) ∈ W) (h : FW c d o x.toNat) : cutG W (here c.m0 d) j = x := BitVec.eq_of_toNat_eq (cutG_word hW hw h x.isLt)

end

end

end ProverAsm.Bus.X64.Balance.CutState
