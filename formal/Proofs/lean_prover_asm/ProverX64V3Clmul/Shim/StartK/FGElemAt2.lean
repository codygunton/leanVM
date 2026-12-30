module

public import ProverX64V3Clmul.Shim.StartK.FGElemAt1

/-!
# `start`'s phase G: a witness element's name

- `strIn_of`: the name's `String` at `e` in memory that agrees on its 48 bytes and its buffer.
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.End.Repr ProverAsm.Model.Shim ProverAsm.Model.Execute
open ProverX64V3Clmul.Shim (RtNow TodoOk)
open ProverAsm.Statement.TranscriptTier (Disjoint stackRegion NotOwned InRegions)
open ProverX64V3Clmul.Shim.DecodeOp (u64At)
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)
open LeanVM.Parameters (E)

@[expose] public section

/-- **A name's `String` at `e`** in memory `D` that agrees with `d` on its 48 bytes and its buffer. -/
theorem strIn_of {d D : DataMem} {e : BitVec 64} {name : String} (h48 : AgreeAt d D e 48)
    (hm : Mapped d e 48) (hN : NameStr d (fieldOf d e 0) (fieldOf d e 1) (fieldOf d e 2) name)
    (hbuf : AgreeAt d D (BitVec.ofNat 64 (fieldOf d e 1)) name.toUTF8.size) :
    StrIn D e 0 name := by
  obtain ⟨hc, hl, h63, hp0, hby⟩ := hN
  have e0 : e + BitVec.ofNat 64 0 = e := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hmD := h48.mapped hm
  unfold StrIn
  refine vecIn_of (by rw [e0]; exact fun i hi ↦ hmD i (by omega)) ?_ ?_
  · rw [e0, h48.field (k := 2) (by omega), hl]
    simp [ByteArray.length_toList]
  · rw [e0, h48.field (k := 0) (by omega), h48.field (k := 1) (by omega)]
    refine ⟨by rw [hc]; simp [ByteArray.length_toList], by rw [hc]; exact h63, hp0, Nat.mod_one _,
      fun j hj ↦ ?_⟩
    have hj' : j < name.toUTF8.size := by simpa [ByteArray.length_toList] using hj
    have ha : elemAddr (fieldOf d e 1) 1 j =
        BitVec.ofNat 64 (fieldOf d e 1) + BitVec.ofNat 64 j := by
      unfold elemAddr; rw [Nat.one_mul]
    rw [ha]
    have hg : D.get? (BitVec.ofNat 64 (fieldOf d e 1) + BitVec.ofNat 64 j) =
        some name.toUTF8.toList[j] := (hbuf j hj').trans (hby j hj)
    refine ⟨fun i hi ↦ ?_, hg⟩
    have hi0 : i = 0 := by omega
    subst hi0
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hg]
    rfl

end

end ProverX64V3Clmul.Shim.StartK
