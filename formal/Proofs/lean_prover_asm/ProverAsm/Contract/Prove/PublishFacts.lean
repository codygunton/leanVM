module

public import ProverAsm.Contract.Prove.PublishAdmit
public import ProverAsm.Contract.Prove.Handoff.FromEntry
public import ProverAsm.Contract.Prove.LateImage
public import ProverAsm.Contract.Prove.TranscriptInit
import ProverAsm.Commit.X64.Ood.Entry.FromDrop
import ProverAsm.Heavy

/-!
# The caller's bytes that the transcript and the build read after the run

- `seed_bytes`: the program's IV and the public input, as `cpu::prove`'s entry has them; `seed_bytes_on` for each layout of the program;
- `powers_kept`: a `TABLES` that was built at the entry has the same bytes and live buffers where the shared memory's state holds.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel GPowTablesAt)
open ProverAsm.Model.End (HeapBlock fieldOf)
open ProverAsm.Model.End.Repr (CallShape callRepr shimRepr)
open ProverX64V3Clmul.Shim (StartProgram)

public section

section
variable [Kraken.Labels] {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}

omit [Kraken.Labels] in
/-- **The IV and the public input in a memory `d'`** that has the caller's bytes of the memory `d`, for the program in the layout `callRepr`. -/
theorem seed_bytes_on [CallShape] {d d' : DataMem} {pa pi : BitVec 64} (hv : ValidInput x) (hs : StartProgram x program) (hp : callRepr.programAt d pa program bl) (hm : Mapped d pi 48)
    (hi : ∀ j < 6, fieldOf d pi j = (ProverAsm.Statement.publicInputWords x.input).getD j 0) (h : ∀ q, InRange pa 216 q ∨ InRange pi 48 q → d'.get? q = d.get? q) :
    BytesAt d' (Statement.Commit.off pa 184) (LeanVM.Protocol.KeccakHash.digestBytes (LeanVM.Protocol.Verifier.fiatShamirIv (LeanVM.bytecodeWords x.prog))) ∧
      BytesAt d' pi (ProverAsm.Contract.Transcript.piBytes (LeanVM.publicInputDigest x.input)) := by
  have h1 := iv_bytes hp
  rw [hs.stacked hv, List.toList_toArray] at h1
  have h2 := pi_bytes hm hi
  refine ⟨fun i hi' ↦ ?_, fun i hi' ↦ ?_⟩
  · rw [ProverAsm.Commit.X64.Finish.length_digestBytes] at hi'
    rw [← h1 i (by rw [ProverAsm.Commit.X64.Finish.length_digestBytes]; exact hi')]
    refine h _ (.inl ?_)
    rw [Statement.Commit.off, ProverAsm.Runtime.add_ofNat_add]
    exact inRange_offset (by omega)
  · rw [ProverAsm.Commit.X64.Ood.Entry.piBytes_len] at hi'
    rw [← h2 i (by rw [ProverAsm.Commit.X64.Ood.Entry.piBytes_len]; exact hi')]
    exact h _ (.inr (inRange_offset hi'))

omit [Kraken.Labels] in
/-- **`seed_bytes_on` for the C entry's program** (`shimRepr`). -/
theorem seed_bytes {d d' : DataMem} {pa pi : BitVec 64} (hv : ValidInput x) (hs : StartProgram x program) (hp : shimRepr.programAt d pa program bl) (hm : Mapped d pi 48)
    (hi : ∀ j < 6, fieldOf d pi j = (ProverAsm.Statement.publicInputWords x.input).getD j 0) (h : ∀ q, InRange pa 216 q ∨ InRange pi 48 q → d'.get? q = d.get? q) :
    BytesAt d' (Statement.Commit.off pa 184) (LeanVM.Protocol.KeccakHash.digestBytes (LeanVM.Protocol.Verifier.fiatShamirIv (LeanVM.bytecodeWords x.prog))) ∧
      BytesAt d' pi (ProverAsm.Contract.Transcript.piBytes (LeanVM.publicInputDigest x.input)) :=
  seed_bytes_on hv hs hp hm hi h

/-- **The tables stay**, from the memory `w` where they are built. -/
theorem powers_kept {tb cell : BitVec 64} {off : Nat} {σs σ : RtState} {ms : MachineData} {w d : DataMem} {H : BitVec 64 → Prop}
    (h : ((readyVocab tb cell off σs ms).tabled w).Sh.At σ d H) (h0 : ProverAsm.Runtime.WordAt w (addrOf gPowTablesLabel + 48#64) 4 0) :
    (GPowTablesAt σ d ∧ ProverAsm.Runtime.WordAt d (addrOf gPowTablesLabel + 48#64) 4 0) ∧ gPowBlocks d = gPowBlocks w ∧
      (∀ i < 56, d.get? (Statement.Commit.off (addrOf gPowTablesLabel) i) = w.get? (Statement.Commit.off (addrOf gPowTablesLabel) i)) ∧
      ∀ b ∈ gPowBlocks w, ∀ i < b.2, d.get? (Statement.Commit.off b.1 i) = w.get? (Statement.Commit.off b.1 i) := by
  obtain ⟨h1, -⟩ := h.2.1 h0.2
  have hs : ∀ i < 56, d.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) = w.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := fun i hi ↦
    (h1 _ (.inl (inRange_offset hi))).2
  refine ⟨⟨(ready_facts h.1).1, h0.of_agree fun i hi ↦ ?_⟩, gPowBlocks_same hs, hs, fun b hb i hi ↦ (h1 _ (.inr ⟨b, hb, inRange_offset hi⟩)).2⟩
  have := hs (48 + i) (by omega)
  rwa [← ProverAsm.Runtime.add_ofNat_add] at this

end

end

#guard_axioms seed_bytes_on
#guard_axioms seed_bytes
#guard_axioms powers_kept

end ProverAsm.Contract.Prove.EntryImage
