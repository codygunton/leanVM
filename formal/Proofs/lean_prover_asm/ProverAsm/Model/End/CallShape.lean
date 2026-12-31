module

public import ProverAsm.Model.End.ReprLaws
public import ProverAsm.Model.End.ReprBare
public import ProverAsm.Model.End.WitnessName
public import ProverX64V3Clmul.Execute.WalkMem.SitesShort
import ProverAsm.Heavy

/-!
# The layout of the program that a caller of `cpu::prove` has in memory

The theorems from `cpu::prove`'s entry read the program by a few laws only. `CallShape` is a layout with these laws; `callRepr` is the representation with it. What is free is
the content of `fn_ranges` and `src_lines`. The fields' offsets are the pinned build's: `prog` and `iv` name them, and `programAt` asks `ProgramOk` and `programBlocks`, which read
fixed offsets. The witness's layout is the pinned build's too.

`shimShape`: the program that the C entry makes, without function ranges and source lines. It is the instance, so a statement that names no layout is of that program, and there
`callRepr` is `shimRepr` by definition. A program with function ranges and source lines is `callerShape` (`ProverAsm/Model/End/CallerRepr.lean`), which a caller names.
-/

namespace ProverAsm.Model.End.Repr

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem (SitesLaw bareSites)
open ProverX64V3Clmul.Shim.DecodeOp (OpAt)

@[expose] public section

/-- The representation with the program's layout `progOf`, and `shimRepr`'s witness elements. -/
@[reducible] def reprOf (progOf : DataMem → List UInt8 → ProverAsm.Model.Shim.Program → List HeapBlock → Prop)
    (frame : ∀ {d d' : DataMem} {bs : List UInt8} {p : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}, progOf d bs p bl →
      (∀ b ∈ bl, ∀ i < b.2, d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i)) → progOf d' bs p bl) : ProgramRepr where
  progOf := progOf
  progOf_frame := frame
  witnessElem := shimRepr.witnessElem
  witnessElem_frame := shimRepr.witnessElem_frame

/-- **A layout of the `Program` at `cpu::prove`'s entry**, with all that the theorems from there read by. -/
class CallShape where
  /-- The 216 bytes `bs` hold the program, its heap the blocks `bl`. -/
  progOf : DataMem → List UInt8 → ProverAsm.Model.Shim.Program → List HeapBlock → Prop
  /-- It reads the memory in these blocks only. -/
  frame : ∀ {d d' : DataMem} {bs : List UInt8} {p : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}, progOf d bs p bl →
    (∀ b ∈ bl, ∀ i < b.2, d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i)) → progOf d' bs p bl
  /-- What `execute_once` reads. -/
  laws : ProgramLaws (reprOf progOf frame)
  /-- The instructions' `Vec`, which the build reads. -/
  prog : ∀ {d : DataMem} {bs : List UInt8} {p : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}, progOf d bs p bl →
    bsWord bs 16 8 = p.decoded.prog.length ∧ VecBody (restrict d bl) 48 8 (OpAt (restrict d bl)) (bsWord bs 0 8) (bsWord bs 8 8) p.decoded.prog
  /-- The Fiat-Shamir IV. -/
  iv : ∀ {d : DataMem} {bs : List UInt8} {p : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}, progOf d bs p bl →
    bs.drop 184 = LeanVM.Protocol.KeccakHash.digestBytes (LeanVM.Protocol.Verifier.fiatShamirIv (p.stacked.map ProverAsm.Model.Shim.kOf).toList)
  /-- What the layout says of the functions and the lines: at least that they have few bytes, so an error's text has no long name. -/
  sites : SitesLaw
  bare : ∀ {d : DataMem} {a : BitVec 64} {p : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}, (reprOf progOf frame).programAt d a p bl → sites.At d a

/-- The condition on the sites is the layout's. -/
instance callSites [L : CallShape] : SitesLaw := L.sites

/-- **The representation of the caller's program and witness.** -/
abbrev callRepr [L : CallShape] : ProgramRepr := reprOf L.progOf L.frame

/-- **The C entry's program.** -/
instance shimShape : CallShape where
  progOf := shimRepr.progOf
  frame := shimRepr.progOf_frame
  laws := shimRepr_laws
  prog h := ⟨h.2.1.1, h.2.1.2.1⟩
  iv h := h.2.2.2.2.2.2.2.2
  sites := bareSites
  bare := shimRepr_bare

end

public section

/-- There `callRepr` is `shimRepr`. -/
theorem callRepr_shim : @callRepr shimShape = shimRepr := rfl

variable [CallShape]

theorem callRepr_laws : ProgramLaws callRepr := CallShape.laws

theorem callRepr_name : NameLaw callRepr := shimRepr_name

theorem callRepr_bare {d : DataMem} {a : BitVec 64} {p : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} (h : callRepr.programAt d a p bl) : SitesLaw.At d a :=
  CallShape.bare h

end

end ProverAsm.Model.End.Repr

#guard_axioms ProverAsm.Model.End.Repr.callRepr_shim
#guard_axioms ProverAsm.Model.End.Repr.callRepr_laws
#guard_axioms ProverAsm.Model.End.Repr.callRepr_name
#guard_axioms ProverAsm.Model.End.Repr.callRepr_bare
