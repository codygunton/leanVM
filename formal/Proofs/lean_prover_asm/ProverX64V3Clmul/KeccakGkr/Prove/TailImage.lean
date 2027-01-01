module

public import ProverX64V3Clmul.KeccakGkr.Prove.TailPre
public import ProverX64V3Clmul.KeccakGkr.Prove.ImageOff
import ProverAsm.Contract.Prove.ImageReturn
import ProverAsm.Heavy

/-!
# The linked file along `Witness::prove`'s run (x86-64)

`EntryImage c`: the file's read-only objects at the entry. `RunT.imageOff`: the run writes none of their bytes and hands none of them out, so they are there at each call of the tail.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime hiding Disp
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile

/-- **The file's read-only objects at `prove`'s entry**, off what the call writes. -/
@[expose] public def EntryImage [Kraken.Labels] (c : Call) : Prop :=
  ImageOff c.σ c.X c.lines (c.S + proveFrame) (reg c.m0 .rdx) [(reg c.m0 .rdi, 48)] c.h c.m0

public section

variable [Kraken.Labels] {c : Call} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σc : RtState} {d : MachineData}

/-- **At a state of the run** the file's objects are as at the entry, for a call whose stack is in `prove`'s and whose regions `rs` are the opening's, on the stack, or handed out by the run. -/
theorem RunT.imageOff (h : RunT c lines bl sp pf pv σc d) (hI : EntryImage c) {N : Nat} {rs : List Region}
    (hs : ∀ p, scratchRet d N p → scratchRet c.m0 c.n p)
    (hr : ∀ p, InRegions rs p → InRange (reg c.m0 .rdi) 48 p ∨ scratchRet c.m0 c.n p ∨ Prov c p) :
    ImageOff σc c.X lines N (reg c.m0 .rdx) rs (hT c pv) d := by
  have hq : ∀ q, InRegions (ProverAsm.Contract.Prove.EntryImage.proveImageAll.fixed) q → ¬ Prov c q ∧ ¬ Wr c q ∧ ¬ InRange (reg c.m0 .rdi) 48 q := fun q hq ↦ by
    obtain ⟨hm, ho, hst, hrg, hps, hbk, hw⟩ := hI.2 q hq
    refine ⟨?_, ?_, fun hin ↦ hrg ⟨_, List.mem_singleton_self _, hin⟩⟩
    · rintro (hp | hp | ⟨i, hi, hp⟩ | ⟨b, hb, hin⟩)
      · exact ho hp
      · exact not_unm_of_isSome hm hp
      · exact hw (.inr (.inr ⟨i, hi, hp⟩))
      · exact hbk ⟨b, by simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hb), hin⟩
    · rintro (hp | hp | hp)
      · exact hst hp
      · exact hps hp
      · exact hw hp
  have hag : ∀ q, InRegions (ProverAsm.Contract.Prove.EntryImage.proveImageAll.fixed) q → d.dmem.get? q = c.m0.dmem.get? q := fun q hf ↦
    h.get_eq (hq q hf).1 (hq q hf).2.1 (hq q hf).2.2 (hI.2 q hf).1
  refine ⟨hI.1.of_same fun r hr q hin ↦ hag q ⟨r, hr, hin⟩, fun q hf ↦ ?_⟩
  obtain ⟨hnp, hnw, hno⟩ := hq q hf
  obtain ⟨hm, ho, hst, hrg, hps, hbk, hw⟩ := hI.2 q hf
  refine ⟨by rw [hag q hf]; exact hm, fun hp ↦ hnp (h.born (.inl hp)), fun hp ↦ hst (hs q hp), fun hp ↦ ?_, hps, fun hp ↦ ?_, fun hp ↦ ?_⟩
  · rcases hr q hp with hp | hp | hp
    · exact hno hp
    · exact hst hp
    · exact hnp hp
  · rcases hT_blocks hp with hp | hp
    · exact hnp (h.pvFrom q hp)
    · exact hbk hp
  · rcases ProverX64V3Clmul.Mle.FillTab.Disp.W_since h.started hp with hp | hp | ⟨i, hi, hp⟩
    · exact hw (.inl hp)
    · exact hw (.inr (.inl hp))
    · exact hnp (h.linesFrom i hi q hp)

end

end ProverX64V3Clmul.KeccakGkr.Prove

#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.RunT.imageOff
