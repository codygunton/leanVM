module

public import Elf.X64.Sym.Basic
public import Elf.X64.Sym.Cfg.Rt
public import Elf.X64.Sym.Run
public import ProverAsm.Model.Segments.SegMachine
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.AllocA
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Go
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Call
public import ProverX64V3Clmul.Runtime.Common

/-!
# `segments::run`'s dispatch's preparation (x86-64): a leaf and a call at part (b)'s templates

Past `Prediction::own`'s call every template of part (b) has the base's regions and `memcpy`'s GOT
slot only (`pc` with no window of its own, `pc_regions`).

- `Leaf`: what a walk's leaf that writes only the frame below the pushes (`lim`) leaves: `Sofar`,
  `Go`, the frame off `lim`, memory kept mapped (`leaf_of`); a call leaf's RSP (`leaf_rsp`);
- `pc_call`: a call leaf from one such template to the next, for a callee whose return is an
  `RtPost` with its result `G` in the ranges `clim` or in outer memory `Gx`, or a stop;
- `memcpy_ret`: `memcpy`'s return as an `RtPost` that leaves the runtime as it was.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep
open ProverAsm.Statement (AtAllocFailure allocFailureEntries)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverAsm.Commit.X64 (InRange.exists)
public section
variable [Host] {c : Ctx}
/-- **`memcpy`'s return** from RSP's `S` bytes of stack: an `RtPost` that leaves the runtime at `σ`,
its destination none of the runtime's bytes or of its GOT slots'; the bytes copied, off the
callee's stack, from a mapped source; memory changed nowhere else. -/
theorem memcpy_ret {rt : Runtime} {S : Nat} {σ : RtState} {m m' : MachineData}
    (hpre : RtPre rt S σ m) (h : UpToScratch S MemcpyPost m m')
    (hsrc : Mapped m.dmem (reg m .rsi) (reg m .rdx).toNat)
    (hown : ∀ a, InRange (reg m .rdi) (reg m .rdx).toNat a → ¬ σ.own a)
    (hgot : GotApart (reg m .rdi) (reg m .rdx).toNat)
    (hscr : ∀ i < (reg m .rdx).toNat, ¬ scratch m S (reg m .rdi + BitVec.ofNat 64 i)) :
    RtPost rt S σ σ (InRange (reg m .rdi) (reg m .rdx).toNat) m m' ∧
      (∀ i < (reg m .rdx).toNat, m'.dmem.get? (reg m .rdi + BitVec.ofNat 64 i) =
        m.dmem.get? (reg m .rsi + BitVec.ofNat 64 i)) ∧
      SameOutside m.dmem m'.dmem
        (fun p ↦ InRange (reg m .rdi) (reg m .rdx).toNat p ∨ scratch m S p) := by
  obtain ⟨⟨dd, ⟨-, hb, hs, hsv⟩, hsc⟩, hk⟩ := h
  obtain ⟨-, hinv, hla, hsr, hgs, hgo⟩ := hpre
  have hso : SameOutside m.dmem m'.dmem
      (fun p ↦ InRange (reg m .rdi) (reg m .rdx).toNat p ∨ scratch m S p) := fun p hp ↦
    (hsc p fun h ↦ hp (.inr h)).trans (hs p fun h ↦ hp (.inl h))
  have hnot : ∀ p, σ.own p → m'.dmem.get? p = m.dmem.get? p := fun p hp ↦ hso p fun h ↦
    h.elim (fun h ↦ hown p h hp) fun h ↦ hsr p (scratchRet_of_scratch h) hp
  refine ⟨⟨⟨hsv.1, ProverAsm.Runtime.Kept.off hk⟩, rt.inv_frame σ _ _ hinv hnot,
      ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk, fun p hp ↦ hso p fun h ↦ hp ?_,
      fun p hp ↦ .inl hp, ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hgs hso
        fun l hl i hi h ↦ h.elim (hgot l hl i hi) fun h ↦
          hgo l hl i hi (scratchRet_of_scratch h),
      ⟨rfl, rfl⟩⟩, fun i hi ↦ ?_, hso⟩
  · exact h.elim (fun h ↦ .inr (.inr (.inl h))) fun h ↦ .inr (.inl h)
  · refine (hsc _ (hscr i hi)).trans ?_
    have h1 := hb i (by simpa only [NativeRustcX64.bytesOf, List.length_map, List.length_range] using hi)
    have h2 := hsrc i hi
    show dd.get? _ = _
    rw [h1]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h2
    rw [hv]
    rfl
end
end ProverX64V3Clmul.Execute.SegRun.Top.Prep
