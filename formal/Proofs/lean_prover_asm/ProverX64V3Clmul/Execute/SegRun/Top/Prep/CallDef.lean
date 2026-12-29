module

public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.GoDef
public import ProverX64V3Clmul.Execute.SegRun.Top.SiteWrDef
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.FreesDef
public import Elf.X64.Sym.LoadBytes
public import ProverX64V3Clmul.Execute.SegRun.Launch.KeepDef
public import ProverX64V3Clmul.Execute.WalkMem.E5.ReadDef
public import ProverX64V3Clmul.Execute.SegRun.Top.LinesOffDef

/-!
# Part of `Call` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Prep.Call`:
`memcpy_ret`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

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
