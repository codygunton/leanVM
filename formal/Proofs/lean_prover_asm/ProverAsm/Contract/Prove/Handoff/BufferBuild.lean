module

public import ProverAsm.Contract.Prove.Handoff.Retained
public import ProverAsm.Contract.Prove.Handoff.Window118
public import ProverAsm.Contract.Prove.KeptCommit
public import ProverAsm.Contract.Prove.PublishShared
import ProverAsm.Heavy

/-!
# A byte of the caller's from the call of `cpu::prove` to the end of the build (x86-64)

**`untouched_build`**: a byte that is mapped at the call, none of the runtime's, not in the call's stack or objects and not in the memory that the calls share, is at 2656 as at the call, and no stage from there on writes it (`Untouched`).
It may be in a live block of the caller's: then the block has no byte of the shared memory, and it stays live.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.LayoutDrop
open NativeRustcX64.Sym (inRange_iff)

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
private theorem frame_arith {R S : Nat} (h1 : S ≤ R) (h2 : R + 2888 ≤ 2 ^ 64) : R - 8 + (2888 + 8) ≤ 2 ^ 64 ∧ R - S + (S + 2888) ≤ 2 ^ 64 := by omega

/-- A byte of the callees' stack or of the frame with its return slot is in the frame's region. -/
private theorem codeByte_region {σ : RtState} {S : Nat} {m : MachineData} (hF : OwnFrame σ 2888 m) (h1 : S ≤ (rspOf m).toNat) (hS : 8 ≤ S) {q : BitVec 64} (h : CodeByte S m q) :
    InRange (frameRegion S m).1 (frameRegion S m).2 q := by
  rcases h with h | h
  · exact inRange_le h (show S + 8 ≤ S + 2888 by omega)
  · have h2 := hF.top
    have e := Fragment.sub_toNat (x := rspOf m) (n := S) h1
    have e' := Fragment.sub_toNat (x := rspOf m) (n := 8) (by omega)
    unfold NoWrap at h2
    have k' : (rspOf m - BitVec.ofNat 64 8).toNat + (2888 + 8) ≤ 2 ^ 64 := by rw [e']; exact (frame_arith h1 h2).1
    have k : (rspOf m - BitVec.ofNat 64 S).toNat + (S + 2888) ≤ 2 ^ 64 := by rw [e]; exact (frame_arith h1 h2).2
    have h := (inRange_iff k').1 h
    refine (inRange_iff k).2 ?_
    rw [e'] at h
    rw [e]
    clear e e' k k'
    generalize (rspOf m).toNat = R at *
    omega

/-- **From the call of `cpu::prove` to the end of the build.** `m0` is the state at the call, with the runtime at `σ0`, the shared memory `H0` and the call's own bytes `C`; `m` is the state at 118 and `m'` at 2656. -/
public theorem untouched_build {C H0 M : BitVec 64 → Prop} {σ0 σ σ' : RtState} {m0 m m' : MachineData} {tb pool wp : BitVec 64} {tlsOff S T : Nat} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {a : BuildArgs}
    {sc : Scratches} {bs : List (BitVec 64 × Nat)} {q : BitVec 64}
    (hr : ReadyFrom (fun p ↦ C p ∨ HeldMem σ0 H0 p) σ0 m0 σ tb tlsOff M m) (hb : BuildFrom (fun p ↦ C p ∨ HeldMem σ0 H0 p) σ0 m0 S σ tb M t a m) (hbl : BlocksFrom (OwnBlocks σ0 H0) m0 σ M a m)
    (hmap : (m0.dmem.get? q).isSome) (hown : ¬ σ0.own q) (hC : ¬ C q) (hH : ¬ H0 q) (hlive : ∀ c ∈ σ0.live, InRange c.1 c.2 q → ¬ Meets H0 c) (hst : ∀ p, StatByte tb p → H0 p)
    (hF : OwnFrame σ 2888 m) (hsl : StackOffLive σ (rspOf m - BitVec.ofNat 64 S) (S + 8)) (hS : 8 ≤ S) (hrsp : S ≤ (rspOf m).toNat)
    (hR : RetainedAt σ M m σ' tb tlsOff T pool wp sc m') (hK : StaysAt S σ M tb (buildFreed a m) m σ' T pool wp sc m') (he : rspOf m' = rspOf m)
    (hbs : ∀ b ∈ bs, b ∈ buildFreed a m ∧ b ∈ σ'.live) :
    m'.dmem.get? q = m0.dmem.get? q ∧ Untouched S σ' T pool wp sc bs m' q := by
  have hla := hb.live
  have hla' := hR.ready.live
  -- what is left to show for both cases
  have key : m'.dmem.get? q = m0.dmem.get? q → ¬ σ'.own q → ¬ WarmMem σ' T pool wp sc (tb + addrOf workerIdDtpoffLabel) m'.dmem q → ¬ CodeByte S m q → ¬ InRegions bs q →
      m'.dmem.get? q = m0.dmem.get? q ∧ Untouched S σ' T pool wp sc bs m' q := fun h1 h2 h3 h4 h5 ↦
    ⟨h1, h1 ▸ hmap, h2, ⟨fun hx ↦ h3 (.inl (.inl hx)), fun ⟨hT, hx⟩ ↦ (lateMem_iff.mp hx).elim (fun hx ↦ h3 (.inl (.inr (.inr (.inr ⟨hT, hx⟩))))) fun hx ↦ hH (hst q (.inr (.inl hx))),
      fun hx ↦ h3 (.inl (.inr (.inl hx)))⟩, by rw [codeByte_rsp he]; exact h4, h5⟩
  by_cases hc : ∃ c ∈ σ0.live, InRange c.1 c.2 q
  · obtain ⟨c, hc, hin⟩ := hc
    obtain ⟨c1, c2, c3⟩ := hbl c ⟨hc, hlive c hc hin⟩
    obtain ⟨c4, c5⟩ := hK.block c c1 c2 fun p hp ↦ (c3 p hp).1
    obtain ⟨i, hi, ei⟩ := range_offset hin
    refine key ((c5 q hin).trans (c3 q hin).2) (fun hx ↦ hla'.1 c c4 i hi (by rw [← ei]; exact hx)) (fun hx ↦ ?_) (fun hx ↦ ?_) fun ⟨b, hb', hx⟩ ↦ ?_
    · rcases hK.warm q hx with hx | hx | hx | ⟨b, hb', hb'', hx⟩
      · exact (c3 q hin).1 hx
      · exact hla.1 c c1 i hi (by rw [← ei]; exact hx)
      · have := (hla.2.2 c c1).1 i hi
        rw [← ei] at this
        exact isNone_not_some hx this
      · exact c2 (live_eq hla hb'' c1 hx hin ▸ hb')
    · rcases hx with hx | hx
      · exact Fragment.not_apart (hla.2.2 c c1).2.1 (by have h2 := hF.top; unfold NoWrap at h2 ⊢; rw [Fragment.sub_toNat hrsp]; omega) hin hx (hsl c c1)
      · exact Fragment.not_apart (hla.2.2 c c1).2.1 (by have h2 := hF.top; unfold NoWrap at h2 ⊢; rw [Fragment.sub_toNat (n := 8) (by omega)]; omega) hin hx (hF.live c c1)
    · exact c2 (live_eq hla' (hbs b hb').2 c4 hx hin ▸ (hbs b hb').1)
  · have hno : ¬ HeapByte (fun p ↦ C p ∨ HeldMem σ0 H0 p) σ0 m0 q := by
      rintro (hx | hx | hx | hx | hx | ⟨c, h1, -, h2⟩)
      · exact hown hx
      · exact isNone_not_some hx hmap
      · exact hc hx
      · exact hC hx
      · exact hH hx
      · exact hc ⟨c, h1, h2⟩
    have hsrc : ¬ SrcByte σ m q := fun hx ↦ hno (hr.heap q hx)
    have hM : ¬ M q := fun hx ↦ hno (hr.src q hx)
    have e1 := hb.same q hno
    have hcode : ¬ InRange (frameRegion S m).1 (frameRegion S m).2 q := fun hx ↦ hno (hb.code q hx)
    have hsrc' : ¬ SrcByte σ' m' q := fun hx ↦ hsrc (hR.back q hx)
    refine key ((hK.byte q (e1 ▸ hmap) ⟨fun hx ↦ hsrc (.inl hx), fun b hb' hx ↦ hsrc (.inr (.inr ⟨b, hb', hx⟩))⟩ hM (fun hx ↦ hH (hst q hx)) hcode).trans e1) (fun hx ↦ hsrc' (.inl hx)) (fun hx ↦ ?_)
      (fun hx ↦ hcode (codeByte_region hF hrsp hS hx)) fun ⟨b, hb', hx⟩ ↦ hsrc' (.inr (.inr ⟨b, (hbs b hb').2, hx⟩))
    rcases hK.warm q hx with hx | hx | hx | ⟨b, -, hb', hx⟩
    · exact hM hx
    · exact hsrc (.inl hx)
    · exact hsrc (.inr (.inl hx))
    · exact hsrc (.inr (.inr ⟨b, hb', hx⟩))

end

#guard_axioms untouched_build

end ProverAsm.Contract.Prove.EntryImage
