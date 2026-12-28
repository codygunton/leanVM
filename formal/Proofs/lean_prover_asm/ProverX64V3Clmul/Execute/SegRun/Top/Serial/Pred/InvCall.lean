module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Kit
public import ProverX64V3Clmul.Field.Inv.Contract
public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.KeccakGkr.Frame

/-!
# `segments::run`'s serial part (x86-64): `F64::inv`'s call in `predict`

`inv_pre`: its precondition from `PCore` (its two constants are `cpu::hints`'); `inv_after`: its postcondition as a call
that leaves the runtime, every block and every safe byte as they were.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre)

public section

variable [Host] {c : Ctx} {w : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
  {bl own : List Region} {tb : Option GPowHdr} {σ : RtState} {m m' : MachineData}

omit [Host] in
theorem invStack_le : Field.Inv.invStack ≤ walkFrame := by decide

/-- **`F64::inv`'s precondition.** -/
theorem inv_pre (h : PCore c w es bl own tb σ m.dmem) (hpre : EntryPre c) (hL : Layout c)
    (hrsp : rspOf m = c.R - 8#64) : Field.Inv.InvPre m := by
  have hst := (h.sofar.rtPre_callee hrsp).1
  have hle := invStack_le
  have hst' : NativeRustcX64.StackOk m Field.Inv.invStack := ProverX64V3Clmul.Runtime.StackOk.mono hst (Nat.le_trans hle (Nat.le_add_left _ _))
  have hn := hst'.1
  obtain ⟨-, hR8, -, h1, h2⟩ := h.sofar.toNats
  have hF := segRunFrame_eq
  have HC : Hints.HintsConsts σ m Field.Inv.invStack :=
    (h.pre hpre hL).consts.1.of_agree (fun _ _ ↦ rfl) (show c.S + segRunFrame ≤ (rspOf c.m0).toNat from h1) hn
      (show (rspOf c.m0).toNat - (c.S + segRunFrame) ≤ _ by rw [hrsp, hR8]; omega)
      (show _ ≤ (rspOf c.m0).toNat by rw [hrsp, hR8]; omega)
  obtain ⟨hl, hfr, hfa⟩ := HC
  obtain ⟨hb, hal, hca⟩ := hl Field.Inv.spillLabel (by simp [Hints.lookupLabels])
  exact ⟨hst', by rw [hrsp, c.R_sub8]; exact toNat_sub2448_mod16 hL.align, hfr.1, hfa.1, hfa.2.1.symm, hb, hal, hca.1,
    hca.2.1.symm⟩

/-- **After `F64::inv`**: the runtime's state, the blocks and the safe bytes as they were. -/
theorem inv_after (h : PCore c w es bl own tb σ m.dmem) (hpre : EntryPre c) (hL : Layout c)
    (hrsp : rspOf m = c.R - 8#64) (hq : Field.Inv.InvPost m m') :
    RtPostRel c.rt (c.S + walkFrame) σ σ (fun _ ↦ False) (InRegions []) m m' ∧
      PCore c w es bl own tb σ m'.dmem ∧ Same c σ σ [] m.dmem m'.dmem := by
  obtain ⟨-, hs, hsv, -⟩ := hq
  have hrt := h.sofar.rtPre_callee hrsp
  have hst := hrt.1
  have hle := invStack_le
  have hW : ∀ p, InRange (stackBelow m Field.Inv.invStack) Field.Inv.invStack p → scratch m (c.S + walkFrame) p := by
    exact fun p hp ↦ stk_sub (Nat.le_trans hle (Nat.le_add_left _ _)) hst.1 hp
  obtain ⟨-, hinv, hla, hsr, hgs, hgo⟩ := hrt
  have hnot : ∀ p, σ.own p → m'.dmem.get? p = m.dmem.get? p := fun p hp ↦ hs p fun hc ↦
    hsr p (scratchRet_of_scratch (hW p hc)) hp
  have hrel : RtPostRel c.rt (c.S + walkFrame) σ σ (fun _ ↦ False) (InRegions []) m m' :=
    ⟨⟨hsv.1, fun p _ h ↦ hsv.2 p h⟩, c.rt.inv_frame σ _ _ hinv hnot,
      ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hsv.2, fun p hp ↦ hs p fun hc ↦ hp (.inr (.inl (hW p hc))),
      fun p hp ↦ .inl hp, ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hgs hs
        fun l hl i hi hc ↦ hgo l hl i hi (scratchRet_of_scratch (hW _ hc)), rfl, rfl⟩
  have hhole : HoleKept m m' := fun p _ hn ↦ by
    rw [hs p fun hc ↦ isSome_isNone (KeccakGkr.stackOk_mapped hst (scratchRet_of_scratch (hW p hc))) hn]
    exact hn
  exact ⟨hrel, PCore.swap (L1 := []) (bs := []) (nb := []) (L2 := own) h hpre hL hrsp (fun _ hp ↦ hp.elim) hrel
    (fun p hp ↦ .inl hp) hhole ⟨fun _ hb ↦ absurd hb List.not_mem_nil, List.Pairwise.nil⟩
    (fun b hb ↦ absurd hb List.not_mem_nil) fun b ↦ by simp⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred
