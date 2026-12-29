module

public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Calls
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Objs
public import ProverX64V3Clmul.Execute.SegRun.Top.PoolAtDef

/-!
# `segments::run`'s tail (x86-64) keeps the pool's state

`TRun.pool`: the tail's run writes the call's own memory and gives back the function's blocks, so the pool's state (`PoolAt`) stays.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Leave

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)

public section

variable [Host] {c : Ctx} {σ σ' : RtState} {lv lv' ds : List Region} {tb : Option GPowHdr} {me m : MachineData} {X : BitVec 64 → Prop}

/-- **The pool's state along the tail's run**, for the blocks `lv'` left. -/
theorem TRun.pool (hL : Layout c) (hso : Sofar c σ lv tb me.dmem) (hd : ∀ x ∈ ds, x ∈ lv) (D : TRun c σ X me ds σ' m)
    (hso' : Sofar c σ' lv' tb m.dmem) (hlv : ∀ x ∈ lv', x ∈ lv) (h : PoolAt c σ tb lv me.dmem) : PoolAt c σ' tb lv' m.dmem := by
  obtain ⟨hk, -, -, hsame, hown, -, hthr⟩ := D.frame
  refine h.step hL hso (rs := ds)
    { sub := hd
      kept := hk
      own := hown
      same := fun q hq ↦ hsame q fun hp ↦ ?_
      live := fun b hb hn ↦ (D.mem_live b).mpr ⟨hb, hn⟩
      new := fun b hb hn ↦ absurd ((D.mem_live b).mp hb).1 hn
      threads := hthr } hso' (fun b hb _ hq ↦ .inr (.inr ⟨b, hlv b hb, hq⟩)) (fun _ hq ↦ .inl hq)
    (D.slot hL hso hd (o := 64) (n := 8) (by decide) h.inTask)
    (.of_words fun i h1 h2 ↦ ((Quiet.mem hL hso hd (Nat.lt_trans h2 (show 712 < 768 by decide)) (.inr h1)).eq D).1)
  rcases hp with hp | (hp | hp) | ⟨b, hb, hp⟩ | hp
  · exact hq (.inl hp)
  · exact hq (.inr (.inr (.inl (scratchRet_of_scratch (c.call_scratch hp)))))
  · exact hq (.inr (.inr ((wable_or ((D.xw q hp).wable hso lv)).imp_right .inl)))
  · exact hq (.inr (.inr (.inr (.inl ⟨b, List.mem_append_right _ (hd b hb), hp⟩))))
  · exact hq (.inr (.inl hp))

end

#guard_axioms TRun.pool

end ProverX64V3Clmul.Execute.SegRun.Top.Leave
