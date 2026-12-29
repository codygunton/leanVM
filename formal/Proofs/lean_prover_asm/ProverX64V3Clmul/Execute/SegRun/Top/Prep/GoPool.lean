module

public import ProverX64V3Clmul.Execute.SegRun.Top.PoolAt
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Go

/-!
# `segments::run`'s dispatch's preparation (x86-64) keeps the pool's state

`Go.pool`: the pool's state (`PoolAt`) at `Ready` is there along part (b), for the call's blocks and those handed out since.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverX64V3Clmul.Hints (GPowHdr)

public section

variable [Host] {c : Ctx} {σ σ' : RtState} {lv : List Region} {tb : Option GPowHdr} {d d' : DataMem}

/-- **The pool's state stays** (`PoolAt`): the part writes its own memory only. `lv'`: the call's blocks at `Ready`, and blocks handed out since. -/
theorem Go.pool (hL : Layout c) (h : Go c σ d σ' d') (hso : Sofar c σ lv tb d) {lv' : List Region} (hso' : Sofar c σ' lv' tb d')
    (hlv : ∀ b ∈ lv', b ∈ lv ∨ b ∉ σ.live) (hP : PoolAt c σ tb lv d) : PoolAt c σ' tb lv' d' := by
  refine hP.step hL hso (rs := [])
    { sub := fun _ hb ↦ absurd hb List.not_mem_nil
      kept := fun q hq hm ↦ h.kept q (fun ho ↦ hq (.inl ho)) hm
      own := fun q ho ↦ (h.own q ho).imp_right .inl
      same := fun q hq ↦ h.safe q ⟨⟨fun ho ↦ hq (.inl ho), ?_⟩, fun hs ↦ hq (.inr (.inr (.inl hs)))⟩ fun ht ↦
        hq (.inr (.inr (.inr (.inl ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), inTab_ma ht⟩))))
      live := fun b hb _ ↦ h.live b hb
      new := fun b hb hn q hq ↦ ((h.fresh b hb hn).2 q hq).imp_right .inl
      threads := h.threads } hso' (fun b hb q hq ↦ ?_) (fun _ hq ↦ .inl hq) (hP.inTask.of_agree fun i hi ↦ ?_)
    (.of_words fun i h1 h2 ↦ h.safe _ (hso.mem_byte hL (ProverX64V3Clmul.Hints.inRange_off0 (Nat.lt_trans h2 (show 712 < 768 by decide)))).1 fun ht ↦ ?_)
  · cases e : d.get? q with
    | none => exact absurd (.inr (.inl (by rw [e]; rfl))) hq
    | some v => rfl
  · rcases hlv b hb with hb' | hn
    · exact .inr (.inr ⟨b, hb', hq⟩)
    · exact ((h.fresh b (hso'.live_of_lv hb) hn).2 q hq).imp_right .inl
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.frame _ (.inl (by omega))
  · have ht : (c.ma + BitVec.ofNat 64 i - (c.ma + 48#64)).toNat < 648 := ht
    rw [show c.ma + BitVec.ofNat 64 i - (c.ma + 48#64) = BitVec.ofNat 64 (i - 48) by bv_omega, BitVec.toNat_ofNat] at ht
    omega

end

#guard_axioms Go.pool

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
