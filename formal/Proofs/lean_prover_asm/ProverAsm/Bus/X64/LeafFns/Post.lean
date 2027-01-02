module

public import ProverAsm.Bus.X64.LayoutOf.Fn.Step
import ProverAsm.Contract.Prove.ImageTransform

/-!
# From what a function did to its contract's return

A call of a function `z` that returned did `Eff`. Its contract says it in other words: `Eff.relPost`, `Eff.perm`, `Eff.blocksLive`, `Eff.moved`, `Eff.notOwned`.
-/

namespace ProverAsm.Bus.X64.LeafFns

open NativeRustcX64
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.EntryImage (inRange_base)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Eff)

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ2 : RtState} {W W' : BitVec 64 → Prop} {gone came : List Blk} {m m' : MachineData}

theorem Eff.relPost (E : Eff rt S σ σ2 W gone came m m') (hW : ∀ p, W p ∨ InRegions gone p → W' p) : RtPostRel rt S σ σ2 W' (InRegions gone) m m' := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := E.frame
  refine ⟨⟨E.saved, f1⟩, f2, f3, f4.mono fun p h ↦ ?_, fun p h ↦ (f5 p h).imp_right fun h ↦ h.imp_right fun h ↦ hW p (.inr h), f6, f7⟩
  rcases h with h | (h | h) | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl (hW p (.inl h))))
  · exact .inr (.inr (.inl (hW p (.inr h))))
  · exact .inr (.inr (.inr h))

omit [Kraken.Labels] in
theorem perm_erase : ∀ {gone live rest : List Blk}, live.Perm (gone ++ rest) → rest.Perm (gone.foldl List.erase live)
  | [], _, _, h => h.symm
  | b :: gone, live, rest, h => by
    refine perm_erase (gone := gone) ?_
    have := h.erase b
    rwa [List.cons_append, List.erase_cons_head] at this

theorem Eff.perm (E : Eff rt S σ σ2 W gone came m m') : σ2.live.Perm (came ++ gone.foldl List.erase σ.live) := by
  obtain ⟨r, h1, h2⟩ := E.live
  exact h2.trans ((perm_erase h1).append_left came)

theorem Eff.mem (E : Eff rt S σ σ2 W gone came m m') {b : Blk} (hb : b ∈ came) : b ∈ σ2.live := by
  obtain ⟨r, -, h2⟩ := E.live
  exact h2.mem_iff.mpr (List.mem_append_left _ hb)

theorem Eff.blocksLive (E : Eff rt S σ σ2 W gone came m m') : Statement.TranscriptTier.BlocksLive σ2 m'.dmem came := fun b hb ↦
  ⟨Eff.mem E hb, (E.frame.2.2.1.2.2 b (Eff.mem E hb)).1, (E.frame.2.2.1.2.2 b (Eff.mem E hb)).2.1⟩

theorem Eff.moved {z : Pm} (C : z.Ok) (E : Eff z.rt z.S z.σ0 σ2 W z.gv came z.m0 m') : Statement.TranscriptTier.Moved z.S z.σ0 σ2 z.m0 m' z.gv came :=
  .inr fun b hb ↦ ⟨(Eff.blocksLive E b hb).2.1, (Eff.blocksLive E b hb).2.2, fun i hi ↦ by
    have h := E.new b hb _ (inRange_base hi)
    exact ⟨h, E.frame.2.2.1.1 b (Eff.mem E hb) i hi, fun hs ↦ (C.stack_byte hs).2.1 h⟩⟩

theorem Eff.notOwned {z : Pm} (E : Eff z.rt z.S z.σ0 σ2 W z.gv came z.m0 m') {rs : List Blk} (h : ∀ p, InRegions rs p → ¬ z.Src p) :
    Statement.TranscriptTier.NotOwned σ2 rs := fun p hp ho ↦ h p hp (E.frame.2.2.2.2.1 p ho)

end

#guard_axioms Eff.relPost
#guard_axioms Eff.perm
#guard_axioms Eff.moved

end ProverAsm.Bus.X64.LeafFns
