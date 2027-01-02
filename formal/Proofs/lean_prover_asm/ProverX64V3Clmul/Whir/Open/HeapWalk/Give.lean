module

public import ProverX64V3Clmul.Whir.Open.HeapWalk.Grow
public import ProverX64V3Clmul.Whir.Open.HeapWalk.Enter

/-!
# The walk of a function that is given a block

- `Ok.give`: a call that is given live blocks of its caller's, which it may free or grow.
- `Hp.swapped`: at its end it holds one block for them (`Swapped`). `Hp.unchanged`: it holds them still, as they were.
-/

namespace ProverX64V3Clmul.Whir.Open.HeapWalk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding setAt byteOf
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Statement.TranscriptTier (LiveSwap)

public section

variable [Kraken.Labels] {x : Fx} {gv new : List (BitVec 64 × Nat)} {d : MachineData}

/-- **A call that is given blocks.** -/
theorem Ok.give (h : Ok x) (hd : ∀ q, InRegions gv q → ¬ x.St q ∧ ¬ x.Rd q) : Ok { x with gv := gv } := by
  have key : ∀ {q}, ¬ HeapBase x.σ0 x.m0 x.gv q → ¬ InRegions gv q → ¬ HeapBase x.σ0 x.m0 gv q := fun h1 h2 h3 ↦ by
    rcases h3 with h3 | h3 | h3
    · exact h1 (.inl h3)
    · exact h1 (.inr (.inl h3))
    · exact h2 h3
  exact { stk := h.stk, room := h.room, al := h.al, fal := h.fal, st := fun q hq ↦ ⟨key (h.st q hq).1 fun hg ↦ (hd q hg).1 hq, (h.st q hq).2⟩, wr := h.wr,
          rd := fun q hq ↦ ⟨key (h.rd q hq).1 fun hg ↦ (hd q hg).2 hq, (h.rd q hq).2⟩ }

/-- **The function holds one block for those that it was given.** -/
theorem Hp.swapped {c' : BitVec 64 × Nat} (h : Hp x [c'] d) (hr : ∀ r, calleeSaved r = true → d.regs.get64 r = x.m0.regs.get64 r)
    (hs : SameOutside x.m0.dmem d.dmem (fun q ↦ x.σ0.own q ∨ scratch x.m0 x.S q ∨ x.Wr q ∨ (x.m0.dmem.get? q).isNone ∨ InRegions x.gv q)) :
    Swapped x.rt x.S x.σ0 x.Wr x.gv c' x.m0 d := by
  obtain ⟨⟨σ, hh⟩, hdf⟩ := h
  refine ⟨σ, ⟨⟨hr, fun p hp hm ↦ hh.kept p hp hm⟩, hh.rtAt.1, hh.rtAt.2.1, fun q hq ↦ hs q fun h ↦ hq ?_, fun q hq ↦ ?_, hh.rtAt.2.2, hh.thr⟩, hh.own, hh.live,
    fun q hq ↦ hh.base c' (List.mem_singleton_self _) q hq, hh.fresh c' (List.mem_singleton_self _), hdf⟩
  · rcases h with h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (.inl h)))
    · exact .inr (.inr (.inr h))
    · exact .inr (.inr (.inl (.inr h)))
  · rcases hh.own q hq with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))

/-- **The function holds the blocks that it was given**, as they were. -/
theorem Hp.unchanged (h : Hp x x.gv d) (hg : ∀ c ∈ x.gv, c ∈ x.σ0.live) (hr : ∀ r, calleeSaved r = true → d.regs.get64 r = x.m0.regs.get64 r)
    (hs : SameOutside x.m0.dmem d.dmem (fun q ↦ x.σ0.own q ∨ scratch x.m0 x.S q ∨ x.Wr q ∨ (x.m0.dmem.get? q).isNone ∨ InRegions x.gv q))
    (hsm : ∀ q, InRegions x.gv q → d.dmem.get? q = x.m0.dmem.get? q) : ∃ σ', RtPost x.rt x.S x.σ0 σ' x.Wr x.m0 d ∧ NoGift x.σ0 σ' x.m0 ∧ LiveSwap x.σ0 σ' [] [] := by
  obtain ⟨⟨σ, hh⟩, hdf⟩ := h
  have hown : ∀ q, σ.own q → x.σ0.own q ∨ (x.m0.dmem.get? q).isNone := fun q hq ↦ by
    rcases hh.own q hq with h | h | ⟨c, hc, h⟩
    · exact .inl h
    · exact .inr h
    · exact absurd hq (hh.blk hc h).2
  refine ⟨σ, ⟨⟨hr, fun p hp hm ↦ ?_⟩, hh.rtAt.1, hh.rtAt.2.1, fun q hq ↦ ?_, fun q hq ↦ (hown q hq).imp_right .inl, hh.rtAt.2.2, hh.thr⟩, hown, fun y ↦ ?_⟩
  · by_cases h : InRegions x.gv p
    · obtain ⟨c, hc, h⟩ := h; exact (hh.blk hc h).1
    · exact hh.kept p (fun hq ↦ hq.elim (fun hq ↦ hp (.inl hq)) h) hm
  · by_cases h : InRegions x.gv q
    · exact hsm q h
    · refine hs q fun h' ↦ hq ?_
      rcases h' with h' | h' | h' | h' | h'
      · exact .inl h'
      · exact .inr (.inl h')
      · exact .inr (.inr (.inl h'))
      · exact .inr (.inr (.inr h'))
      · exact absurd h' h
  · rw [hh.live y]
    have := hg y
    simp only [List.not_mem_nil, not_false_eq_true, and_true, or_false]
    tauto

/-- Fewer blocks are kept, and more may change. -/
theorem Eff.less {kp kp' new' : List (BitVec 64 × Nat)} {d' : MachineData} {W W' : BitVec 64 → Prop} (h : Eff x kp new' d d' W) (h1 : ∀ c ∈ kp', c ∈ kp) (h2 : ∀ q, W q → W' q) : Eff x kp' new' d d' W' :=
  ⟨h.saved, h.hp, fun c hc ↦ h.keep c (h1 c hc), fun q hq hn ↦ h.same q (hq.imp_right (Or.imp_right (Or.imp_right fun ⟨c, hc, h⟩ ↦ ⟨c, h1 c hc, h⟩))) fun h ↦ hn (h2 q h)⟩

end

end ProverX64V3Clmul.Whir.Open.HeapWalk
