module

public import ProverAsm.Commit.X64.Ood.Append
public import ProverAsm.Commit.X64.Ood.Entry.Commit
public import ProverAsm.Commit.X64.Ood.Entry.OpenKeeps
public import ProverAsm.Commit.X64.Ood.Entry.Pre
public import ProverAsm.Runtime.X64.Budget
import ProverAsm.Heavy

/-!
# The commitment's `ProverData` at `ood_sample`'s stop

`OodStop`: what the code after 3748 has, from the state at 3267: `ood_sample`'s postcondition with what it does not say
(`OodMore`), and the commitment's `ProverData` at `2192(%rsp)`, where the opening reads it, with its blocks live, off
the workers' scratch lines, pairwise apart, and none of the proof's block or of the claim's (`DataAt`). The hole is left
alone. `OpenKeeps` starts at 3748: it is the frame for the stages from there to the opening.

`ood_stop` gives it from the state at 3677. `ood_sample` writes its stack, the frame, the proof's block and what a
dispatch may write. A block that the commitment made holds only memory that the runtime could change at 3267, so it is
off the stack, the frame and the pool's memory; and it is a live block, no scratch line and not the proof's.
-/

namespace ProverAsm.Commit.X64.Ood.Entry

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Ood
open ProverAsm.Commit.X64.Keep (Made OffLines DataAt BlocksApart dataBlocks live_not_own live_mapped)
open ProverAsm.Statement.Whir (DataBufs ProverDataAt)
open ProverAsm.Statement.TranscriptTier (VecHdr rootObserved)
open LeanVM.Protocol (Digest256)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- The commitment's root, as `CommitPost` states it from the start `m0`. -/
def commitRoot (m0 : MachineData) (msg : List K) : Digest256 :=
  treeRoot (proveCommitLoc.logN m0 - 6 + proveCommitLoc.rate m0)
    (committedWord (proveCommitLoc.logN m0) (proveCommitLoc.rate m0) msg)

/-- **The blocks that `ood_sample` leaves**, by the words of their `Vec`s: the proof's, and the claim's point's. -/
def endBlocks (m0 : MachineData) (d : DataMem) : List (BitVec 64 × Nat) :=
  [proofBlockOf m0 d, claimBlockOf m0 d]

/-- **The commitment's blocks that the opening takes**: the `ProverData`'s at `2192(%rsp)`, whose buffers are `b`, and
the claim's point's. -/
def openBlocks (b : DataBufs) (m0 : MachineData) (d : DataMem) : List (BitVec 64 × Nat) :=
  dataBlocks b d (frameAt m0 2192) ++ [claimBlockOf m0 d]

/-- The header of the proof's `Vec` in the `ProverState` at `960(%rsp)`, from its words. -/
def proofHdr (m : MachineData) : VecHdr where
  cap := BitVec.ofNat 64 (wordOf m.dmem (frameAt m 960 + BitVec.ofNat 64 240) 8)
  ptr := BitVec.ofNat 64 (wordOf m.dmem (frameAt m 960 + BitVec.ofNat 64 240 + 8#64) 8)

/-- `After`'s clauses on all memory, as a conjunction: the way from `m0` to `m'` as one call that dispatches and frees
the blocks of `pv`, and where the proof's block `b` comes from. Unlike `After`, it does not see the runtime's budget. -/
def WayTo [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (pv : VecHdr) (m0 : MachineData) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (b : BitVec 64 × Nat)
    (m' : MachineData) : Prop :=
  DispatchRt rt σ0 σ' pool wp cell T sc (pv.block 1) lines m0 m' ∧
    KeptOff (CallRel σ0 T sc (pv.block 1) m0.dmem) m0.dmem m'.dmem ∧
    SameOutside m0.dmem m'.dmem (fun q => DispatchMem S σ0 pool wp T sc m0 q ∨ InRegions (pv.block 1) q ∨
      Fragment.InFrag m0 2888 q) ∧
    b ∈ σ'.live ∧ ∀ q, InRange b.1 b.2 q → CallRel σ0 T sc (pv.block 1) m0.dmem q

/-- **At 3748**, from the state `m0` at 3267: `ood_sample` ran from a state `m` with `OodPre` to `d` with `OodPostAt`
and `OodMore`, the runtime there at `σe` and the scratches with `lines'`; the `ProverData` of the commitment is at
`2192(%rsp)`; the hole is left alone from `m0` to `d`; and `OpenKeeps` starts at `d` with the blocks that the opening
takes, which are pairwise apart. The proof's block is the only one that a later stage may free. `WayTo` is what the way
from `m0` to `m` left, the proof's block at `m0` freed (`proofHdr_eq`). -/
def OodStop [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (msg : List K) (sponge : Sponge) (proof : List UInt8) (m0 d : MachineData) : Prop :=
  ∃ σ' lines buf cap m, OodPre rt S σ' T pool wp cell { sc with lines := lines } proveOodLoc
      (rootObserved sponge (commitRoot m0 msg)) (proof ++ digestBytes (commitRoot m0 msg)) buf cap msg m ∧
    (rspOf m = rspOf m0 ∧ WayTo rt S σ0 T pool wp cell sc (proofHdr m0) m0 σ' lines (buf, cap) m) ∧
    (frameWord m 120 = proveCommitLoc.logN m0 ∧ frameWord m 136 = proveCommitLoc.rate m0) ∧ ∃ σe lines',
      OodPostAt rt S σ' σe T pool wp cell { sc with lines := lines } proveOodLoc
        (rootObserved sponge (commitRoot m0 msg)) (proof ++ digestBytes (commitRoot m0 msg)) buf cap msg m d ∧
      OodMore σe (rootObserved sponge (commitRoot m0 msg)) (proof ++ digestBytes (commitRoot m0 msg)) msg m d ∧
      DispatchRt rt σ' σe pool wp cell T { sc with lines := lines } [(buf, cap)] lines' m d ∧
      DataAt σ0 σe T sc lines' m0 msg (endBlocks m0 d.dmem) (frameAt m0 2192) d.dmem ∧ HoleKept m0 d ∧
      ∃ b, ProverDataAt d.dmem (frameAt m0 2192) b (proveCommitLoc.logN m0) (proveCommitLoc.rate m0) msg ∧
        BlocksApart (openBlocks b m0 d.dmem) ∧
        OpenKeeps rt S σ0 T pool wp cell sc m0 d.dmem (openBlocks b m0 d.dmem) [proofBlockOf m0 d.dmem] σe lines' d ∧
        OffLines T lines' (proofBlockOf m0 d.dmem)

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ' : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {sponge : Sponge} {proof : List UInt8} {pv : VecHdr} {p : BitVec 64}
  {m0 m d : MachineData} {lines : Nat → BitVec 64 × Nat} {buf : BitVec 64} {cap : Nat}

/-- `OodStop` gives `ood_sample`'s own contract: `OodPost` from a state with `OodPre`. -/
theorem OodStop.posts (h : OodStop rt S σ0 T pool wp cell sc msg sponge proof m0 d) : ∃ σ' lines buf cap m,
    OodPre rt S σ' T pool wp cell { sc with lines := lines } proveOodLoc
      (rootObserved sponge (commitRoot m0 msg)) (proof ++ digestBytes (commitRoot m0 msg)) buf cap msg m ∧
    OodPost rt S σ' T pool wp cell { sc with lines := lines } proveOodLoc
      (rootObserved sponge (commitRoot m0 msg)) (proof ++ digestBytes (commitRoot m0 msg)) buf cap msg m d := by
  obtain ⟨σ', lines, buf, cap, m, hpre, -, -, σe, _, hq, -⟩ := h
  exact ⟨σ', lines, buf, cap, m, hpre, oodPost_iff.mpr ⟨σe, hq⟩⟩

/-- **The `ProverData` at 3748 has the plan of its commitment**, for `T` threads. -/
theorem OodStop.backing (h : OodStop rt S σ0 T pool wp cell sc msg sponge proof m0 d) :
    Deployment.C4.Target.DataBacking d.dmem (frameAt m0 2192) T (proveCommitLoc.logN m0) (proveCommitLoc.rate m0) msg := by
  obtain ⟨_, _, _, _, _, -, -, -, _, _, -, -, -, ⟨_, -, -, -, h⟩, -⟩ := h
  exact h

/-- The proof's header is what the words say. -/
theorem proofHdr_eq (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) : proofHdr m0 = pv := by
  obtain ⟨h1, h2, -⟩ := e.ps.2.1.1
  have a1 : wordOf m0.dmem (frameAt m0 960 + BitVec.ofNat 64 240) 8 = pv.cap.toNat := h1.2
  have a2 : wordOf m0.dmem (frameAt m0 960 + BitVec.ofNat 64 240 + 8#64) 8 = pv.ptr.toNat := h2.2
  unfold proofHdr
  rw [a1, a2, BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq]

/-- `OodStop` does not speak of the runtime's budget. -/
theorem OodStop.ofBudget {B : Nat}
    (h : OodStop (rt.withBudget B) S σ0 T pool wp cell sc msg sponge proof m0 d) :
    OodStop rt S σ0 T pool wp cell sc msg sponge proof m0 d :=
  have ⟨σ', lines, buf, cap, m, h1, h2, h3, σe, lines', h4, h5, h6, h7, h8, b, h9, h10, h11, h12⟩ := h
  ⟨σ', lines, buf, cap, m, h1, h2, h3, σe, lines', h4, h5, h6, h7, h8, b, h9, h10,
    ⟨h11.rt, h11.ready, h11.shared, h11.blocks, h11.slots⟩, h12⟩

/-- **From 3677 to 3748 with the `ProverData`.** -/
theorem ood_stop (hS : 8 ≤ S) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0)
    (hpre : OodPre rt S σ' T pool wp cell { sc with lines := lines } proveOodLoc
      (rootObserved sponge (commitRoot m0 msg)) (proof ++ digestBytes (commitRoot m0 msg)) buf cap msg m)
    (ha : After rt S σ0 T pool wp cell sc pv m0 σ' lines (buf, cap) m) (hho : HoleKept m0 m)
    (hw : frameWord m 120 = proveCommitLoc.logN m0 ∧ frameWord m 136 = proveCommitLoc.rate m0)
    (hdat : DataAt σ0 σ' T sc lines m0 msg [(buf, cap)] (frameAt m0 2720) m.dmem)
    (hq : OodEnd rt S σ' T pool wp cell { sc with lines := lines } (rootObserved sponge (commitRoot m0 msg))
      (proof ++ digestBytes (commitRoot m0 msg)) buf cap msg m d) :
    OodStop rt S σ0 T pool wp cell sc msg sponge proof m0 d := by
  obtain ⟨σe, hpost, hmore, lines', hD, hlc, hlp, hcp⟩ := hq
  have hpost' := hpost
  obtain ⟨ptr, cap', zp, zcap, -, -, -, hkp, hs, -,
    ⟨_, -, u248, -⟩, u240, hreg, ⟨_, -, u8, -⟩, -, u0, hfz, -⟩ :=
    hpost
  have hRt := h.2.2.2.1
  have hla := ha.rt.1.2.1
  have fa : ∀ o, frameAt m o = frameAt m0 o := fun o => by unfold frameAt; rw [ha.rsp]
  have hblocks : endBlocks m0 d.dmem = [(ptr, cap'), (zp, 24 * zcap)] := by
    replace u248 : UsizeAt d.dmem (off (frameAt m0 960) 248) ptr.toNat := by rw [← fa]; exact u248
    replace u240 : UsizeAt d.dmem (off (frameAt m0 960) 240) cap' := by rw [← fa]; exact u240
    replace u8 : UsizeAt d.dmem (off (frameAt m0 2360) 8) zp.toNat := by rw [← fa]; exact u8
    replace u0 : UsizeAt d.dmem (frameAt m0 2360) zcap := by rw [← fa]; exact u0
    unfold endBlocks proofBlockOf claimBlockOf
    rw [(ProverAsm.Bus.X64.wordAt_of_usizeAt u248).2, (ProverAsm.Bus.X64.wordAt_of_usizeAt u240).2,
      (ProverAsm.Bus.X64.wordAt_of_usizeAt u8).2, (ProverAsm.Bus.X64.wordAt_of_usizeAt u0).2]
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hdat' : DataAt σ0 σe T sc lines' m0 msg (endBlocks m0 d.dmem) (frameAt m0 2192) d.dmem := by
    refine hdat.step (fun i hi => ?_) fun r h0 ⟨hlive, hoff, hby⟩ hne => ?_
    · have := hmore.data i hi
      rwa [fa, fa] at this
    have hne' : r ≠ (buf, cap) := fun he => hne (he ▸ List.mem_singleton_self _)
    have ho : ∀ q, InRange r.1 r.2 q → ¬ σ'.own q := fun q hq => live_not_own hla hlive hq
    have hsm : ∀ q, InRange r.1 r.2 q → (m.dmem.get? q).isSome := fun q hq => live_mapped hla hlive hq
    have hblk : ∀ q, InRange r.1 r.2 q → ¬ InRange buf cap q := fun q hq hb =>
      live_not_both hla hlive ha.live hne' hq hb
    have hself : InRange r.1 r.2 r.1 := inRange_self h0
    -- a byte that the runtime may change from 3677 on is none of the block's
    have hrt : ∀ q, InRange r.1 r.2 q → ¬ RtMem σ' T lines m.dmem q := fun q hq hx => by
      rcases hx with hx | hx | ⟨j, hj, hx⟩
      · exact ho q hq hx
      · exact not_none_of_some (hsm q hq) hx
      · exact hoff j hj q hx hq
    refine ⟨⟨⟨hD.2.1 r hlive (fun hb => ?_) hne, fun i hi q hl hq => ?_, hby⟩, fun hb => ?_⟩, fun q hq => hs q ?_⟩
    · obtain ⟨i, hi, he⟩ := List.mem_map.mp hb
      refine hoff i (List.mem_range.mp hi) r.1 ?_ hself
      show InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 r.1
      rw [show lineBlock (lines i) = r from he]
      exact hself
    · rcases hD.2.2.2.2.1 i hi q hl with hx | ⟨b, hb, hx⟩
      · exact hrt q hq hx
      · obtain rfl := List.mem_singleton.mp hb
        exact hblk q hq hx
    · rw [hblocks] at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · rcases hreg.1 with hx | hx
        · exact hne' (List.cons.inj hx).1
        · obtain ⟨-, -, hb⟩ := hx _ (List.mem_singleton_self _)
          have hq := ProverAsm.Transcript.X64Tier.inRange_add ptr (n := cap') h0
          rcases (hb 0 h0).1 with hx | hx | ⟨b, hb, hx⟩ | hx
          · exact ho _ hq hx
          · exact not_none_of_some (hsm _ hq) hx
          · obtain rfl := List.mem_singleton.mp hb
            exact hblk _ hq hx
          · exact hrt _ hq hx
      · obtain rfl := List.mem_singleton.mp hb
        exact hfz.2.2 hlive
    · have hc := hby q hq
      have hfr : ∀ {o n : Nat}, o + n ≤ 2888 → InRange (frameAt m o) n q → False := fun {o n} hon hx =>
        (held_frag hRt hS e (e.frame.inFrag_slot hon (by rwa [fa] at hx))).1 (.inl hc)
      rintro ((hx | hx | hx | hx | ⟨i, hi, hx | hx⟩ | hx | hx) | ⟨b, hb, hx⟩ | ⟨b, hb, hx⟩)
      · unfold scratch at hx
        rw [ha.rsp] at hx
        exact (held_scr hRt e (ProverAsm.Transcript.X64Tier.InRange.mono hx (Nat.le_add_right _ _))).1 (.inl hc)
      · exact ho q hq hx
      · exact not_none_of_some (hsm q hq) hx
      · exact (held_shared h e (shared_of_pool (pool_back ha.rt hx))).1 (.inl hc)
      · exact (ha.rt.2.2.1.1.2.2.2.1 i hi).2.2.2.2.2.2 q (.inl hx) r hlive hq
      · exact hoff i hi q hx hq
      · exact ho q hq hx
      · exact not_none_of_some (hsm q hq) hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · exact hfr (o := 960) (n := 288) (by decide) hx
        · exact hblk q hq hx
        · exact hfr (o := 2360) (n := 56) (by decide) hx
      · obtain ⟨s, hs, rfl⟩ := slot_end ha.rsp hb
        exact (held_frag hRt hS e (e.frame.inFrag_slot (slots_ok s hs).1.2.2 hx)).1 (.inl hc)
  obtain ⟨b, hd, hm, hap, -⟩ := id hdat'
  have hcl : claimBlockOf m0 d.dmem = (zp, 24 * zcap) := (List.cons.inj (List.cons.inj hblocks).2).1
  have hbC : claimBlockOf m d.dmem = claimBlockOf m0 d.dmem := by unfold claimBlockOf; rw [fa]
  have hbP : proofBlockOf m d.dmem = proofBlockOf m0 d.dmem := by unfold proofBlockOf; rw [fa]
  rw [hbC] at hlc
  rw [hbP] at hlp
  rw [hbC, hbP] at hcp
  have hlaE := hD.1.2.1
  have hmemE : claimBlockOf m0 d.dmem ∈ endBlocks m0 d.dmem := List.mem_cons_of_mem _ (List.mem_singleton_self _)
  have hclive : claimBlockOf m0 d.dmem ∈ σe.live := hcl ▸ hfz.2.1
  have hway : WayTo rt S σ0 T pool wp cell sc (proofHdr m0) m0 σ' lines (buf, cap) m := by
    rw [proofHdr_eq e]
    exact ⟨ha.rt, ha.kept, ha.same, ha.live, ha.fresh⟩
  refine ⟨σ', lines, buf, cap, m, hpre, ⟨ha.rsp, hway⟩, hw, σe, lines', hpost', hmore, hD, hdat',
    hho.trans hmore.hole, b, hd, ?_, ⟨hD.1, hD.2.2.1,
    fun q hq => shared_back ha.rt (shared_back hD hq), fun r hr h0 => ?_, fun q hq => ?_⟩, hlp⟩
  · -- the claim's point is none of the `ProverData`'s blocks, and all are live
    refine List.pairwise_append.mpr ⟨hap, List.pairwise_singleton _ _, fun r hr c hc h1 h2 => ?_⟩
    obtain rfl := List.mem_singleton.mp hc
    exact pairwise_of_mem (fun _ _ h => by unfold Apart at *; omega) hlaE.2.1 (hm r hr h1).1.1 hclive
      fun he => (hm r hr h1).2 (he ▸ hmemE)
  · rcases List.mem_append.mp hr with hr | hr
    · have hM := hm r hr h0
      exact ⟨⟨hM.1.1, hM.1.2.1, fun hb => hM.2 (List.mem_singleton.mp hb ▸ List.mem_cons_self)⟩, fun q hq =>
        ⟨openOff_of_not_held hS h e fun hh => hh.1 (.inl (hM.1.2.2 q hq)), rfl⟩⟩
    · obtain rfl := List.mem_singleton.mp hr
      refine ⟨⟨hclive, hlc, fun hb => ?_⟩, fun q hq => ⟨openOff_of_not_held hS h e fun hh => ?_, rfl⟩⟩
      · have hself := inRange_self (a := (claimBlockOf m0 d.dmem).1) h0
        exact hcp _ (List.mem_singleton.mp hb ▸ hself) hself
      · rw [hcl] at hq
        obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hfz.1.2.1 hq
        rcases (hfz.1.2.2 i hi).1 with hx | hx | hx
        · exact ha.own hh hx
        · exact not_none_of_some (ha.some hh) hx
        · exact hx
  · -- the 240 bytes: frame bytes, which the runtime could not change
    have hfr := e.frame.inFrag_slot (o := 2192) (n := 240) (by decide) hq
    have hh := held_frag hRt hS e hfr
    have hrt : ¬ (RtMem σ' T lines m.dmem q ∨ InRange buf cap q) := by
      rintro ((hx | hx | ⟨j, hj, hx⟩) | hx)
      · exact ha.own hh hx
      · exact not_none_of_some (ha.some hh) hx
      · exact ha.regions hh ⟨_, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
          List.mem_cons_of_mem _ List.mem_cons_self⟩, hx⟩
      · exact ha.new hh hx
    refine ⟨openOff_slots h e hq, ⟨hkp q hrt (ha.some hh), fun ho => ?_, fun b hb hx => ?_⟩, rfl⟩
    · rcases hD.2.2.2.2.2.2.1 q ho with hx | hx | ⟨b, hb, hx⟩
      · exact ha.own hh hx
      · exact not_none_of_some (ha.some hh) hx
      · rcases List.mem_append.mp hb with hb | hb
        · obtain rfl := List.mem_singleton.mp hb
          exact ha.new hh hx
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
          exact hrt (.inl (.inr (.inr ⟨i, List.mem_range.mp hi, hx⟩)))
    · by_cases hbl : b ∈ σ'.live
      · have hF := hpre.2.2.1
        have hfr' : Fragment.InFrag m 2888 q := by
          unfold Fragment.InFrag Fragment.fragBase at hfr ⊢
          rwa [ha.rsp]
        exact Fragment.not_apart (hla.2.2 b hbl).2.1 hF.noWrap hx hfr' (hF.stackOffLive b hbl)
      · rcases hD.2.2.2.2.2.1 b hb hbl q hx with hy | ⟨r, hr, hy⟩
        · exact hrt (.inl hy)
        · obtain rfl := List.mem_singleton.mp hr
          exact hrt (.inr hy)

end

#guard_axioms OodStop.posts
#guard_axioms proofHdr_eq
#guard_axioms ood_stop

end

end ProverAsm.Commit.X64.Ood.Entry
