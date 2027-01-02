import ProverX64V3Clmul.Shim.ProveJoin.Rows.Reduction
import ProverX64V3Clmul.KeccakGkr.Prove.TailEnd
import ProverX64V3Clmul.KeccakGkr.Prove.PoolAtCall
import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Sent
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Forms
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.WholeTarget
import ProverAsm.Runtime.ThereOf
import ProverX64V3Clmul.KeccakGkr.ProveLayer.Base
import ProverAsm.Heavy

/-!
# What `Witness::prove` leaves is what its row promises

`ProveLeft` is the state at the return, in the terms of the run through the code. `reductionBack_of` gives the row's `ReductionBack`: the result's blocks and the proof's are the ones that the caller then holds, and
with `HoleOff` the library's state says that no data is in the hole.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.Rows

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Rows Deployment.C2.Target
open ProverX64V3Clmul.KeccakGkr.Prove (Call Entry RunT VecIn ResAt ProveLeft Done claimBlocks vecBlock drive hT oldLine Prov liveApart_ne inRange_first psAt_live wordAt_of_natAt proveFrame)
open ProverAsm.Model.KeccakGkr.Stage (stageWitness stageLayer)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile LeanVM.Semantics
open ProverX64V3Clmul.Shim.ProveJoin.BusTables (lim lim_of esAt_limbs limbAt vecFree_at)
open ProverX64V3Clmul.DropGlue (vecFree)

/-- **A script run on the sponge and the proof** is one run on the sponge, whose bytes the proof has after its own. -/
theorem transcriptRun_of_drive {α : Type} : ∀ (s : Script α) {sp sp' : Sponge} {pf pf' : List UInt8} {x : α}, drive s sp pf = some (x, sp', pf') →
    ∃ bytes, transcriptRun s sp = some (x, sp', bytes) ∧ pf' = pf ++ bytes
  | .ret _, _, _, _, _, _, h => by cases h; exact ⟨[], rfl, (List.append_nil _).symm⟩
  | .send y k, sp, _, pf, _, _, h => by
    obtain ⟨b, h1, h2⟩ := transcriptRun_of_drive k (show drive k _ (pf ++ y.toBytes) = _ from h)
    exact ⟨y.toBytes ++ b, by simp only [transcriptRun, h1, Option.map_some], by rw [h2, List.append_assoc]⟩
  | .sample k, sp, _, _, _, _, h => transcriptRun_of_drive (k _) h
  | .grind _, _, _, _, _, _, h => by cases h
  | .commit _ _, _, _, _, _, _, h => by cases h
  | .query _, _, _, _, _, _, h => by cases h

section
variable [Host]

/-- A `Vec<F192>` whose block is held, as the rows state it. -/
theorem vecHeld_of {R : BitVec 64 → Prop} {d : DataMem} {a : BitVec 64} {b : BitVec 64 × Nat} {xs : List E} {own : List (BitVec 64 × Nat)} (h : VecIn R d a b xs)
    (hb : ∀ q ∈ (if b.2 = 0 then [] else [vecBlock b]), q ∈ own) : VecHeld own d a xs := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hlt : ∀ {p n}, ProverAsm.Statement.NatAt R d p 8 n → UsizeAt d p n := fun h ↦ ProverAsm.Bus.X64.usizeAt_of_wordAt (wordAt_of_natAt h) (by have := h.1; omega)
  refine ⟨b.1, ⟨⟨b.2, hlt h1, hlt h2, hlt h3, h4, h5, fun e ↦ h6 (by rw [e]; rfl), h7⟩, esAt_limbs h8 fun e he j hj ↦ ?_⟩, ?_⟩
  · obtain ⟨k0, k1, k2⟩ := h9 e he
    have ea : BitVec.ofNat 64 (b.1.toNat + 24 * e) = b.1 + BitVec.ofNat 64 (24 * e) := by rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [ea] at k0 k1 k2
    rw [lim_of hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he]
    unfold limbAt
    match j, hj with
    | 0, _ => exact wordAt_of_natAt k0
    | 1, _ => rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact wordAt_of_natAt k1
    | 2, _ => rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact wordAt_of_natAt k2
  · by_cases h0 : b.2 = 0
    · exact .inl (by omega)
    · refine .inr ⟨vecBlock b, hb _ (by rw [ite_eq_right h0]; exact List.mem_singleton_self _), rfl, ?_⟩
      exact Nat.mul_le_mul_left 24 h4

omit [Host] in
/-- The address that the drop of a `Vec<F192>` frees is its block's. -/
theorem vecFree_vecIn {R : BitVec 64 → Prop} {d : DataMem} {a : BitVec 64} {b : BitVec 64 × Nat} {xs : List E} (h : VecIn R d a b xs) : vecFree d a = ((if b.2 = 0 then [] else [vecBlock b]) : List (BitVec 64 × Nat)).map (·.1) := by
  rw [vecFree_at (wordAt_of_natAt h.1) (wordAt_of_natAt h.2.1)]
  split <;> rfl

omit [Host] in
/-- Blocks that are apart and not empty are each named once. -/
theorem nodup_of_apart {l : List (BitVec 64 × Nat)} (h : l.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) (hp : ∀ b ∈ l, 0 < b.2) : l.Nodup :=
  h.imp_of_mem fun {a b} ha _ hab e ↦ by
    subst e
    have := hp a ha
    unfold Apart at hab
    omega

/-- **What the run leaves is the row's return.** -/
theorem reductionBack_of {rt : Runtime} {S : Nat} {tb cell : BitVec 64} {off steps : Nat} {col : Array K} {c : Call} (H : KeccakCall rt S tb cell off steps col c) (hh : HoleOff rt) {st : MachineState}
    (h : Done c stageLayer st) : ReductionBack rt S tb cell off steps col c st := by
  obtain ⟨hpc, hrsp, hdf, o, sp', pf', lines, pv, σ', ob, sb, _, hdrive, hpost, R, hres, rfl, hpos, hap⟩ := h
  obtain ⟨bytes, hrun, rfl⟩ := transcriptRun_of_drive _ hdrive
  obtain ⟨hw, rfl⟩ := H.witness
  rw [hw] at hrun hdrive
  have he := H.pre
  obtain ⟨rfl, rfl⟩ := H.sizes
  obtain ⟨rfl, rfl, rfl⟩ := H.thread
  have hthr := he.disp.thr
  have hla := R.frame.2.2.1
  have hblk : ∀ b ∈ pv.block 1, b ∈ (hT c pv).blocks := fun b hb ↦ List.mem_append_left _ (List.mem_append_left _ hb)
  have hps := psAt_live R.ps
  have hloose : ∀ p, Prov c p → RtMem c.σ c.X.T c.lines c.m0.dmem p ∨ InRegions (c.h.proof.block 1) p := fun p hp ↦
    hp.elim (fun h ↦ .inl (.inl h)) fun h ↦ h.elim (fun h ↦ .inl (.inr (.inl h))) fun h ↦ h.elim (fun h ↦ .inl (.inr (.inr h))) .inr
  have hlive : ∀ b ∈ pv.block 1 ++ claimBlocks ob sb, b ∈ σ'.live := fun b hb ↦ (List.mem_append.mp hb).elim (fun hb ↦ hps b (hblk b hb)) fun hb ↦ (R.blocks b hb).1
  have hprov : ∀ b ∈ pv.block 1 ++ claimBlocks ob sb, ∀ p, InRange b.1 b.2 p → Prov c p := fun b hb p hp ↦
    (List.mem_append.mp hb).elim (fun hb ↦ R.pvFrom p ⟨b, hb, hp⟩) fun hb ↦ (R.blocks b hb).2 p hp
  have hbpos : ∀ b ∈ pv.block 1 ++ claimBlocks ob sb, 0 < b.2 := fun b hb ↦ (hla.2.2 b (hlive b hb)).2.2.2.2.1
  have hsh : ∀ b ∈ pv.block 1 ++ claimBlocks ob sb, ∀ p, InRange b.1 b.2 p → ¬c.X.Shared lines st.data.dmem p := fun b hb p hp ↦
    (List.mem_append.mp hb).elim (fun hb ↦ R.stackX p (.inr (.inr ⟨b, hblk b hb, hp⟩))) fun hb ↦ (R.blOff b hb p hp).1
  have hpw : (pv.block 1 ++ claimBlocks ob sb).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := by
    refine List.pairwise_append.mpr ⟨?_, hap, fun b hb b' hb' ↦ liveApart_ne hla (hps b (hblk b hb)) (R.blocks b' hb').1 fun e ↦ ?_⟩
    · unfold TranscriptTier.VecHdr.block; split
      · exact .nil
      · exact List.pairwise_singleton ..
    · exact (R.blOff b' hb' b'.1 (inRange_first (hpos b' hb'))).2.2 ⟨b, hblk b hb, by rw [e]; exact inRange_first (hpos b' hb')⟩
  refine ⟨σ', pv.block 1 ++ claimBlocks ob sb, o, sp', bytes, ?_, hrun, ⟨ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.drive_ground _ hdrive H.ground, pv, R.ps, fun b hb ↦ List.mem_append_left _ hb⟩,
    vecHeld_of hres.1 fun q hq ↦ List.mem_append_right _ (List.mem_append_left _ hq), vecHeld_of hres.2 fun q hq ↦ List.mem_append_right _ (List.mem_append_right _ hq),
    _, ?_, nodup_of_apart hpw hbpos, fun _ hb ↦ hb⟩
  refine ⟨hpc, hrsp, hdf, hpost.1.1, ⟨lines, ⟨R.frame.rtAt, fun b hb h1 h2 ↦ ?_, R.poolReady he H.ready, fun q hq ↦ ?_, fun i hi p hp ↦ hloose p (R.linesFrom i hi p hp),
    fun b hb hnb p hp ↦ hloose p (R.newLive b hb hnb p hp), fun p hp ↦ ?_, R.frame.threads⟩, fun b hb hin ↦ ?_⟩, ?_, fun q hq _ ↦ hh _ _ R.frame.rtAt.1 q hq, fun p hp ↦ hpost.2.2.2.1 p fun hc ↦ hp ?_,
    fun q hq hm ↦ hpost.1.2 q (fun h ↦ hq ?_) hm, fun b hb hl ↦ ?_, hlive, ?_, fun b hb ↦ ⟨(hla.2.2 b (hlive b hb)).2.1, ?_⟩⟩
  · refine R.keep b hb (he.rt.2.2.1.2.2 b hb).2.2.2.2.1 h2 fun i hi e ↦ h1 ?_
    rw [e]
    exact List.mem_map_of_mem (f := fun i ↦ lineBlock (c.lines i)) (List.mem_range.mpr hi)
  · by_cases hT : 2 ≤ c.X.T
    · exact poolMem_thr (sc := ⟨c.X.tbs, c.X.off, c.lines⟩) hT (R.since hT) hq
    · exact absurd hq.1 hT
  · rcases R.frame.2.2.2.2.1 p hp with h' | h' | ⟨i, hi, h'⟩ | ⟨b, hb, h'⟩
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr ⟨_, List.mem_append_right _ (List.mem_map_of_mem (f := fun i ↦ lineBlock (c.lines i)) (List.mem_range.mpr hi)), h'⟩)
    · exact .inr (.inr ⟨b, List.mem_append_left _ hb, h'⟩)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hin
    have h0 := inRange_first (hbpos _ hb)
    exact hsh _ hb _ h0 (.inl (.inr (.inr ⟨i, List.mem_range.mp hi, h0⟩)))
  · have := R.disp.pub.inTask
    rw [H.inTask.1] at this
    exact this
  · rcases hc with h' | h' | (h' | h' | h' | h') | h'
    · exact .inl (.inr (.inl h'))
    · exact .inl (.inl h')
    · exact .inr (.inr ⟨_, List.mem_cons_self .., h'⟩)
    · exact .inr (.inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), h'⟩)
    · obtain ⟨b, hb, h'⟩ := h'
      exact .inr (.inr ⟨b, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb), h'⟩)
    · rcases h' with ⟨hT, h' | h'⟩ | h' | h'
      · exact .inl (.inr (.inr (.inr (.inl (.inl h')))))
      · exact .inl (.inr (.inr (.inr (.inl (.inr ⟨hT, (ProverX64V3Clmul.Mle.FillTab.Disp.late_iff hthr).mp h'⟩)))))
      · exact .inr (.inl (by rw [← H.inTask.1]; exact h'))
      · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨_, h'.choose_spec.1, .inr h'.choose_spec.2⟩)))))
    · exact .inl (.inr (.inr (.inl h')))
  · rcases h with h | h | h
    · exact .inl (.inl h)
    · exact .inr h
    · exact .inl (.inr (.inr h))
  · refine Classical.byContradiction fun hn ↦ ?_
    obtain ⟨n1, n2⟩ := not_or.mp hn
    exact he.live_not_prov hl (hbpos b hb) n1 (fun i hi e ↦ n2 (by rw [e]; exact List.mem_map_of_mem (f := fun i ↦ lineBlock (c.lines i)) (List.mem_range.mpr hi))) (hprov b hb _ (inRange_first (hbpos b hb)))
  · exact hpw
  · obtain ⟨h1, h2, -⟩ := he.rsp_toNat
    have h3 : (rspOf c.m0 - BitVec.ofNat 64 (c.S + proveFrame)).toNat = (rspOf c.m0).toNat - (c.S + proveFrame) := by
      have : c.n = c.S + proveFrame := rfl
      have hx := (rspOf c.m0).isLt
      rw [toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ProverX64V3Clmul.KeccakGkr.ProveLayer.apart_of_off (a := rspOf c.m0 - BitVec.ofNat 64 (c.S + proveFrame)) (n := c.S + proveFrame + 8) ?_ (hla.2.2 b (hlive b hb)).2.1 (by omega) (hbpos b hb) fun q hq hin ↦
      he.prov_off (hprov b hb q hin) hq
    unfold NoWrap
    have : c.n = c.S + proveFrame := rfl
    omega
  · have hv : TranscriptTier.VecHdrAt st.data.dmem (reg c.m0 .rdx + BitVec.ofNat 64 TranscriptTier.proofOff) pv _ := R.ps.2.1.1
    unfold claimBlocks
    rw [List.map_append, List.map_append, ← vecFree_vecIn hres.1, ← vecFree_vecIn hres.2, ← List.append_assoc]
    congr 2
    unfold proofFree TranscriptTier.VecHdr.block
    rw [vecFree_at hv.1 hv.2.1]
    have hz : pv.cap.toNat = 0 ↔ pv.cap = 0 := ⟨fun h ↦ BitVec.eq_of_toNat_eq h, fun h ↦ by rw [h]; rfl⟩
    by_cases h0 : pv.cap = 0
    · rw [ite_eq_left h0, ite_eq_left (hz.mpr h0)]; rfl
    · rw [ite_eq_right h0, ite_eq_right fun h ↦ h0 (hz.mp h)]; rfl

end

end ProverX64V3Clmul.Shim.ProveJoin.Rows

#guard_axioms ProverX64V3Clmul.Shim.ProveJoin.Rows.reductionBack_of
