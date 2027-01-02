module

public import ProverAsm.Whir.Rec.Kit.GrindCall
public import ProverAsm.Whir.Rec.Kit.Ps
public import ProverAsm.Whir.Rec.Kit.Cuts
public import ProverAsm.Transcript.X64Tier.Grind.Exit
import ProverAsm.Heavy

/-!
# The state after a call of `grind`

`heap_of`: the cut's `ProverState` for a callee. `grind_back`: the cut after the call: the proof's block is its old one or a new one, the other held blocks stay, and the frame is the same. `names_swap`:
the addresses of the held buffers still differ from each other.
-/

namespace ProverAsm.Whir.Rec.Kit

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (PsBufs proverStateBytes)
open ProverAsm.Statement.TranscriptTier (GrindPost grindFound VecHdr PsHeap)
open ProverAsm.Transcript.X64Tier.Grind (ProofOffLines)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The held blocks without `old`. -/
def without (own old : List (BitVec 64 × Nat)) : List (BitVec 64 × Nat) := own.filter fun b ↦ b ∉ old

end

public section

theorem mem_without {own old : List (BitVec 64 × Nat)} {b : BitVec 64 × Nat} : b ∈ without own old ↔ b ∈ own ∧ b ∉ old := by simp [without]

variable [Kraken.Labels] {rt : Runtime} {S Sg : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 m m' : MachineData} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {f' F : Nat} {sp : Sponge} {proof : List UInt8} {openings : List (List UInt8)} {pb : PsBufs}

local notation "Kept'" => CallKept rt S σ T pool wp tb cell sc
local notation "Home'" => Home rt S σ T pool wp tb cell sc blocks ps m0

omit [Kraken.Labels] in
/-- The blocks of a `ProverState`: the proof's, then the others. -/
theorem blocks_split (h : ProverAsm.Statement.Whir.ProverStateAt m.dmem ps sp proof openings pb) :
    ∃ rest, pb.blocks = (hdrOf pb.proof).block 1 ++ rest ∧ ∀ v : VecHdr, ({ heapOf pb with proof := v } : PsHeap).blocks = v.block 1 ++ rest := by
  obtain ⟨c1, c2, c3⟩ := caps_lt h
  refine ⟨(heapOf pb).openings.block 24 ++ (heapOf pb).slots.flatMap fun v ↦ v.block 1, ?_, fun v ↦ ?_⟩
  · rw [← blocks_heapOf c1 c2 c3]
    exact List.append_assoc ..
  · exact List.append_assoc ..

/-- **The cut's `ProverState` for a callee.** -/
theorem heap_of (H : Home') (hk : Kept' F blocks ps m0 σ' lines own m) (hps : ProverAsm.Statement.Whir.ProverStateAt m.dmem ps sp proof openings pb) (hbl : ∀ b ∈ pb.blocks, b ∈ own)
    (hnd : (pb.blocks.map (·.1)).Nodup) : ProverAsm.Statement.TranscriptTier.ProverStateAt σ' m.dmem ps sp proof openings (heapOf pb) := by
  have hl : ∀ b ∈ pb.blocks, b ∈ σ'.live := fun b hb ↦ hk.own.live b (hbl b hb)
  have hpw := (H.regs _ List.mem_cons_self).1.1
  have hnd' : pb.blocks.Nodup := List.Nodup.of_map _ hnd
  refine toHeap hps hk.la hl ⟨fun r hr ↦ (List.mem_cons.mp hr).elim (fun e ↦ e ▸ hpw) fun hr ↦ (hk.la.2.2 r (hl r hr)).2.1, List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, ?_⟩⟩
  · exact Fragment.apart_of_disjoint (by show 0 < ProverAsm.Statement.TranscriptTier.psSize; decide) (hk.la.2.2 b (hl b hb)).2.2.2.2.1 hpw (hk.la.2.2 b (hl b hb)).2.1 fun q h1 h2 ↦ hk.own_ps H (hbl b hb) h2 h1
  · refine List.Pairwise.imp_of_mem (fun {b b'} hb hb' hne ↦ ?_) hnd'
    obtain ⟨-, w, -, -, p, -⟩ := hk.la.2.2 b (hl b hb)
    obtain ⟨-, w', -, -, p', -⟩ := hk.la.2.2 b' (hl b' hb')
    exact Fragment.apart_of_disjoint p p' w w' fun q h1 h2 ↦ live_not_both hk.la (hl b hb) (hl b' hb') hne h1 h2

/-- What a call of `grind` leaves of the `ProverState`: nothing found and the state as it was, or the nonce `x` bound and sent. AL tells which. -/
@[expose] def Ground (sp : Sponge) (proof : List UInt8) (openings : List (List UInt8)) (pb : PsBufs) (ps : BitVec 64) (v : VecHdr) (m' : MachineData) : Prop :=
  (grindFound sp = none ∧ (reg m' .rax).setWidth 8 = 1 ∧ ProverAsm.Statement.Whir.ProverStateAt m'.dmem ps sp proof openings (withProof pb v)) ∨
    ∃ x, grindFound sp = some x ∧ (reg m' .rax).setWidth 8 = 0 ∧
      ProverAsm.Statement.Whir.ProverStateAt m'.dmem ps (Id.run (absorbNonce (m := Id) keccakF1600 sp x)).2 (proof ++ x.toBytes) openings (withProof pb v)

/-- **The cut after a call of `grind`.** -/
theorem grind_back (H : Home') (hA : Args σ T pool wp tb cell sc blocks ps m0 8) (hk : Kept' (F + 8) blocks ps m0 σ' lines own m) (hS : 48 ≤ F) (hn : ProverAsm.Statement.TranscriptTier.grindStack Sg + (F + 8) ≤ S)
    (hps : ProverAsm.Statement.Whir.ProverStateAt m.dmem ps sp proof openings pb) (hbl : ∀ b ∈ pb.blocks, b ∈ own) (hrdi : reg m .rdi = ps)
    (hpost : GrindPost rt Sg tb cell σ' T pool wp { sc with lines := lines } sp proof openings (heapOf pb) m m') (hoff : ProofOffLines T { sc with lines := lines } ps m'.dmem)
    (hrsp : rspOf m' = rspOf m0 - BitVec.ofNat 64 f') :
    ∃ σ'' lines'' v, Kept' f' blocks ps m0 σ'' lines'' (without own ((hdrOf pb.proof).block 1) ++ v.block 1) m' ∧ FrSame m0 F (F + 8 + 8) [] m.dmem m'.dmem ∧
      OwnSame (without own ((hdrOf pb.proof).block 1)) m.dmem m'.dmem ∧ (∀ r, calleeSaved r = true → reg m' r = reg m r) ∧
      (withProof pb v).blocks = v.block 1 ++ pb.blocks.drop ((hdrOf pb.proof).block 1).length ∧ Ground sp proof openings pb ps v m' := by
  obtain ⟨rest, hsp1, hsp2⟩ := blocks_split hps
  obtain ⟨σ'', v, lines'', hD, hsv, hso, hvl, hmv, hit, hdf, -, -, -, hres⟩ := hpost
  simp only [hrdi] at hso hres
  have hlk := hk.la
  have hold : ∀ b ∈ (hdrOf pb.proof).block 1, b ∈ own := fun b hb ↦ hbl b (hsp1 ▸ List.mem_append_left _ hb)
  -- `IN_TASK` is clear before and after, so the call changes no byte of it
  have hso' : SameOutside m.dmem m'.dmem fun q ↦ DispatchMem (ProverAsm.Statement.TranscriptTier.grindStack Sg) σ' pool wp T { sc with lines := lines } m q ∨
      (InRange ps proverStateBytes q ∨ InRegions ((hdrOf pb.proof).block 1) q) := fun q hq ↦ by
    by_cases ht : InRange (tb + addrOf inTaskDtpoffLabel) 1 q
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists ht
      rw [hit.byte hi, hk.inTask.byte hi]
    · exact hso q fun hx ↦ by
        rcases hx with hx | hx | hx | hx
        · exact hq (.inl hx)
        · exact hq (.inr (.inl hx))
        · exact hq (.inr (.inr hx))
        · exact ht hx
  -- the new block's bytes: of the old one, or what the runtime could change
  have hsrc : ∀ b ∈ v.block 1, ∀ q, InRange b.1 b.2 q → RtMem σ' T lines m.dmem q ∨ InRegions ((hdrOf pb.proof).block 1) q := fun b hb q hq ↦ by
    rcases hmv with e | hh
    · exact .inr ⟨b, e ▸ hb, hq⟩
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
      rcases ((hh b hb).2.2 i hi).1 with h | h | h | h
      · exact .inl (.inl h)
      · exact .inl (.inr (.inl h))
      · exact .inr h
      · exact .inl h
  have hpos : ∀ b ∈ own, InRange b.1 b.2 b.1 := fun b hb ↦ inRange_self (hlk.2.2 b (hk.own.live b hb)).2.2.2.2.1
  -- a kept block is not the new one
  have hdis : ∀ b ∈ without own ((hdrOf pb.proof).block 1), b ∉ v.block 1 := fun b hb hv ↦ by
    obtain ⟨h1, h2⟩ := mem_without.mp hb
    rcases hsrc b hv b.1 (hpos b h1) with h | ⟨r, hr, h⟩
    · exact hk.own_rt h1 (hpos b h1) h
    · exact h2 (live_eq hlk (hk.own.live b h1) (hk.own.live r (hold r hr)) (hpos b h1) h ▸ hr)
  have hvn : (v.block 1).Nodup := by unfold VecHdr.block; split <;> simp
  have hown : (without own ((hdrOf pb.proof).block 1) ++ v.block 1).Nodup :=
    List.nodup_append.mpr ⟨(own_nodup hk.own hlk).filter _, hvn, fun b hb b' hb' e ↦ hdis b hb (e ▸ hb')⟩
  -- the header of the proof in memory
  have hhdr : ∃ n, ProverAsm.Statement.TranscriptTier.VecHdrAt m'.dmem (ps + BitVec.ofNat 64 ProverAsm.Statement.TranscriptTier.proofOff) v n := by
    rcases hres with ⟨-, -, rfl, -, h⟩ | ⟨x, -, -, h⟩ <;> exact ⟨_, h.2.1.1⟩
  have hnl : ∀ b ∈ v.block 1, b ∉ ({ sc with lines := lines'' } : Scratches).blocks T := fun b hb hm ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
    have hi := List.mem_range.mp hi
    obtain ⟨n, hh⟩ := hhdr
    exact hoff v hh.1 hh.2.1 i hi _ (hD.2.2.1.1.2.2.2.1 i hi).1 hb
  have hWm : ∀ q, InRange ps proverStateBytes q ∨ InRegions ((hdrOf pb.proof).block 1) q → Mine S ps own m0 q := fun q hq ↦
    hq.elim (fun h ↦ .inr (.inl h)) fun ⟨r, hr, h⟩ ↦ .inr (.inr ⟨r, hold r hr, h⟩)
  have hk' : Kept' f' blocks ps m0 σ'' lines'' (without own ((hdrOf pb.proof).block 1) ++ v.block 1) m' :=
    hk.dispatch H (by omega) hn hD hsv.2 hold hso' hWm hrsp hdf (fun b hb ↦ (List.mem_append.mp hb).imp mem_without.mp fun hb ↦ ⟨hvl b hb, hsrc b hb, hnl b hb⟩) hown
  refine ⟨σ'', lines'', v, hk', frSame_disp H hA hk hn hso' fun o ho hw ↦ ?_, ownSame_disp H hk hn hso' (fun b hb ↦ (mem_without.mp hb).1) fun b hb q hq hw ↦ ?_, hsv.1, ?_, ?_⟩
  · -- a slot is neither in the `ProverState` nor in a held block
    have hst := (slot_cases H hA (F := F) (by omega) ho).1
    refine absurd (hWm _ hw) fun hm ↦ ?_
    rcases hw with hw | ⟨r, hr, hw⟩
    · exact hst.2.2 ⟨_, List.mem_cons_self, hw⟩
    · exact (hk.own_src (hold r hr) hw).elim hst.1 fun ⟨b, hb, h⟩ ↦ hst.2.2 ⟨b, List.mem_cons_of_mem _ hb, h⟩
  · obtain ⟨h1, h2⟩ := mem_without.mp hb
    rcases hw with hw | ⟨r, hr, hw⟩
    · exact hk.own_ps H h1 hq hw
    · exact h2 (live_eq hlk (hk.own.live b h1) (hk.own.live r (hold r hr)) hq hw ▸ hr)
  · rw [show pb.blocks.drop ((hdrOf pb.proof).block 1).length = rest by rw [hsp1, List.drop_left]]
    rcases hres with ⟨-, -, rfl, -, h⟩ | ⟨x, -, -, h⟩
    · exact (ofHeap hps h hk'.la (.inl rfl)).2.trans (hsp2 _)
    · exact (ofHeap hps h hk'.la (.inr (by simp [NativeProver.Transcript.length_toBytes, ← List.length_pos_iff]))).2.trans (hsp2 _)
  · rcases hres with ⟨h1, h2, rfl, -, h⟩ | ⟨x, h1, h2, h⟩
    · exact .inl ⟨h1, h2, (ofHeap hps h hk'.la (.inl rfl)).1⟩
    · exact .inr ⟨x, h1, h2, (ofHeap hps h hk'.la (.inr (by simp [NativeProver.Transcript.length_toBytes, ← List.length_pos_iff]))).1⟩

omit [Kraken.Labels] in
/-- **The names of the buffers after a call that moves the proof's block**: `A` are the addresses of the other buffers. -/
theorem names_swap {σ'' : RtState} {d : DataMem} {v : VecHdr} {A : List (BitVec 64)} (hps : ProverAsm.Statement.Whir.ProverStateAt m.dmem ps sp proof openings pb)
    (hbl : ∀ b ∈ pb.blocks, b ∈ own) (hnd : (A ++ pb.blocks.map (·.1)).Nodup) (hA : ∀ q ∈ A, ∃ n, (q, n) ∈ own)
    (ho : OwnOk S m0 σ'' (without own ((hdrOf pb.proof).block 1) ++ v.block 1)) (hl : LiveApart σ'' d)
    (hv : (withProof pb v).blocks = v.block 1 ++ pb.blocks.drop ((hdrOf pb.proof).block 1).length) :
    (A ++ (withProof pb v).blocks.map (·.1)).Nodup ∧ (∀ q ∈ A, ∃ n, (q, n) ∈ without own ((hdrOf pb.proof).block 1)) ∧ Stays own (without own ((hdrOf pb.proof).block 1)) A ∧
      ∀ b ∈ (withProof pb v).blocks, b ∈ without own ((hdrOf pb.proof).block 1) ++ v.block 1 := by
  obtain ⟨rest, hsp1, -⟩ := blocks_split hps
  have hr : pb.blocks.drop ((hdrOf pb.proof).block 1).length = rest := by rw [hsp1, List.drop_left]
  rw [hr] at hv
  rw [hsp1, List.map_append] at hnd
  obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp hnd
  obtain ⟨n4, n5, n6⟩ := List.nodup_append.mp n2
  -- a block at an address of `A`, and one of `rest`, is not the proof's old one
  have hst : Stays own (without own ((hdrOf pb.proof).block 1)) A := fun b hb hm ↦ mem_without.mpr ⟨hb, fun ho ↦ n3 _ hm _ (List.mem_append_left _ (List.mem_map_of_mem ho)) rfl⟩
  have hAm : ∀ q ∈ A, ∃ n, (q, n) ∈ without own ((hdrOf pb.proof).block 1) := fun q hq ↦ let ⟨n, h⟩ := hA q hq; ⟨n, hst _ h hq⟩
  have hrm : ∀ b ∈ rest, b ∈ without own ((hdrOf pb.proof).block 1) := fun b hb ↦
    mem_without.mpr ⟨hbl b (hsp1 ▸ List.mem_append_right _ hb), fun ho ↦ n6 _ (List.mem_map_of_mem ho) _ (List.mem_map_of_mem hb) rfl⟩
  have hnn := own_nodup ho hl
  have hnew : ∀ b ∈ v.block 1, ∀ c ∈ without own ((hdrOf pb.proof).block 1), b.1 ≠ c.1 := fun b hb c hc e ↦
    (List.nodup_append.mp hnn).2.2 c hc b hb (own_inj ho hl (List.mem_append_left _ hc) (List.mem_append_right _ hb) e.symm)
  refine ⟨?_, hAm, hst, fun b hb ↦ ?_⟩
  · rw [hv, List.map_append]
    refine List.nodup_append.mpr ⟨n1, List.nodup_append.mpr ⟨?_, n5, fun p hp q hq e ↦ ?_⟩, fun p hp q hq e ↦ ?_⟩
    · unfold VecHdr.block
      split <;> simp
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
      exact hnew b hb c (hrm c hc) e
    · subst e
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
        obtain ⟨n, h⟩ := hAm _ hp
        exact hnew b hb _ h rfl
      · exact n3 _ hp _ (List.mem_append_right _ hq) rfl
  · rw [hv] at hb
    exact (List.mem_append.mp hb).elim (List.mem_append_right _) fun hb ↦ List.mem_append_left _ (hrm b hb)

end

end ProverAsm.Whir.Rec.Kit
