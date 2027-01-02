module

public import ProverAsm.Whir.Rec.Commit.Walk0
public import ProverAsm.Whir.Rec.Kit.GrindBack
public import ProverAsm.Whir.Rec.Kit.Slot

/-!
# The cut after a call that grows the proof

`grown_back`: as `grind_back`, for `add_root` and `send`, which dispatch nothing.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Statement.Whir.X64
open ProverAsm.Statement.TranscriptTier (ProofGrown VecHdr PsHeap)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open ProverAsm.Statement.Whir (PsBufs proverStateBytes)

set_option linter.unusedSectionVars false

public section

variable [Kraken.Labels] {rt : Runtime} {S n : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 m m' : MachineData} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {sp sp' : Sponge} {proof proof' : List UInt8} {openings : List (List UInt8)} {pb : PsBufs}

local notation "Kept'" => CallKept rt S σ T pool wp tb cell sc

theorem grown_back (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hA : Args σ T pool wp tb cell sc blocks ps m0 8) (hk : Kept' (recFrame + 8) blocks ps m0 σ' lines own m) (hn : n + (recFrame + 8) ≤ S)
    (hps : ProverAsm.Statement.Whir.ProverStateAt m.dmem ps sp proof openings pb) (hbl : ∀ b ∈ pb.blocks, b ∈ own) (hpost : ProofGrown rt n σ' ps (heapOf pb) (fun _ ↦ False) sp' proof' openings m m')
    (hne : proof' ≠ []) (hrsp : rspOf m' = rspOf m0 - BitVec.ofNat 64 recFrame) :
    ∃ σ'' v, Kept' recFrame blocks ps m0 σ'' lines (without own ((hdrOf pb.proof).block 1) ++ v.block 1) m' ∧ FrSame m0 recFrame frN [] m.dmem m'.dmem ∧
      OwnSame (without own ((hdrOf pb.proof).block 1)) m.dmem m'.dmem ∧ (∀ r, calleeSaved r = true → reg m' r = reg m r) ∧
      (withProof pb v).blocks = v.block 1 ++ pb.blocks.drop ((hdrOf pb.proof).block 1).length ∧ ProverAsm.Statement.Whir.ProverStateAt m'.dmem ps sp' proof' openings (withProof pb v) := by
  obtain ⟨rest, hsp1, hsp2⟩ := blocks_split hps
  obtain ⟨σ'', v, hR, hst, hlive, hmv, hno, -, hdf⟩ := hpost
  have hlk := hk.la
  have hold : ∀ b ∈ (hdrOf pb.proof).block 1, b ∈ own := fun b hb ↦ hbl b (hsp1 ▸ List.mem_append_left _ hb)
  have hsrc : ∀ b ∈ v.block 1, ∀ q, InRange b.1 b.2 q → σ'.own q ∨ (m.dmem.get? q).isNone ∨ InRegions ((hdrOf pb.proof).block 1) q := fun b hb q hq ↦ by
    rcases hmv with e | hh
    · exact .inr (.inr ⟨b, e ▸ hb, hq⟩)
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
      exact ((hh b hb).2.2 i hi).1
  have hpos : ∀ b ∈ own, InRange b.1 b.2 b.1 := fun b hb ↦ inRange_self (hlk.2.2 b (hk.own.live b hb)).2.2.2.2.1
  have hdis : ∀ b ∈ without own ((hdrOf pb.proof).block 1), b ∉ v.block 1 := fun b hb hv ↦ by
    obtain ⟨h1, h2⟩ := mem_without.mp hb
    rcases hsrc b hv b.1 (hpos b h1) with h | h | ⟨r, hr, h⟩
    · exact hk.own_rt h1 (hpos b h1) (.inl h)
    · exact hk.own_rt h1 (hpos b h1) (.inr (.inl h))
    · exact h2 (live_eq hlk (hk.own.live b h1) (hk.own.live r (hold r hr)) (hpos b h1) h ▸ hr)
  have hvn : (v.block 1).Nodup := by unfold VecHdr.block; split <;> simp
  have hown : (without own ((hdrOf pb.proof).block 1) ++ v.block 1).Nodup :=
    List.nodup_append.mpr ⟨(own_nodup hk.own hlk).filter _, hvn, fun b hb b' hb' e ↦ hdis b hb (e ▸ hb')⟩
  have hWm : ∀ q, InRange ps proverStateBytes q ∨ InRegions ((hdrOf pb.proof).block 1) q ∨ False → Mine S ps own m0 q := fun q hq ↦
    hq.elim (fun h ↦ .inr (.inl h)) fun h ↦ h.elim (fun ⟨r, hr, h⟩ ↦ .inr (.inr ⟨r, hold r hr, h⟩)) False.elim
  have hk' : Kept' recFrame blocks ps m0 σ'' lines (without own ((hdrOf pb.proof).block 1) ++ v.block 1) m' :=
    hk.rtCall (old := (hdrOf pb.proof).block 1) (new := v.block 1) H (by decide) hn hR hrsp hdf hlive (fun b hb ↦ .inl (hold b hb)) hWm
      (fun q hq ho ↦ hq.elim (fun h ↦ (hno q ⟨_, List.mem_singleton.mpr rfl, h⟩ ho).elim) fun h ↦ h.elim id False.elim) (fun q hq ↦ hq) (fun b hb ↦ .inr (hsrc b hb))
      (fun b hb ↦ (List.mem_append.mp hb).imp mem_without.mp id) hown
  have h2 := ofHeap hps hst hk'.la (.inr hne)
  refine ⟨σ'', v, hk', frSame_rt H hA hk hn hR fun o ho hw ↦ ?_, ownSame_rt H hk (by decide) hn hR (fun b hb ↦ (mem_without.mp hb).1) fun b hb q hq hw ↦ ?_, hR.1.1, ?_, h2.1⟩
  · have hst := (slot_cases H hA (F := recFrame) (by omega) ho).1
    rcases hw with hw | ⟨r, hr, hw⟩ | hw
    · exact (hst.2.2 ⟨_, List.mem_cons_self, hw⟩).elim
    · exact ((hk.own_src (hold r hr) hw).elim hst.1 fun ⟨b, hb, h⟩ ↦ hst.2.2 ⟨b, List.mem_cons_of_mem _ hb, h⟩).elim
    · exact hw.elim
  · obtain ⟨h1, h2⟩ := mem_without.mp hb
    rcases hw with hw | ⟨r, hr, hw⟩ | hw
    · exact hk.own_ps H h1 hq hw
    · exact h2 (live_eq hlk (hk.own.live b h1) (hk.own.live r (hold r hr)) hq hw ▸ hr)
    · exact hw
  · rw [show pb.blocks.drop ((hdrOf pb.proof).block 1).length = rest by rw [hsp1, List.drop_left]]
    exact h2.2.trans (hsp2 _)

end

end ProverAsm.Whir.Rec.Commit
