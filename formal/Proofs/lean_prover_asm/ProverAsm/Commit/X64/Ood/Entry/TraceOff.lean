module

public import ProverAsm.Commit.X64.Ood.Entry.FromDrop
public import ProverAsm.Contract.Layout.BuildCallees
public import ProverAsm.Commit.X64.Keep.ImageSource
import ProverAsm.Heavy

/-!
# The trace's blocks hold no byte that the commitment's facts speak of

`LendOff` is the premise of `drop_commit` on the trace's blocks at 2656.

- `TraceOff`: its parts on the pool, the scratches' lines and the static data. The rest follows from the runtime's own
  facts: a worker's thread-local words are in no live block (`TlsScratch`).
- `TraceOff.build`: it goes through code that dispatches, as `layout::build` does (118 to 2656).
- `TraceOff.lendOff`: with the pool ready, it gives `LendOff`.
- `lendOff_build`: `LendOff` at 2656 from `BuildPre` and `BuildPost`'s clauses. What remains: the trace has the same
  blocks as at the build's start (`hsame`: the code moves the trace's 224 bytes), and there its blocks are off the
  pool's memory and the static data (`hpool`, `hstat`).
-/

namespace ProverAsm.Commit.X64.Ood.Entry

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Ood
open ProverAsm.Commit.X64.Keep (dispatchStatics threadStatics)
open ProverAsm.Contract.Layout (traceBlocks BuildPre BuildArgs proveBuildLoc witnessBlocks vecBlock)
open ProverAsm.Transcript.X64Tier (inRange_add)
open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {m m' : MachineData} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K} {bs : List (BitVec 64 × Nat)} {d : DataMem}

/-- The static data that the commitment's facts speak of: the dispatcher's `IN_TASK` byte, the word of the claim's
vtable, the statics that a dispatch reads and that a thread writes, the constants, and what `ood_sample` reads. -/
def lateStat (sc : Scratches) : List (BitVec 64 × Nat) :=
  itR sc :: claimOnceSlot :: (dispatchStatics ++ threadStatics ++ (commitConsts ++ oodRo))

/-- **The blocks `bs` are off** the pool's memory and its threads' records, the scratches' lines and the static data. -/
structure TraceOff (σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (bs : List (BitVec 64 × Nat))
    (d : DataMem) : Prop where
  pool : ∀ q, InRegions bs q → ¬ PoolMem pool wp T d q ∧ ∀ i, 0 < i → i < T → ¬ InRange (σ.thr i) threadBytes q
  lines : ∀ q, InRegions bs q → ∀ i < T, ¬ InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q
  stat : ∀ q, InRegions bs q → ¬ InRegions (lateStat sc) q ∧ ¬ ThreadRo q

/-- **`TraceOff` goes through code that dispatches**, if the code frees no byte of the blocks. -/
theorem TraceOff.build {freed : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat}
    (h : TraceOff σ T pool wp sc bs m.dmem) (hD : DispatchRt rt σ σ' pool wp cell T sc freed lines' m m')
    (hla : LiveApart σ m.dmem) (hl : ∀ b ∈ bs, b ∈ σ.live) (hf : ∀ q, InRegions bs q → ¬ InRegions freed q) :
    TraceOff σ' T pool wp { sc with lines := lines' } bs m'.dmem := by
  obtain ⟨-, -, -, h4, h5, -, -, h8⟩ := hD
  refine ⟨fun q hq => ⟨fun hp => ?_, fun i h0 hi hx => (h.pool q hq).2 i h0 hi (h8.2 ▸ hx)⟩, fun q hq i hi hx => ?_,
    h.stat⟩
  · exact (h4 q hp).elim (h.pool q hq).1 fun ⟨i, h0, hi, hx⟩ => (h.pool q hq).2 i h0 hi hx
  · obtain ⟨b, hb, hin⟩ := id hq
    obtain ⟨j, hj, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
    rcases h5 i hi _ hx with (hx | hx | ⟨k, hk, hx⟩) | hx
    · exact hla.1 b (hl b hb) j hj hx
    · exact not_none_of_some ((hla.2.2 b (hl b hb)).1 j hj) hx
    · exact h.lines _ hq k hk hx
    · exact hf _ hq hx

/-- **`LendOff`** from `TraceOff` and the runtime's facts at one state. -/
theorem TraceOff.lendOff (h : TraceOff σ T pool wp sc bs m.dmem) (hP : PoolReady σ T pool wp cell sc m.dmem)
    (hl : ∀ b ∈ bs, b ∈ σ.live) (hst : ∀ q, InRegions bs q → ¬ scratchRet m S q)
    (hmsg : ∀ q, InRegions bs q → ¬ InRange (proveCommitLoc.msg m) (8 * msg.length) q) :
    LendOff σ S T pool wp cell sc msg bs m := by
  have htls := fun i hi => hP.1.2.2.2.1 i hi
  have hT : 0 < T := by
    obtain ⟨_, _, -, -, -, -, h1⟩ := hP.1.1
    exact h1
  have hword : ∀ {q}, InRegions bs q → ∀ i < T,
      ¬ (InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q ∨ ThreadWord sc.tbs i q) :=
    fun ⟨b, hb, hin⟩ i hi hx =>
    (htls i hi).2.2.2.2.2.2 _ hx b (hl b hb) hin
  have hstat : ∀ {q r}, InRegions bs q → r ∈ lateStat sc → InRange r.1 r.2 q → False := fun hq hr hx =>
    (h.stat _ hq).1 ⟨_, hr, hx⟩
  have hD : ∀ {r}, r ∈ dispatchStatics ++ threadStatics ++ (commitConsts ++ oodRo) → r ∈ lateStat sc := fun hr =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)
  have hdisp : ∀ {r}, r ∈ dispatchStatics → r ∈ lateStat sc := fun hr =>
    hD (List.mem_append_left _ (List.mem_append_left _ hr))
  refine ⟨hl, hst, fun q hq ⟨r, hr, hx⟩ => ?_, fun q hq hx => ?_, fun _ q hq => (h.stat q hq).2,
    fun q hq ⟨r, hr, hx⟩ => ?_⟩
  · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
    have hi := List.mem_range.mp hi
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hword hq i hi (.inl hx)
    · obtain rfl := List.mem_singleton.mp hr
      exact h.lines q hq i hi hx
  · rcases hx with (hx | hx | hx | hx | hx) | ⟨i, hi, ⟨hT2, h0, hw, hx⟩ | hx⟩ | ⟨hT2, hx⟩
    · exact (h.pool q hq).1 hx
    · exact hstat hq (hdisp List.mem_cons_self) hx
    · exact hstat hq (hdisp (List.mem_cons_of_mem _ List.mem_cons_self)) hx
    · rw [hP.1.2.2.2.2.1] at hx
      exact hword hq 0 hT (.inr (.inl hx))
    · exact hstat hq (hdisp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hx
    · have hlive : PoolLive σ pool wp T m.dmem := hP.1.2.2.2.2.2.2.1 hT2
      rw [(hlive.2.2.2 i h0 hi).2.2 hw] at hx
      exact (h.pool q hq).2 i h0 hi hx
    · exact hword hq i hi (.inr (.inl hx))
    · rcases hx with ⟨i, h0, hi, hx | ⟨l, hl', hx⟩⟩ | ⟨l, hl', hx⟩
      · exact (h.pool q hq).2 i h0 hi hx
      · exact hword hq i hi (.inr (.inr ⟨h0, l, hl', hx⟩))
      · exact hstat hq (hD (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨l, hl', rfl⟩)))) hx
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hmsg q hq hx
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact hstat hq List.mem_cons_self hx
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact hstat hq (List.mem_cons_of_mem _ List.mem_cons_self) hx
        · rcases List.mem_cons.mp hr with rfl | hr
          · exact hstat hq (hdisp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hx
          · exact hstat hq (hD (List.mem_append_right _ hr)) hx

/-- **`LendOff` at 2656** from `layout::build`'s contract: `hpre` is its precondition at 118, `hD`, `hreg`, `hlive` and
`hfresh` are clauses of `BuildPost` (`Fresh` gives the form of `hfresh`), and `hcap` is a part of its `WitnessAt`: a
`Vec`'s length is within its capacity.

Open premises. `hsame`: the trace at `536(%rsp)` has the blocks that it has at 118. `hpool`, `hstat`: at 118 these
blocks are off the pool's memory and the static data. -/
theorem lendOff_build {tb : BitVec 64} {a : BuildArgs} {lines' : Nat → BitVec 64 × Nat}
    (hpre : BuildPre rt S σ T pool wp cell tb sc proveBuildLoc a m) (hrsp : rspOf m' = rspOf m)
    (hD : DispatchRt rt σ σ' pool wp cell T sc a.taken lines' m m')
    (hreg : Regions σ' m' S ((frameAt m' 536, 224) :: traceBlocks m'.dmem (frameAt m' 536)))
    (hlive : ∀ b ∈ traceBlocks m'.dmem (frameAt m' 536), b ∈ σ'.live)
    (hfresh : ∀ b ∈ witnessBlocks m'.dmem (frameAt m 1824),
      Handed S σ σ' (InRegions (sc.blocks T)) m m' b.1 b.2 ∧ b ∈ σ'.live)
    (hcap : msg.length ≤ frameWord m' 1824)
    (hsame : traceBlocks m'.dmem (frameAt m' 536) = traceBlocks m.dmem (off (proveBuildLoc.exec m) 56))
    (hpool : ∀ q, InRegions (traceBlocks m.dmem (off (proveBuildLoc.exec m) 56)) q → ¬ PoolMem pool wp T m.dmem q ∧
      ∀ i, 0 < i → i < T → ¬ InRange (σ.thr i) threadBytes q)
    (hstat : ∀ q, InRegions (traceBlocks m.dmem (off (proveBuildLoc.exec m) 56)) q →
      ¬ InRegions (lateStat sc) q ∧ ¬ ThreadRo q) :
    LendOff σ' S T pool wp cell { sc with lines := lines' } msg (traceBlocks m'.dmem (frameAt m' 536)) m' := by
  obtain ⟨-, -, -, hRt, -, -, -, -, -, -, -, -, hlv, hrs, -, -, hscr, -⟩ := hpre
  have hla := hRt.2.2.1
  have hla' : LiveApart σ' m'.dmem := hD.1.2.1
  have hlt : ∀ b ∈ traceBlocks m.dmem (off (proveBuildLoc.exec m) 56), b ∈ σ.live := fun b hb =>
    hlv b (List.mem_append_right _ hb)
  have hstk : ∀ q, InRegions (traceBlocks m'.dmem (frameAt m' 536)) q → ¬ scratchRet m' S q :=
    fun q ⟨b, hb, hq⟩ hs => by
      have ho := (hreg.1 b (List.mem_cons_of_mem _ hb)).1
      have hok : NoWrap (rspOf m' - BitVec.ofNat 64 S) (S + 8) := by
        have h1 := hRt.1.1
        have h2 := hRt.1.2.1
        unfold NoWrap
        rw [hrsp, Fragment.sub_toNat h1]
        omega
      exact Fragment.not_apart ho.1 hok hq hs ho.2
  have h0 : TraceOff σ T pool wp sc (traceBlocks m.dmem (off (proveBuildLoc.exec m) 56)) m.dmem := by
    refine ⟨hpool, fun q ⟨b, hb, hq⟩ i hi hx => ?_, hstat⟩
    exact hscr q ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hx⟩
      ⟨b, List.mem_append_left _ (List.mem_append_right _ hb), hq⟩
  have h1 := h0.build hD hla hlt fun q ⟨b, hb, hq⟩ ⟨f, hf, hx⟩ => by
    have hp := (List.pairwise_append.mp (List.pairwise_append.mp hrs.2).1).2.2 f (List.mem_append_right _ hf) b hb
    exact Fragment.not_apart (hla.2.2 f (hlv f (List.mem_append_left _ hf))).2.1 (hla.2.2 b (hlt b hb)).2.1 hx hq hp
  rw [← hsame] at h1
  refine h1.lendOff hD.2.2.1 hlive hstk fun q ⟨b, hb, hq⟩ hx => ?_
  have hf := hfresh (vecBlock m'.dmem (frameAt m 1824) 8) (List.mem_append_left _ (List.mem_append_left _
    List.mem_cons_self))
  have hfr : ∀ o, frameAt m o = frameAt m' o := fun o => by unfold frameAt; rw [hrsp]
  have hne : vecBlock m'.dmem (frameAt m 1824) 8 ≠ b := fun he => by
    have hb0 := hsame ▸ hb
    obtain ⟨hm0, -, -, -, hp0, -⟩ := hla.2.2 b (hlt b hb0)
    have hin : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 0) := inRange_add _ hp0
    rw [he] at hf
    rcases (hf.1.2.2 0 hp0).1 with h | h | ⟨r, hr, hx⟩
    · exact hla.1 b (hlt b hb0) 0 hp0 h
    · exact not_none_of_some (hm0 0 hp0) h
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      exact h0.lines _ ⟨b, hb0, hin⟩ i (List.mem_range.mp hi) hx
  have hap := @List.Pairwise.forall _ _ _ ⟨fun _ _ h ↦ Or.symm h⟩ hla'.2.1 _ hf.2 _ (hlive b hb) hne
  refine Fragment.not_apart (hla'.2.2 _ hf.2).2.1 (hla'.2.2 b (hlive b hb)).2.1 ?_ hq hap
  have hp : (vecBlock m'.dmem (frameAt m 1824) 8).1 = proveCommitLoc.msg m' := by
    show BitVec.ofNat 64 (wordOf m'.dmem (off (frameAt m 1824) 8) 8) = BitVec.ofNat 64 (frameWord m' 1832)
    rw [show off (frameAt m 1824) 8 = frameAt m' 1832 by
      rw [hfr]
      exact addr_add _ 1824 8]
    rfl
  have hn : (vecBlock m'.dmem (frameAt m 1824) 8).2 = 8 * frameWord m' 1824 := by
    show 8 * wordOf m'.dmem (frameAt m 1824) 8 = 8 * wordOf m'.dmem (frameAt m' 1824) 8
    rw [hfr]
  show InRange (vecBlock m'.dmem (frameAt m 1824) 8).1 (vecBlock m'.dmem (frameAt m 1824) 8).2 q
  rw [hp, hn]
  exact Nat.lt_of_lt_of_le hx (Nat.mul_le_mul_left 8 hcap)

end

end

#guard_axioms TraceOff.build
#guard_axioms TraceOff.lendOff
#guard_axioms lendOff_build

end ProverAsm.Commit.X64.Ood.Entry
