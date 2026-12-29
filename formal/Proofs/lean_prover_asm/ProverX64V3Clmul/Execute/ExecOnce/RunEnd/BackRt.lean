module

public import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.OkRun
public import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.Back
public import ProverX64V3Clmul.Execute.ExecOnce.EntryShared
public import ProverX64V3Clmul.Execute.ExecOnce.CallReal
public import ProverAsm.Runtime.SharedAlloc
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the runtime at the return of the run

The run dispatches jobs, so its contract is at the real runtime (`SharedStep`), and `execute_once` is walked at the runtime that
owns the shared memory (`onceCall`).

- `OnceBack`: what the run leaves, in `SharedStep`'s words: the call's blocks `bl0` taken, the blocks `bl1` handed back;
- `block_new`: a block of the function's was no live block of the entry;
- **`rtX_back`**: `RtX` at the return, with the blocks `bl1` and those of the function's that the run did not take.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Model.End ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverX64V3Clmul.Execute.SegRun (Fr inRange_addr)
open ProverX64V3Clmul.Execute.WalkMem (WalkW)

@[expose] public section

/-- **What the run leaves** from `d` (the runtime at `r`, the shared memory `H`) to `d'` (at `r'`, `H'`): `SharedStep` with the
objects written and the blocks `bl0` taken; the blocks `bl1` live, apart, none of the shared memory, each one of `bl0` or of bytes that the
runtime could hand out. -/
structure OnceBack [Kraken.Labels] (V : ExecVocab) (rt : Runtime) (S : Nat) (r r' : RtState) (H H' : BitVec 64 → Prop)
    (bl0 bl1 : List Region) (d d' : MachineData) : Prop where
  step : SharedStep V rt S r r' H H' (WalkW d bl0) (fun b ↦ b ∈ bl0 ∨ V.frees r d.dmem H b) d d'
  live : ∀ b ∈ bl1, b ∈ r'.live ∧ ¬Meets H' b
  src : ∀ b ∈ bl1, b ∈ bl0 ∨ ∀ i < b.2, Source r d (fun b ↦ b ∈ bl0 ∨ V.frees r d.dmem H b) (b.1 + BitVec.ofNat 64 i)
  disj : ProverAsm.Statement.TranscriptTier.Disjoint bl1

open Classical in
/-- The runtime's live blocks that are none of the function's. -/
noncomputable def othersOf (σ : RtState) (bl : List Region) : List Region := σ.live.filter fun b ↦ decide (b ∉ bl)

end

public section

variable [Host] {c : Call}

/-- **A block of the function's was no live block of the entry.** -/
theorem block_new (he : Entry c) {σ' : RtState} {B : List Region} {d : MachineData} (hrt : c.fr.RtNow σ' B d) {b : Region}
    (hb : b ∈ B) : b ∉ c.σ.live := fun hl ↦ by
  have hla := he.ok.2.2.1
  have hpos := (hla.2.2 b hl).2.2.2.2.1
  rcases hrt.heapish hb 0 hpos with h | h
  · exact hla.1 b hl 0 hpos h
  · have hm := (hla.2.2 b hl).1 0 hpos
    rw [Option.isNone_iff_eq_none.mp h] at hm
    cases hm

variable {V : ExecVocab} {rt : Runtime} {r r' : RtState} {H H' : BitVec 64 → Prop} {B0 F L rest bl1 : List Region}
  {d d' : MachineData}

/-- **The runtime after the run**, as `execute_once` sees it: `bl1` and the function's other blocks `rest`. `Sh`: a state of the shared memory that holds there; it may
say more than `V.Sh`. -/
theorem rtX_back (he : Entry c) (hd : c.fr.Keeps d)
    (hrt : c.fr.RtNow (view r H fun _ ↦ False) B0 d) (hb : CallBlks c B0 F L) (hB : B0.Perm (F ++ rest)) (hN : B0.Nodup)
    (hs : V.Sh.At r d.dmem H) (hla : LiveApart r d.dmem) (h : OnceBack V rt c.S r r' H H' (F ++ L) bl1 d d')
    {Sh : Shared} (hsh : Sh.At r' d'.dmem H') :
    RtPostRel (sharedRt rt V.Sh (fun _ ↦ False) fun _ ↦ True) c.S (view r H fun _ ↦ False) (view r' H' fun _ ↦ False) (WalkW d (F ++ L)) (InRegions (F ++ L)) d d' ∧
      RtX c (InRegions L) ⟨sharedRt rt Sh (fun _ ↦ False) fun _ ↦ True, othersOf (view r' H' fun _ ↦ False) (bl1 ++ rest)⟩
        (view r' H' fun _ ↦ False) (bl1 ++ rest) d' ∧
      (∀ b ∈ c.σ.live, b ∉ L → b ∈ othersOf (view r' H' fun _ ↦ False) (bl1 ++ rest)) ∧
      ∀ b ∈ othersOf (view r' H' fun _ ↦ False) (bl1 ++ rest), b ∈ c.σ.live ∨
        ∀ i < b.2, c.fr.Heapish (b.1 + BitVec.ofNat 64 i) ∨ InRegions L (b.1 + BitVec.ofNat 64 i) := by
  have hW : ∀ b ∈ F ++ L, ∀ p, InRange b.1 b.2 p → WalkW d (F ++ L) p := fun b hb p hp ↦
    ⟨b, List.mem_append_right _ hb, hp⟩
  have hpost := h.step.toPost hs (K := fun _ ↦ False) (P := fun _ ↦ True) fixed_plain hW
  have hFLv : ∀ b ∈ F ++ L, b ∈ (view r H fun _ ↦ False).live := fun b hb' ↦
    (hrt.live b).mpr ((List.mem_append.mp hb').imp (hb.sub b) (hb.lan b))
  have hFl : ∀ b ∈ F ++ L, b ∈ r.live := fun b hb' ↦ (mem_view.mp (hFLv b hb')).1
  have hrest : ∀ b ∈ rest, b ∈ B0 := fun b hb' ↦ hB.mem_iff.mpr (List.mem_append_right _ hb')
  have hNr := hB.nodup_iff.mp hN
  have hrF : ∀ b ∈ rest, b ∉ F ++ L := fun b hb' hx ↦ by
    rcases List.mem_append.mp hx with hx | hx
    · exact List.disjoint_of_nodup_append hNr hx hb'
    · exact block_new he hrt (hrest b hb') (hb.lan b hx)
  have hvl := hrt.at'.2.1
  -- a byte that the run could hand out
  have hsrcb : ∀ p, Source (view r H fun _ ↦ False) d (· ∈ F ++ L) p → c.fr.Heapish p ∨ InRegions L p := fun p hp ↦ by
    rcases hp with hp | hp | ⟨b, hb', hin⟩
    · exact .inl (hrt.own p hp)
    · rcases KeptRel.isNoneRt (R := c.fr.σ.own) hd hp with h | h
      · exact .inl (.inl h)
      · exact .inl (.inr h)
    · rcases List.mem_append.mp hb' with hx | hx
      · obtain ⟨i, hi, rfl⟩ := inRange_addr hin
        exact .inl (hrt.heapish (hb.sub b hx) i hi)
      · exact .inr ⟨b, hx, hin⟩
  have hlive : ∀ b ∈ bl1 ++ rest, b ∈ (view r' H' fun _ ↦ False).live := fun b hb' ↦ by
    rcases List.mem_append.mp hb' with hx | hx
    · exact mem_view.mpr (h.live b hx)
    · exact h.step.keepsView hs hla hFl ((hrt.live b).mpr (.inl (hrest b hx))) (hrF b hx)
  have hpos1 : ∀ b ∈ bl1, 0 < b.2 := fun b hb' ↦
    (hpost.apart.2.2 b (hlive b (List.mem_append_left _ hb'))).2.2.2.2.1
  have hsrcv : ∀ b ∈ bl1, b ∈ F ++ L ∨ ∀ i < b.2,
      Source (view r H fun _ ↦ False) d (· ∈ F ++ L) (b.1 + BitVec.ofNat 64 i) := fun b hb' ↦
    (h.src b hb').imp_right fun hx i hi ↦ source_view hs (hx i hi)
  -- a block that is handed back and was live is one that the run took
  have cross : ∀ b ∈ bl1, b ∈ (view r H fun _ ↦ False).live → b ∈ F ++ L := fun b hb1 hv ↦ by
    rcases hsrcv b hb1 with hx | hx
    · exact hx
    · have hp := hpos1 b hb1
      rcases hx 0 hp with hx | hx | ⟨b', hb', hin⟩
      · exact absurd hx (hvl.1 b hv 0 hp)
      · exact absurd hx (isNone_absurd ((hvl.2.2 b hv).1 0 hp))
      · exact liveApart_eq hvl hv (hFLv b' hb') (inRange_add hp) hin ▸ hb'
  have hnd : (bl1 ++ rest).Nodup := by
    refine List.nodup_append.mpr ⟨?_, (List.nodup_append.mp hNr).2.1, fun b hb1 b' hb2 e ↦ ?_⟩
    · refine h.disj.2.imp_of_mem fun {a b} ha hb' hap e ↦ ?_
      subst e
      have := hpos1 a ha
      unfold Apart at hap
      omega
    · subst e
      exact hrF b hb2 (cross b hb1 ((hrt.live b).mpr (.inl (hrest b hb2))))
  refine ⟨hpost,
    { at' := ⟨⟨r', H', d'.dmem, rfl, h.step.post.2.1, h.step.post.2.2.1, ⟨hsh, fixed_plain⟩, fun _ _ ↦ rfl⟩, hpost.apart, hpost.got⟩
      own := fun p hp ↦ hsrcb p (h.step.ownView hs hp)
      live := fun b ↦ ?_
      sep := fun b hb' hx ↦ ?_
      nodup := hnd
      src := fun b hb' i hi ↦ ?_
      hole := hrt.hole.trans h.step.hole
      threads := hrt.threads.trans hpost.threads }, fun b hb' hn ↦ ?_, fun b hb' ↦ ?_⟩
  · refine ⟨fun hx ↦ ?_, fun hx ↦ hx.elim (hlive b) fun hx ↦ (List.mem_filter.mp hx).1⟩
    by_cases hm : b ∈ bl1 ++ rest
    · exact .inl hm
    · exact .inr (List.mem_filter.mpr ⟨hx, decide_eq_true hm⟩)
  · exact of_decide_eq_true (List.mem_filter.mp hx).2 hb'
  · rcases List.mem_append.mp hb' with hx | hx
    · rcases hsrcv b hx with hy | hy
      · exact hsrcb _ (.inr (.inr ⟨b, hy, inRange_add hi⟩))
      · exact hsrcb _ (hy i hi)
    · exact .inl (hrt.heapish (hrest b hx) i hi)
  · -- a live block of the entry that the run did not take
    have hv := (hrt.live b).mpr (.inr hb')
    have hnb : b ∉ B0 := fun hx ↦ block_new he hrt hx hb'
    have hnF : b ∉ F ++ L := fun hx ↦ (List.mem_append.mp hx).elim (fun hx ↦ hnb (hb.sub b hx)) hn
    refine List.mem_filter.mpr ⟨h.step.keepsView hs hla hFl hv hnF, decide_eq_true fun hx ↦ ?_⟩
    exact (List.mem_append.mp hx).elim (fun hx ↦ hnF (cross b hx hv)) fun hx ↦ hnb (hrest b hx)
  · -- any other live block
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hb'
    have h2 := of_decide_eq_true h2
    obtain ⟨h3, -⟩ := mem_view.mp h1
    rcases h.step.live b h3 with hx | hx
    · by_cases hm : Meets H b
      · exact .inr fun i hi ↦ .inl (hrt.own _ (.inr (.inl (.inr ⟨b, hx, hm, inRange_add hi⟩))))
      · rcases (hrt.live b).mp (mem_view.mpr ⟨hx, hm⟩) with hy | hy
        · rcases List.mem_append.mp (hB.mem_iff.mp hy) with hz | hz
          · exact .inr fun i hi ↦ .inl (hrt.heapish hy i hi)
          · exact absurd (List.mem_append_right _ hz) h2
        · exact .inl hy
    · exact .inr fun i hi ↦ hsrcb _ (source_view hs (hx i hi))

#guard_axioms rtX_back

end

end ProverX64V3Clmul.Execute.ExecOnce
