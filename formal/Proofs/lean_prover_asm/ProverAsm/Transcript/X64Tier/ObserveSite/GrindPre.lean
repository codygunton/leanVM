module

public import ProverAsm.Contract.Prove.GrindSite
public import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Transcript.X64Tier.Grind.Entry
import ProverAsm.Commit.X64.Ood.Entry.Quiet
import ProverAsm.Commit.X64.Ood.Inv
import ProverAsm.Commit.X64.Ood.Eval
import ProverAsm.Heavy

/-!
# `GrindPre` goes through a step of the transcript

**`grindPre_step`**: where a call of `grind` would meet its precondition, it meets it after a step of the transcript too
(`TrStep`), for the `ProverState` that the step leaves, if the step writes nothing else that `grind` or the pool's
threads use (`GrindHeld`). A byte of `GrindHeld` keeps its value, is still none of the runtime's and is in no block of
the `ProverState` (`keep`); the pool stays ready (`PoolReady.of_agree_lines`).
-/

namespace ProverAsm.Transcript.X64Tier.ObserveSite

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.GrindSite
open ProverAsm.Statement (tableRegions TablesAt vtableRegions dispatchVtables RodataSafe)
open ProverAsm.Statement.Keccak (firstNonceTables)
open ProverAsm.Statement.Commit.X64 (Scratches PoolReady ScratchPre DispatchRt)
open ProverAsm.Commit.X64.Ood (inScratch_regions)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {tb cell : BitVec 64} {σ σ' : RtState} {T : Nat} {p wp : BitVec 64}
  {sc : Scratches} {sponge sponge' : Sponge} {proof proof' : List UInt8} {openings : List (List UInt8)} {h : PsHeap}
  {pv : VecHdr} {mc d : MachineData} {W F : BitVec 64 → Prop}

/-- What `grind` reads, or the pool's threads use, is data memory, none of the runtime's, off the call's stack, the
`ProverState` and its blocks. -/
theorem held_facts (hpre : GrindPre rt S tb cell σ T p wp sc sponge proof openings h mc) {q : BitVec 64}
    (hq : GrindHeld p wp T tb cell sc σ mc.dmem q) :
    (mc.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ scratchRet mc (grindStack S) q ∧ ¬ InRange (reg mc .rdi) psSize q ∧
      ¬ InRegions h.blocks q := by
  obtain ⟨⟨-, -, ⟨-, -, hla, -, -, -⟩, -, hdisj, hno, -⟩, -, htab, -, -, hnp, hready, -, -, -, -, hscr, -, htm, -, -,
    hit, -, -, -, hvp, hsh, hro, hstart, hwid, -⟩ := hpre
  have hstk : ∀ {a}, scratchRet mc (grindStack S) a → InRange (stackRegion mc (grindStack S)).1
      (stackRegion mc (grindStack S)).2 a := fun h => h
  rcases hq with hq | hq | ⟨hT, hq⟩ | hq | hq
  · obtain ⟨h1, h2⟩ := hsh q hq
    refine ⟨?_, h2, fun h => h1 ⟨stackRegion mc (grindStack S), by simp, hstk h⟩,
      fun h => h1 ⟨(reg mc .rdi, psSize), by simp, h⟩,
      fun ⟨b, hb, h⟩ => h1 ⟨b, by simp [hb], h⟩⟩
    have hw : ∀ {a : BitVec 64} {n v : Nat}, ProverAsm.Runtime.WordAt mc.dmem a n v → InRange a n q →
        (mc.dmem.get? q).isSome := fun hv hin => by
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
      exact hv.1 i hi
    rcases hq with (hq | hq | hq) | hq
    · refine PoolReady.reads_mapped hready (.inl ?_)
      rcases hq with hq | hq | hq | hq
      · exact .inl hq
      · exact .inr (.inl hq)
      · exact .inr (.inr (.inl hq))
      · exact .inr (.inr (.inr (.inl hq)))
    · obtain ⟨v, hv, -⟩ := hnp
      exact hw hv hq
    · exact hw hit hq
    · rcases hq with ⟨i, hi, ⟨hT, h0, ho, hq⟩ | hq⟩ | ⟨hT, hq⟩
      · rw [((hready.1.2.2.2.2.2.2.1 hT).2.2.2 i h0 hi).2.2.1 ho] at hq
        exact (hstart hT).1 q (.inl (.inl ⟨i, h0, hi, .inl hq⟩))
      · exact (PoolReady.tlsByte hready hi (.inr (.inl hq))).1
      · exact (hstart hT).1 q (.inl hq)
  · obtain ⟨h1, h2⟩ := hro q hq
    refine ⟨?_, h2, fun h => h1 ⟨stackRegion mc (grindStack S), by simp, hstk h⟩,
      fun h => h1 ⟨(reg mc .rdi, psSize), by simp, h⟩,
      fun ⟨b, hb, h⟩ => h1 ⟨b, by simp [hb], h⟩⟩
    rcases hq with hq | hq
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
      exact (hvp _ (List.mem_singleton_self _)).1 i hi
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
      exact htm i hi
  · obtain ⟨h1, h2, -⟩ := hwid hT q hq
    exact ⟨(hstart hT).1 q (.inr hq), h2, fun h => h1 ⟨stackRegion mc (grindStack S), by simp, hstk h⟩,
      fun h => h1 ⟨(reg mc .rdi, psSize), by simp, h⟩,
      fun ⟨b, hb, h⟩ => h1 ⟨b, by simp [hb], h⟩⟩
  · obtain ⟨r, hr, hin⟩ := hq
    have hnw : ∀ x ∈ stackRegion mc (grindStack S) :: tableRegions firstNonceTables ++
        (reg mc .rdi, psSize) :: h.blocks, NoWrap x.1 x.2 := hdisj.1
    have hpw := hdisj.2
    rw [List.cons_append] at hpw
    have h1 := (List.pairwise_cons.mp hpw).1 r (List.mem_append_left _ hr)
    have h2 := (List.pairwise_append.mp (List.pairwise_cons.mp hpw).2).2.2 r hr
    have hr' := hnw r (by simp [hr])
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
    refine ⟨?_, hno _ ⟨r, List.mem_cons_of_mem _ hr, hin⟩, ?_, ?_, ?_⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      exact (htab t ht).2.1 i hi
    · exact not_inRange_of_apart h1.symm hr' (hnw (stackRegion mc (grindStack S)) (by simp)) hi
    · exact not_inRange_of_apart (h2 _ List.mem_cons_self) hr' (hnw (reg mc .rdi, psSize) (by simp)) hi
    · rintro ⟨b, hb, hb'⟩
      exact not_inRange_of_apart (h2 b (List.mem_cons_of_mem _ hb)) hr' (hnw b (by simp [hb])) hi hb'
  · have h1 := hscr q hq
    have h2 := ProverAsm.Commit.X64.Ood.Entry.scratch_safe hla hready hq
    exact ⟨h2.1, h2.2, fun h => h1 ⟨stackRegion mc (grindStack S), by simp, hstk h⟩,
      fun h => h1 ⟨(reg mc .rdi, psSize), by simp, h⟩,
      fun ⟨b, hb, h⟩ => h1 ⟨b, by simp [hb], h⟩⟩

/-- **A byte of data memory that is neither the runtime's nor in the proof's block** stays both after a step. -/
theorem _root_.ProverAsm.Contract.GrindSite.TrStep.safe {ps : BitVec 64} {dm dm' : DataMem}
    (hs : TrStep rt W ps h σ dm σ' pv dm') (q : BitVec 64) (h1 : (dm.get? q).isSome) (h2 : ¬ σ.own q)
    (h3 : ¬ InRegions (h.proof.block 1) q) : (dm'.get? q).isSome ∧ ¬ σ'.own q ∧ ¬ InRegions (pv.block 1) q := by
  have hn : ¬ (σ.own q ∨ (dm.get? q).isNone ∨ InRegions (h.proof.block 1) q) := by
    rintro (h | h | h)
    · exact h2 h
    · exact not_none_of_some h1 h
    · exact h3 h
  refine ⟨hs.kept q (fun h => h.elim h2 h3) h1, fun ho => hn (hs.own q ho), fun ⟨b, hb, hin⟩ => ?_⟩
  rcases hs.block with he | he
  · exact h3 ⟨b, he ▸ hb, hin⟩
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
    exact hn (he b hb i hi)

/-- **`GrindPre` after a step of the transcript**, and what `grind` uses then it used before the step too. -/
theorem grindPre_step_held (htb : sc.tbs 0 = tb) (hpre : GrindPre rt S tb cell σ T p wp sc sponge proof openings h mc)
    (hs : TrStep rt W (reg mc .rdi) h σ mc.dmem σ' pv d.dmem) (hW : ∀ q, W q → scratchRet mc (grindStack S) q ∨ F q)
    (hF : ∀ q, F q → ¬ GrindHeld p wp T tb cell sc σ mc.dmem q)
    (hps' : ProverStateAt σ' d.dmem (reg mc .rdi) sponge' proof' openings { h with proof := pv })
    (hgr' : sponge'.ground = none) (hdf' : d.df = false) (hrsp : rspOf d = rspOf mc)
    (hrdi : reg d .rdi = reg mc .rdi) :
    GrindPre rt S tb cell σ' T p wp sc sponge' proof' openings { h with proof := pv } d ∧
      ∀ q, GrindHeld p wp T tb cell sc σ' d.dmem q → GrindHeld p wp T tb cell sc σ mc.dmem q := by
  let H := GrindHeld p wp T tb cell sc σ mc.dmem
  have hf := fun {q} (hq : H q) => held_facts hpre hq
  obtain ⟨⟨hdf, hal, ⟨hst, hinv, hla, hsr, hgot, hgo⟩, hps, hdisj, hno, hgp⟩, hrc, htab, htg, hgr, hnp,
    hready, hpp, htnw, hpnw, hgnw, hscr, hvt, htm, htn, hto, hit, hitt, hitg, hitv, hvp, hsh, hro,
    hstart, hwid, hlate⟩ := hpre
  -- the proof's old and new blocks among the state's
  have hold : ∀ q, InRegions (h.proof.block 1) q → InRegions h.blocks q := fun q ⟨b, hb, hin⟩ =>
    ⟨b, List.mem_append_left _ (List.mem_append_left _ hb), hin⟩
  have hblk' : ∀ b ∈ ({ h with proof := pv } : PsHeap).blocks, b ∈ pv.block 1 ∨ b ∈ h.blocks := fun b hb => by
    simp only [PsHeap.blocks, List.mem_append] at hb ⊢
    rcases hb with (hb | hb) | hb
    · exact .inl hb
    · exact .inr (.inl (.inr hb))
    · exact .inr (.inr hb)
  have hsafe := hs.safe
  have keep : ∀ q, H q → d.dmem.get? q = mc.dmem.get? q ∧
      (d.dmem.get? q).isSome ∧ ¬ σ'.own q ∧ ¬ InRegions ({ h with proof := pv } : PsHeap).blocks q := fun q hq => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hf hq
    have h6 := hsafe q h1 h2 fun h => h5 (hold q h)
    refine ⟨hs.same q ?_, h6.1, h6.2.1, fun ⟨b, hb, hin⟩ => ?_⟩
    · rintro (h | h | h | h | h)
      · exact h2 h
      · exact not_none_of_some h1 h
      · exact (hW q h).elim h3 fun h => hF q h hq
      · exact h4 h
      · exact h5 (hold q h)
    · exact (hblk' b hb).elim (fun hb => h6.2.2 ⟨b, hb, hin⟩) fun hb => h5 ⟨b, hb, hin⟩
  have word : ∀ {a : BitVec 64} {n v : Nat}, ProverAsm.Runtime.WordAt mc.dmem a n v →
      (∀ q, InRange a n q → H q) → ProverAsm.Runtime.WordAt d.dmem a n v :=
    fun hv hin => hv.of_agree fun i hi => (keep _ (hin _ (inRange_add _ hi))).1
  -- the kinds of bytes
  have kS : ∀ {q}, GrindShared p wp T tb cell mc.dmem q → H q := fun h => .inl (.inl h)
  have kW : ∀ {q}, WorkerMem σ wp T sc.tbs mc.dmem q → H q := fun h => .inl (.inr h)
  have kC : ∀ {q}, InRegions (sc.regions T) q → H q :=
    fun h => .inr (.inr (.inr (.inr h)))
  have kT : ∀ {q}, InRegions (tableRegions firstNonceTables) q → H q :=
    fun h => .inr (.inr (.inr (.inl h)))
  have kD : ∀ {q}, DispatchReads p wp T cell mc.dmem q → H q := fun h =>
    kS (h.panic_or_shared.elim (fun h => .inr (.inl h)) .inl)
  have kTW : ∀ {i}, i < T → ∀ {q}, ThreadWord sc.tbs i q → H q := fun {i} hi {q} hq => by
    rcases hq with hq | ⟨h0, l, hl, hq⟩
    · exact kW (.inl ⟨i, hi, .inr hq⟩)
    · exact kW (.inr ⟨by omega, .inl ⟨i, h0, hi, .inr ⟨l, hl, hq⟩⟩⟩)
  have kB : ∀ {i}, i < T → ∀ {q}, TlsByte sc i q → H q := fun {i} hi {q} hq =>
    hq.elim (fun h => kC (inScratch_regions hi (.inl h))) (kTW hi)
  have hnotold : ∀ {b : BitVec 64 × Nat} {q}, InRange b.1 b.2 q → H q →
      b ∉ h.proof.block 1 := fun hin hq hb => (hf hq).2.2.2.2 (hold _ ⟨_, hb, hin⟩)
  -- the pool is ready
  have hP' : PoolReady σ' T p wp cell sc d.dmem :=
    PoolReady.of_agree_lines hready hs.threads hs.liveApart (fun i hi q hq => (keep q (kTW hi hq)).2.1)
      (fun q hq _ => by
        rcases hq with hq | ⟨i, hi, hq⟩
        · exact (keep q (kD hq)).1
        · exact (keep q (kB hi (.inl hq))).1)
      (fun i hi hpos hb => (hs.live _).mpr (.inl ⟨hb, by
        have h0 : InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 (lineBlock (sc.lines i)).1 :=
          inRange_self (show 0 < lineBytes * (sc.lines i).2 from Nat.mul_pos (by decide) hpos)
        exact hnotold h0 (kC (inScratch_regions hi (.inr h0)))⟩))
      (fun b hb hq => (hs.live _).mpr (.inl ⟨hb, by
        rcases hq with ⟨q, hin, hq⟩ | ⟨i, h0, hi, rfl⟩
        · exact hnotold hin (kD (.inl hq))
        · have hin : InRange (σ.thr i) threadBytes (σ.thr i) := inRange_self (by decide)
          exact hnotold (b := (σ.thr i, threadBytes)) hin (kW (.inr ⟨by omega, .inl ⟨i, h0, hi, .inl hin⟩⟩))⟩))
      (fun q hq ho => absurd ho (by
        rcases hq with hq | ⟨i, hi, hq⟩
        · exact (keep q (kD (.inl hq))).2.2.1
        · exact (keep q (kB hi hq)).2.2.1))
      (fun b hb => ((hs.live b).mp hb).imp (·.1) fun hb i hi q hq hin =>
        (keep q (kB hi hq)).2.2.2 ⟨b, List.mem_append_left _ (List.mem_append_left _ hb), hin⟩)
      fun q ⟨i, _, hi, hin⟩ => (keep q (kTW hi (.inl hin))).1
  have hD : DispatchRt rt σ σ' p wp cell T sc (h.proof.block 1) sc.lines mc d := by
    refine ⟨⟨hs.inv, hs.liveApart, hs.got⟩, fun b hb _ hn => (hs.live b).mpr (.inl ⟨hb, hn⟩), hP', fun q hq => ?_,
      fun i hi q hq => .inl (.inr (.inr ⟨i, hi, hq⟩)), fun b hb hnb q hq => ?_, fun q hq => ?_, hs.threads⟩
    · exact .inl ((ProverX64V3Clmul.Runtime.poolMem_congr_of
        (fun hT _ hq => (keep _ (kD (.inl ⟨hT, .inr (.inl hq)⟩))).1) q).mp hq)
    · rcases (hs.live b).mp hb with hb | hb
      · exact absurd hb.1 hnb
      · rcases hs.block with he | he
        · exact .inr ⟨b, he ▸ hb, hq⟩
        · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
          rcases he b hb i hi with h | h | h
          · exact .inl (.inl h)
          · exact .inl (.inr (.inl h))
          · exact .inr h
    · rcases hs.own q hq with h | h | ⟨b, hb, h⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨b, List.mem_append_left _ hb, h⟩)
  -- shared bytes after the step are shared bytes before it
  have back : ∀ {q}, GrindShared p wp T tb cell d.dmem q ∨ WorkerMem σ' wp T sc.tbs d.dmem q →
      GrindShared p wp T tb cell mc.dmem q ∨ WorkerMem σ wp T sc.tbs mc.dmem q := fun {q} hq => by
    have hr : DispatchReads p wp T cell mc.dmem q ∨ WorkerMem σ wp T sc.tbs mc.dmem q →
        GrindShared p wp T tb cell mc.dmem q ∨ WorkerMem σ wp T sc.tbs mc.dmem q :=
      .imp_left fun h => h.panic_or_shared.elim (fun h => .inr (.inl h)) .inl
    rcases hq with ((hq | hq) | hq | hq) | hq
    · exact hr (ProverAsm.Commit.X64.Ood.shared_of_pool (ProverAsm.Commit.X64.Ood.pool_back hD (.inl hq)))
    · exact .inl (.inl (.inr hq))
    · exact .inl (.inr (.inl hq))
    · exact .inl (.inr (.inr hq))
    · exact hr (ProverAsm.Commit.X64.Ood.shared_back hD (.inr hq))
  have hstk : stackRegion d (grindStack S) = stackRegion mc (grindStack S) := by unfold stackRegion; rw [hrsp]
  have hscrR : ∀ q, scratchRet d (grindStack S) q ↔ scratchRet mc (grindStack S) q := fun q => by
    unfold scratchRet; rw [hrsp]
  -- the stack's, the state's and the tables' bytes
  have hdnw := hdisj.1
  have hdpw := hdisj.2
  rw [List.cons_append] at hdpw
  have hsub : ∀ b ∈ h.blocks, b ∈ (reg mc .rdi, psSize) :: h.blocks := fun b hb => List.mem_cons_of_mem _ hb
  have hap1 := (List.pairwise_cons.mp hdpw).1
  have hap2 := (List.pairwise_append.mp (List.pairwise_cons.mp hdpw).2)
  have hpsN : NoWrap (reg mc .rdi) psSize := hdnw (reg mc .rdi, psSize) (by simp)
  have hstkS : ∀ q, scratchRet mc (grindStack S) q →
      (d.dmem.get? q).isSome ∧ ¬ σ'.own q ∧ ¬ InRegions (pv.block 1) q := fun q hq => by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    refine hsafe _ (hst.2.2 i hi) (hsr _ hq) fun ⟨b, hb, hin⟩ => ?_
    have hb' : b ∈ h.blocks := List.mem_append_left _ (List.mem_append_left _ hb)
    exact not_inRange_of_apart (hap1 b (List.mem_append_right _ (hsub b hb')))
      (hdnw (stackRegion mc (grindStack S)) (by simp)) (hdnw b (by simp [hb'])) hi hin
  have hpsS : ∀ q, InRange (reg mc .rdi) psSize q → ¬ σ'.own q := fun q hq => by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    refine (hsafe _ (ProverStateAt.mapped hps _ List.mem_cons_self i hi) (hno _ ⟨_, List.mem_cons_self, hq⟩)
      fun ⟨b, hb, hin⟩ => ?_).2.1
    have hb' : b ∈ h.blocks := List.mem_append_left _ (List.mem_append_left _ hb)
    exact not_inRange_of_apart ((List.pairwise_cons.mp hap2.2.1).1 b hb') hpsN (hdnw b (by simp [hb'])) hi hin
  have hnew : ∀ b ∈ pv.block 1, 0 < b.2 ∧ NoWrap b.1 b.2 := fun b hb => by
    have := hs.liveApart.2.2 b ((hs.live b).mpr (.inr hb))
    exact ⟨this.2.2.2.2.1, this.2.1⟩
  have htpos : ∀ r ∈ tableRegions firstNonceTables, 0 < r.2 := fun r hr => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    have : ∀ t ∈ firstNonceTables, 0 < t.2.length := by decide +kernel
    exact this t ht
  have hcross : ∀ r ∈ stackRegion mc (grindStack S) :: tableRegions firstNonceTables,
      ∀ b ∈ (reg mc .rdi, psSize) :: ({ h with proof := pv } : PsHeap).blocks, Apart r.1 r.2 b.1 b.2 := by
    have h0 : ∀ r ∈ stackRegion mc (grindStack S) :: tableRegions firstNonceTables,
        ∀ b ∈ (reg mc .rdi, psSize) :: h.blocks, Apart r.1 r.2 b.1 b.2 := fun r hr b hb => by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hap1 b (List.mem_append_right _ hb)
      · exact hap2.2.2 r hr b hb
    intro r hr b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h0 r hr _ List.mem_cons_self
    rcases hblk' b hb with hb | hb
    · refine Fragment.apart_of_disjoint ?_ (hnew b hb).1 (hdnw r ?_) (hnew b hb).2 fun q h1 h2 => ?_
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact Nat.succ_pos _
        · exact htpos r hr
      · rcases List.mem_cons.mp hr with rfl | hr <;> simp [*]
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact (hstkS q h1).2.2 ⟨b, hb, h2⟩
        · exact (keep q (kT ⟨r, hr, h1⟩)).2.2.2 ⟨b, List.mem_append_left _ (List.mem_append_left _ hb), h2⟩
    · exact h0 r hr b (hsub b hb)
  -- off the regions, for a held byte
  have hoff : ∀ {q}, H q → ¬ InRegions (sc.regions T) q →
      ¬ InRegions (stackRegion mc (grindStack S) :: (reg mc .rdi, psSize) ::
        ({ h with proof := pv } : PsHeap).blocks ++ sc.regions T) q ∧ ¬ σ'.own q := fun {q} hq hn => by
    refine ⟨fun ⟨r, hr, hin⟩ => ?_, (keep q hq).2.2.1⟩
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact (hf hq).2.2.1 hin
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact (hf hq).2.2.2.1 hin
        · exact (keep q hq).2.2.2 ⟨r, hr, hin⟩
    · exact hn ⟨r, hr, hin⟩
  refine ⟨?_, fun q hq => hq.imp back id⟩
  unfold GrindPre PsCallPre
  dsimp only
  rw [hstk, hrdi]
  refine ⟨⟨hdf', by rw [hrsp]; exact hal, ⟨⟨by rw [hrsp]; exact hst.1, by rw [hrsp]; exact hst.2.1, fun i hi => ?_⟩,
    hs.inv, hs.liveApart, fun q hq => (hstkS q ((hscrR q).mp hq)).2.1, hs.got,
    fun l hl i hi hq => hgo l hl i hi ((hscrR _).mp hq)⟩,
    hps', ⟨fun r hr => ?_, ?_⟩, fun q ⟨r, hr, hin⟩ => ?_, hgp⟩, ?_, fun t ht => ?_, htg, hgr', ?_, hP',
    fun hT => ?_, htnw, hpnw, hgnw, fun q hq ⟨r, hr, hin⟩ => ?_, ⟨word hvt.1 fun q hq => ?_, hvt.2⟩,
    fun i hi => ?_, htn, word hto fun q hq => ?_, word hit fun q hq => kS (.inr (.inr hq)),
    fun hq => ?_, hitg, hitv, fun r hr => ?_,
    fun q hq => ?_, fun q hq => ?_, ?_, fun hT q hq => ?_, fun hT q hq => hlate hT q (lateMem_threads hs.threads hq)⟩
  · rw [hrsp]
    exact (hstkS _ (inRange_add _ hi)).1
  · rcases List.mem_append.mp hr with hr | hr
    · exact hdnw r (List.mem_append_left _ hr)
    · exact hps'.2.2.2.2.2.2.1 r hr
  · exact List.pairwise_append.mpr ⟨hdisj.2.sublist (List.sublist_append_left _ _), hps'.2.2.2.2.2.2.2, hcross⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hpsS q hin
    · exact (keep q (kT ⟨r, hr, hin⟩)).2.2.1
  · refine fun i hi => ((keep _ (kT ⟨_, Grind.rc_tables, inRange_add _ ?_⟩)).1).trans (hrc i hi)
    rwa [Grind.rcBytes_length] at hi
  · obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := htab t ht
    have hr : ((Kraken.label! t.1).toBitVec, t.2.length) ∈ tableRegions firstNonceTables :=
      List.mem_map.mpr ⟨t, ht, rfl⟩
    refine ⟨⟨fun i hi => ((keep _ (kT ⟨_, hr, inRange_add _ hi⟩)).1).trans (h1 i hi), h2⟩,
      fun i hi => (keep _ (kT ⟨_, hr, inRange_add _ hi⟩)).2.1, h4, ?_⟩
    unfold ProverAsm.Statement.stackOf at h5 ⊢
    rwa [hrsp]
  · obtain ⟨v, hv, h0⟩ := hnp
    exact ⟨v, word hv fun q hq => kS (.inr (.inl hq)), h0⟩
  · have := hP'.1.2.1 hT
    rwa [htb] at this
  · have h1 := hscr q hq
    rcases List.mem_append.mp hr with hr | hr
    · exact h1 ⟨r, List.mem_append_left _ hr, hin⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact h1 ⟨(reg mc .rdi, psSize), by simp, hin⟩
      · exact (keep q (kC hq)).2.2.2 ⟨r, hr, hin⟩
  · exact .inr (.inl (.inl (InRange.of_off hq (by decide) hvt.2)))
  · exact (keep _ (.inr (.inl (.inr (inRange_add _ hi))))).2.1
  · exact .inr (.inl (.inr (InRange.of_off (o := 8) hq (by decide) htn)))
  · rcases ProverAsm.Commit.X64.Ood.poolReads_back hD hq with hq | ⟨hT, hq⟩
    · exact hitt hq
    · refine (hready.2.2.2.1 hT).1 ?_
      rwa [htb]
  · obtain ⟨h1, h2⟩ := hvp r hr
    have hk : ∀ i < r.2, H (r.1 + BitVec.ofNat 64 i) := fun i hi => by
      obtain rfl := List.mem_singleton.mp hr
      exact .inr (.inl (.inl (inRange_add _ hi)))
    refine ⟨fun i hi => (keep _ (hk i hi)).2.1, fun i hi => ⟨(keep _ (hk i hi)).2.2.1, fun hq => ?_⟩⟩
    rcases ProverAsm.Commit.X64.Ood.pool_back hD (.inl hq) with hq | ⟨hT, hq⟩
    · exact (h2 i hi).2 hq
    · exact hlate hT _ hq ⟨r, List.mem_append_left _ hr, inRange_add _ hi⟩
  · have hq := back hq
    obtain ⟨h1, -⟩ := hsh q hq
    obtain ⟨h2, h3⟩ := hoff (.inl hq) fun ⟨r, hr, hin⟩ => h1 ⟨r, List.mem_append_right _ hr, hin⟩
    refine ⟨fun ⟨r, hr, hin⟩ => ?_, h3⟩
    simp only [List.mem_append, List.mem_cons] at hr
    rcases hr with ((rfl | hr) | rfl | hr) | hr
    · exact h2 ⟨_, by simp, hin⟩
    · exact h1 ⟨r, by simp [hr], hin⟩
    · exact h2 ⟨(reg mc .rdi, psSize), by simp, hin⟩
    · exact h2 ⟨r, by simp [hr], hin⟩
    · exact h2 ⟨r, by simp [hr], hin⟩
  · obtain ⟨h1, -⟩ := hro q hq
    exact hoff (.inr (.inl hq)) fun ⟨r, hr, hin⟩ => h1 ⟨r, List.mem_append_right _ hr, hin⟩
  · have hst' : StartReady σ T sc.tbs d.dmem := hstart.of_agree (fun hT q hq _ => (keep q (kW (.inr ⟨hT, hq⟩))).2.1)
      fun hT q hq => (keep q (.inr (.inr (.inl ⟨hT, hq⟩)))).1
    unfold StartReady StartApart StartMem at hst' ⊢
    rwa [hs.threads.2]
  · obtain ⟨h1, -, h2⟩ := hwid hT q hq
    obtain ⟨h3, h4⟩ := hoff (.inr (.inr (.inl ⟨hT, hq⟩))) fun ⟨r, hr, hin⟩ => h1 ⟨r, List.mem_append_right _ hr, hin⟩
    exact ⟨h3, h4, h2⟩

/-- **`GrindPre` after a step of the transcript.** -/
theorem grindPre_step (htb : sc.tbs 0 = tb) (hpre : GrindPre rt S tb cell σ T p wp sc sponge proof openings h mc)
    (hs : TrStep rt W (reg mc .rdi) h σ mc.dmem σ' pv d.dmem) (hW : ∀ q, W q → scratchRet mc (grindStack S) q ∨ F q)
    (hF : ∀ q, F q → ¬ GrindHeld p wp T tb cell sc σ mc.dmem q)
    (hps' : ProverStateAt σ' d.dmem (reg mc .rdi) sponge' proof' openings { h with proof := pv })
    (hgr' : sponge'.ground = none) (hdf' : d.df = false) (hrsp : rspOf d = rspOf mc)
    (hrdi : reg d .rdi = reg mc .rdi) :
    GrindPre rt S tb cell σ' T p wp sc sponge' proof' openings { h with proof := pv } d :=
  (grindPre_step_held htb hpre hs hW hF hps' hgr' hdf' hrsp hrdi).1

end

#guard_axioms grindPre_step

end

end ProverAsm.Transcript.X64Tier.ObserveSite
