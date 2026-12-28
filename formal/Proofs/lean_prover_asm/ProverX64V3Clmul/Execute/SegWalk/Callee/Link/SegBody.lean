module

public import ProverX64V3Clmul.Execute.Links.SegBody
public import ProverX64V3Clmul.Execute.Links.SegStep
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Link.Push
public import ProverX64V3Clmul.Execute.SegWalk.Ranges

/-!
# `Segment::link` under a run (x86-64): what the call takes of its run

`SAcc`: the call's bytes are the run's (`SegIn`). `SAcc.lacc`, `SB.le`, `SB.segIn`: what the push and a call on the segment take of it.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.Link

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Execute.SegWalk
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (Frame toNat_sub_of_le toNat_add_of_lt not_inRange_of_apart'
  not_isNone_of_isSome scratchRet_iff scratch_iff)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegMem)
open ProverX64V3Clmul.Execute.Links

@[expose] public section

/-- **What the call takes of its run** (`SegIn`). -/
structure SAcc [Host] (E : RunCfg) (c : SCtx) : Prop where
  ok : E.Ok
  rt : c.rt = E.rt
  seg : SegIn E (c.S + 64) c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.m0

end

public section

variable [Host] {E : RunCfg} {c : SCtx} {σ1 : RtState} {h1 : SegHdrs} {s1 : SegMem GPow} {tb1 : Option GPowHdr} {d : DataMem} {L : Lay}

/-- The frame and the callees' stack are the call's stack. -/
theorem stk_in (P : c.Pre) {q : BitVec 64} (hq : InRange (c.F - BitVec.ofNat 64 c.S) (c.S + frameBytes) q) :
    scratchRet c.m0 (c.S + 64) q := by
  have := P.S_le; have := P.top
  rw [ProverX64V3Clmul.Execute.SegWalk.inRange_toNat (by unfold NoWrap; rw [P.base_toNat]; unfold frameBytes; omega), P.base_toNat] at hq
  unfold frameBytes at hq
  rw [P.stack_iff]; omega

/-- The frame is the run's. -/
theorem SAcc.frame (A : SAcc E c) (P : c.Pre) : Owns E (InRange c.F frameBytes) := fun d q hq ↦ by
  refine A.ok.stk d q (A.seg.stk q ?_)
  have := P.S_le; have := P.top; have hF := P.F_toNat
  rw [ProverX64V3Clmul.Execute.SegWalk.inRange_toNat (by unfold NoWrap frameBytes; omega), hF] at hq
  unfold frameBytes at hq
  rw [P.stack_iff]; omega

/-- **The fixed regions of a copy of the push** are the run's. -/
theorem SAcc.lacc (A : SAcc E c) (P : c.Pre) (hsz : L.sz = segBytes) (hpl : L.pool = linkPoolLabel) : LAcc E (c.lctx L) where
  ok := A.ok
  rt := A.rt
  stk q hq := A.seg.stk q (stk_in P hq)
  self d q hq := A.seg.seg d q (hsz ▸ hq)
  pool d q hq := A.seg.pools d q ⟨(addrOf linkPoolLabel, 16), by simp [walkRo, segPoolRegions, poolRegions], by
    have h : InRange (addrOf L.pool) 16 q := hq
    rwa [hpl] at h⟩
  lpool d q hq := A.seg.pools d q ⟨(addrOf HashTable.linksPoolLabel, 16), by
    simp [walkRo, segPoolRegions, HashTable.poolRegions, segConsts]
    exact .inr (.inr (.inr (.inl rfl))), hq⟩

/-- A block of the segment's tables is the run's. -/
theorem SB.has (A : SAcc E c) (B : SB c σ1 h1 s1 tb1 d) {b : Region} (hb : b ∈ h1.blocks) : Has E d b.1 b.2 :=
  A.seg.has_block A.ok (A.rt ▸ B.on.rt.2.1) B.on.rt.2.2.1 B.on.held B.step.g hb

/-- **The links held by the run.** -/
theorem SB.le (A : SAcc E c) (P : c.Pre) (B : SB c σ1 h1 s1 tb1 d) (ho : L.o = 152) {g : LinkG} {mp : UInt32 → Option (List Nat)} {lvh : Nat → VecHdr}
    (H : LH (c.lctx L) σ1 d h1.x.linkCtrl g mp lvh) (hg : segT g = h1.x.links) (hlv : h1.lv = gBlocks g lvh) :
    LE E (c.lctx L) σ1 d h1.x.linkCtrl g mp lvh := by
  have hmask : g.mask = h1.x.links.mask := by rw [← hg]; rfl
  have hbl : ∀ b ∈ lb h1.x.linkCtrl g lvh, b ∈ h1.blocks := fun b hb ↦ by
    rw [lb, List.mem_append, hmask, ← hlv] at hb
    rw [blocks_links]; simp only [List.mem_append]; tauto
  have hfz : FrozenIsTable E (InRegions (c.gh.blocks s1.mem.g)) := by rw [B.step.g]; exact A.seg.frozen
  have hT := SegWalk.SegOn.thaw hfz B.on (X := fun q ↦ InRange c.sa segBytes q ∨ InRegions h1.blocks q) fun _ h ↦ h
  have hsub : ∀ p, LMay (c.lctx L) σ1 (lb h1.x.linkCtrl g lvh) d p →
      CallW σ1 (c.S + 64) (c.up d) (fun q ↦ InRange c.sa segBytes q ∨ InRegions h1.blocks q) p := by
    rintro p (hp | (hp | hp) | ⟨b, hb, hp⟩ | hp)
    · exact .inl hp
    · exact .inr (.inl (P.low_scratch hp))
    · have h : InRange (c.sa + BitVec.ofNat 64 L.o) 32 p := hp
      rw [ho] at h
      exact .inr (.inr (.inl (.inl (inRange_part (B.on.held.disj.1 _ List.mem_cons_self) (o := 152) (by decide) h))))
    · exact .inr (.inr (.inl (.inr ⟨b, hbl b hb, hp⟩)))
    · exact .inr (.inr (.inr hp))
  exact ⟨H, fun d' hd q hq ↦ hT d' (hd.mono hsub) q (hsub q hq), fun h0 ↦
    A.seg.empty _ (B.step.empty _ (by simp [emptyCtrls, ← hmask, h0]))⟩

/-- **What a call on the segment from the body takes.** -/
theorem SB.segIn (A : SAcc E c) (P : c.Pre) (B : SB c σ1 h1 s1 tb1 d) (hs : SegMem.SameRanges c.s s1) {m1 : MachineData} (hr : rspOf m1 = c.F) :
    SegIn E c.S c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh m1 where
  stk q hq := A.seg.stk q (P.low_stack (by
    unfold scratchRet at hq
    rw [hr] at hq
    exact hq))
  seg := A.seg.seg
  own d q := fun ⟨k, hk, ho, hq⟩ ↦ A.seg.own d q ⟨k, hk, by unfold segOwn at ho ⊢; rw [← B.own]; exact ho, hq⟩
  cells k hk hr := A.seg.cells k hk (hs.reads ▸ hr)
  pgt := A.seg.pgt
  ga := A.seg.ga
  gblocks := by rw [B.step.g]; exact A.seg.gblocks
  empty e he := A.seg.empty e (B.step.empty e he)
  consts := A.seg.consts
  pools := A.seg.pools
  frozen := by rw [B.step.g]; exact A.seg.frozen
  paged k hk := A.seg.paged k (by unfold segOwn at hk ⊢; rw [← B.own]; exact hk)

end

end ProverX64V3Clmul.Execute.SegWalk.Callee.Link
