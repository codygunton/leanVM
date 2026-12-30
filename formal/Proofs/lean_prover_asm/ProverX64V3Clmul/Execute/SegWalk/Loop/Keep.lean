module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.In
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Acc
public import ProverX64V3Clmul.Execute.SegWalk.CacheKeep
public import ProverX64V3Clmul.Execute.SegRun.Worker.WalkIn
public import ProverAsm.Model.Segments.E3Facts

/-!
# `walk::<Segment>`'s loop under a run (x86-64): the bytes, from the call's

`CallIn E c a`: the run `E` holds the bytes that the call of the walk takes (`WalkIn`), the plan's header and the g-power table's blocks as the prologue reads them.
`CallIn.loopIn`: with the run since the entry (`Acc`) and the model's part (`MemOk`: the segment's ranges the start's, its cache sound), it holds the loop's bytes
(`LoopIn`) at each state of the loop. `MemOk` is kept by the model's own steps (`MemOk.hint`, `MemOk.hints`, `MemOk.op`, `MemOk.gGrow`), so no handler proves it.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (Run Plan RHint Op runHintS runOpS runHintS_pres runOpS_pres runHintS_entries)
open ProverAsm.Model.Segments (SegMem toSegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The model since the start `a`**: the segment's ranges the start's, its cache sound, the run's streams as many as at the start. -/
structure MemOk (a : Start) (r : Run) (mem : SegMem GPow) : Prop where
  ranges : SegMem.SameRanges (toSegMem a.x0) mem
  cache : CacheSound mem
  streams : r.streams.size = a.x0.2.1.streams.size
  /-- The shared g-power table is sound. -/
  inv : mem.mem.g.Inv

/-- **The run `E` holds the call's bytes** (`WalkIn`), the program's pointer and the g-power table's blocks as the loop's context has them. -/
structure CallIn [Kraken.Labels] (E : RunCfg) (c : Ctx) (a : Start) : Prop where
  walk : WalkIn E c.K c.rt c.S a.x0 c.pg c.pgt c.ga c.n c.m0
  prog : WordAt c.m0.dmem (c.pl + 72#64) 8 c.ph.program.toNat
  gBlocks : c.gh.blocks a.x0.1.1.g = c.K.gBlocks c.m0.dmem c.ga a.x0.1.1.g
  /-- The start's own cells lie in the pages (`SegWalkPre.ownPaged`). -/
  paged : ∀ k, segOwn a.x0.2.2.1 k = true → k < pageCells * c.n
  model : WalkModel c.plan c.stop a.x0
  /-- Each state of the walk has room for its step, if the run needs it. -/
  room : AnyStop E ∨ ProverAsm.Model.Segments.WalkRoom c.plan a.x0

end

public section

/-! ## The model -/

section
variable {a : Start} {r r' : Run} {s s' : SegMem GPow}

/-- At the start, the cache empty. -/
theorem MemOk.start (h : a.x0.2.2.1.cache = fun _ ↦ none) (hg : a.x0.1.1.g.Inv) : MemOk a a.x0.2.1 (toSegMem a.x0) := ⟨.refl _, CacheSound.empty h, rfl, hg⟩

private theorem MemOk.kept (h : MemOk a r s) : CacheKept s s := ⟨.refl s, rfl, h.cache⟩

private theorem MemOk.next (h : MemOk a r s) (h' : CacheKept s s') (hr : r'.entries = r.entries) : MemOk a r' s' :=
  ⟨h.ranges.trans h'.1, h'.2.2, .trans (by have := congrArg Array.size hr; simpa [Run.entries] using this) h.streams, h'.2.1 ▸ h.inv⟩

/-- Another run with as many streams. -/
theorem MemOk.withRun (h : MemOk a r s) (hr : r'.streams.size = r.streams.size) : MemOk a r' s := ⟨h.ranges, h.cache, hr.trans h.streams, h.inv⟩

/-- A hint keeps it. -/
theorem MemOk.hint (h : MemOk a r s) {x : RHint} {sid : Nat} (hr : runHintS r x sid s = .ok (r', s')) : MemOk a r' s' :=
  h.next (runHintS_pres (cache_preserves h.inv) r x sid s r' s' h.kept hr) (runHintS_entries r x sid s r' s' hr)

/-- Hints keep it. -/
theorem MemOk.hints (h : MemOk a r s) {l : List (RHint × Nat)} (hr : l.foldlM hintStepS r s = .ok (r', s')) : MemOk a r' s' :=
  h.next (ProverAsm.Model.Execute.PresS.foldlM (f := hintStepS) (fun b x ↦ runHintS_pres (cache_preserves h.inv) b x.1 x.2) l r s r' s' h.kept hr)
    (ProverAsm.Model.Execute.ResS.foldlM (E' := Run.entries) (f := hintStepS) (fun b x ↦ runHintS_entries b x.1 x.2) l r s r' s' hr)

/-- An op keeps it. -/
theorem MemOk.op (h : MemOk a r s) {plan : Plan} {ks ks' : Array LeanVM.Semantics.KeccakState} {op : Op}
    (hr : runOpS plan ks r op s = .ok ((r', ks'), s')) : MemOk a r' s' :=
  h.next (runOpS_pres (cache_preserves h.inv) plan ks r op s _ s' h.kept hr) (ProverAsm.Model.Execute.runOpS_entries plan ks r op s _ s' hr)

/-- The dispatch's cover keeps it. -/
theorem MemOk.gGrow (h : MemOk a r s) (k : Nat) : MemOk a r (s.gGrow k) := h.next ((cache_preserves h.inv).gGrow s k h.kept) rfl

end

/-! ## The bytes -/

section
variable {c : Ctx} {m : MachineData}

/-- The walk's frame, with its callees' return slot, and the callees' stack are in the walk's stack. -/
theorem Ctx.stack_sub (hs : StackOk c.m0 c.S) (hS : walkFrame + 8 ≤ c.S) {q : BitVec 64}
    (h : InRange (frameReg c.R).1 (frameReg c.R).2 q ∨ InRange (c.R - 8#64 - BitVec.ofNat 64 c.hS) (c.hS + 8) q) : scratchRet c.m0 c.S q := by
  obtain ⟨hN, hT, -⟩ := hs
  have hhS : c.hS = c.S - 2800 := rfl
  have hRe : c.R = rspOf c.m0 - BitVec.ofNat 64 2792 := rfl
  replace hS : 2800 ≤ c.S := hS
  have h1 : (rspOf c.m0 - BitVec.ofNat 64 c.S).toNat = (rspOf c.m0).toNat - c.S := KeccakGkr.toNat_sub_of_le hN
  have h2 : c.R.toNat = (rspOf c.m0).toNat - 2792 := by rw [hRe]; exact KeccakGkr.toNat_sub_of_le (by omega)
  have h4 : (c.R - 8#64).toNat = c.R.toNat - 8 := KeccakGkr.toNat_sub_of_le (by omega)
  have h3 : (c.R - 8#64 - BitVec.ofNat 64 c.hS).toNat = (c.R - 8#64).toNat - c.hS := KeccakGkr.toNat_sub_of_le (by omega)
  have hpl := q.isLt
  unfold scratchRet InRange
  rw [BitVec.toNat_sub, h1]
  rcases h with h | h
  · change InRange (c.R - 8#64) 2808 q at h
    unfold InRange at h
    rw [BitVec.toNat_sub, h4] at h
    generalize q.toNat = p at *
    generalize (rspOf c.m0).toNat = r0 at *
    clear h1 h3 h4 hRe
    omega
  · unfold InRange at h
    rw [BitVec.toNat_sub, h3, h4] at h
    generalize q.toNat = p at *
    generalize (rspOf c.m0).toNat = r0 at *
    clear h1 h3 h4 hRe
    omega

variable [Kraken.Labels] {E : RunCfg} {a : Start} {s : LS} {eb : List Region}

omit [Kraken.Labels] in
private theorem segOwn_eq {g g' : ProverAsm.Model.Segments.Segment} (h : g'.own = g.own) (k : Nat) : segOwn g' k = segOwn g k := by unfold segOwn; rw [h]

/-- The program's sites at the entry are the run's to read. -/
theorem CallIn.sites (h : CallIn E c a) : Reads E (sitesFoot c.m0.dmem (BitVec.ofNat 64 c.ph.program.toNat)) := h.walk.sites _ h.prog

/-- **The run holds the loop's bytes** at each state of the loop (see the module's docstring). -/
theorem CallIn.loopIn (h : CallIn E c a) (hon : On c s m) (acc : Acc c a s eb m) (hM : MemOk a s.r s.mem) : LoopIn E c s m := by
  have hW := h.walk
  have hcon : ∀ {r : Region}, r ∈ walkConsts → Reads E (InRange r.1 r.2) := fun hr d q hq ↦ hW.consts d q ⟨_, hr, hq⟩
  have hsub := fun q ↦ Ctx.stack_sub (c := c) acc.start.2.2.1 acc.start.2.2.2.1 (q := q)
  have hgb : c.gh.blocks s.mem.mem.g = c.K.gBlocks c.m0.dmem c.ga a.x0.1.1.g := by rw [acc.g]; exact h.gBlocks
  have hfoot : ∀ d : DataMem, (∀ q, ¬ InRange (frameReg c.R).1 (frameReg c.R).2 q → d.get? q = m.dmem.get? q) →
      ∀ q, sitesFoot d (BitVec.ofNat 64 c.ph.program.toNat) q → sitesFoot c.m0.dmem (BitVec.ofNat 64 c.ph.program.toNat) q := fun d hd q hq ↦
    acc.sites q (sitesFoot_of_agree (fun p hp ↦ hd p fun hin ↦
      (hon.held.sites.2 p hp).2.1 ⟨_, List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self), hin⟩) hq)
  exact {
    hin := {
      rt := hW.rt
      frame := fun q hq ↦ hW.stk q (hsub q (.inl hq))
      below := fun q hq ↦ hW.stk q (hsub q (.inr hq))
      seg := hW.seg
      own := fun d q ⟨k, hk, ho, hin⟩ ↦ hW.own d q ⟨k, hk, (segOwn_eq hM.ranges.1 k).symm.trans ho, hin⟩
      cells := fun k hk hr ↦ hW.cells k hk ((congrFun hM.ranges.reads k).symm.trans hr)
      pgt := hW.pgt
      ga := hW.gtab
      gblocks := by
        show Reads E (InRegions (c.gh.blocks s.mem.mem.g))
        rw [hgb]; exact hW.gblocks
      empty := fun e he ↦ by
        rw [acc.empty e he]
        exact hcon (r := (addrOf Args.emptyGroupLabel, 16)) (by simp [walkConsts])
      consts := fun d q hq ↦ by
        rcases hq with ⟨l, hl, hq⟩ | hq | hq
        · exact hcon (r := (addrOf l, 16)) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_map_of_mem (f := fun l ↦ (addrOf l, 16)) hl))))) d q hq
        · exact hcon (r := (addrOf Field.Inv.frobLabel, 6144)) (by simp [walkConsts]) d q hq
        · exact hcon (r := (errnoSlot, 8)) (by simp [walkConsts]) d q hq
      pools := fun d q ⟨r, hr, hq⟩ ↦ hW.consts d q ⟨r, by
        rcases List.mem_cons.1 hr with rfl | hr
        · simp [walkConsts]
        · simp [walkConsts, hr], hq⟩
      errConsts := fun d q ⟨r, hr, hq⟩ ↦ hW.consts d q ⟨r, by simp [walkConsts, hr], hq⟩
      frozen := by
        show FrozenIsTable E (InRegions (c.gh.blocks s.mem.mem.g))
        rw [hgb]; exact hW.frozen
      sites := fun d hd e q hq ↦ h.sites e q (hfoot d hd q hq)
      short := fun d hd ↦ (hW.short _ h.prog).mono (hfoot d hd)
      paged := fun k hk ↦ h.paged k ((segOwn_eq hM.ranges.1 k).symm.trans hk) }
    stk := hW.stk
    res := hW.res
    run := hW.run
    lanes := hW.lanes
    reads := hW.shared
    names := hW.names.imp_right fun hN i hi ↦ by
      obtain ⟨⟨es, hc, pcs, hRun⟩, hsame⟩ := acc.names
      exact (hN _ _ _ _ hRun i (hM.streams ▸ hi)).agree (hsame i (Nat.lt_of_lt_of_le hi hon.held.taken.1))
    consts := hW.consts
    jt := hW.jt
    cache := hM.cache }

end

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
