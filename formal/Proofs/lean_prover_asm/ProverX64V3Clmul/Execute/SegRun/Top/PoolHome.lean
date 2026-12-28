module

public import ProverX64V3Clmul.Execute.SegRun.Top.Site

/-!
# The pool where `segments::run` meets it first (x86-64)

`PoolHome` is the pool between two dispatches at a memory of the call, with the image's words and the thread's storage where the call neither writes nor
frees. It holds at the entry (the caller's ready state) and after the pool's setup in the call itself. `PoolHome.site` gives `PoolSite`, so the context of
each dispatch, from it and what `Sofar` says of the call.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit.X64 (Scratches PoolReady)
open ProverX64V3Clmul.Execute.ExecOnce (segRunRoRegions segRunFrame)
open ProverX64V3Clmul.Pool.FinishCall (SiteG inScratch_regions)
open ProverX64V3Clmul.Trace.Append (InLive)
open ProverX64V3Clmul.Hints (GPowHdr TableMem)

@[expose] public section

variable [Kraken.Labels]

/-- **The pool between two dispatches, at memory `d` of the call.** Producers: at the entry `execute_once`'s shared state; after the call's own setup of the
pool, the setup's post.
- `ready`, `start`, `tlt`: the pool and its threads' words as a dispatch needs them;
- `nw`: the link;
- `bytes`: the pool's bytes and the image's words are the program's, off the call's stack and in no thread's `SCRATCH`;
- `scr`: no thread's `SCRATCH` is on the call's stack;
- `image`: the image's words and `IN_TASK` are no heap memory;
- `itOff`: `IN_TASK` is none of the words that a dispatch or a thread's start reads. -/
structure PoolHome (c : Ctx) (P : PoolPlace) (σ : RtState) (l : Nat → BitVec 64 × Nat) (d : DataMem) : Prop where
  ready : PoolReady σ c.threads P.p P.wp P.cell ⟨P.tbs, P.off, l⟩ d
  start : StartReady σ c.threads P.tbs d
  tlt : c.threads < 2 ^ 64
  nw : NoWrap (addrOf topologyLabel) topoBytes ∧ NoWrap (addrOf poolLabel) poolStaticBytes ∧ NoWrap (addrOf globalPanicCountLabel) 8
  bytes : ∀ q, PoolBytes σ c.threads P.p P.wp P.cell P.tbs d q ∨ ImageWord (site c P σ l d) q →
    (d.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1 ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) q ∧
      ¬ ProverAsm.Statement.Commit.X64.InRegions (Scratches.regions ⟨P.tbs, P.off, l⟩ c.threads) q
  scr : ∀ q, ProverAsm.Statement.Commit.X64.InRegions (Scratches.regions ⟨P.tbs, P.off, l⟩ c.threads) q → ¬ scratchRet c.m0 (c.S + segRunFrame) q
  image : ∀ q, ImageWord (site c P σ l d) q → ¬ InLive σ q
  itOff : ∀ q, Statics q ∨ InRange P.cell 8 q ∨ 2 ≤ c.threads ∧ ThreadRo q → ¬ InRange (site c P σ l d).it 1 q

/-- **A byte of the call's that is none of the pool's**: data memory, not the runtime's, off the stack, in no `SCRATCH`, not `IN_TASK`. -/
def Away (c : Ctx) (P : PoolPlace) (σ : RtState) (l : Nat → BitVec 64 × Nat) (d : DataMem) (q : BitVec 64) : Prop :=
  (d.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1 ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) q ∧
    ¬ ProverAsm.Statement.Commit.X64.InRegions (Scratches.regions ⟨P.tbs, P.off, l⟩ c.threads) q ∧
    ¬ PoolBytes σ c.threads P.p P.wp P.cell P.tbs d q ∧ ¬ InRange (site c P σ l d).it 1 q

end

public section

variable [Host] {c : Ctx} {P : PoolPlace} {σ : RtState} {l : Nat → BitVec 64 × Nat} {lv : List Region} {tb : Option GPowHdr} {d : DataMem}
  {q : BitVec 64}

omit [Host] in
/-- What a thread writes at any time is one of the pool's bytes. -/
theorem late_poolBytes [Kraken.Labels] {T : Nat} {p wp cell : BitVec 64} {tbs : Nat → BitVec 64} (hT : 2 ≤ T) (h : LateMem σ T tbs q) :
    PoolBytes σ T p wp cell tbs d q := by
  rcases h with h | ⟨i, -, hi, h⟩
  · exact .inr (.inr ⟨hT, h⟩)
  · exact .inr (.inl ⟨i, hi, .inr h⟩)

omit [Host] in
/-- A static that a dispatch reads is one of the pool's bytes. -/
theorem static_poolBytes [Kraken.Labels] {T : Nat} {p wp cell : BitVec 64} {tbs : Nat → BitVec 64} (h : Statics q ∨ InRange cell 8 q) :
    PoolBytes σ T p wp cell tbs d q := by
  rcases h with (h | h | h) | h
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr (.inr h))))
  · exact .inl (.inr (.inr (.inr (.inl h))))

/-- **Such a byte is quiet** but, perhaps, one that the threads' code reads. -/
theorem Away.quietRo (h : Away c P σ l d q) : QuietRo (site c P σ l d) q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨⟨h1, ⟨h2, h3, fun i hi hx ↦ h5 (inScratch_regions (sc := ⟨P.tbs, P.off, l⟩) hi hx)⟩, fun hs ↦ h4 ((stk_iff c d q).1 hs), h7,
      fun hT ↦ ⟨fun hm ↦ h6 (.inl (.inl hm)), fun hl ↦ h6 (late_poolBytes hT hl)⟩⟩,
    fun hs ↦ h6 (static_poolBytes (.inl hs)), fun hc ↦ h6 (static_poolBytes (.inr hc))⟩

namespace PoolHome

/-- A byte of the image or of the pool, `Still` if the pool's code does not write it. -/
theorem still (h : PoolHome c P σ l d) (hq : PoolBytes σ c.threads P.p P.wp P.cell P.tbs d q ∨ ImageWord (site c P σ l d) q)
    (hi : ¬ InRange (site c P σ l d).it 1 q) (hp : 2 ≤ c.threads → ¬ PoolMem P.p P.wp c.threads d q ∧ ¬ LateMem σ c.threads P.tbs q) :
    (site c P σ l d).Still q := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.bytes q hq
  exact ⟨h1, ⟨h2, h3, fun i hi hx ↦ h5 (inScratch_regions (sc := ⟨P.tbs, P.off, l⟩) hi hx)⟩, fun hs ↦ h4 ((stk_iff c d q).1 hs), hi, hp⟩

/-- **The dispatch's context.** `hvt`: the `call` slot of some vtable of the call's. -/
theorem ctx (h : PoolHome c P σ l d) (so : Sofar c σ lv tb d) (hs : (site c P σ l d).CtxStack)
    (ro : ∀ q, InRegions segRunRoRegions q → Away c P σ l d q) : (site c P σ l d).PassCtx c.rt := by
  have hit : ImageWord (site c P σ l d) (site c P σ l d).it := .inr (.inl (BarFix.self _))
  obtain ⟨i1, i2, i3, i4, i5⟩ := h.bytes _ (.inr hit)
  have hst : ∀ {q}, Statics q ∨ InRange P.cell 8 q → 2 ≤ c.threads → ¬ PoolMem P.p P.wp c.threads d q ∧ ¬ LateMem σ c.threads P.tbs q := fun {q} hq hT ↦ by
    refine ⟨fun hm ↦ ?_, fun hl ↦ ?_⟩
    · have k := (h.ready.1.2.1 hT).statics q hm
      rcases hq with (hq | hq | hq) | hq
      · exact k.1 (.inl hq)
      · exact k.1 (.inr (.inl hq))
      · exact k.2 hq
      · exact k.1 (.inr (.inr hq))
    · have k := (h.ready.2.2.1 hT q hl).2.2
      rcases hq with (hq | hq | hq) | hq
      · exact k.1 (.inl hq)
      · exact k.1 (.inr (.inl hq))
      · exact k.2 hq
      · exact k.1 (.inr (.inr hq))
  exact
    { stack := hs
      rtp := so.rtPre
      scr := ⟨h.ready.1.2.2.2.1, h.scr⟩
      ex := fun hT ↦ ⟨addrOf Pool.FinishCall.Fix.fixVt,
        { rt := so.rtPre
          ready := h.ready
          shared := by
            refine ⟨fun q hq ↦ ?_, h.nw.1, h.nw.2.1, fun q hq ↦ ?_, fun _ q hq ↦ ?_, h.start⟩
            · have k := (h.ready.1.2.1 hT).statics q hq
              rintro (h' | h' | h' | h')
              · exact k.1 (.inl h')
              · exact k.1 (.inr (.inl h'))
              · exact k.1 (.inr (.inr h'))
              · exact k.2 h'
            · obtain ⟨-, h2, h3, h4, h5⟩ := h.bytes q (.inl hq)
              exact ⟨h4, h2, h3, by rwa [List.append_nil]⟩
            · obtain ⟨-, h2, h3, h4, h5⟩ := h.bytes q (.inr (.inr (.inr ⟨hT, .inl hq⟩)))
              exact ⟨h4, h2, h3, h5, fun _ hr ↦ absurd hr List.not_mem_nil⟩
          scr := h.scr
          given := fun _ ⟨_, hr, _⟩ ↦ absurd hr List.not_mem_nil
          ro := fun _ _ _ ⟨_, hr, _⟩ ↦ absurd hr List.not_mem_nil
          vt := fun q hq ↦ by
            obtain ⟨h1, h2, -, h4, h5, -⟩ := ro q ⟨_, ro_fixVt, hq⟩
            exact ⟨h1, h2, h4, by rwa [List.append_nil]⟩ }⟩
      topo := h.ready.1.1
      cellW := h.ready.1.2.2.1
      topoNw := h.nw.1
      poolNw := h.nw.2.1
      panicNw := h.nw.2.2
      tlt := h.tlt
      itM := i1
      itOff := ⟨i2, i3, fun i hi hx ↦ i5 (inScratch_regions (sc := ⟨P.tbs, P.off, l⟩) hi hx)⟩
      itStk := fun hs ↦ i4 ((stk_iff c d _).1 hs)
      stat := fun {q} hq ↦ h.still (.inl (static_poolBytes hq)) (h.itOff q (hq.imp_right .inl)) (hst hq)
      ro := fun hT q hq ↦ h.still (.inr (.inr (.inr ⟨hT, .inl hq⟩))) (h.itOff q (.inr (.inr ⟨hT, hq⟩))) fun hT ↦ (h.ready.2.2.2 hT).2.2 q hq }

/-- **`PoolSite` from the pool at home.** The call's objects and `TABLE` are none of the pool's bytes and of the threads' read-only words, its read-only
objects none of the pool's bytes, its blocks none that the pool needs. -/
theorem site (h : PoolHome c P σ l d) (so : Sofar c σ lv tb d) (hs : (site c P σ l d).CtxStack)
    (ro : ∀ q, InRegions segRunRoRegions q → Away c P σ l d q)
    (obj : ∀ q, InRegions (objRegions c) q ∨ TableMem tb q → Away c P σ l d q ∧ (2 ≤ c.threads → ¬ ThreadRo q))
    (blks : ∀ b ∈ lv, ¬ SiteNeeds (site c P σ l d) b) : PoolSite c P σ l tb lv d := by
  have quiet : ∀ {q}, InRegions (objRegions c) q ∨ TableMem tb q → Quiet (Top.site c P σ l d) q := fun hq ↦ by
    obtain ⟨h1, h2⟩ := obj _ hq
    obtain ⟨k1, k2, k3⟩ := h1.quietRo
    exact ⟨k1, k2, k3, h2⟩
  exact ⟨h.ctx so hs ro, h.ready, h.image, fun q hq ↦ quiet (.inl hq), fun q hq ↦ (ro q hq).quietRo, blks, fun q hq ↦ quiet (.inr hq)⟩

end PoolHome

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.PoolHome.site
