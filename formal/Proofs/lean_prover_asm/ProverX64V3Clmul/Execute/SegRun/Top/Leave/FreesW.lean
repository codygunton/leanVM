module

public import Elf.MemMono
public import Elf.X64.Sym.Cfg.Cut
public import Elf.X64.Sym.Cfg.Cut2
public import Elf.X64.Sym.Cfg.Frame
public import Elf.X64.Sym.Cfg.RtKeep
public import Elf.X64.Sym.Run
public import ProverAsm.Commit.X64.Mem
public import ProverAsm.Heavy
public import ProverAsm.Model.Execute.EmitCount
public import ProverAsm.Model.Execute.Link
public import ProverAsm.Model.HashTable.Rehash
public import ProverAsm.Model.Segments.E2Facts
public import ProverAsm.Model.Segments.E2Links
public import ProverAsm.Model.Segments.E2b
public import ProverAsm.Model.Segments.E3
public import ProverAsm.Model.Segments.E3Links
public import ProverAsm.Model.Segments.FixupsOk
public import ProverAsm.Model.Segments.Frame
public import ProverAsm.Model.Segments.MemInv
public import ProverAsm.Model.Segments.OverFrom
public import ProverAsm.Model.Segments.Reorder
public import ProverAsm.Model.Segments.SegEmitsTail
public import ProverAsm.Model.Segments.SegMachine
public import ProverAsm.Model.Segments.Serial
public import ProverAsm.Model.Segments.SerialInv
public import ProverAsm.Model.Segments.SerialKeep
public import ProverAsm.Model.Segments.Sim.Esc
public import ProverAsm.Model.Segments.Sim.Hist
public import ProverAsm.Model.Segments.Sim.Link
public import ProverAsm.Model.Segments.Sim.Store
public import ProverAsm.Runtime.FixupsTable
public import ProverAsm.Runtime.TraceAppendSite
public import ProverX64V3Clmul.Execute.Ends.Drop
public import ProverX64V3Clmul.Execute.ExecOnce.Contract
public import ProverX64V3Clmul.Execute.FormatContract
public import ProverX64V3Clmul.Execute.SegRun.Frame
public import ProverX64V3Clmul.Execute.SegRun.Top.Agree
public import ProverX64V3Clmul.Execute.SegRun.Top.AgreeObjs
public import ProverX64V3Clmul.Execute.SegRun.Top.AgreeObjsTail
public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.Execute.SegRun.Top.Bridge
public import ProverX64V3Clmul.Execute.SegRun.Top.PassPre
public import ProverX64V3Clmul.Execute.SegRun.Top.Safe
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Free
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Frees
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Stack
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Write
public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract
public import ProverX64V3Clmul.Execute.SegRun.Worker.PoolsAt
public import ProverX64V3Clmul.Execute.SegWalk.Agree
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Shared
public import ProverX64V3Clmul.Execute.WalkMem.Bridge
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Held
public import ProverX64V3Clmul.Hints.Contract
public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.KeccakGkr.Blocks
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.Pool.FinishCall.CutTail
public import ProverX64V3Clmul.Pool.FinishCall.Frame
public import ProverX64V3Clmul.Pool.GPowers.Fill
public import ProverX64V3Clmul.Runtime.Publish
public meta import ProverAsm.Heavy

/-!
# `segments::run` by its cuts (x86-64): `Sofar` across a run that writes and gives back blocks

`Sofar.freesW`: `Sofar.frees` for a run that also writes bytes of the call's own (its frame, the
objects), as the tail does: it moves the g-power table back into the `Mem` between two calls of
`free`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.KeccakGkr (Frame Frame.get_eq isNone_of_kept not_isNone_of_isSome apart_of_pairwise)
open ProverAsm.Commit.X64 (InRange.exists not_inRange_of_apart' Apart.symm)
public section
variable [Host] {c : Ctx} {σ σ' : RtState} {lv lv' bs : List Region} {tb : Option GPowHdr}
  {d d' : DataMem}
/-- **`Sofar` after giving back the blocks `bs`** of the function's own: from memory `d` to `d'` the
runtime went from `σ` to `σ'` (`Frame`) taking `bs` back, the run writing `W`, bytes of the call's
stack and of the objects, the hole left alone; `lv'` is `lv` without `bs`. -/
theorem Sofar.freesW (h : Sofar c σ lv tb d) (henv : RunEnv c σ tb d) (hb : ∀ b ∈ bs, b ∈ lv)
    (hlv : ∀ x, x ∈ lv' ↔ x ∈ lv ∧ x ∉ bs)
    {W : BitVec 64 → Prop} (hW0 : ∀ p, W p → Wable c [] p)
    (hf : Frame c.rt σ σ' W (InRegions bs) (c.virt d) (c.virt d'))
    (hlive : LiveSwap σ σ' bs []) (hhole : HoleKept (c.virt d) (c.virt d')) (hL : Layout c) :
    Sofar c σ' lv' tb d' := by
  have hla := h.apart
  have hWl : ∀ p, W p → Wable c lv p := fun p hp ↦ (hW0 p hp).imp_right fun ⟨r, hr, hin⟩ ↦
    ⟨r, List.mem_append_left _ (by simpa using hr), hin⟩
  have hlv0 : ∀ x ∈ lv, x ∈ σ.live := fun x hx ↦ h.live_of_lv hx
  have hbm := fun (b : Region) (hbs : b ∈ bs) ↦ hla.2.2 b (hlv0 b (hb b hbs))
  have hmem' := mem_of_swap hlive
  -- A block that is none of `bs` shares no byte with them.
  have hoff : ∀ x ∈ σ.live, x ∉ bs → ∀ p, InRange x.1 x.2 p → ¬ InRegions bs p :=
    fun x hx hn p hp ⟨b, hbs, hin⟩ ↦ not_inRange_of_apart'
      (apart_of_pairwise hla.2.1 hx (hlv0 b (hb b hbs)) fun e ↦ hn (e ▸ hbs))
      (hla.2.2 x hx).2.1 (hbm b hbs).2.1 hp hin
  -- The stack holds no byte of `bs`.
  have hstk : ∀ p, scratchRet c.m0 (c.S + segRunFrame) p → ¬ InRegions bs p :=
    fun p hp ⟨b, hbs, hin⟩ ↦ not_inRange_of_apart' (h.stackLive b (hlv0 b (hb b hbs)))
      (hbm b hbs).2.1 h.stack_noWrap hin hp
  -- A byte the runtime did not own, mapped and off `bs`, it does not own now.
  have hnew : ∀ p, ¬ σ.own p → (d.get? p).isSome → ¬ InRegions bs p → ¬ σ'.own p :=
    fun p h1 h2 h3 ho ↦ by
      rcases hf.2.2.2.2.1 p ho with h' | h' | h'
      · exact h1 h'
      · exact not_isNone_of_isSome h2 h'
      · exact h3 h'
  -- The bytes of `bs`: the runtime's, unmapped at the entry, or the caller's blocks.
  have hbB : ∀ p, InRegions bs p →
      c.σ0.own p ∨ (c.m0.dmem.get? p).isNone ∨ InRegions c.bl0 p := fun p ⟨b, hbs, hp⟩ ↦ by
    rcases h.handed b (hb b hbs) with h' | ⟨-, -, h'⟩
    · exact .inr (.inr ⟨b, h', hp⟩)
    · obtain ⟨i, hi, rfl⟩ := InRange.exists hp
      exact (h' i hi).1
  -- The pool's reads keep their bytes.
  have hrb : ∀ q, c.E.reads (c.virt d) q → ¬ InRegions bs q := fun q hq ⟨b, hbs, hin⟩ ↦
    (h.fresh b (hb b hbs)).2.2.2 q hq hin
  have hR : ∀ q, c.E.reads (c.virt d) q → d'.get? q = d.get? q := fun q hq ↦ by
    obtain ⟨h1, -, h3⟩ := h.reads q hq
    exact hf.get_eq h1 (fun hs ↦ (h.wOk q (hWl q hs)).2.2.1 hq) (hrb q hq) h3
  have hW : ∀ p, InRegions c.bl0 p → c.W p := fun p ⟨r, hr, hp⟩ ↦
    .inl ⟨r, List.mem_append_right _ hr, hp⟩
  have hnone : ∀ p, (d.get? p).isNone →
      c.σ0.own p ∨ (c.m0.dmem.get? p).isNone ∨ InRegions c.bl0 p := fun p hp ↦ by
    by_cases hr : c.σ0.own p ∨ InRegions c.bl0 p
    · exact hr.imp_right .inr
    · refine .inr (.inl ?_)
      cases hm : c.m0.dmem.get? p with
      | none => rfl
      | some _ => exact absurd hp (not_isNone_of_isSome (h.kept p hr (by rw [hm]; rfl)))
  have hroot : ∀ p, σ.own p ∨ (d.get? p).isNone ∨ InRegions bs p →
      c.σ0.own p ∨ (c.m0.dmem.get? p).isNone ∨ InRegions c.bl0 p := fun p hp ↦ by
    rcases hp with hp | hp | hp
    · exact h.own p hp
    · exact hnone p hp
    · exact hbB p hp
  -- `TABLE`'s memory keeps its bytes and is not the runtime's.
  obtain ⟨ht, -, -⟩ := henv.table
  have hbT := fun (p : BitVec 64) (hp : TableMem tb p) ↦ table_off_blocks h henv hb hp
  have hag : ∀ p, TableMem tb p → d'.get? p = d.get? p := fun p hp ↦ by
    obtain ⟨h1, h2, h3⟩ := hbT p hp
    exact hf.get_eq h1 (fun hs ↦ (h.wOk p (hWl p hs)).2.1 hp) h3 h2
  refine
    { inv := hf.2.1
      apart := hf.2.2.1
      same := fun p hp ↦ ?_
      kept := fun p hp hm ↦ hf.1 p (fun h' ↦ (hroot p (h'.imp_right .inr)).elim (fun h ↦ hp (.inl h))
        fun h ↦ h.elim (not_isNone_of_isSome hm) fun h ↦ hp (.inr h)) (h.kept p hp hm)
      threads := h.threads.trans hf.threads
      own := fun p hp ↦ hroot p (hf.2.2.2.2.1 p hp)
      got := hf.2.2.2.2.2.1
      stackLive := fun x hx ↦ h.stackLive x ((hmem' x).mp hx).1
      swap := ?_
      handed := fun x hx ↦ ?_
      table := fun t htt ↦ ?_
      hole := h.hole.trans hhole
      objsOff := h.objsOff
      objsLive := fun r hr x hx ↦ h.objsLive r hr x ((hmem' x).mp hx).1
      wOk := fun p hp ↦ ?_
      pool := ?_
      rtPre := ?_
      fresh := fun x hx ↦ ?_
      reads := fun q hq ↦ ?_
      tabReads := fun q hq ↦ h.tabReads q ((c.E.reads_frame _ _ hR q).mp hq)
      tabSrc := h.tabSrc
      image := h.image_agree fun q hq ↦ by
        obtain ⟨h1, h2, -, h4⟩ := h.ro_quiet hq
        exact hf.get_eq h1 (fun hs ↦ h4 (hWl q hs))
          (fun ⟨b, hbs, hin⟩ ↦ h4 (.inr ⟨b, List.mem_append_right _ (hb b hbs), hin⟩)) h2
      dispOff := h.dispOff.agree hR }
  · -- memory outside the allowed bytes is the entry's
    refine (show d'.get? p = d.get? p from hf.2.2.2.1 p fun h' ↦ hp ?_).trans (h.same p hp)
    have key : c.σ0.own p ∨ (c.m0.dmem.get? p).isNone ∨ InRegions c.bl0 p →
        c.σ0.own p ∨ scratch c.m0 (c.S + segRunFrame) p ∨ c.W p ∨ TableMem tb p ∨
          (c.m0.dmem.get? p).isNone := fun h'' ↦ by
      rcases h'' with h'' | h'' | h''
      · exact .inl h''
      · exact .inr (.inr (.inr (.inr h'')))
      · exact .inr (.inr (.inl (hW p h'')))
    rcases h' with h' | h' | h' | h'
    · exact key (hroot p (.inl h'))
    · exact h.wable_same (hWl p h')
    · exact key (hroot p (.inr (.inr h')))
    · exact key (hnone p h')
  · refine h.swap.step (fr := bs) (fun x hx hn ↦ (hmem' x).mpr ⟨hx, hn⟩)
      (fun x hx h0 ↦ Classical.byContradiction fun hn ↦ (h.fresh x (hb x hx)).1 hn h0) (fun x hx ↦ (hmem' x).mpr ?_)
      fun x hx hn ↦ absurd ((hmem' x).mp hx).1 hn
    rcases List.mem_append.mp hx with h1 | h1
    · exact ⟨h.live_of_lv ((hlv x).mp h1).1, ((hlv x).mp h1).2⟩
    · exact ⟨h.swap.named x (List.mem_append_right _ h1), fun e ↦ h.not_tableNew (hb x e) (hbm x e).2.2.2.2.1 h1⟩
  · obtain ⟨hxl, hne⟩ := (hlv x).mp hx
    rcases h.handed x hxl with h1 | ⟨hm, hnw, hi⟩
    · exact .inl h1
    · exact .inr ⟨fun i hi' ↦ hf.1 _ (fun h' ↦ h'.elim (hi i hi').2.1
        (hoff x (hlv0 x hxl) hne _ (ProverAsm.Commit.X64.inRange_add _ hi'))) (hm i hi'), hnw, fun i hi' ↦ ⟨(hi i hi').1,
        hnew _ (hi i hi').2.1 (hm i hi') (hoff x (hlv0 x hxl) hne _
          (ProverAsm.Commit.X64.inRange_add _ hi')), (hi i hi').2.2⟩⟩
  · obtain ⟨h1, h2, h3⟩ := h.table t htt
    refine ⟨DlogTableAt.swap (DlogTableAt.of_agree h1 hag) (fun p hp ↦ ?_) ?_, h2, h3⟩
    · have := hbT p (.inl (by
        obtain ⟨r, hr, hpr⟩ := hp
        rw [List.mem_singleton] at hr
        subst hr
        exact hpr))
      exact hnew p this.1 this.2.1 this.2.2
    · intro g hg x hx
      refine (hmem' x).mpr ⟨(tableBlocks_live (hg ▸ ht) x hx).1, fun e ↦ ?_⟩
      exact not_apart_self (hbm x e).2.2.2.2.1 (((h.fresh x (hb x e)).2.2.1 x
        (List.mem_singleton_self _)).2 g hg x hx)
  · refine c.E.keep σ σ' (c.virt d) (c.virt d') c.threads h.pool hf.threads hf.2.2.1 hR
      (fun x hx hn ↦ (hmem' x).mpr ⟨hx, fun e ↦ (h.fresh x (hb x e)).2.1 hn⟩)
      (fun x hx hxn ↦ absurd ((hmem' x).mp hx).1 hxn) (fun q hq ho ↦ ?_) hhole
    rcases hf.2.2.2.2.1 q ho with h' | h' | h'
    · exact .inl h'
    · exact .inr h'
    · exact absurd h' (hrb q hq)
  · exact ProverX64V3Clmul.KeccakGkr.RtPre.of_frame h.rtPre hf rfl (Nat.le_refl _)
      fun p hp hs ↦ hstk p hs hp
  · obtain ⟨hxl, -⟩ := (hlv x).mp hx
    obtain ⟨f1, f2, f3, f4⟩ := h.fresh x hxl
    exact ⟨f1, fun hn ↦ f2 (c.E.needs_frame _ _ x hR hn), f3,
      fun q hq ↦ f4 q ((c.E.reads_frame _ _ hR q).mp hq)⟩
  · have hq' := (c.E.reads_frame _ _ hR q).mp hq
    obtain ⟨h1, h2, h3⟩ := h.reads q hq'
    exact ⟨hnew q h1 h3 (hrb q hq'), h2, by rw [hR q hq']; exact h3⟩
  · -- what the call writes itself: fewer blocks, and `bs` apart from all of it
    have hwl : Wable c lv p := by
      rcases hp with hp | ⟨r, hr, hpr⟩
      · exact .inl hp
      · rcases List.mem_append.mp hr with hr | hr
        · exact .inr ⟨r, List.mem_append_left _ hr, hpr⟩
        · exact .inr ⟨r, List.mem_append_right _ ((hlv r).mp hr).1, hpr⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := h.wOk p hwl
    have hnb : ¬ InRegions bs p := by
      rcases hp with hp | ⟨r, hr, hpr⟩
      · exact hstk p (scratch_stk hp)
      · rcases List.mem_append.mp hr with hr | hr
        · rintro ⟨b, hbs, hin⟩
          exact not_inRange_of_apart' (h.objsLive r hr b (hlv0 b (hb b hbs)))
            (hL.objs_noWrap r hr) (hbm b hbs).2.1 hpr hin
        · obtain ⟨hrl, hne⟩ := (hlv r).mp hr
          exact hoff r (hlv0 r hrl) hne p hpr
    exact ⟨hnew p h1 h5 hnb, h2, fun hq ↦ h3 ((c.E.reads_frame _ _ hR p).mp hq), h4, hf.1 _ (fun h' ↦ h'.elim h1 hnb) h5⟩
end
#guard_axioms Sofar.freesW
end ProverX64V3Clmul.Execute.SegRun.Top
