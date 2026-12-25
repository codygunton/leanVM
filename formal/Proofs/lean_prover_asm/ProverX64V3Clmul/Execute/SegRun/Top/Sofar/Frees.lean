module

public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Free
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Write

/-!
# `segments::run` by its cuts (x86-64): `Sofar` across a run that gives back blocks

`Sofar.free` for a list of blocks `bs` of the function's own, given back by callees that free more
than one block (`drop_glue`): the run is one `Frame` that wrote only the call's scratch stack and
gave the runtime the bytes of `bs`, its live blocks swapped for none (`LiveSwap σ σ' bs []`).

- `Sofar.frees`: `Sofar` after the run, with `lv` less `bs`;
- `MemHeld.frees`: the `Mem` held after it, none of `bs` a block of the `Mem`'s.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.KeccakGkr (Frame Frame.get_eq isNone_of_kept not_isNone_of_isSome
  apart_of_pairwise)
open ProverAsm.Commit.X64 (InRange.exists not_inRange_of_apart' Apart.symm)

public section

variable [Host] {c : Ctx} {σ σ' : RtState} {lv lv' bs : List Region} {tb : Option GPowHdr}
  {d d' : DataMem}

omit [Host] in
/-- The live blocks after `bs` are given back. -/
theorem mem_of_swap (h : LiveSwap σ σ' bs []) (x : Region) :
    x ∈ σ'.live ↔ x ∈ σ.live ∧ x ∉ bs := by
  rw [h x]
  exact ⟨fun hx ↦ hx.resolve_right List.not_mem_nil, .inl⟩

omit [Host] in
/-- A byte of the scratch stack is on the stack with the return address. -/
theorem scratch_stk {m : MachineData} {n : Nat} {p : BitVec 64} (hp : scratch m n p) :
    scratchRet m n p :=
  Nat.lt_of_lt_of_le hp (Nat.le_add_right _ _)

/-- `TABLE`'s memory is in none of the function's blocks. -/
theorem table_off_blocks (h : Sofar c σ lv tb d) (henv : RunEnv c σ tb d)
    (hb : ∀ b ∈ bs, b ∈ lv) {p : BitVec 64} (hp : TableMem tb p) :
    ¬ σ.own p ∧ (d.get? p).isSome ∧ ¬ InRegions bs p := by
  have hla := h.apart
  obtain ⟨ht, -, -⟩ := henv.table
  rcases hp with hp | ⟨hg, hge, x, hx, hpx⟩
  · obtain ⟨i, hi, rfl⟩ := InRange.exists hp
    refine ⟨ht.2.2.1 _ ⟨_, List.mem_singleton_self _, hp⟩, ht.1 i hi, fun ⟨b, hbs, hin⟩ ↦ ?_⟩
    have hbm := hla.2.2 b (h.live_of_lv (hb b hbs))
    exact not_inRange_of_apart' (Apart.symm (((h.fresh b (hb b hbs)).2.2.1 b
      (List.mem_singleton_self _)).1)) ht.2.1 hbm.2.1 hp hin
  · subst hge
    have hxl := tableBlocks_live ht x hx
    obtain ⟨i, hi, rfl⟩ := InRange.exists hpx
    refine ⟨hla.1 x hxl.1 i hi, hxl.2.1 i hi, fun ⟨b, hbs, hin⟩ ↦ ?_⟩
    have hbm := hla.2.2 b (h.live_of_lv (hb b hbs))
    exact not_inRange_of_apart' (Apart.symm (((h.fresh b (hb b hbs)).2.2.1 b
      (List.mem_singleton_self _)).2 hg rfl x hx)) hxl.2.2 hbm.2.1 hpx hin

/-- **`Sofar` after giving back the blocks `bs`** of the function's own: from memory `d` to `d'` the
runtime went from `σ` to `σ'` (`Frame`) writing only the call's scratch stack and taking `bs` back,
the hole left alone; `lv'` is `lv` without `bs`. -/
theorem Sofar.frees (h : Sofar c σ lv tb d) (henv : RunEnv c σ tb d) (hb : ∀ b ∈ bs, b ∈ lv)
    (hlv : ∀ x, x ∈ lv' ↔ x ∈ lv ∧ x ∉ bs)
    (hf : Frame c.rt σ σ' (scratch c.m0 (c.S + segRunFrame)) (InRegions bs) (c.virt d) (c.virt d'))
    (hlive : LiveSwap σ σ' bs []) (hhole : HoleKept (c.virt d) (c.virt d')) (hL : Layout c) :
    Sofar c σ' lv' tb d' := by
  have hla := h.apart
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
    obtain ⟨h1, h2, h3⟩ := h.reads q hq
    exact hf.get_eq h1 (fun hs ↦ h2 (scratch_stk hs)) (hrb q hq) h3
  have hW : ∀ p, InRegions c.bl0 p → c.W p := fun p ⟨r, hr, hp⟩ ↦
    .inl ⟨r, List.mem_append_right _ hr, hp⟩
  have hroot : ∀ p, σ.own p ∨ (d.get? p).isNone ∨ InRegions bs p →
      c.σ0.own p ∨ (c.m0.dmem.get? p).isNone ∨ InRegions c.bl0 p := fun p hp ↦ by
    rcases hp with hp | hp | hp
    · exact h.own p hp
    · exact .inr (.inl (isNone_of_kept h.kept hp))
    · exact hbB p hp
  -- `TABLE`'s memory keeps its bytes and is not the runtime's.
  obtain ⟨ht, -, -⟩ := henv.table
  have hbT := fun (p : BitVec 64) (hp : TableMem tb p) ↦ table_off_blocks h henv hb hp
  have hag : ∀ p, TableMem tb p → d'.get? p = d.get? p := fun p hp ↦ by
    obtain ⟨h1, h2, h3⟩ := hbT p hp
    exact hf.get_eq h1 (fun hs ↦ henv.table_off h hp (scratch_stk hs)) h3 h2
  refine
    { inv := hf.2.1
      apart := hf.2.2.1
      same := fun p hp ↦ ?_
      kept := fun p hp ↦ hf.1 p (h.kept p hp)
      own := fun p hp ↦ hroot p (hf.2.2.2.2.1 p hp)
      got := hf.2.2.2.2.2
      stackLive := fun x hx ↦ h.stackLive x ((hmem' x).mp hx).1
      swap := fun x ↦ ?_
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
      tabSrc := h.tabSrc }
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
    · exact .inr (.inl h')
    · exact key (hroot p (.inr (.inr h')))
    · exact .inr (.inr (.inr (.inr (isNone_of_kept h.kept h'))))
  · rw [hmem' x, h.swap x, List.mem_append, List.mem_append, hlv x]
    constructor
    · rintro ⟨h1 | h1 | h1, hne⟩
      · exact .inl h1
      · exact .inr (.inl ⟨h1, hne⟩)
      · exact .inr (.inr h1)
    · rintro (h1 | ⟨h1, hne⟩ | h1)
      · exact ⟨.inl h1, fun e ↦ (h.fresh x (hb x e)).1 h1.2 h1.1⟩
      · exact ⟨.inr (.inl h1), hne⟩
      · exact ⟨.inr (.inr h1), fun e ↦ h.not_tableNew (hb x e) (hbm x e).2.2.2.2.1 h1⟩
  · obtain ⟨hxl, hne⟩ := (hlv x).mp hx
    rcases h.handed x hxl with h1 | ⟨hm, hnw, hi⟩
    · exact .inl h1
    · exact .inr ⟨fun i hi' ↦ hf.1 _ (hm i hi'), hnw, fun i hi' ↦ ⟨(hi i hi').1,
        hnew _ (hi i hi').2.1 (hm i hi') (hoff x (hlv0 x hxl) hne _
          (ProverAsm.Commit.X64.inRange_add _ hi')), (hi i hi').2.2⟩⟩
  · obtain ⟨h1, h2, h3⟩ := h.table t htt
    refine ⟨DlogTableAt.swap (DlogTableAt.of_agree h1 hf.1 hag) (fun p hp ↦ ?_) ?_, h2, h3⟩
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
  · refine c.E.keep σ σ' (c.virt d) (c.virt d') c.threads h.pool hf.1 hR
      (fun x hx hn ↦ (hmem' x).mpr ⟨hx, fun e ↦ (h.fresh x (hb x e)).2.1 hn⟩)
      (fun x hx hxn ↦ absurd ((hmem' x).mp hx).1 hxn) (fun q hq ho ↦ ?_) hhole
    rcases hf.2.2.2.2.1 q ho with h' | h' | h'
    · exact .inl h'
    · exact .inr h'
    · exact absurd h' (hrb q hq)
  · obtain ⟨⟨hs1, hs2, hs3⟩, -, -, hsc, -, hgo⟩ := h.rtPre
    exact ⟨⟨hs1, hs2, fun i hi ↦ hf.1 _ (hs3 i hi)⟩, hf.2.1, hf.2.2.1,
      fun p hp ↦ hnew p (hsc p hp) (h.stack_mapped hp) (hstk p hp), hf.2.2.2.2.2, hgo⟩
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
    exact ⟨hnew p h1 h5 hnb, h2, fun hq ↦ h3 ((c.E.reads_frame _ _ hR p).mp hq), h4, hf.1 _ h5⟩

/-- **The `Mem` held after giving back `bs`**, blocks of the function's own, none the `Mem`'s; its
links' empty group (if any) apart from the stack and the live blocks. -/
theorem MemHeld.frees (h : Sofar c σ lv tb d) (henv : RunEnv c σ tb d) (hb : ∀ b ∈ bs, b ∈ lv)
    (F : Frame c.rt σ σ' (scratch c.m0 (c.S + segRunFrame)) (InRegions bs) (c.virt d) (c.virt d'))
    (hlive : LiveSwap σ σ' bs []) {hm : WalkMem.MemHdrs}
    {x : ProverAsm.Model.Execute.Mem ProverAsm.Model.Hints.GPow}
    (H : WalkMem.MemHeld σ d c.ma hm x tb) (hbl : ∀ y ∈ hm.blocks x, y ∉ bs)
    (hes : WalkMem.EmptyGroupOk σ d c.ma (c.stk :: σ.live)) :
    WalkMem.MemHeld σ' d' c.ma hm x tb := by
  have hla := h.apart
  have hbσ := fun (b : Region) (hbs : b ∈ bs) ↦ h.live_of_lv (hb b hbs)
  have hbm := fun (b : Region) (hbs : b ∈ bs) ↦ hla.2.2 b (hbσ b hbs)
  have hmem' := mem_of_swap hlive
  have hnwS := h.stack_noWrap
  obtain ⟨ht, -, -⟩ := henv.table
  have hdisj := H.disj
  -- What the run leaves alone.
  have hget : ∀ p, ¬ σ.own p → (d.get? p).isSome → ¬ scratchRet c.m0 (c.S + segRunFrame) p →
      ¬ InRegions bs p → d'.get? p = d.get? p := fun p h1 h2 h3 h4 ↦
    F.get_eq h1 (fun hs ↦ h3 (scratch_stk hs)) h4 h2
  -- The `Mem`'s bytes: not the runtime's, mapped, off the stack and `bs`.
  have hFoot : ∀ p, WalkMem.memFoot c.ma hm x p → ¬ σ.own p ∧ (d.get? p).isSome ∧
      ¬ scratchRet c.m0 (c.S + segRunFrame) p ∧ ¬ InRegions bs p := by
    rintro p (⟨r, hr, hp⟩ | ⟨h0, hp⟩)
    · have hnwr : NoWrap r.1 r.2 := hdisj.1 r hr
      refine ⟨H.notOwned p ⟨r, hr, hp⟩, ?_, ?_, fun ⟨b, hbs, hin⟩ ↦ ?_⟩
      · obtain ⟨i, hi, rfl⟩ := InRange.exists hp
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact H.mapped i hi
        · exact (H.live r hr').2.1 i hi
      · rcases List.mem_cons.mp hr with rfl | hr'
        · exact not_inRange_of_apart' (h.objsOff _ (by simp [objRegions])) hnwr hnwS hp
        · exact not_inRange_of_apart' (h.stackLive r (H.live r hr').1) hnwr hnwS hp
      · rcases List.mem_cons.mp hr with rfl | hr'
        · exact not_inRange_of_apart' (h.objsLive _ (by simp [objRegions]) b (hbσ b hbs)) hnwr
            (hbm b hbs).2.1 hp hin
        · exact not_inRange_of_apart' (apart_of_pairwise hla.2.1 (H.live r hr').1 (hbσ b hbs)
            fun e ↦ hbl r hr' (e ▸ hbs)) hnwr (hbm b hbs).2.1 hp hin
    · obtain ⟨hw1, hw2⟩ := WalkMem.links_words H.full
      obtain ⟨hnw, hby, hno, -, hap⟩ := hes hm.ctrl hw1 (by rw [← h0]; exact hw2)
      obtain ⟨i, hi, rfl⟩ := InRange.exists hp
      refine ⟨hno _ ⟨_, List.mem_singleton_self _, hp⟩, ?_,
        not_inRange_of_apart' (hap _ List.mem_cons_self) hnw hnwS hp, fun ⟨b, hbs, hin⟩ ↦
        not_inRange_of_apart' (hap _ (List.mem_cons_of_mem _ (hbσ b hbs))) hnw (hbm b hbs).2.1 hp
          hin⟩
      have := hby i (by simp; omega)
      rw [this]; rfl
  refine WalkMem.MemHeld.frame H F.1 (fun p hp ↦ ?_)
    (fun y hy ↦ (hmem' y).mpr ⟨(H.live y hy).1, hbl y hy⟩)
    (fun g hg y hy ↦ (hmem' y).mpr ⟨(tableBlocks_live (hg ▸ ht) y hy).1, fun e ↦ ?_⟩)
    (fun y hy hny ↦ absurd ((hmem' y).mp hy).1 hny) F.2.2.2.2.1 fun p hp ↦
      ⟨fun hf ↦ (hFoot p hf).2.2.2 hp, fun ht' ↦ (table_off_blocks h henv hb ht').2.2 hp⟩
  · rcases hp with hp | hp
    · obtain ⟨h1, h2, h3, h4⟩ := hFoot p hp
      exact hget p h1 h2 h3 h4
    · obtain ⟨h1, h2, h3⟩ := table_off_blocks h henv hb hp
      exact hget p h1 h2 (henv.table_off h hp) h3
  · exact not_apart_self (hbm y e).2.2.2.2.1 (((h.fresh y (hb y e)).2.2.1 y
      (List.mem_singleton_self _)).2 g hg y hy)

end

#guard_axioms Sofar.frees
#guard_axioms MemHeld.frees

end ProverX64V3Clmul.Execute.SegRun.Top
