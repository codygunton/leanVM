module

public import ProverX64V3Clmul.Execute.SegRun.Top.Safe
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Free
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Write

/-!
# `segments::run` by its cuts (x86-64): `Sofar` across a run that gives back blocks

`Sofar.free` for a list of blocks `bs` of the function's own, given back by callees that free more
than one block (`drop_glue`): the run is one `Frame` that wrote only the call's scratch stack and
gave the runtime the bytes of `bs`, its live blocks swapped for none (`LiveSwap σ σ' bs []`).

- `Sofar.frees`: `Sofar` after the run, with `lv` less `bs`;
- `RunEnv.frees`, `ObjsHeld.frees`: the callees' environment and the objects after it, none of `bs` a
  block of the objects'.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Hints ProverX64V3Clmul.Runtime

open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame runRoData)

open ProverX64V3Clmul.Execute.WalkMem (roData constRegs links_words)

open ProverX64V3Clmul.KeccakGkr (Frame Frame.get_eq Frame.mono Frame.threads not_isNone_of_isSome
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
theorem table_off_own (h : Sofar c σ lv tb d) (ht : DlogTableAt σ d tb)
    (hb : ∀ b ∈ bs, b ∈ lv) {p : BitVec 64} (hp : TableMem tb p) :
    ¬ σ.own p ∧ (d.get? p).isSome ∧ ¬ InRegions bs p := by
  have hla := h.apart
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

/-- `TABLE`'s memory is in none of the function's blocks, in the callees' environment. -/
theorem table_off_blocks (h : Sofar c σ lv tb d) (henv : RunEnv c σ tb d)
    (hb : ∀ b ∈ bs, b ∈ lv) {p : BitVec 64} (hp : TableMem tb p) :
    ¬ σ.own p ∧ (d.get? p).isSome ∧ ¬ InRegions bs p :=
  table_off_own h henv.table.1 hb hp

/-- **`Sofar` after giving back the blocks `bs`** of the function's own: from memory `d` to `d'` the
runtime went from `σ` to `σ'` (`Frame`) writing only the call's scratch stack and taking `bs` back,
the hole left alone; `lv'` is `lv` without `bs`. `htab`: the facts on `TABLE` (`RunEnv.table`, `SegRunPre.table`). -/
theorem Sofar.freesT (h : Sofar c σ lv tb d) (htab : DlogTableAt σ d tb ∧ TableOffStack (c.virt d) (c.S + segRunFrame) ∧
    TableBlocksOffStack tb (c.virt d) (c.S + segRunFrame)) (hb : ∀ b ∈ bs, b ∈ lv)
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
  -- Such a byte stays mapped.
  have hkp : ∀ p, ¬ σ.own p → ¬ InRegions bs p → (d.get? p).isSome → (d'.get? p).isSome :=
    fun p h1 h2 h3 ↦ hf.1 p (fun h ↦ h.elim h1 h2) h3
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
    · exact h.unmapped hp
    · exact hbB p hp
  -- `TABLE`'s memory keeps its bytes and is not the runtime's.
  have ht := htab.1
  have hbT := fun (p : BitVec 64) (hp : TableMem tb p) ↦ table_off_own h ht hb hp
  have hag : ∀ p, TableMem tb p → d'.get? p = d.get? p := fun p hp ↦ by
    obtain ⟨h1, h2, h3⟩ := hbT p hp
    exact hf.get_eq h1 (fun hs ↦ table_off_stk htab h hp (scratch_stk hs)) h3 h2
  refine
    { inv := hf.2.1
      apart := hf.2.2.1
      same := fun p hp ↦ ?_
      kept := h.kept_step hf.1 fun p hp ↦ hroot p (hp.imp_right .inr)
      threads := ⟨hf.threads.1.trans h.threads.1, hf.threads.2.trans h.threads.2⟩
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
        obtain ⟨h1, h2, h3, h4⟩ := h.ro_quiet hq
        exact hf.get_eq h1 (fun hs ↦ h3 (scratch_stk hs))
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
    · exact .inr (.inl h')
    · exact key (hroot p (.inr (.inr h')))
    · exact key (h.unmapped h')
  · refine h.swap.step (fr := bs) (fun x hx hn ↦ (hmem' x).mpr ⟨hx, hn⟩)
      (fun x hx h0 ↦ Classical.byContradiction fun hn ↦ (h.fresh x (hb x hx)).1 hn h0) (fun x hx ↦ (hmem' x).mpr ?_)
      fun x hx hn ↦ absurd ((hmem' x).mp hx).1 hn
    rcases List.mem_append.mp hx with h1 | h1
    · exact ⟨h.live_of_lv ((hlv x).mp h1).1, ((hlv x).mp h1).2⟩
    · exact ⟨h.swap.named x (List.mem_append_right _ h1), fun e ↦ h.not_tableNew (hb x e) (hbm x e).2.2.2.2.1 h1⟩
  · obtain ⟨hxl, hne⟩ := (hlv x).mp hx
    rcases h.handed x hxl with h1 | ⟨hm, hnw, hi⟩
    · exact .inl h1
    · exact .inr ⟨fun i hi' ↦ hkp _ (hi i hi').2.1 (hoff x (hlv0 x hxl) hne _
        (ProverAsm.Commit.X64.inRange_add _ hi')) (hm i hi'), hnw, fun i hi' ↦ ⟨(hi i hi').1,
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
  · obtain ⟨⟨hs1, hs2, hs3⟩, -, -, hsc, -, hgo⟩ := h.rtPre
    exact ⟨⟨hs1, hs2, fun i hi ↦ hkp _ (hsc _ (inRange_off0 hi))
      (hstk _ (inRange_off0 hi)) (hs3 i hi)⟩, hf.2.1, hf.2.2.1,
      fun p hp ↦ hnew p (hsc p hp) (h.stack_mapped hp) (hstk p hp), hf.2.2.2.2.2.1, hgo⟩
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
    exact ⟨hnew p h1 h5 hnb, h2, fun hq ↦ h3 ((c.E.reads_frame _ _ hR p).mp hq), h4, hkp p h1 hnb h5⟩

/-- **`Sofar` after giving back `bs`**, in the callees' environment (`Sofar.freesT`). -/
theorem Sofar.frees (h : Sofar c σ lv tb d) (henv : RunEnv c σ tb d) (hb : ∀ b ∈ bs, b ∈ lv)
    (hlv : ∀ x, x ∈ lv' ↔ x ∈ lv ∧ x ∉ bs)
    (hf : Frame c.rt σ σ' (scratch c.m0 (c.S + segRunFrame)) (InRegions bs) (c.virt d) (c.virt d'))
    (hlive : LiveSwap σ σ' bs []) (hhole : HoleKept (c.virt d) (c.virt d')) (hL : Layout c) :
    Sofar c σ' lv' tb d' :=
  h.freesT henv.table hb hlv hf hlive hhole hL

/-- **`Sofar` after freeing `b`**, a block of the function's own (`Sofar.frees`). -/
theorem Sofar.free {b : Region} (h : Sofar c σ lv tb d) (henv : RunEnv c σ tb d) (hb : b ∈ lv)
    (hlv : ∀ x, x ∈ lv' ↔ x ∈ lv ∧ x ≠ b)
    (hf : Frame c.rt σ σ' (scratch c.m0 (c.S + segRunFrame)) (InRange b.1 b.2) (c.virt d)
      (c.virt d'))
    (hlive : σ'.live = σ.live.erase b) (hhole : HoleKept (c.virt d) (c.virt d'))
    (hL : Layout c) : Sofar c σ' lv' tb d' :=
  h.frees (bs := [b]) henv (fun x hx ↦ List.mem_singleton.mp hx ▸ hb)
    (fun x ↦ by rw [hlv x, List.mem_singleton])
    (hf.mono (fun _ h ↦ h) fun p hp ↦ ⟨b, List.mem_singleton_self b, hp⟩)
    (fun x ↦ by
      rw [hlive, (nodup_live h.apart).mem_erase_iff, and_comm, List.mem_singleton]
      exact ⟨.inl, fun hx ↦ hx.resolve_right List.not_mem_nil⟩) hhole hL

/-- **The callees' environment with the runtime at `σ'`**, memory fixed, when `σ'` owns none of the
bytes the environment is about (`RunFoot`, the workers' kit's) and `TABLE`'s blocks are live. -/
theorem RunEnv.swapOn (h : RunEnv c σ tb d)
    (hno : ∀ q, RunFoot c tb q ∨ InRegions c.KS.ro q ∨ c.KS.reads q → ¬ σ'.own q)
    (hlt : ∀ g, tb = some g → ∀ x ∈ g.blocks ProverAsm.Model.Hints.babyTable, x ∈ σ'.live) : RunEnv c σ' tb d := by
  obtain ⟨hl, hf, hfa⟩ := h.consts.1
  have f5 : ∀ q, ConstByte q → ¬ σ'.own q := fun q hq ↦
    hno q (.inl (.inr (.inr (.inr (.inr (.inl hq))))))
  refine ⟨h.shared, fun q hq ↦ ?_, h.jt, h.wconsts, h.roTable, h.constsTable, fun r hr ↦ ?_,
    ⟨⟨fun l hlm ↦ ⟨(hl l hlm).1, (hl l hlm).2.1, (hl l hlm).2.2.1, (hl l hlm).2.2.2.1, fun i hi ↦
        f5 _ (.inl ⟨l, hlm, inRange_off0 hi⟩)⟩,
      ⟨hf.1, ⟨hf.2.1.1, hf.2.1.2.1, hf.2.1.2.2.1, fun i hi ↦ f5 _ (.inr (.inr (inRange_off0 hi)))⟩, hf.2.2⟩,
      hfa.1, hfa.2.1, fun i hi ↦ f5 _ (.inr (.inl (inRange_off0 hi)))⟩, h.consts.2.1,
      ⟨h.consts.2.2.1.1, h.consts.2.2.1.2.1, fun i hi ↦
        hno _ (.inl (.inr (.inr (.inr (.inr (.inr (.inl (inRange_off0 hi))))))))⟩, h.consts.2.2.2⟩,
    ⟨DlogTableAt.swap h.table.1 (fun q ⟨r, hr, hin⟩ ↦ ?_) hlt, h.table.2.1, h.table.2.2⟩,
    ⟨⟨h.errConsts.1.1, fun r hr ↦ ⟨(h.errConsts.1.2 r hr).1, (h.errConsts.1.2 r hr).2.1, fun i hi ↦
      hno _ (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨r, hr, inRange_off0 hi⟩))))))))⟩⟩,
      h.errConsts.2⟩, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · obtain ⟨h1, -, h3, h4⟩ := h.readsOk q hq
    exact ⟨h1, hno q (.inl (.inl hq)), h3, h4⟩
  · obtain ⟨h1, h2, h3, -⟩ := h.ro r hr
    exact ⟨h1, h2, h3, fun i hi ↦
      hno _ (.inl (.inr (.inr (.inr (.inl ⟨r, hr, inRange_off0 hi⟩)))))⟩
  · rw [List.mem_singleton] at hr
    subst hr
    exact hno q (.inl (.inr (.inl (.inl hin))))
  · obtain ⟨⟨h1, h2, h3, -⟩, h4⟩ := h.runRo q hq
    refine ⟨⟨h1, h2, h3, fun i hi ↦
      hno _ (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨q, hq, ?_⟩))))))))⟩, h4⟩
    rw [runRoData_len q hq]
    exact inRange_off0 hi
  · obtain ⟨h1, -, h3⟩ := h.kitSafe q hq
    exact ⟨h1, hno q (.inr hq), h3⟩

/-- **The objects with the runtime after the blocks `bs` are given back**, memory fixed: it owns also
their bytes (`hown`), which the objects do not read (`hoff`); the live blocks are the same but `bs`
(`hl1`, `hl2`), none of the objects' or `TABLE`'s. As `ObjsHeld.swap`. -/
theorem ObjsHeld.swapOffs {w : ProverAsm.Model.Execute.WalkState ProverAsm.Model.Hints.GPow}
    {es : List ProverAsm.Model.Trace.Emit}
    {bl : List Region} (ho : ObjsHeld c σ tb d w es bl)
    (hown : ∀ q, σ'.own q → σ.own q ∨ (d.get? q).isNone ∨ InRegions bs q)
    (hl1 : ∀ x ∈ σ.live, x ∉ bs → x ∈ σ'.live) (hl2 : ∀ x ∈ σ'.live, x ∈ σ.live)
    (hbl : ∀ x ∈ bl, x ∉ bs) (htb : ∀ g, tb = some g → ∀ x ∈ g.blocks ProverAsm.Model.Hints.babyTable, x ∉ bs)
    (hoff : ∀ q, ObjsFoot c tb d bl q → ¬ InRegions bs q) : ObjsHeld c σ' tb d w es bl := by
  obtain ⟨hm, hs', ent, hc, pcs, rh, hk, hM, hR, hE, h240, hRS, hV, hH, hbe, ⟨hEG, hAl⟩⟩ := ho
  have hmb : ∀ x ∈ hm.blocks (gless w.1), x ∈ bl := fun x hx ↦ by
    rw [hbe]
    simp only [List.mem_append]
    exact .inl (.inl (.inl (.inl hx)))
  refine ⟨hm, hs', ent, hc, pcs, rh, hk, ?_, hR, hE, h240, hRS, hV, hH, hbe, ⟨?_, hAl⟩⟩
  · refine hM.frame (d' := d) (fun _ _ ↦ rfl)
      (fun x hx ↦ hl1 x (hM.live x hx).1 (hbl x (hmb x hx)))
      (fun g hg x hx ↦ hl1 x ?_ (htb g hg x hx)) (fun x hx hnx ↦ absurd (hl2 x hx) hnx) hown
      fun q hq ↦ ⟨fun hf ↦ ?_, fun ht ↦ hoff q (.inr (.inr (.inr (.inr (.inr (.inl ht)))))) hq⟩
    · subst hg
      exact ((tableBlocks_live hM.table) x hx).1
    · rcases hf with ⟨r, hr, hin⟩ | ⟨hz, hin⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact hoff q (.inl hin) hq
        · exact hoff q (.inr (.inr (.inr (.inl ⟨r, hmb r hr, hin⟩)))) hq
      · obtain ⟨h1, h2⟩ := links_words hM.full
        rw [hz] at h2
        exact hoff q (.inr (.inr (.inr (.inr (.inr (.inr ⟨hm.ctrl, h1, h2, hin⟩)))))) hq
  · intro ctrl h1 h2
    obtain ⟨a1, a2, a3, a4, a5⟩ := hEG ctrl h1 h2
    refine ⟨a1, a2, fun q hq hoq ↦ ?_, a4, fun r hr ↦ ?_⟩
    · obtain ⟨r, hr, hin⟩ := id hq
      rw [List.mem_singleton] at hr
      subst hr
      rcases hown q hoq with h | h | h
      · exact a3 q hq h
      · obtain ⟨i, hi, rfl⟩ := InRange.exists hin
        refine isSome_isNone ?_ h
        rw [a2 i (by simpa using hi)]
        rfl
      · exact hoff q (.inr (.inr (.inr (.inr (.inr (.inr ⟨ctrl, h1, h2, hin⟩)))))) h
    · rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact a5 _ (List.mem_append_left _ List.mem_cons_self)
        · exact a5 _ (List.mem_append_left _ (List.mem_cons_of_mem _ (hl2 r hr)))
      · exact a5 _ (List.mem_append_right _ hr)

/-- What the callees' environment reads: read-only bytes, `TABLE`'s memory or the `Mem`'s plan word. -/
theorem RunFoot.ro {p : BitVec 64} (hp : RunFoot c tb p) :
    RoByte c p ∨ TableMem tb p ∨ InRange (c.ma + 728#64) 8 p := by
  have img : ∀ {r : Region}, r ∈ roData ++ constRegs ++ errConstRegions ++
      ProverAsm.Statement.tableRegions runRoData → InRange r.1 r.2 p → RoByte c p := fun hr hin ↦
    .inl ⟨_, List.mem_append_left _ hr, hin⟩
  rcases hp with hp | hp | hp | ⟨q, hq, hp⟩ | (⟨l, hl, hp⟩ | hp | hp) | hp | ⟨r, hr, hp⟩ | ⟨q, hq, hp⟩
  · exact .inl (.inr (.inl hp))
  · exact .inr (.inl hp)
  · exact .inr (.inr hp)
  · exact .inl (img (r := q) (by simp [hq]) hp)
  · exact .inl (img (r := (addrOf l, 16)) (by
      simp only [constRegs, List.mem_append, List.mem_map]
      exact .inl (.inl (.inr (.inl ⟨l, hl, rfl⟩)))) hp)
  · exact .inl (img (r := (addrOf Field.Inv.frobLabel, 6144)) (by simp [constRegs]) hp)
  · exact .inl (img (r := (ProverX64V3Clmul.Hints.errnoSlot, 8)) (by simp [constRegs]) hp)
  · exact .inl (img (r := (addrOf vtableLabel + 32#64, 8)) (by simp [constRegs]) hp)
  · exact .inl (img (r := r) (by simp [hr]) hp)
  · exact .inl (img (r := (addrOf q.1, q.2.length))
      (List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩)) hp)

/-- **The function's blocks hold nothing the callees' environment reads.** -/
theorem runFoot_off (hL : Layout c) (h : Sofar c σ lv tb d) (henv : RunEnv c σ tb d)
    (hb : ∀ b ∈ bs, b ∈ lv) {p : BitVec 64} (hp : RunFoot c tb p) : ¬ InRegions bs p := by
  rcases hp.ro with hp | hp | hp
  · exact fun ⟨b, hbs, hin⟩ ↦ (h.ro_quiet hp).2.2.2
      (.inr ⟨b, List.mem_append_right _ (hb b hbs), hin⟩)
  · exact (table_off_blocks h henv hb hp).2.2
  · rintro ⟨b, hbs, hin⟩
    have hbl := h.live_of_lv (hb b hbs)
    refine not_inRange_of_apart' (h.objsLive (c.ma, WalkMem.memBytes) (by simp [objRegions]) b hbl)
      (hL.objs_noWrap _ (by simp [objRegions])) (h.apart.2.2 b hbl).2.1 ?_ hin
    obtain ⟨i, hi, rfl⟩ := InRange.exists hp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_off0 (show 728 + i < 768 by omega)

/-- **The callees' environment after giving back `bs`**, blocks of the function's own that hold none of the
workers' kit's data. -/
theorem RunEnv.frees (hL : Layout c) (h : Sofar c σ lv tb d) (henv : RunEnv c σ tb d)
    (hb : ∀ b ∈ bs, b ∈ lv) (hkit : ∀ q, InRegions c.KS.ro q ∨ c.KS.reads q → ¬ InRegions bs q)
    (F : Frame c.rt σ σ' (scratch c.m0 (c.S + segRunFrame)) (InRegions bs) (c.virt d) (c.virt d'))
    (hlive : LiveSwap σ σ' bs []) : RunEnv c σ' tb d' := by
  have hsafe : ∀ q, RunFoot c tb q ∨ InRegions c.KS.ro q ∨ c.KS.reads q →
      Safe c σ d q ∧ ¬ InRegions bs q := fun q hq ↦ by
    rcases hq with hq | hq
    · exact ⟨RunFoot.safe hL h henv hq, runFoot_off hL h henv hb hq⟩
    · exact ⟨henv.kit_safe hq, hkit q hq⟩
  refine (henv.swapOn (fun q hq ho ↦ ?_) fun g hg x hx ↦ ?_).agree (fun q hq ↦ ?_) fun q hq ↦ ?_
  · obtain ⟨hs, hn⟩ := hsafe q hq
    rcases F.2.2.2.2.1 q ho with h' | h' | h'
    · exact hs.1.1 h'
    · exact not_isNone_of_isSome hs.1.2 h'
    · exact hn h'
  · refine (mem_of_swap hlive x).mpr ⟨(tableBlocks_live (hg ▸ henv.table.1) x hx).1, fun e ↦ ?_⟩
    exact not_apart_self (h.apart.2.2 x (h.live_of_lv (hb x e))).2.2.2.2.1
      (((h.fresh x (hb x e)).2.2.1 x (List.mem_singleton_self _)).2 g hg x hx)
  · exact F.1 q (fun ho ↦ ho.elim (henv.kitSafe q hq).2.1 (hkit q hq)) (henv.mapped hq)
  · obtain ⟨hs, hn⟩ := hsafe q (.inl hq)
    exact F.get_eq hs.1.1 (fun h' ↦ hs.2 (scratch_stk h')) hn hs.1.2

/-- **The objects after giving back `bs`**, blocks of the function's own, none the objects' `bl`. -/
theorem ObjsHeld.frees (hL : Layout c) (h : Sofar c σ lv tb d) (henv : RunEnv c σ tb d)
    (hb : ∀ b ∈ bs, b ∈ lv) {w : ProverAsm.Model.Execute.WalkState ProverAsm.Model.Hints.GPow}
    {es : List ProverAsm.Model.Trace.Emit} {bl : List Region} (ho : ObjsHeld c σ tb d w es bl)
    (hbl : ∀ x ∈ bl, x ∈ σ.live) (hn : ∀ x ∈ bl, x ∉ bs)
    (F : Frame c.rt σ σ' (scratch c.m0 (c.S + segRunFrame)) (InRegions bs) (c.virt d) (c.virt d'))
    (hlive : LiveSwap σ σ' bs []) : ObjsHeld c σ' tb d' w es bl := by
  have hbσ := fun (b : Region) (hbs : b ∈ bs) ↦ h.live_of_lv (hb b hbs)
  have hnw := fun (b : Region) (hbs : b ∈ bs) ↦ (h.apart.2.2 b (hbσ b hbs)).2.1
  have obj : ∀ r ∈ objRegions c, ∀ p, InRange r.1 r.2 p → ¬ InRegions bs p :=
    fun r hr p hp ⟨b, hbs, hin⟩ ↦ not_inRange_of_apart' (h.objsLive r hr b (hbσ b hbs))
      (hL.objs_noWrap r hr) (hnw b hbs) hp hin
  -- what the objects read is in none of `bs`
  have hoff : ∀ p, ObjsFoot c tb d bl p → ¬ InRegions bs p := fun p hp ↦ by
    rcases hp with hp | hp | hp | ⟨r, hr, hp⟩ | hp | hp | ⟨ctrl, h1, h2, hp⟩
    · exact obj (c.ma, WalkMem.memBytes) (by simp [objRegions]) p hp
    · exact obj (c.ra, SegRun.runBytes) (by simp [objRegions]) p hp
    · exact obj (c.la, 24) (by simp [objRegions]) p hp
    · rintro ⟨b, hbs, hin⟩
      exact not_inRange_of_apart' (apart_of_pairwise h.apart.2.1 (hbl r hr) (hbσ b hbs)
        fun e ↦ hn r hr (e ▸ hbs)) (h.apart.2.2 r (hbl r hr)).2.1 (hnw b hbs) hp hin
    · exact runFoot_off hL h henv hb (.inl hp)
    · exact runFoot_off hL h henv hb (.inr (.inl hp))
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hEG, -⟩⟩ := ho
      obtain ⟨a1, -, -, -, a5⟩ := hEG ctrl h1 h2
      rintro ⟨b, hbs, hin⟩
      exact not_inRange_of_apart' (a5 _ (List.mem_append_left _ (List.mem_cons_of_mem _
        (hbσ b hbs)))) a1 (hnw b hbs) hp hin
  refine (ho.swapOffs (bs := bs) F.2.2.2.2.1 (fun x hx hnx ↦ (mem_of_swap hlive x).mpr ⟨hx, hnx⟩)
    (fun x hx ↦ ((mem_of_swap hlive x).mp hx).1) hn (fun g hg x hx e ↦ ?_) hoff).agree
    fun p hp ↦ ?_
  · exact not_apart_self (h.apart.2.2 x (hbσ x e)).2.2.2.2.1
      (((h.fresh x (hb x e)).2.2.1 x (List.mem_singleton_self _)).2 g hg x hx)
  · have hs := ObjsFoot.safe hL h henv ho hbl hp
    exact F.get_eq hs.1.1 (fun h' ↦ hs.2 (scratch_stk h')) (hoff p hp) hs.1.2

end

#guard_axioms Sofar.frees

#guard_axioms RunEnv.frees

#guard_axioms ObjsHeld.frees

end ProverX64V3Clmul.Execute.SegRun.Top
