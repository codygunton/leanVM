module

public import ProverX64V3Clmul.Execute.SegRun.Top.Bridge
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Call
public import ProverAsm.Commit.X64.Mem

/-!
# `segments::run`'s cuts (x86-64): `Sofar` across any step

`Sofar.step`: `Sofar` after a step of the call given as a `DispatchEnv.Next` from the blocks `lv` to
`lv'`, which may write the call's bytes (`Wable`), `TABLE`'s memory and what the pool's environment
writes, and may build `TABLE`. Every new byte comes from where new memory comes from (`Src`): the
runtime, unmapped memory, the blocks given back, a freed scratch line. A `free`, a drop, a call that
swaps blocks, a dispatch and the pool's setup are instances; they differ in how they show the `Next`
(`Sofar.step_keep` where the pool is left alone).

The lemmas before it say what a byte of `Src` is not: on the call's stack, an object's, `TABLE`'s, a
read-only one.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open NativeRustcX64.Sym.Cfg (common_of_not_apart addr_of_range)
open ProverX64V3Clmul.Hints ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Runtime (StackOk.of_same)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

public section

/-- A built table stays (`TableStep` is transitive). -/
theorem tableStep_trans {tb0 tb tb' : Option GPowHdr} (h1 : TableStep tb0 tb) (h2 : TableStep tb tb') :
    TableStep tb0 tb' := fun h ↦ by
  have e := h1 h
  rw [h2 (by rw [e]; exact h), e]

/-- `TABLE`'s memory grows along a `TableStep`. -/
theorem tableMem_mono [Kraken.Labels] {tb tb' : Option GPowHdr} (h : TableStep tb tb') {p : BitVec 64}
    (hp : TableMem tb p) : TableMem tb' p := by
  rcases hp with hp | ⟨g, rfl, hp⟩
  · exact .inl hp
  · exact .inr ⟨g, h rfl, hp⟩

/-- **The table's blocks built in two steps** are those built in one. -/
theorem mem_tableNew_trans {tb0 tb tb' : Option GPowHdr} (h1 : TableStep tb0 tb)
    (h2 : TableStep tb tb') {x : Region} :
    x ∈ tableNew tb0 tb ∨ x ∈ tableNew tb tb' ↔ x ∈ tableNew tb0 tb' := by
  cases tb0 with
  | some a =>
    have e1 : tb = some a := h1 rfl
    subst e1
    have e2 : tb' = some a := h2 rfl
    subst e2
    simp [tableNew]
  | none =>
    cases tb with
    | none => simp [tableNew]
    | some b =>
      have e2 : tb' = some b := h2 rfl
      subst e2
      simp [tableNew]

/-- A built table's blocks are live. -/
theorem table_live [Kraken.Labels] {σ : RtState} {d : DataMem} {tb : Option GPowHdr}
    (h : DlogTableAt σ d tb) {g : GPowHdr} (hg : tb = some g) {x : Region}
    (hx : x ∈ g.blocks ProverAsm.Model.Hints.babyTable) : x ∈ σ.live := by
  obtain ⟨-, -, -, -, hw⟩ := h
  subst hg
  exact (hw.2.2.2.1 x hx).1

/-- Two distinct live blocks are apart. -/
theorem apart_of_ne : ∀ {l : List Region}, l.Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) →
    ∀ {x y : Region}, x ∈ l → y ∈ l → x ≠ y → Apart x.1 x.2 y.1 y.2
  | [], _, _, _, hx, _, _ => by cases hx
  | z :: t, h, x, y, hx, hy, hne => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp hx with ex | hx' <;> rcases List.mem_cons.mp hy with ey | hy'
    · exact absurd (ex.trans ey.symm) hne
    · subst ex
      exact h.1 y hy'
    · subst ey
      have := h.1 x hx'
      unfold Apart at this ⊢
      omega
    · exact apart_of_ne h.2 hx' hy' hne

/-- Two apart ranges that do not wrap around share no byte. -/
theorem not_inRange_both {a b p : BitVec 64} {n k : Nat} (hap : Apart a n b k) (ha : NoWrap a n)
    (hb : NoWrap b k) (h1 : InRange a n p) (h2 : InRange b k p) : False := by
  unfold NoWrap at ha hb
  rw [ProverX64V3Clmul.Runtime.inRange_iff ha] at h1
  rw [ProverX64V3Clmul.Runtime.inRange_iff hb] at h2
  unfold Apart at hap
  omega

/-- A block of the table after a step is one of the old table's or a new one. -/
theorem tableBlock_split {tb tb' : Option GPowHdr} (hs : TableStep tb tb') {g : GPowHdr}
    (e : tb' = some g) {x : Region} (hx : x ∈ g.blocks ProverAsm.Model.Hints.babyTable) :
    tb = some g ∨ x ∈ tableNew tb tb' := by
  by_cases h : tb.isSome
  · exact .inl ((hs h).symm.trans e)
  · rw [Option.not_isSome_iff_eq_none.mp h, e]
    exact .inr hx

/-- A byte of `TABLE` after a step is one of the old `TABLE`'s or in a new block. -/
theorem tableMem_split [Kraken.Labels] {tb tb' : Option GPowHdr} (hs : TableStep tb tb')
    {q : BitVec 64} (hq : TableMem tb' q) :
    TableMem tb q ∨ ∃ x ∈ tableNew tb tb', InRange x.1 x.2 q := by
  rcases hq with hq | ⟨g, e, x, hx, hin⟩
  · exact .inl (.inl hq)
  · exact (tableBlock_split hs e hx).imp (fun e' ↦ .inr ⟨g, e', x, hx, hin⟩) fun h ↦ ⟨x, h, hin⟩

variable [Host] {c : Ctx} {σ σ' : RtState} {lv lv' L : List Region} {tb tb' : Option GPowHdr}
  {d d' : DataMem} {q : BitVec 64}

omit [Host] in
/-- `n` bytes below `x` and the 8 at `x`, not wrapping. -/
theorem noWrap_below {x : BitVec 64} {n : Nat} (h1 : n ≤ x.toNat) (h2 : NoWrap x 8) :
    NoWrap (x - BitVec.ofNat 64 n) (n + 8) := by
  unfold NoWrap at h2 ⊢
  rw [toNat_sub_ofNat h1]
  omega

/-- The entry's RSP above the call's stack, the return address below `2 ^ 64`. -/
theorem Sofar.stk (h : Sofar c σ lv tb d) :
    c.S + segRunFrame ≤ (rspOf c.m0).toNat ∧ NoWrap (rspOf c.m0) 8 := by
  obtain ⟨⟨h1, h2, -⟩, -⟩ := h.rtPre
  exact ⟨h1, h2⟩

/-- The stack below the entry's RSP: `S + segRunFrame` bytes and the return address, not
wrapping. -/
theorem Sofar.stack_noWrap (h : Sofar c σ lv tb d) :
    NoWrap (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)) (c.S + segRunFrame + 8) := by
  obtain ⟨h1, h2⟩ := h.stk
  exact noWrap_below h1 h2

/-! ## What new memory is not -/

/-- A scratch line is live. -/
theorem Sofar.line_live (h : Sofar c σ lv tb d) {b : Region} (hb : c.E.line σ (c.virt d) b) :
    b ∈ σ.live :=
  c.E.needs_live _ _ _ _ h.pool (c.E.line_needs _ _ _ hb)

omit [Host] in
theorem src_mono [Kraken.Labels] {E : DispatchEnv} {m : MachineData} {L L' : List Region}
    (hs : ∀ b ∈ L, b ∈ L') (h : E.Src σ m L q) : E.Src σ m L' q :=
  h.imp_right (Or.imp_right (Or.imp_left fun ⟨b, hb, hin⟩ ↦ ⟨b, hs b hb, hin⟩))

/-- New memory is off the call's stack. -/
theorem Sofar.src_off_stack (h : Sofar c σ lv tb d) (hl : ∀ b ∈ L, b ∈ σ.live)
    (hq : c.E.Src σ (c.virt d) L q) : ¬ scratchRet c.m0 (c.S + segRunFrame) q := fun hs ↦ by
  have hg := h.stack_good hs
  have key : ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := fun b hb hin ↦
    not_inRange_both (h.stackLive b hb) (h.apart.2.2 b hb).2.1 h.stack_noWrap hin hs
  rcases hq with hq | hq | ⟨b, hb, hin⟩ | ⟨b, hb, hin⟩
  · exact hg.1 hq
  · exact isSome_isNone hg.2 hq
  · exact key b (hl b hb) hin
  · exact key b (h.line_live hb) hin

/-- New memory is no object's. -/
theorem Sofar.src_off_obj (hL : Layout c) (h : Sofar c σ lv tb d) (hl : ∀ b ∈ L, b ∈ σ.live)
    (hq : c.E.Src σ (c.virt d) L q) {r : Region} (hr : r ∈ objRegions c) : ¬ InRange r.1 r.2 q :=
  fun hs ↦ by
    obtain ⟨h1, -, -, -, h5⟩ := h.wOk q (.inr ⟨r, List.mem_append_left _ hr, hs⟩)
    have key : ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := fun b hb hin ↦
      not_inRange_both (h.objsLive r hr b hb) (hL.objs_noWrap r hr) (h.apart.2.2 b hb).2.1 hs hin
    rcases hq with hq | hq | ⟨b, hb, hin⟩ | ⟨b, hb, hin⟩
    · exact h1 hq
    · exact isSome_isNone h5 hq
    · exact key b (hl b hb) hin
    · exact key b (h.line_live hb) hin

/-- A block apart from `TABLE` holds none of its bytes. -/
theorem offTable_byte' (htb : DlogTableAt σ d tb) (hla : LiveApart σ d) {b : Region}
    (hb : NoWrap b.1 b.2) (ho : OffTable tb [b]) (hin : InRange b.1 b.2 q) : ¬ TableMem tb q := by
  obtain ⟨h1, h2⟩ := ho b (List.mem_singleton_self _)
  rintro (hq | ⟨g, e, x, hx, hq⟩)
  · exact not_inRange_both h1 hb htb.2.1 hin hq
  · exact not_inRange_both (h2 g e x hx) hb (hla.2.2 x (table_live htb e hx)).2.1 hin hq

/-- New memory taken from the call's own blocks is none of `TABLE`'s. -/
theorem Sofar.src_off_table (h : Sofar c σ lv tb d) (htb : DlogTableAt σ d tb)
    (hq : c.E.Src σ (c.virt d) lv q) : ¬ TableMem tb q := fun ht ↦ by
  have hg := table_good htb h.apart ht
  rcases hq with hq | hq | ⟨b, hb, hin⟩ | ⟨b, hb, hin⟩
  · exact hg.1 hq
  · exact isSome_isNone hg.2 hq
  · exact offTable_byte' htb h.apart (h.apart.2.2 b (h.live_of_lv hb)).2.1 (h.fresh b hb) hin ht
  · exact offTable_byte' htb h.apart (h.apart.2.2 b (h.line_live hb)).2.1 (h.tabLine b hb) hin ht

/-- **No dispatch writes `TABLE`'s memory**: what it writes the pool's environment reads (`tabReads`), or it is in
a scratch line (`tabLine`). -/
theorem Sofar.tabWrites (h : Sofar c σ lv tb d) (htb : DlogTableAt σ d tb)
    (hq : c.E.writes σ (c.virt d) q) : ¬ TableMem tb q :=
  (c.E.writes_reads _ _ _ hq).elim (h.tabReads q) fun ⟨b, hb, hin⟩ ↦
    offTable_byte' htb h.apart (h.apart.2.2 b (h.line_live hb)).2.1 (h.tabLine b hb) hin

/-- New memory at a cut was new memory at the entry. -/
theorem Sofar.src0 (h : Sofar c σ lv tb d)
    (hq : c.E.Src σ (c.virt d) (lv ++ tableNew c.tb0 tb) q) : c.E.Src c.σ0 c.m0 c.bl0 q :=
  h.next.src (fun _ hq ↦ .inr (h.unm0 hq)) (fun _ hb _ hq ↦ h.blk_src hb hq) hq

/-! ## The step -/

/-- **`Sofar` across a step** from memory `d` and the runtime at `σ` to `d'` and `σ'`, the call's
blocks `lv` replaced by `lv'`, `TABLE` gone from `tb` to `tb'`:
- `hN`: the pool's environment, the runtime's memory and the live blocks (`DispatchEnv.Next`);
- `hso`: memory changed only where the runtime owned it, at bytes the call writes itself, in
  `TABLE`'s memory, where the pool's environment writes, and where it was unmapped;
- `hlv`: a block of `lv'` was one of `lv` or is new memory; `htN`: a block of the table built in the
  step is none of `lv'` and new memory. -/
theorem Sofar.step (hL : Layout c) (h : Sofar c σ lv tb d) (htb : DlogTableAt σ d tb)
    (hN : c.E.Next c.threads σ σ' (c.virt d) (c.virt d') (lv ++ tableNew c.tb0 tb)
      (lv' ++ tableNew c.tb0 tb'))
    (hinv : c.rt.Inv σ' d') (hla' : LiveApart σ' d') (hgot : GotSlots σ' d') (hk : Kept d d')
    (hhole : HoleKept (c.virt d) (c.virt d'))
    (hso : SameOutside d d' fun p ↦ σ.own p ∨ Wable c lv p ∨ TableMem tb' p ∨
      c.E.writes σ (c.virt d) p ∨ (d.get? p).isNone)
    (hlv : ∀ b ∈ lv', b ∈ lv ∨ ∀ q, InRange b.1 b.2 q → c.E.Src σ (c.virt d) lv q)
    (hstep : TableStep tb tb') (htb' : DlogTableAt σ' d' tb')
    (htN : ∀ b ∈ tableNew tb tb', b ∉ lv' ∧
      ∀ q, InRange b.1 b.2 q → c.E.Src σ (c.virt d) lv q) :
    Sofar c σ' lv' tb' d' := by
  have hmid : ∀ b ∈ lv ++ tableNew c.tb0 tb, b ∈ σ.live := fun b hb ↦ h.live_of_new hb
  have up : ∀ {q}, c.E.Src σ (c.virt d) lv q →
      c.E.Src σ (c.virt d) (lv ++ tableNew c.tb0 tb) q := src_mono fun _ ↦ List.mem_append_left _
  have tn : ∀ {x}, x ∈ tableNew c.tb0 tb ∨ x ∈ tableNew tb tb' ↔ x ∈ tableNew c.tb0 tb' :=
    mem_tableNew_trans h.tabStep hstep
  -- the step's blocks are live after it
  have live' : ∀ b ∈ lv' ++ tableNew c.tb0 tb', b ∈ σ'.live := fun b hb ↦ by
    obtain ⟨_, _, -, hs, -, -⟩ := hN.live
    exact (hs b).mpr (.inr (List.mem_append_left _ hb))
  have hpos : ∀ b ∈ σ'.live, 0 < b.2 := fun b hb ↦ (hla'.2.2 b hb).2.2.2.2.1
  have hnw : ∀ b ∈ σ'.live, NoWrap b.1 b.2 := fun b hb ↦ (hla'.2.2 b hb).2.1
  have hN' := h.next_trans hN
  -- a block live now and not before is made of new memory
  have hbytes : ∀ x ∈ σ'.live, x ∉ σ.live → ∀ q, InRange x.1 x.2 q →
      c.E.Src σ (c.virt d) (lv ++ tableNew c.tb0 tb) q := fun x hx hn q hin ↦ by
    obtain ⟨_, pn, -, hs, -, hp⟩ := hN.live
    rcases (hs x).mp hx with h1 | h1
    · exact absurd h1.1 hn
    rcases List.mem_append.mp h1 with h1 | h1
    · rcases List.mem_append.mp h1 with h1 | h1
      · rcases hlv x h1 with h2 | h2
        · exact absurd (h.live_of_lv h2) hn
        · exact up (h2 q hin)
      · obtain ⟨g, e, hg⟩ := mem_tableNew h1
        rcases tableBlock_split hstep e hg with e' | h2
        · exact absurd (table_live htb e' hg) hn
        · exact up ((htN x h2).2 q hin)
    · exact (hp x h1).2.2 q hin
  -- a byte of a block apart from ranges that new memory misses
  have hapN : ∀ x ∈ σ'.live, x ∉ σ.live → ∀ (a : BitVec 64) (l : Nat), 0 < l →
      (∀ q, c.E.Src σ (c.virt d) (lv ++ tableNew c.tb0 tb) q → ¬ InRange a l q) →
      Apart x.1 x.2 a l := fun x hx hn a l hl ho ↦
    apart_of_inRange (hpos x hx) hl fun q h1 h2 ↦ ho q (hbytes x hx hn q h1) h2
  -- the blocks of `lv'` are apart from `TABLE`
  have hfresh : ∀ b ∈ lv', OffTable tb' [b] := fun b hb r hr ↦ by
    rw [List.mem_singleton] at hr
    subst hr
    have hbl := live' r (List.mem_append_left _ hb)
    have old : OffTable tb [r] := by
      rcases hlv r hb with h1 | h1
      · exact h.fresh r h1
      · intro r' hr'
        rw [List.mem_singleton] at hr'
        subst hr'
        exact ⟨apart_of_inRange (hpos r' hbl) (by decide) fun q h2 h3 ↦
            h.src_off_table htb (h1 q h2) (.inl h3),
          fun g e x hx ↦ apart_of_inRange (hpos r' hbl)
            (h.apart.2.2 x (table_live htb e hx)).2.2.2.2.1 fun q h2 h3 ↦
              h.src_off_table htb (h1 q h2) (.inr ⟨g, e, x, hx, h3⟩)⟩
    obtain ⟨o1, o2⟩ := old r (List.mem_singleton_self _)
    refine ⟨o1, fun g e x hx ↦ ?_⟩
    rcases tableBlock_split hstep e hx with e' | hx'
    · exact o2 g e' x hx
    · exact apart_of_ne hla'.2.1 hbl (table_live htb' e hx) fun he ↦ (htN x hx').1 (he ▸ hb)
  -- what the pool's environment writes is what the postcondition allows
  have hW : ∀ p, c.E.writes σ (c.virt d) p → c.σ0.own p ∨ scratch c.m0 (c.S + segRunFrame) p ∨
      c.W p ∨ TableMem tb p ∨ (c.m0.dmem.get? p).isNone := fun p hp ↦
    (h.next.writes p hp).elim (fun h1 ↦ .inr (.inr (.inl (.inr h1)))) src_same
  have up' : ∀ {p}, c.σ0.own p ∨ scratch c.m0 (c.S + segRunFrame) p ∨ c.W p ∨ TableMem tb p ∨
      (c.m0.dmem.get? p).isNone → c.σ0.own p ∨ scratch c.m0 (c.S + segRunFrame) p ∨ c.W p ∨
      TableMem tb' p ∨ (c.m0.dmem.get? p).isNone := fun hp ↦
    hp.imp_right (Or.imp_right (Or.imp_right (Or.imp_left (tableMem_mono hstep))))
  -- what the pool reads now
  have hrd : ∀ q, c.E.reads σ' (c.virt d') q → c.E.reads σ (c.virt d) q ∨
      c.E.Src σ (c.virt d) (lv ++ tableNew c.tb0 tb) q := hN.reads
  -- `TABLE`'s bytes are the old ones or new memory
  have hT : ∀ q, TableMem tb' q → TableMem tb q ∨ c.E.Src σ (c.virt d) lv q := fun q hq ↦
    (tableMem_split hstep hq).imp_right fun ⟨x, hx, hin⟩ ↦ (htN x hx).2 q hin
  refine
    { inv := hinv
      apart := hla'
      same := fun p hp ↦ ?_
      kept := fun p hp ↦ hk p (h.kept p hp)
      got := hgot
      next := hN'
      handed := fun b hb ↦ ?_
      table := fun t ht ↦ ?_
      tabStep := tableStep_trans h.tabStep hstep
      hole := h.hole.trans hhole
      stackLive := fun x hx ↦ ?_
      rtPre := ⟨StackOk.of_same h.rtPre.1 rfl hk, hinv, hla',
        fun p hp ho ↦ h.src_off_stack hmid (hN.own p ho) hp, hgot, h.rtPre.2.2.2.2.2⟩
      fresh := hfresh
      objsOff := h.objsOff
      objsLive := fun r hr x hx ↦ ?_
      reads := fun q hq ↦ ?_
      wOk := fun p hp ↦ ?_
      tabReads := fun q hq ht ↦ ?_
      tabLine := fun b hb ↦ ?_
      tabSrc := fun b hb i hi ↦ ?_
      image := fun q hq ↦ ?_
      roReads := h.roReads }
  · -- same
    refine (hso p fun hx ↦ hp ?_).trans (h.same p fun hx ↦ hp (up' hx))
    rcases hx with hx | hx | hx | hx | hx
    · exact src_same (h.own p hx)
    · exact up' (h.wable_same hx)
    · exact .inr (.inr (.inr (.inl hx)))
    · exact up' (hW p hx)
    · exact .inr (.inr (.inr (.inr (h.unm0 hx))))
  · -- handed
    have hbl := live' b (List.mem_append_left _ hb)
    have mk : (∀ q, InRange b.1 b.2 q → c.E.Src c.σ0 c.m0 c.bl0 q ∧
        ¬ scratchRet c.m0 (c.S + segRunFrame) q) → Handed (c.S + segRunFrame) c.σ0 σ'
          (c.E.Old c.σ0 c.m0 c.bl0) c.m0 (c.virt d') b.1 b.2 := fun hq ↦
      ⟨(hla'.2.2 b hbl).1, hnw b hbl, fun i hi ↦ ⟨(hq _ (inRange_add hi)).1, hla'.1 b hbl i hi,
        fun hs ↦ (hq _ (inRange_add hi)).2 hs⟩⟩
    rcases hlv b hb with h1 | h1
    · refine .inr (mk fun q hin ↦ ⟨h.blk_src (List.mem_append_left _ h1) hin, fun hs ↦ ?_⟩)
      have hl := h.live_of_lv h1
      exact not_inRange_both (h.stackLive b hl) (h.apart.2.2 b hl).2.1 h.stack_noWrap hin hs
    · exact .inr (mk fun q hin ↦ ⟨h.src0 (up (h1 q hin)), h.src_off_stack hmid (up (h1 q hin))⟩)
  · -- table
    exact ⟨htb', tableStep_trans (h.table t ht).2.1 hstep, fun g e b hb ↦
      hpos b (table_live htb' e hb)⟩
  · -- stackLive
    by_cases hxo : x ∈ σ.live
    · exact h.stackLive x hxo
    · exact hapN x hx hxo _ _ (Nat.succ_pos _) fun q hq ↦ h.src_off_stack hmid hq
  · -- objsLive
    by_cases hxo : x ∈ σ.live
    · exact h.objsLive r hr x hxo
    · have hr0 : 0 < r.2 := by
        have hr' := hr
        simp only [objRegions, List.mem_cons, List.not_mem_nil, or_false] at hr'
        rcases hr' with rfl | rfl | rfl | rfl <;> exact Nat.succ_pos _
      have := hapN x hx hxo _ _ hr0 fun q hq ↦ h.src_off_obj hL hmid hq hr
      unfold Apart at this ⊢
      omega
  · -- reads
    obtain ⟨h1, h2⟩ := c.E.reads_own _ _ _ _ hN.ok hq
    exact ⟨h1, (hrd q hq).elim (fun h3 ↦ (h.reads q h3).2.1) (h.src_off_stack hmid), h2⟩
  · -- wOk
    have old : Wable c lv p → ¬ c.E.Src σ (c.virt d) (lv ++ tableNew c.tb0 tb) p →
        ¬ σ'.own p ∧ ¬ TableMem tb' p ∧ ¬ c.E.reads σ' (c.virt d') p ∧ OffGot p ∧
          (d'.get? p).isSome := fun hw hn ↦ by
      obtain ⟨-, h2, h3, h4, h5⟩ := h.wOk p hw
      exact ⟨fun ho ↦ hn (hN.own p ho), fun ht ↦ (hT p ht).elim h2 fun h6 ↦ hn (up h6),
        fun hq ↦ (hrd p hq).elim h3 hn, h4, hk _ h5⟩
    rcases hp with hs | ⟨r, hr, hin⟩
    · exact old (.inl hs) fun hq ↦ h.src_off_stack hmid hq (scratchRet_of_scratch hs)
    rcases List.mem_append.mp hr with hr | hr
    · exact old (.inr ⟨r, List.mem_append_left _ hr, hin⟩) fun hq ↦
        h.src_off_obj hL hmid hq hr hin
    · have hrl := live' r (List.mem_append_left _ hr)
      have hg := live_good hla' hrl hin
      refine ⟨hg.1, offTable_byte' htb' hla' (hnw r hrl) (hfresh r hr) hin,
        fun hq ↦ (hN.off r (List.mem_append_left _ hr)).2 p hq hin, fun l hl i hi he ↦ ?_, hg.2⟩
      exact hgot.2.1 r hrl l hl i hi (he ▸ hin)
  · -- tabReads
    rcases tableMem_split hstep ht with ht | ⟨x, hx, hin⟩
    swap
    · exact (hN.off x (List.mem_append_right _ (tn.mp (.inr hx)))).2 q hq hin
    have hg := table_good htb h.apart ht
    rcases hrd q hq with h1 | h1 | h1 | ⟨x, hx, hin⟩ | ⟨x, hx, hin⟩
    · exact h.tabReads q h1 ht
    · exact hg.1 h1
    · exact isSome_isNone hg.2 h1
    · rcases List.mem_append.mp hx with hx | hx
      · exact h.src_off_table htb (.inr (.inr (.inl ⟨x, hx, hin⟩))) ht
      · exact (hN.off x (List.mem_append_right _ (tn.mp (.inl hx)))).2 q hq hin
    · exact h.src_off_table htb (.inr (.inr (.inr ⟨x, hx, hin⟩))) ht
  · -- tabLine
    have hn := c.E.line_needs _ _ _ hb
    have hbl := c.E.needs_live _ _ _ _ hN.ok hn
    -- a line is none of the blocks the step leaves the call
    have off : ∀ x ∈ tableNew c.tb0 tb', b ≠ x := fun x hx e ↦
      (hN.off x (List.mem_append_right _ hx)).1 (e ▸ hn)
    intro r hr
    rw [List.mem_singleton] at hr
    subst hr
    rcases hN.line r hb with h1 | ⟨hwas, hsrc⟩
    · obtain ⟨o1, o2⟩ := h.tabLine r h1 r (List.mem_singleton_self _)
      refine ⟨o1, fun g e x hx ↦ ?_⟩
      rcases tableBlock_split hstep e hx with e' | hx'
      · exact o2 g e' x hx
      · exact apart_of_ne hla'.2.1 hbl (table_live htb' e hx) (off x (tn.mp (.inr hx')))
    refine ⟨apart_of_inRange (hpos r hbl) (by decide) fun q h2 h3 ↦ ?_, fun g e x hx ↦
      apart_of_ne hla'.2.1 hbl (table_live htb' e hx) ?_⟩
    · have hg := table_good htb h.apart (.inl h3)
      rcases hsrc q h2 with h4 | h4 | ⟨x, hx, hin⟩ | h4
      · exact hg.1 h4
      · exact isSome_isNone hg.2 h4
      · rcases List.mem_append.mp hx with hx | hx
        · exact h.src_off_table htb (.inr (.inr (.inl ⟨x, hx, hin⟩))) (.inl h3)
        · obtain ⟨g, rfl, hx'⟩ := mem_tableNew hx
          have hd := htb.2.2.2.2.2.2.2.2.1
          exact not_inRange_both ((List.pairwise_cons.mp hd.2).1 x hx') htb.2.1
            (h.apart.2.2 x (table_live htb rfl hx')).2.1 h3 hin
      · exact h.src_off_table htb (.inr (.inr (.inr h4))) (.inl h3)
    · rcases tableBlock_split hstep e hx with e' | hx'
      · intro he
        rcases hwas with h1 | h1
        · exact h1 (he ▸ table_live htb e' hx)
        rcases List.mem_append.mp h1 with h1 | h1
        · have h2 := (h.fresh r h1 r (List.mem_singleton_self _)).2 g e' x hx
          have h3 := hpos r hbl
          rw [← he] at h2
          unfold Apart at h2
          omega
        · exact off r (tn.mp (.inl h1)) rfl
      · exact off x (tn.mp (.inr hx'))
  · -- tabSrc
    rcases tn.mpr hb with h1 | h1
    · exact h.tabSrc b h1 i hi
    · exact h.src0 (up ((htN b h1).2 _ (inRange_add hi)))
  · -- image
    obtain ⟨h0, h1, h2⟩ := h.image q hq
    have hns : ¬ c.E.Src σ (c.virt d) (lv ++ tableNew c.tb0 tb) q := fun hs ↦ h0.not_src (h.src0 hs)
    have hnt : ¬ TableMem tb' q := fun ht ↦ (hT q ht).elim h1 fun h3 ↦ hns (up h3)
    obtain ⟨q1, q2, -, q4⟩ := h.ro_quiet hq
    refine ⟨h0, hnt, (hso q fun hx ↦ ?_).trans h2⟩
    rcases hx with hx | hx | hx | hx | hx
    · exact q1 hx
    · exact q4 hx
    · exact hnt hx
    · exact (h.next.writes q hx).elim h0.2.2.2.2 h0.not_src
    · exact isSome_isNone q2 hx

/-! ## Giving blocks back, and calls that swap blocks -/

/-- **`Sofar` across a call that swaps the blocks `bl` for `nb` and may build `TABLE`**: the callee
writes the call's bytes (`Wable`) and `TABLE`'s memory of the table it leaves (`tb'`, a `TableStep`
from the `tb` at the call, in place after it: `htb'`); the runtime comes to own what it owned, what
was unmapped and bytes of `bl` only (`hgift`); the live blocks `bl` swapped for `nb` and the blocks
of the table it built (`hswap`), pairwise apart (`hdisj`), each one of `bl` or handed out (`hnew`).
The function's own live blocks `own`, none of them in `bl`, stay. -/
theorem Sofar.swapT {bl own nb : List Region} (hL : Layout c) (h : Sofar c σ (bl ++ own) tb d)
    {S' : Nat} {G : BitVec 64 → Prop} {m m' : MachineData} (hd : m.dmem = d)
    (hsc : ∀ p, scratch m S' p → scratch c.m0 (c.S + segRunFrame) p)
    (hG : ∀ p, G p → Wable c (bl ++ own) p ∨ TableMem tb' p)
    (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0) (hown : ∀ b ∈ own, b ∉ bl)
    (hstep : TableStep tb tb') (htb' : DlogTableAt σ' m'.dmem tb')
    (hpost : RtPost c.rt S' σ σ' G m m')
    (hgift : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions bl p)
    (hhole : HoleKept m m') (hdisj : Disjoint (nb ++ tableNew tb tb'))
    (hnew : ∀ b ∈ nb ++ tableNew tb tb', b ∈ bl ∨
      Handed S' σ σ' (InRegions bl) m m' b.1 b.2)
    (hswap : LiveSwap σ σ' bl (nb ++ tableNew tb tb')) :
    Sofar c σ' (own ++ nb) tb' m'.dmem := by
  subst hd
  obtain ⟨hsv, hinv, hla, hso, -, hgot, hthr⟩ := hpost
  have htb := (h.table c.tb0 htb0).1
  have tn : ∀ {x}, x ∈ tableNew c.tb0 tb ∨ x ∈ tableNew tb tb' ↔ x ∈ tableNew c.tb0 tb' :=
    mem_tableNew_trans h.tabStep hstep
  have hbL : ∀ b ∈ bl, b ∈ bl ++ own := fun b ↦ List.mem_append_left _
  have hpos : ∀ b ∈ nb ++ tableNew tb tb', 0 < b.2 := fun b hb ↦
    (hla.2.2 b ((hswap b).2 (.inr hb))).2.2.2.2.1
  -- a block after the call is made of new memory
  have hsrc : ∀ b ∈ nb ++ tableNew tb tb', ∀ q, InRange b.1 b.2 q →
      σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions bl q := fun b hb q hin ↦ by
    rcases hnew b hb with h1 | h1
    · exact .inr (.inr ⟨b, h1, hin⟩)
    · obtain ⟨hi, he⟩ := eq_add_of_inRange hin
      have h2 := (h1.2.2 _ hi).1
      rwa [he] at h2
  have toSrc : ∀ {q}, σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions bl q →
      c.E.Src σ (c.virt m.dmem) (bl ++ own) q := fun hq ↦
    hq.imp_right (Or.imp_right fun ⟨b, hb, hin⟩ ↦ .inl ⟨b, hbL b hb, hin⟩)
  -- what is good and none of `bl`'s stays: the pool's reads
  have hout : ∀ q, Good σ m.dmem q → ¬ InRegions bl q →
      ¬ (σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions bl q) := fun q hg hb hx ↦
    hx.elim hg.1 fun hx ↦ hx.elim (isSome_isNone hg.2) hb
  have hrg : ∀ q, c.E.reads σ (c.virt m.dmem) q →
      ¬ (σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions bl q) := fun q hq ↦
    hout q ⟨(h.reads q hq).1, (h.reads q hq).2.2⟩ fun ⟨b, hb, hin⟩ ↦ h.not_reads (hbL b hb) q hq hin
  have hrd : ∀ q, c.E.reads σ (c.virt m.dmem) q → m'.dmem.get? q = m.dmem.get? q := fun q hq ↦
    hso q fun hx ↦ by
      have hw : ¬ Wable c (bl ++ own) q := fun hw ↦ (h.wOk q hw).2.2.1 hq
      rcases hx with hx | hx | hx | hx
      · exact hrg q hq (.inl hx)
      · exact hw (.inl (hsc q hx))
      · rcases hG q hx with hx | hx
        · exact hw hx
        · rcases tableMem_split hstep hx with hx | ⟨x, hx, hin⟩
          · exact h.tabReads q hq hx
          · exact hrg q hq (hsrc x (List.mem_append_right _ hx) q hin)
      · exact hrg q hq (.inr (.inl hx))
  -- a new block that is none of `bl` was not live
  have hnl : ∀ b ∈ nb ++ tableNew tb tb', b ∉ bl → b ∉ σ.live := fun b hb hn hl ↦ by
    have h0 : InRange b.1 b.2 b.1 := by
      have := hpos b hb
      unfold InRange
      simpa using this
    refine hout b.1 (live_good h.apart hl h0) (fun ⟨x, hx, hin⟩ ↦ ?_) (hsrc b hb b.1 h0)
    have hxl := h.live_of_lv (hbL x hx)
    exact not_inRange_both (apart_of_ne h.apart.2.1 hl hxl fun e ↦ hn (e ▸ hx))
      (h.apart.2.2 b hl).2.1 (h.apart.2.2 x hxl).2.1 h0 hin
  -- `TABLE`'s old blocks are none of `bl`
  have tabB : ∀ x ∈ tableNew c.tb0 tb, x ∉ bl := fun x hx hb ↦
    h.not_tableNew (hbL x hb) (h.apart.2.2 x (h.live_of_lv (hbL x hb))).2.2.2.2.1 hx
  have hN : c.E.Next c.threads σ σ' (c.virt m.dmem) (c.virt m'.dmem)
      ((bl ++ own) ++ tableNew c.tb0 tb) ((own ++ nb) ++ tableNew c.tb0 tb') := by
    refine h.step_keep hthr hla hrd (fun q hq ↦ (hgift q hq).imp_right (Or.imp_right
      fun ⟨b, hb, hin⟩ ↦ ⟨b, hbL b hb, hin⟩)) (fun x ↦ ?_) fun b hb ↦ ?_
    · rw [hswap x]
      have hl : x ∈ own ∨ x ∈ tableNew c.tb0 tb → x ∈ σ.live ∧ x ∉ bl := fun hx ↦
        hx.elim (fun hx ↦ ⟨h.live_of_lv (List.mem_append_right _ hx), hown x hx⟩)
          fun hx ↦ ⟨h.live_of_new (List.mem_append_right _ hx), tabB x hx⟩
      simp only [List.mem_append, ← tn]
      constructor
      · rintro (⟨h1, h2⟩ | h1 | h1)
        · by_cases ho : x ∈ own ∨ x ∈ tableNew c.tb0 tb
          · exact .inr (ho.elim (fun ho ↦ .inl (.inl ho)) fun ho ↦ .inr (.inl ho))
          · exact .inl ⟨h1, fun hx ↦ hx.elim (fun hx ↦ hx.elim h2 fun hx ↦ ho (.inl hx))
              fun hx ↦ ho (.inr hx)⟩
        · exact .inr (.inl (.inr h1))
        · exact .inr (.inr (.inr h1))
      · rintro (⟨h1, h2⟩ | (h1 | h1) | h1 | h1)
        · exact .inl ⟨h1, fun hx ↦ h2 (.inl (.inl hx))⟩
        · exact .inl (hl (.inl h1))
        · exact .inr (.inl h1)
        · exact .inl (hl (.inr h1))
        · exact .inr (.inr h1)
    · have nw : ∀ b ∈ nb ++ tableNew tb tb', b ∈ (bl ++ own) ++ tableNew c.tb0 tb ∨
          (b ∉ σ.live ∧ ∀ q, c.E.reads σ (c.virt m.dmem) q → ¬ InRange b.1 b.2 q) := fun b hb ↦ by
        by_cases hx : b ∈ bl
        · exact .inl (List.mem_append_left _ (hbL b hx))
        · exact .inr ⟨hnl b hb hx, fun q hq hin ↦ hrg q hq (hsrc b hb q hin)⟩
      rcases List.mem_append.mp hb with hb | hb
      · rcases List.mem_append.mp hb with hb | hb
        · exact .inl (List.mem_append_left _ (List.mem_append_right _ hb))
        · exact nw b (List.mem_append_left _ hb)
      · rcases tn.mpr hb with hb | hb
        · exact .inl (List.mem_append_right _ hb)
        · exact nw b (List.mem_append_right _ hb)
  refine h.step hL htb hN hinv hla hgot hsv.2 (fun p hp hn ↦ hhole p hp hn) (fun p hp ↦ hso p fun hx ↦
    hp ?_) (fun b hb ↦ ?_) hstep htb' fun b hb ↦ ⟨fun hb' ↦ ?_, fun q hin ↦
      toSrc (hsrc b (List.mem_append_right _ hb) q hin)⟩
  · rcases hx with hx | hx | hx | hx
    · exact .inl hx
    · exact .inr (.inl (.inl (hsc p hx)))
    · exact (hG p hx).elim (fun hx ↦ .inr (.inl hx)) fun hx ↦ .inr (.inr (.inl hx))
    · exact .inr (.inr (.inr (.inr hx)))
  · rcases List.mem_append.mp hb with hb | hb
    · exact .inl (List.mem_append_right _ hb)
    · exact .inr fun q hin ↦ toSrc (hsrc b (List.mem_append_left _ hb) q hin)
  · rcases List.mem_append.mp hb' with hb' | hb'
    · exact hnl b (List.mem_append_right _ hb) (hown b hb')
        (h.live_of_lv (List.mem_append_right _ hb'))
    · have h1 := (List.pairwise_append.mp hdisj.2).2.2 b hb' b hb
      have h2 := hpos b (List.mem_append_right _ hb)
      unfold Apart at h1
      omega

end

end ProverX64V3Clmul.Execute.SegRun.Top
