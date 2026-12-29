module

public import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Runtime.Ranges
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Write
public import ProverX64V3Clmul.Execute.WalkMem.Callee.HeldDef

/-!
# `segments::run`'s cuts (x86-64): `Sofar` across a call into the runtime

`Sofar.call`: a callee that took the runtime from `σ` to `σ'` (`RtPost`), wrote only bytes the
call may write (`G` among `Wable`) and its own scratch stack inside the call's, gave the runtime
nothing (`hgift`), left the hole alone and handed out the blocks `nb` (`Handed`, which become live
beside the old ones) keeps `Sofar`, with `nb` among the call's live blocks. An allocator's call
(`Allocated`), `GPow::new`'s, and a callee that allocates nothing (`nb = []`) are instances.

The bytes the facts are about are *good* (`Good`: data memory the runtime does not own): the
callee changes none of them off its stack, and a block it hands out holds none of them.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open NativeRustcX64.Sym.Cfg (common_of_not_apart addr_of_range)

open ProverX64V3Clmul.Hints ProverX64V3Clmul.Execute.ExecOnce

public section

variable [Kraken.Labels] {c : Ctx} {σ σ' : RtState} {lv : List Region} {tb : Option GPowHdr}
  {d : DataMem}

/-- **A good byte**: data memory the runtime does not own. -/
@[expose] def Good (σ : RtState) (d : DataMem) (p : BitVec 64) : Prop :=
  ¬ σ.own p ∧ (d.get? p).isSome

omit [Kraken.Labels] in
/-- Two ranges with no common byte are apart. -/
theorem apart_of_inRange {b c : BitVec 64} {n l : Nat} (hn : 0 < n) (hl : 0 < l)
    (h : ∀ p, InRange b n p → InRange c l p → False) : Apart b n c l := by
  refine Classical.byContradiction fun hap ↦ ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hl hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
  exact h _ (inRange_add hi) (hj' ▸ inRange_add hj)

omit [Kraken.Labels] in
/-- A live block's bytes are good. -/
theorem live_good (hla : LiveApart σ d) {b : Region} (hb : b ∈ σ.live) {p : BitVec 64}
    (hp : InRange b.1 b.2 p) : Good σ d p := by
  obtain ⟨hi, he⟩ := eq_add_of_inRange hp
  rw [← he]
  exact ⟨hla.1 b hb _ hi, (hla.2.2 b hb).1 _ hi⟩

/-- `TABLE`'s bytes and its blocks are good. -/
theorem table_good (h1 : DlogTableAt σ d tb) (hla : LiveApart σ d) {p : BitVec 64}
    (hp : TableMem tb p) : Good σ d p := by
  obtain ⟨hmap, -, hno, -, hw⟩ := h1
  rcases hp with hp | ⟨g, rfl, r, hr, hin⟩
  · refine ⟨hno p ⟨_, List.mem_singleton_self _, hp⟩, ?_⟩
    obtain ⟨hi, he⟩ := eq_add_of_inRange hp
    rw [← he]
    exact hmap _ hi
  · exact live_good hla (hw.2.2.2.1 r hr).1 hin

/-- The call's stack and return address are good. -/
theorem Sofar.stack_good (h : Sofar c σ lv tb d) {p : BitVec 64}
    (hp : scratchRet c.m0 (c.S + segRunFrame) p) : Good σ d p := by
  refine ⟨h.rtPre.2.2.2.1 p hp, ?_⟩
  obtain ⟨hi, he⟩ := eq_add_of_inRange hp
  have e : ((c.virt d).dmem.get? (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame) +
      BitVec.ofNat 64 _)).isSome := h.rtPre.1.2.2 _ hi
  rw [he] at e
  exact e

omit [Kraken.Labels] in
theorem scratchRet_of_scratch {m : MachineData} {S : Nat} {p : BitVec 64} (h : scratch m S p) :
    scratchRet m S p := by
  unfold scratch InRange at h
  unfold scratchRet InRange
  omega

/-- **`Sofar` across a call into the runtime** from `m` (memory `d`) to `m'`: its scratch stack
inside the call's, the bytes `G` it is given among those the call writes, the runtime given
nothing, the hole left alone, the blocks `nb` handed out and live beside the old ones. `TABLE` at
`tb` in `d` (`RunEnv.table`). -/
theorem Sofar.call (h : Sofar c σ lv tb d) {S' : Nat} {G : BitVec 64 → Prop}
    {m m' : MachineData} (hd : m.dmem = d)
    (hsc : ∀ p, scratch m S' p → scratch c.m0 (c.S + segRunFrame) p)
    (hG : ∀ p, G p → Wable c lv p) (htb : DlogTableAt σ d tb)
    (hpost : RtPost c.rt S' σ σ' G m m')
    (hgift : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone) (hhole : HoleKept m m')
    {nb : List Region} (hnb : ∀ b ∈ nb, Handed S' σ σ' (fun _ ↦ False) m m' b.1 b.2)
    (hlive : ∀ x, x ∈ σ'.live ↔ x ∈ nb ∨ x ∈ σ.live) :
    Sofar c σ' (nb ++ lv) tb m'.dmem := by
  subst hd
  obtain ⟨hsv, hinv, hla, hso, -, hgot, hthr⟩ := hpost
  have hk : KeptOff σ.own m.dmem m'.dmem := fun p hp ↦ hsv.2 p fun h ↦ h.elim hp id
  -- a good byte off the callee's stack is unchanged and stays good
  have hagree : ∀ p, Good σ m.dmem p → ¬ Wable c lv p → m'.dmem.get? p = m.dmem.get? p :=
    fun p hg hw ↦ hso p fun hR ↦ by
      rcases hR with hR | hR | hR | hR
      · exact hg.1 hR
      · exact hw (.inl (hsc p hR))
      · exact hw (hG p hR)
      · exact isSome_isNone hg.2 hR
  have hgood : ∀ p, Good σ m.dmem p → Good σ' m'.dmem p := fun p hg ↦
    ⟨fun ho ↦ (hgift p ho).elim hg.1 (isSome_isNone hg.2), hk p hg.1 hg.2⟩
  -- the pool's reads: good, off the callee's stack, so unchanged
  have hrg : ∀ q, c.E.reads (c.virt m.dmem) q → Good σ m.dmem q ∧ ¬ Wable c lv q :=
    fun q hq ↦ by
      obtain ⟨h1, -, h3⟩ := h.reads q hq
      exact ⟨⟨h1, h3⟩, fun hw ↦ (h.wOk q hw).2.2.1 hq⟩
  have hrd : ∀ q, c.E.reads (c.virt m.dmem) q →
      (c.virt m'.dmem).dmem.get? q = (c.virt m.dmem).dmem.get? q :=
    fun q hq ↦ hagree q (hrg q hq).1 (hrg q hq).2
  have hrf : ∀ q, c.E.reads (c.virt m'.dmem) q ↔ c.E.reads (c.virt m.dmem) q :=
    c.E.reads_frame _ _ hrd
  -- a new block: not empty, its bytes not good, now the call's
  have hpos : ∀ b ∈ nb, 0 < b.2 := fun b hb ↦ (hla.2.2 b ((hlive b).2 (.inl hb))).2.2.2.2.1
  have hbad : ∀ b ∈ nb, ∀ p, InRange b.1 b.2 p →
      ¬ Good σ m.dmem p ∧ ¬ σ'.own p ∧ (m'.dmem.get? p).isSome ∧
        (σ.own p ∨ (m.dmem.get? p).isNone) := fun b hb p hp ↦ by
    obtain ⟨hi, he⟩ := eq_add_of_inRange hp
    obtain ⟨hsrc, hno, -⟩ := (hnb b hb).2.2 _ hi
    have hmap := (hnb b hb).1 _ hi
    rw [he] at hsrc hno hmap
    have hsrc' : σ.own p ∨ (m.dmem.get? p).isNone := hsrc.elim .inl fun h ↦ h.elim .inr False.elim
    exact ⟨fun hg ↦ hsrc'.elim hg.1 (isSome_isNone hg.2), hno, hmap, hsrc'⟩
  have hbadb : ∀ b ∈ nb, ∀ i < b.2, σ.own (b.1 + BitVec.ofNat 64 i) ∨
      (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone :=
    fun b hb i hi ↦ (hbad b hb _ (inRange_add hi)).2.2.2
  -- a new block is apart from a range of good bytes
  have hap : ∀ b ∈ nb, ∀ (a : BitVec 64) (l : Nat), 0 < l →
      (∀ p, InRange a l p → Good σ m.dmem p) → Apart b.1 b.2 a l :=
    fun b hb a l hl hg ↦ apart_of_inRange (hpos b hb) hl fun p h1 h2 ↦
      (hbad b hb p h1).1 (hg p h2)
  -- the bytes `R` the postcondition allows to change
  have hR : ∀ p, σ.own p ∨ scratch m S' p ∨ G p ∨ (m.dmem.get? p).isNone →
      c.σ0.own p ∨ scratch c.m0 (c.S + segRunFrame) p ∨ c.W p ∨ TableMem tb p ∨
        (c.m0.dmem.get? p).isNone := fun p hp ↦ by
    have src : c.σ0.own p ∨ (c.m0.dmem.get? p).isNone ∨ InRegions c.bl0 p →
        c.σ0.own p ∨ scratch c.m0 (c.S + segRunFrame) p ∨ c.W p ∨ TableMem tb p ∨
          (c.m0.dmem.get? p).isNone := fun hs ↦ hs.imp_right fun hs ↦
      hs.elim (.inr ∘ .inr ∘ .inr) fun ⟨r, hr, hin⟩ ↦ .inr (.inl (.inl ⟨r, List.mem_append_right _ hr, hin⟩))
    rcases hp with hp | hp | hp | hp
    · exact src (h.own p hp)
    · exact .inr (.inl (hsc p hp))
    · exact h.wable_same (hG p hp)
    · exact src (h.unmapped hp)
  refine ⟨hinv, hla, fun p hp ↦ ?_, h.kept_step hk h.own,
    ⟨hthr.1.trans h.threads.1, hthr.2.trans h.threads.2⟩, fun p hp ↦ ?_, hgot, ?_,
    fun b hb ↦ ?_, fun t ht ↦ ?_, h.hole.trans fun p hp hn ↦ hhole p hp hn, ?_, fun x hx ↦ ?_,
    ⟨⟨h.rtPre.1.1, h.rtPre.1.2.1, fun i hi ↦ hk _ (h.rtPre.2.2.2.1 _ (inRange_add hi)) (h.rtPre.1.2.2 i hi)⟩, hinv, hla,
      fun p hp ↦ (hgood p (h.stack_good hp)).1, hgot, h.rtPre.2.2.2.2.2⟩,
    fun b hb ↦ ?_, h.objsOff, fun r hr x hx ↦ ?_, fun q hq ↦ ?_, fun p hp ↦ ?_,
    fun q hq ↦ h.tabReads q ((hrf q).mp hq), h.tabSrc,
    h.image_agree fun q hq ↦ hagree q ⟨(h.ro_quiet hq).1, (h.ro_quiet hq).2.1⟩ (h.ro_quiet hq).2.2.2,
    h.dispOff.agree hrd⟩
  · -- same
    by_cases hp' : σ.own p ∨ scratch m S' p ∨ G p ∨ (m.dmem.get? p).isNone
    · exact absurd (hR p hp') hp
    · rw [hso p hp']
      exact h.same p hp
  · -- own
    rcases hgift p hp with h1 | h1
    · exact h.own p h1
    · exact h.unmapped h1
  · -- swap
    refine h.swap.step (fr := []) (fun b hb _ ↦ (hlive b).2 (.inr hb)) (fun b hb ↦ absurd hb List.not_mem_nil) (fun b hb ↦ ?_)
      fun b hb hn i hi ↦ (hbadb b (((hlive b).1 hb).resolve_right hn) i hi).elim (h.own _) h.unmapped
    rw [List.append_assoc] at hb
    exact (hlive b).2 ((List.mem_append.mp hb).imp_right (h.swap.named b))
  · -- handed
    rcases List.mem_append.mp hb with hb | hb
    · refine .inr ⟨(hnb b hb).1, (hnb b hb).2.1, fun i hi ↦ ⟨?_, (hbad b hb _ (inRange_add hi)).2.1,
        fun hs ↦ (hbad b hb _ (inRange_add hi)).1 (h.stack_good hs)⟩⟩
      rcases hbadb b hb i hi with h1 | h1
      · exact (h.own _ h1).elim .inl fun h2 ↦ h2.elim (fun h3 ↦ .inr (.inl h3)) (.inr ∘ .inr)
      · exact h.unmapped h1
    · rcases h.handed b hb with h1 | h1
      · exact .inl h1
      · refine .inr ⟨fun i hi ↦ hk _ (h1.2.2 i hi).2.1 (h1.1 i hi), h1.2.1, fun i hi ↦
          ⟨(h1.2.2 i hi).1, fun ho ↦ ?_, (h1.2.2 i hi).2.2⟩⟩
        rcases hgift _ ho with h2 | h2
        · exact (h1.2.2 i hi).2.1 h2
        · exact isSome_isNone (h1.1 i hi) h2
  · -- table
    obtain ⟨h1, h2, h3⟩ := h.table t ht
    refine ⟨WalkMem.DlogTableAt.of_rt (DlogTableAt.of_agree h1 fun p hp ↦ hagree p
        (table_good h1 h.apart hp) fun hw ↦ (h.wOk p hw).2.1 hp)
      (fun p hp ↦ (hgood p (table_good h1 h.apart (.inl (by
        obtain ⟨r, hr, hin⟩ := hp
        rw [List.mem_singleton] at hr
        subst hr
        exact hin)))).1)
      (fun g hg b hb ↦ (hlive b).2 (.inr ?_)), h2, h3⟩
    obtain ⟨-, -, -, -, hw⟩ := h1
    subst hg
    exact (hw.2.2.2.1 b hb).1
  · -- pool
    refine c.E.keep σ σ' (c.virt m.dmem) (c.virt m'.dmem) c.threads h.pool hthr hla hrd
      (fun b hb _ ↦ (hlive b).2 (.inr hb)) (fun b hb hn ↦ ?_) (fun q _ ho ↦ hgift q ho)
      (fun p hp hn ↦ hhole p hp hn)
    have hb : b ∈ nb := ((hlive b).1 hb).resolve_right hn
    exact c.E.fresh_ok_of σ (c.virt m.dmem) c.threads b h.pool (hpos b hb) (hnb b hb).2.1
      (hbadb b hb)
  · -- stackLive
    rcases (hlive x).1 hx with hx | hx
    · exact hap x hx _ _ (by omega) fun p hp ↦ h.stack_good hp
    · exact h.stackLive x hx
  · -- fresh
    rcases List.mem_append.mp hb with hb | hb
    · refine ⟨fun hnot hin ↦ ?_, fun hn ↦ c.E.not_needs σ (c.virt m.dmem) c.threads b h.pool
          h.apart (hpos b hb) (hbadb b hb) (c.E.needs_frame _ _ b hrd hn),
        fun r hr ↦ ?_, fun q hq ↦ fun hin ↦ (hbad b hb q hin).1 (hrg q ((hrf q).mp hq)).1⟩
      · have hl : b ∈ σ.live := h.swap.keeps b hin hnot
        exact (hbad b hb _ (inRange_add (hpos b hb))).1 (live_good h.apart hl (inRange_add (hpos b hb)))
      · rw [List.mem_singleton] at hr
        subst hr
        refine ⟨hap r hb _ _ (by decide) fun p hp ↦ table_good htb h.apart (.inl hp),
          fun g hg x hx ↦ ?_⟩
        obtain ⟨-, -, -, -, hw⟩ := htb
        subst hg
        have hxl := (hw.2.2.2.1 x hx).1
        exact hap r hb _ _ (h.apart.2.2 x hxl).2.2.2.2.1 fun p hp ↦ live_good h.apart hxl hp
    · obtain ⟨h1, h2, h3, h4⟩ := h.fresh b hb
      exact ⟨h1, fun hn ↦ h2 (c.E.needs_frame _ _ b hrd hn), h3, fun q hq ↦ h4 q ((hrf q).mp hq)⟩
  · -- objsLive
    rcases (hlive x).1 hx with hx | hx
    · have hpos' : 0 < r.2 := by
        simp only [objRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> decide
      exact apart_of_inRange hpos' (hpos x hx) fun p h1 h2 ↦ (hbad x hx p h2).1
        (by obtain ⟨h3, -, -, -, h5⟩ := h.wOk p (.inr ⟨r, List.mem_append_left _ hr, h1⟩)
            exact ⟨h3, h5⟩)
    · exact h.objsLive r hr x hx
  · -- reads
    obtain ⟨h1, h2, h3⟩ := h.reads q ((hrf q).mp hq)
    exact ⟨(hgood q ⟨h1, h3⟩).1, h2, hk _ h1 h3⟩
  · -- wOk
    have hold : Wable c lv p → ¬ σ'.own p ∧ ¬ TableMem tb p ∧
        ¬ c.E.reads (c.virt m'.dmem) p ∧ OffGot p ∧ (m'.dmem.get? p).isSome := fun hw ↦ by
      obtain ⟨h1, h2, h3, h4, h5⟩ := h.wOk p hw
      exact ⟨(hgood p ⟨h1, h5⟩).1, h2, fun hq ↦ h3 ((hrf p).mp hq), h4, hk _ h1 h5⟩
    rcases hp with hs | ⟨r, hr, hin⟩
    · exact hold (.inl hs)
    rcases List.mem_append.mp hr with hr | hr
    · exact hold (.inr ⟨r, List.mem_append_left _ hr, hin⟩)
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨hng, hno, hmap, -⟩ := hbad r hr p hin
      refine ⟨hno, fun ht ↦ hng (table_good htb h.apart ht),
        fun hq ↦ hng (hrg p ((hrf p).mp hq)).1, fun l hl i hi he ↦ hng ?_, hmap⟩
      have hg := h.got.1 l hl
      rw [he]
      exact ⟨hg.2.2 i hi, hg.1.1 i hi⟩
    · exact hold (.inr ⟨r, List.mem_append_right _ hr, hin⟩)

end

end ProverX64V3Clmul.Execute.SegRun.Top
