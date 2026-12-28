module

public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Call

/-!
# `segments::run`'s cuts (x86-64): `Sofar` across a call that may build `TABLE`

`Sofar.callE`: `Sofar.call` for a callee that writes, besides bytes the call writes itself
(`Wable`), `TABLE`'s memory (`TableMem`, the table it may build `tb → tb'`, `TableStep`) and bytes
`Wp` the pool's environment may write, after which the pool's environment holds, reads no new byte
and needs no new block. Its new live blocks are handed out (`Handed`): the ones `nb` it gives the
call, after the call's own (`lv ++ nb`), and the blocks of the table it built (`tableNew tb tb'`),
none of them live before. `Sofar.callT`: the same with no `Wp`, the pool's environment kept (the
callee writes nothing the pool reads).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open NativeRustcX64.Sym.Cfg (common_of_not_apart addr_of_range)

open ProverX64V3Clmul.Hints ProverX64V3Clmul.Execute.ExecOnce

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

variable [Kraken.Labels] {c : Ctx} {σ σ' : RtState} {lv : List Region} {tb tb' : Option GPowHdr}
  {d : DataMem}

/-- **`Sofar` across a dispatch that may build `TABLE`**: the callee writes the call's bytes
(`Wable`), `TABLE`'s memory of the table it leaves (`tb'`, a `TableStep` from the `tb` at the
call, in place after it: `htb'`) and bytes `Wp` that the pool's environment may write or that were the runtime's, unmapped or the caller's blocks' at the entry (`hWpW`); the pool's
environment holds after it (`hpool'`), reads no new byte (`hreads`), needs no new block (`hneeds`);
`Wp` is no read-only byte (`hWpR`), and what a dispatch then writes is off the read-only regions (`hdo'`);
each block live after it and not before was handed out (`hnew`); live after it are the
call's `nb` (none live before nor the table's: `hnbN`), the ones live before and the blocks of the
table it built (none live before: `htN`), and perhaps more. `TABLE` at the entry (`htb0`, `SegRunPre.table`). -/
theorem Sofar.callE (h : Sofar c σ lv tb d) {S' : Nat} {G : BitVec 64 → Prop}
    {m m' : MachineData} (hd : m.dmem = d)
    (hsc : ∀ p, scratch m S' p → scratch c.m0 (c.S + segRunFrame) p)
    {Wp : BitVec 64 → Prop} (hG : ∀ p, G p → Wable c lv p ∨ TableMem tb' p ∨ Wp p)
    (hWpW : ∀ q, Wp q → c.E.writes c.m0 q ∨ c.σ0.own q ∨ (c.m0.dmem.get? q).isNone ∨ InRegions c.bl0 q) (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0)
    (hstep : TableStep tb tb') (htb' : DlogTableAt σ' m'.dmem tb')
    (hpool' : c.E.Ok σ' (c.virt m'.dmem) c.threads)
    (hreads : ∀ q, c.E.reads (c.virt m'.dmem) q → c.E.reads (c.virt d) q)
    (hneeds : ∀ b, c.E.needs (c.virt m'.dmem) b → c.E.needs (c.virt d) b)
    (hWpR : ∀ q, RoByte c q → ¬ Wp q) (hdo' : DispOff c m'.dmem)
    (hpost : RtPost c.rt S' σ σ' G m m')
    (hgift : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone) (hhole : HoleKept m m')
    (hnew : ∀ b ∈ σ'.live, b ∉ σ.live → Handed S' σ σ' (fun _ ↦ False) m m' b.1 b.2)
    {nb : List Region} (hnbN : ∀ b ∈ nb, b ∉ σ.live ∧ b ∉ tableNew tb tb')
    (htN : ∀ b ∈ tableNew tb tb', b ∉ σ.live)
    (hlive : ∀ x, x ∈ nb ∨ x ∈ σ.live ∨ x ∈ tableNew tb tb' → x ∈ σ'.live) :
    Sofar c σ' (lv ++ nb) tb' m'.dmem := by
  subst hd
  obtain ⟨hsv, hinv, hla, hso, -, hgot, hthr⟩ := hpost
  have hk : KeptOff σ.own m.dmem m'.dmem := fun p hp ↦ hsv.2 p fun h ↦ h.elim hp id
  obtain ⟨htb, hs0, -⟩ := h.table c.tb0 htb0
  have hgood : ∀ p, Good σ m.dmem p → Good σ' m'.dmem p := fun p hg ↦
    ⟨fun ho ↦ (hgift p ho).elim hg.1 (isSome_isNone hg.2), hk p hg.1 hg.2⟩
  -- the pool's reads: good, off the callee's stack
  have hrg : ∀ q, c.E.reads (c.virt m.dmem) q → Good σ m.dmem q ∧ ¬ Wable c lv q :=
    fun q hq ↦ by
      obtain ⟨h1, -, h3⟩ := h.reads q hq
      exact ⟨⟨h1, h3⟩, fun hw ↦ (h.wOk q hw).2.2.1 hq⟩
  have hrf : ∀ q, c.E.reads (c.virt m'.dmem) q → c.E.reads (c.virt m.dmem) q := hreads
  -- a new block: live, not empty, not wrapping, its bytes not good, now the call's
  have hpos : ∀ b ∈ σ'.live, 0 < b.2 := fun b hb ↦ (hla.2.2 b hb).2.2.2.2.1
  have hnw : ∀ b ∈ σ'.live, NoWrap b.1 b.2 := fun b hb ↦ (hla.2.2 b hb).2.1
  have hbad : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ p, InRange b.1 b.2 p →
      ¬ Good σ m.dmem p ∧ ¬ σ'.own p ∧ (m'.dmem.get? p).isSome ∧
        (σ.own p ∨ (m.dmem.get? p).isNone) := fun b hb hn p hp ↦ by
    obtain ⟨hi, he⟩ := eq_add_of_inRange hp
    obtain ⟨hsrc, hno, -⟩ := (hnew b hb hn).2.2 _ hi
    have hmap := (hnew b hb hn).1 _ hi
    rw [he] at hsrc hno hmap
    have hsrc' : σ.own p ∨ (m.dmem.get? p).isNone := hsrc.elim .inl fun h ↦ h.elim .inr False.elim
    exact ⟨fun hg ↦ hsrc'.elim hg.1 (isSome_isNone hg.2), hno, hmap, hsrc'⟩
  have hbadb : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ i < b.2, σ.own (b.1 + BitVec.ofNat 64 i) ∨
      (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone :=
    fun b hb hn i hi ↦ (hbad b hb hn _ (inRange_add hi)).2.2.2
  -- a new block is apart from a range of good bytes
  have hap : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ (a : BitVec 64) (l : Nat), 0 < l →
      (∀ p, InRange a l p → Good σ m.dmem p) → Apart b.1 b.2 a l :=
    fun b hb hn a l hl hg ↦ apart_of_inRange (hpos b hb) hl fun p h1 h2 ↦
      (hbad b hb hn p h1).1 (hg p h2)
  have hnbL : ∀ b ∈ nb, b ∈ σ'.live := fun b hb ↦ hlive b (.inl hb)
  -- a block of the table left that was not live at the call is one the callee built
  have htNew : ∀ g, tb' = some g → ∀ x ∈ g.blocks ProverAsm.Model.Hints.babyTable, x ∉ σ.live →
      x ∈ tableNew tb tb' := fun g e x hx hxo ↦ by
    by_cases hs : tb.isSome
    · exact absurd (table_live htb ((hstep hs).symm.trans e) hx) hxo
    · rw [Option.not_isSome_iff_eq_none.mp hs, e]
      exact hx
  -- the bytes `R` the postcondition allows to change
  have hR : ∀ p, σ.own p ∨ scratch m S' p ∨ G p ∨ (m.dmem.get? p).isNone →
      c.σ0.own p ∨ scratch c.m0 (c.S + segRunFrame) p ∨ c.W p ∨ TableMem tb' p ∨
        (c.m0.dmem.get? p).isNone := fun p hp ↦ by
    have src : c.σ0.own p ∨ (c.m0.dmem.get? p).isNone ∨ InRegions c.bl0 p →
        c.σ0.own p ∨ scratch c.m0 (c.S + segRunFrame) p ∨ c.W p ∨ TableMem tb' p ∨
          (c.m0.dmem.get? p).isNone := fun hs ↦ hs.imp_right fun hs ↦
      hs.elim (.inr ∘ .inr ∘ .inr) fun ⟨r, hr, hin⟩ ↦ .inr (.inl (.inl ⟨r, List.mem_append_right _ hr, hin⟩))
    rcases hp with hp | hp | hp | hp
    · exact src (h.own p hp)
    · exact .inr (.inl (hsc p hp))
    · rcases hG p hp with hw | ht | hw
      · exact (h.wable_same hw).imp_right
          (Or.imp_right (Or.imp_right (Or.imp_left (tableMem_mono hstep))))
      · exact .inr (.inr (.inr (.inl ht)))
      · exact (hWpW p hw).elim (fun h ↦ .inr (.inr (.inl (.inr h)))) src
    · exact src (h.unmapped hp)
  refine ⟨hinv, hla, fun p hp ↦ ?_, h.kept_step hk h.own,
    ⟨hthr.1.trans h.threads.1, hthr.2.trans h.threads.2⟩, fun p hp ↦ ?_, hgot, ?_,
    fun b hb ↦ ?_, fun t ht ↦ ?_, h.hole.trans fun p hp hn ↦ hhole p hp hn, hpool', fun x hx ↦ ?_,
    ⟨⟨h.rtPre.1.1, h.rtPre.1.2.1, fun i hi ↦ hk _ (h.rtPre.2.2.2.1 _ (inRange_add hi)) (h.rtPre.1.2.2 i hi)⟩, hinv, hla,
      fun p hp ↦ (hgood p (h.stack_good hp)).1, hgot, h.rtPre.2.2.2.2.2⟩,
    fun b hb ↦ ?_, h.objsOff, fun r hr x hx ↦ ?_, fun q hq ↦ ?_, fun p hp ↦ ?_, fun q hq ht ↦ ?_,
    fun b hb i hi ↦ ?_, fun q hq ↦ ?_, hdo'⟩
  · -- same
    by_cases hp' : σ.own p ∨ scratch m S' p ∨ G p ∨ (m.dmem.get? p).isNone
    · exact absurd (hR p hp') hp
    · rw [hso p hp']
      exact h.same p fun hx ↦ hp (hx.imp_right
        (Or.imp_right (Or.imp_right (Or.imp_left (tableMem_mono hstep)))))
  · -- own
    rcases hgift p hp with h1 | h1
    · exact h.own p h1
    · exact h.unmapped h1
  · -- swap
    refine h.swap.step (fr := []) (fun b hb _ ↦ hlive b (.inr (.inl hb))) (fun b hb ↦ absurd hb List.not_mem_nil) (fun b hb ↦ ?_)
      fun b hb hn i hi ↦ (hbadb b hb hn i hi).elim (h.own _) h.unmapped
    rcases List.mem_append.mp hb with hb | hb
    · rcases List.mem_append.mp hb with hb | hb
      · exact hlive b (.inr (.inl (h.live_of_lv hb)))
      · exact hnbL b hb
    · rcases (mem_tableNew_trans hs0 hstep).mpr hb with hb | hb
      · exact hlive b (.inr (.inl (h.swap.named b (List.mem_append_right _ hb))))
      · exact hlive b (.inr (.inr hb))
  · -- handed
    rcases (List.mem_append.mp hb).symm with hb | hb
    · have hbl := hnbL b hb
      have hbn := (hnbN b hb).1
      refine .inr ⟨(hnew b hbl hbn).1, (hnew b hbl hbn).2.1, fun i hi ↦
        ⟨?_, (hbad b hbl hbn _ (inRange_add hi)).2.1,
          fun hs ↦ (hbad b hbl hbn _ (inRange_add hi)).1 (h.stack_good hs)⟩⟩
      rcases hbadb b hbl hbn i hi with h1 | h1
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
    obtain ⟨-, h2, h3⟩ := h.table t ht
    refine ⟨htb', tableStep_trans h2 hstep, fun g e b hbb ↦ ?_⟩
    by_cases hs : tb.isSome
    · exact h3 g ((hstep hs).symm.trans e) b hbb
    · exact hpos b (table_live htb' e hbb)
  · -- stackLive
    by_cases hxo : x ∈ σ.live
    · exact h.stackLive x hxo
    · exact hap x hx hxo _ _ (by omega) fun p hp ↦ h.stack_good hp
  · -- fresh
    rcases (List.mem_append.mp hb).symm with hb | hb
    · have hbl := hnbL b hb
      have hbn := (hnbN b hb).1
      refine ⟨fun hnot hin ↦ hbn (h.swap.keeps b hin hnot),
        fun hn ↦ c.E.not_needs σ (c.virt m.dmem) c.threads b h.pool h.apart (hpos b hbl)
          (hbadb b hbl hbn) (hneeds b hn),
        fun r hr ↦ ?_, fun q hq hin ↦ (hbad b hbl hbn q hin).1 (hrg q (hrf q hq)).1⟩
      rw [List.mem_singleton] at hr
      subst hr
      refine ⟨hap r hbl hbn _ _ (by decide) fun p hp ↦ table_good htb h.apart (.inl hp),
        fun g e x hx ↦ ?_⟩
      have hxl := table_live htb' e hx
      by_cases hxo : x ∈ σ.live
      · exact hap r hbl hbn _ _ (hpos x hxl) fun p hp ↦ live_good h.apart hxo hp
      · exact apart_of_ne hla.2.1 hbl hxl fun e' ↦ (hnbN r hb).2 (e' ▸ htNew g e x hx hxo)
    · obtain ⟨h1, h2, h3, h4⟩ := h.fresh b hb
      have hbo := h.live_of_lv hb
      refine ⟨h1, fun hn ↦ h2 (hneeds b hn), fun r hr ↦ ?_, fun q hq ↦ h4 q (hrf q hq)⟩
      obtain ⟨h5, h6⟩ := h3 r hr
      rw [List.mem_singleton] at hr
      subst hr
      refine ⟨h5, fun g e x hx ↦ ?_⟩
      by_cases hs : tb.isSome
      · exact h6 g ((hstep hs).symm.trans e) x hx
      · have hxl := table_live htb' e hx
        have hxo : x ∉ σ.live := htN x (by
          rw [Option.not_isSome_iff_eq_none.mp hs, e]
          exact hx)
        have := hap x hxl hxo _ _ (hpos r (hlive r (.inr (.inl hbo))))
          fun p hp ↦ live_good h.apart hbo hp
        unfold Apart at this ⊢
        omega
  · -- objsLive
    by_cases hxo : x ∈ σ.live
    · exact h.objsLive r hr x hxo
    · have hpos' : 0 < r.2 := by
        simp only [objRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> decide
      exact apart_of_inRange hpos' (hpos x hx) fun p h1 h2 ↦ (hbad x hx hxo p h2).1
        (by obtain ⟨h3, -, -, -, h5⟩ := h.wOk p (.inr ⟨r, List.mem_append_left _ hr, h1⟩)
            exact ⟨h3, h5⟩)
  · -- reads
    obtain ⟨h1, h2, h3⟩ := h.reads q (hrf q hq)
    exact ⟨(hgood q ⟨h1, h3⟩).1, h2, hk _ h1 h3⟩
  · -- wOk
    have hold : Wable c lv p → ¬ σ'.own p ∧ ¬ TableMem tb' p ∧
        ¬ c.E.reads (c.virt m'.dmem) p ∧ OffGot p ∧ (m'.dmem.get? p).isSome := fun hw ↦ by
      obtain ⟨h1, h2, h3, h4, h5⟩ := h.wOk p hw
      refine ⟨(hgood p ⟨h1, h5⟩).1, fun ht ↦ ?_, fun hq ↦ h3 (hrf p hq), h4, hk _ h1 h5⟩
      rcases ht with ht | ⟨g, e, x, hx, hin⟩
      · exact h2 (.inl ht)
      by_cases hxo : x ∈ σ.live
      · by_cases hs : tb.isSome
        · exact h2 (.inr ⟨g, (hstep hs).symm.trans e, x, hx, hin⟩)
        · exact htN x (by rw [Option.not_isSome_iff_eq_none.mp hs, e]; exact hx) hxo
      · exact (hbad x (table_live htb' e hx) hxo p hin).1 ⟨h1, h5⟩
    rcases hp with hs | ⟨r, hr, hin⟩
    · exact hold (.inl hs)
    rcases List.mem_append.mp hr with hr | hr
    · exact hold (.inr ⟨r, List.mem_append_left _ hr, hin⟩)
    rcases (List.mem_append.mp hr).symm with hr | hr
    · have hrl := hnbL r hr
      have hrn := (hnbN r hr).1
      obtain ⟨hng, hno, hmap, -⟩ := hbad r hrl hrn p hin
      refine ⟨hno, fun ht ↦ ?_, fun hq ↦ hng (hrg p (hrf p hq)).1, fun l hl i hi he ↦ hng ?_, hmap⟩
      · rcases ht with ht | ⟨g, e, x, hx, hin'⟩
        · exact hng (table_good htb h.apart (.inl ht))
        have hxl := table_live htb' e hx
        by_cases hxo : x ∈ σ.live
        · exact hng (live_good h.apart hxo hin')
        · exact not_inRange_both
            (apart_of_ne hla.2.1 hrl hxl fun e' ↦ (hnbN r hr).2 (e' ▸ htNew g e x hx hxo))
            (hnw r hrl) (hnw x hxl) hin hin'
      · have hg := h.got.1 l hl
        rw [he]
        exact ⟨hg.2.2 i hi, hg.1.1 i hi⟩
    · exact hold (.inr ⟨r, List.mem_append_right _ hr, hin⟩)
  · -- tabReads: a block the callee built was handed out, so it holds no good byte
    have hq' := hrf q hq
    rcases ht with ht | ⟨g, e, x, hx, hin⟩
    · exact h.tabReads q hq' (.inl ht)
    by_cases hxo : x ∈ σ.live
    · by_cases hs : tb.isSome
      · exact h.tabReads q hq' (.inr ⟨g, (hstep hs).symm.trans e, x, hx, hin⟩)
      · exact htN x (by rw [Option.not_isSome_iff_eq_none.mp hs, e]; exact hx) hxo
    · exact (hbad x (table_live htb' e hx) hxo q hin).1 (hrg q hq').1
  · -- tabSrc
    rcases (mem_tableNew_trans hs0 hstep).mpr hb with hb | hb
    · exact h.tabSrc b hb i hi
    · rcases hbadb b (hlive b (.inr (.inr hb))) (htN b hb) i hi with h1 | h1
      · exact h.own _ h1
      · exact h.unmapped h1
  · -- image
    obtain ⟨h1, h2, h3⟩ := h.image q hq
    obtain ⟨k1, k2, k3, k4⟩ := h.ro_quiet hq
    have ht : ¬ TableMem tb' q := by
      rintro (ht | ⟨g, e, x, hx, hin⟩)
      · exact h2 (.inl ht)
      by_cases hxo : x ∈ σ.live
      · by_cases hs : tb.isSome
        · exact h2 (.inr ⟨g, (hstep hs).symm.trans e, x, hx, hin⟩)
        · exact htN x (by rw [Option.not_isSome_iff_eq_none.mp hs, e]; exact hx) hxo
      · exact (hbad x (table_live htb' e hx) hxo q hin).1 ⟨k1, k2⟩
    refine ⟨h1, ht, (hso q fun hR' ↦ ?_).trans h3⟩
    rcases hR' with hR' | hR' | hR' | hR'
    · exact k1 hR'
    · exact k4 (.inl (hsc q hR'))
    · rcases hG q hR' with hw | hw | hw
      · exact k4 hw
      · exact ht hw
      · exact hWpR q hq hw
    · exact isSome_isNone k2 hR'

/-- **`Sofar` across a call that may build `TABLE`** (`Sofar.callE` where `Wp` is none of what the pool's environment reads,
`hWpE`): the environment kept, as the callee writes none of what the pool reads (the pool reads good bytes, off
the call's bytes, apart from `TABLE`: `hEtab`). -/
theorem Sofar.callT (h : Sofar c σ lv tb d) {S' : Nat} {G : BitVec 64 → Prop}
    {m m' : MachineData} (hd : m.dmem = d)
    (hsc : ∀ p, scratch m S' p → scratch c.m0 (c.S + segRunFrame) p)
    {Wp : BitVec 64 → Prop} (hG : ∀ p, G p → Wable c lv p ∨ TableMem tb' p ∨ Wp p)
    (hWpW : ∀ q, Wp q → c.E.writes c.m0 q ∨ c.σ0.own q ∨ (c.m0.dmem.get? q).isNone ∨ InRegions c.bl0 q)
    (hWpE : ∀ q, Wp q → ¬ c.E.reads (c.virt d) q) (hWpR : ∀ q, RoByte c q → ¬ Wp q) (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0)
    (hstep : TableStep tb tb') (htb' : DlogTableAt σ' m'.dmem tb')
    (hEtab : ∀ q, c.E.reads (c.virt d) q → ¬ TableMem tb q)
    (hpost : RtPost c.rt S' σ σ' G m m')
    (hgift : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone) (hhole : HoleKept m m')
    (hnew : ∀ b ∈ σ'.live, b ∉ σ.live → Handed S' σ σ' (fun _ ↦ False) m m' b.1 b.2)
    {nb : List Region} (hnbN : ∀ b ∈ nb, b ∉ σ.live ∧ b ∉ tableNew tb tb')
    (htN : ∀ b ∈ tableNew tb tb', b ∉ σ.live)
    (hlive : ∀ x, x ∈ nb ∨ x ∈ σ.live ∨ x ∈ tableNew tb tb' → x ∈ σ'.live) :
    Sofar c σ' (lv ++ nb) tb' m'.dmem := by
  have hpost' := hpost
  subst hd
  obtain ⟨-, -, hla, hso, -, -, hthr⟩ := hpost
  obtain ⟨htb, -, -⟩ := h.table c.tb0 htb0
  have hrg : ∀ q, c.E.reads (c.virt m.dmem) q → Good σ m.dmem q ∧ ¬ Wable c lv q :=
    fun q hq ↦ by
      obtain ⟨h1, -, h3⟩ := h.reads q hq
      exact ⟨⟨h1, h3⟩, fun hw ↦ (h.wOk q hw).2.2.1 hq⟩
  have hbadN : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ p, InRange b.1 b.2 p → ¬ Good σ m.dmem p :=
    fun b hb hn p hp ↦ by
      obtain ⟨hi, he⟩ := eq_add_of_inRange hp
      obtain ⟨hsrc, -, -⟩ := (hnew b hb hn).2.2 _ hi
      rw [he] at hsrc
      exact fun hg ↦ hsrc.elim hg.1 fun h ↦ h.elim (isSome_isNone hg.2) False.elim
  -- what the pool reads is none of `TABLE`'s memory the callee leaves
  have hrT : ∀ q, c.E.reads (c.virt m.dmem) q → ¬ TableMem tb' q := fun q hq ht ↦ by
    rcases ht with ht | ⟨g, e, x, hx, hin⟩
    · exact hEtab q hq (.inl ht)
    by_cases hxo : x ∈ σ.live
    · by_cases hs : tb.isSome
      · exact hEtab q hq (.inr ⟨g, (hstep hs).symm.trans e, x, hx, hin⟩)
      · exact htN x (by rw [Option.not_isSome_iff_eq_none.mp hs, e]; exact hx) hxo
    · exact hbadN x (table_live htb' e hx) hxo q hin (hrg q hq).1
  have hrd : ∀ q, c.E.reads (c.virt m.dmem) q →
      (c.virt m'.dmem).dmem.get? q = (c.virt m.dmem).dmem.get? q :=
    fun q hq ↦ hso q fun hR ↦ by
      rcases hR with hR | hR | hR | hR
      · exact (hrg q hq).1.1 hR
      · exact (hrg q hq).2 (.inl (hsc q hR))
      · exact (hG q hR).elim (hrg q hq).2 fun h ↦ h.elim (hrT q hq) fun h ↦ hWpE q h hq
      · exact isSome_isNone (hrg q hq).1.2 hR
  refine h.callE rfl hsc hG hWpW htb0 hstep htb' ?_ (fun q hq ↦ (c.E.reads_frame _ _ hrd q).mp hq)
    (fun b hb ↦ c.E.needs_frame _ _ b hrd hb)
      hWpR (h.dispOff.agree hrd) hpost' hgift hhole hnew hnbN htN hlive
  refine c.E.keep σ σ' (c.virt m.dmem) (c.virt m'.dmem) c.threads h.pool hthr hla hrd
    (fun b hb _ ↦ hlive b (.inr (.inl hb))) (fun b hb hn ↦ ?_) (fun q _ ho ↦ hgift q ho)
    (fun p hp hn ↦ hhole p hp hn)
  exact c.E.fresh_ok_of σ (c.virt m.dmem) c.threads b h.pool (hla.2.2 b hb).2.2.2.2.1
    (hnew b hb hn).2.1 fun i hi ↦
      ((hnew b hb hn).2.2 i hi).1.elim .inl fun h ↦ h.elim .inr False.elim

end

end ProverX64V3Clmul.Execute.SegRun.Top
