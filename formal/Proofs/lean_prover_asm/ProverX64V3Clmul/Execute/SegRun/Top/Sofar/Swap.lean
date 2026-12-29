module

public import ProverX64V3Clmul.Execute.SegRun.Launch.SofarT
public import ProverX64V3Clmul.Execute.SegRun.Top.AgreeObjs
public import ProverX64V3Clmul.Execute.SegRun.Top.SafeDef

/-!
# `segments::run`'s cuts (x86-64): `Sofar` across a call that swaps blocks

`walk::<Mem>` frees some of the objects' blocks `bl`, hands out others and may build `TABLE`.
`Sofar.swapT`: `Sofar` for the call's live blocks `bl ++ own` before it gives `Sofar` for
`own ++ nb` after it, `nb` the objects' new blocks, the function's `own` ones kept.

The proof goes through the state at which `bl` is given back and nothing else has happened
(`freedOf`: the runtime owns `bl`'s bytes, `bl`'s blocks are not live). From there every block of
`nb` is handed out of the runtime's memory, a kept one of `bl` too, so `Sofar.callT` applies. The
runtime's own invariant is not known at that state, but for the threads that it names; `Sofar` depends on the
context's runtime by that invariant only, so the proof takes the runtime with that part of it only (`anyRt`)
and puts the invariant back.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Hints ProverX64V3Clmul.Execute.ExecOnce

public section

/-- **A runtime that knows only its threads**: `rt` with, for its invariant, that the state names the
threads `T`, `H` and their real records (`ThreadRec`, what `inv_rec` says). -/
@[expose] def anyRt (rt : Runtime) (T H : Nat → BitVec 64) : Runtime where
  budget := rt.budget
  current := rt.current
  pre := rt.pre
  Inv σ d := σ.tls = T ∧ σ.thr = H ∧ ∀ i, 0 < i → σ.tls i ≠ 0 → ThreadRec rt.current σ d i
  inv_frame := fun σ d d' ⟨h1, h2, h3⟩ hag ↦ ⟨h1, h2, fun i hi hn ↦ by
    obtain ⟨ho, v, hw, hv, hp⟩ := h3 i hi hn
    exact ⟨ho, v, WordAt.of_agree hw fun j hj ↦ hag _ (ho _ (inRange_add hj)), hv, fun h0 ↦
      ⟨(hp h0).1, WordAt.of_agree (hp h0).2 fun j hj ↦ hag _ ((hp h0).1 _ (inRange_add hj))⟩⟩⟩
  inv_rec := fun _ _ h ↦ h.2.2
  inv_tls := fun _ _ _ h h' _ _ _ ↦ ⟨by rw [h.1, h'.1], by rw [h.2.1, h'.2.1]⟩

/-- A state that owns more names the same threads' records. -/
theorem threadRec_mono {cur : BitVec 64} {σ σ' : RtState} {d : DataMem} {i : Nat} (h : ThreadRec cur σ d i)
    (ht : σ'.tls = σ.tls) (hr : σ'.thr = σ.thr) (ha : σ'.arg = σ.arg) (ho : ∀ p, σ.own p → σ'.own p) :
    ThreadRec cur σ' d i := by
  unfold ThreadRec at h ⊢
  rw [ht, hr, ha]
  obtain ⟨h1, v, h2, h3, h4⟩ := h
  exact ⟨fun q hq ↦ ho q (h1 q hq), v, h2, h3, fun h0 ↦ ⟨fun q hq ↦ ho q ((h4 h0).1 q hq), (h4 h0).2⟩⟩

/-- What a runtime's invariant says of the threads. -/
theorem anyRt_inv {rt : Runtime} {σ : RtState} {d : DataMem} (h : rt.Inv σ d) {T H : Nat → BitVec 64}
    (ht : σ.tls = T) (hr : σ.thr = H) : (anyRt rt T H).Inv σ d := ⟨ht, hr, rt.inv_rec σ d h⟩

/-- **The runtime's state with the blocks `bl` given back**: it owns their bytes, they are not
live. -/
@[expose] def freedOf (σ : RtState) (bl : List Region) : RtState :=
  { σ with own := fun p ↦ σ.own p ∨ InRegions bl p, live := σ.live.filter fun b ↦ decide (b ∉ bl) }

theorem mem_freedOf {σ : RtState} {bl : List Region} {x : Region} :
    x ∈ (freedOf σ bl).live ↔ x ∈ σ.live ∧ x ∉ bl := by
  show x ∈ σ.live.filter (fun b ↦ decide (b ∉ bl)) ↔ _
  rw [List.mem_filter, decide_eq_true_eq]

/-- The table's new blocks are blocks of the table. -/
theorem of_mem_tableNew {tb tb' : Option GPowHdr} {x : Region} (hx : x ∈ tableNew tb tb') :
    ∃ g, tb' = some g ∧ x ∈ g.blocks ProverAsm.Model.Hints.babyTable := by
  cases tb with
  | some _ => cases hx
  | none =>
    cases tb' with
    | none => cases hx
    | some g => exact ⟨g, rfl, hx⟩

theorem freedOf_apart {σ : RtState} {d : DataMem} {bl : List Region} (h : LiveApart σ d)
    (hbl : ∀ b ∈ bl, b ∈ σ.live) : LiveApart (freedOf σ bl) d := by
  refine ⟨fun b hb i hi ho ↦ ?_, List.Pairwise.sublist List.filter_sublist h.2.1,
    fun b hb ↦ h.2.2 b (mem_freedOf.mp hb).1⟩
  obtain ⟨hb1, hb2⟩ := mem_freedOf.mp hb
  rcases ho with ho | ⟨r, hr, hin⟩
  · exact h.1 b hb1 i hi ho
  · exact not_inRange_both (apart_of_ne h.2.1 hb1 (hbl r hr) fun e ↦ hb2 (e ▸ hr))
      (h.2.2 b hb1).2.1 (h.2.2 r (hbl r hr)).2.1 (inRange_add hi) hin

variable [Host] {c : Ctx} {σ σ' : RtState} {bl own nb : List Region}
  {tb tb' : Option GPowHdr} {d : DataMem}

/-- **`Sofar` with the objects' blocks given back** (`freedOf`), but the runtime's invariant. -/
theorem Sofar.freedOf (hL : Layout c) (h : Sofar c σ (bl ++ own) tb d)
    (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0) (hown : ∀ b ∈ own, b ∉ bl) :
    Sofar { c with rt := anyRt c.rt c.σ0.tls c.σ0.thr } (Top.freedOf σ bl) own tb d := by
  have hinv : (anyRt c.rt c.σ0.tls c.σ0.thr).Inv (Top.freedOf σ bl) d :=
    ⟨h.threads.1, h.threads.2, fun i hi hn ↦
      threadRec_mono (c.rt.inv_rec σ d h.inv i hi hn) rfl rfl rfl fun _ ↦ .inl⟩
  have hbL : ∀ b ∈ bl, b ∈ bl ++ own := fun b hb ↦ List.mem_append_left _ hb
  have hbl : ∀ b ∈ bl, b ∈ σ.live := fun b hb ↦ h.live_of_lv (hbL b hb)
  have hnw : ∀ b ∈ bl, NoWrap b.1 b.2 := fun b hb ↦ (h.apart.2.2 b (hbl b hb)).2.1
  have hA := freedOf_apart h.apart hbl
  -- a block given back is off the stack, the pool's reads and `TABLE`
  have stk : ∀ p, scratchRet c.m0 (c.S + segRunFrame) p → ¬ InRegions bl p :=
    fun _ hp ⟨b, hb, hin⟩ ↦ (h.live_safe (hbl b hb) hin).2 hp
  have rdo : ∀ q, c.E.reads (c.virt d) q → ¬ InRegions bl q := fun q hq ⟨b, hb, hin⟩ ↦
    (h.fresh b (hbL b hb)).2.2.2 q hq hin
  obtain ⟨-, -, hpos⟩ := h.table c.tb0 htb0
  have tabB : ∀ g, tb = some g → ∀ x ∈ g.blocks ProverAsm.Model.Hints.babyTable, x ∉ bl :=
    fun g e x hx hb ↦ by
      have h1 := ((h.fresh x (hbL x hb)).2.2.1 x (List.mem_singleton_self _)).2 g e x hx
      have h2 := hpos g e x hx
      unfold Apart at h1
      omega
  have hgot : GotSlots (Top.freedOf σ bl) d :=
    ⟨fun l hl ↦ ⟨(h.got.1 l hl).1, (h.got.1 l hl).2.1, fun i hi ho ↦
      ho.elim ((h.got.1 l hl).2.2 i hi) fun ⟨b, hb, hin⟩ ↦
        h.got.2.1 b (hbl b hb) l hl i hi hin⟩,
      fun b hb ↦ h.got.2.1 b (mem_freedOf.mp hb).1, h.got.2.2⟩
  refine ⟨hinv, hA, h.same, h.kept, h.threads, fun p hp ↦ ?_, hgot, ?_, fun b hb ↦ ?_,
    fun t ht ↦ ?_, h.hole, ?_, fun b hb ↦ h.stackLive b (mem_freedOf.mp hb).1,
    ⟨h.rtPre.1, hinv, hA, fun p hp ho ↦ ho.elim (h.rtPre.2.2.2.1 p hp) (stk p hp), hgot,
      h.rtPre.2.2.2.2.2⟩,
    fun b hb ↦ h.fresh b (List.mem_append_right _ hb), h.objsOff,
    fun r hr x hx ↦ h.objsLive r hr x (mem_freedOf.mp hx).1,
    fun q hq ↦ ⟨fun ho ↦ ho.elim (h.reads q hq).1 (rdo q hq), (h.reads q hq).2⟩, fun p hp ↦ ?_,
    h.tabReads, h.tabSrc, h.image, h.dispOff⟩
  · -- own
    rcases hp with hp | ⟨b, hb, hin⟩
    · exact h.own p hp
    · rcases h.handed b (hbL b hb) with h1 | h1
      · exact .inr (.inr ⟨b, h1, hin⟩)
      · obtain ⟨hi, he⟩ := eq_add_of_inRange hin
        rw [← he]
        exact (h1.2.2 _ hi).1
  · -- swap
    refine h.swap.step (fr := bl) (fun x hx hn ↦ mem_freedOf.mpr ⟨hx, hn⟩)
      (fun x hx h0 ↦ Classical.byContradiction fun hn ↦ (h.fresh x (hbL x hx)).1 hn h0) (fun x hx ↦ mem_freedOf.mpr ?_)
      fun x hx hn ↦ absurd (mem_freedOf.mp hx).1 hn
    rcases List.mem_append.mp hx with h1 | h1
    · exact ⟨h.live_of_lv (List.mem_append_right _ h1), hown x h1⟩
    · obtain ⟨g, e, hx⟩ := of_mem_tableNew h1
      exact ⟨h.swap.named x (List.mem_append_right _ h1), tabB g e x hx⟩
  · -- handed
    have hb' : b ∈ (Top.freedOf σ bl).live :=
      mem_freedOf.mpr ⟨h.live_of_lv (List.mem_append_right _ hb), hown b hb⟩
    exact (h.handed b (List.mem_append_right _ hb)).imp_right fun ⟨k1, k2, k3⟩ ↦
      ⟨k1, k2, fun i hi ↦ ⟨(k3 i hi).1, hA.1 b hb' i hi, (k3 i hi).2.2⟩⟩
  · -- table
    obtain ⟨h1, h2, h3⟩ := h.table t ht
    refine ⟨WalkMem.DlogTableAt.of_rt h1 (fun p hp ho ↦ ?_) fun g e b hb ↦
      mem_freedOf.mpr ⟨table_live h1 e hb, tabB g e b hb⟩, h2, h3⟩
    rcases ho with ho | ⟨b, hb, hin⟩
    · exact h1.2.2.1 p hp ho
    · obtain ⟨r, hr, hin'⟩ := hp
      rw [List.mem_singleton] at hr
      subst hr
      exact not_inRange_both ((h.fresh b (hbL b hb)).2.2.1 b (List.mem_singleton_self _)).1
        (hnw b hb) h1.2.1 hin hin'
  · -- pool
    exact c.E.keep σ (Top.freedOf σ bl) (c.virt d) (c.virt d) c.threads h.pool ⟨rfl, rfl⟩ hA
      (fun _ _ ↦ rfl)
      (fun b hb hn ↦ mem_freedOf.mpr ⟨hb, fun hx ↦ (h.fresh b (hbL b hx)).2.1 hn⟩)
      (fun b hb hn ↦ absurd (mem_freedOf.mp hb).1 hn)
      (fun q hq ho ↦ .inl (ho.elim id fun hx ↦ absurd hx (rdo q hq))) (fun _ _ h ↦ h)
  · -- wOk
    have hw : Wable c (bl ++ own) p := hp.imp_right fun ⟨r, hr, hin⟩ ↦ ⟨r, by
      rcases List.mem_append.mp hr with hr | hr
      · exact List.mem_append_left _ hr
      · exact List.mem_append_right _ (List.mem_append_right _ hr), hin⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := h.wOk p hw
    refine ⟨fun ho ↦ ho.elim h1 fun hx ↦ ?_, h2, h3, h4, h5⟩
    rcases hp with hs | ⟨r, hr, hin⟩
    · exact stk p (scratchRet_of_scratch hs) hx
    obtain ⟨b, hb, hin'⟩ := hx
    rcases List.mem_append.mp hr with hr | hr
    · exact not_inRange_both (h.objsLive r hr b (hbl b hb)) (hL.objs_noWrap r hr) (hnw b hb)
        hin hin'
    · have hrl := h.live_of_lv (List.mem_append_right _ hr)
      exact not_inRange_both
        (apart_of_ne h.apart.2.1 hrl (hbl b hb) fun e ↦ hown r hr (e ▸ hb))
        (h.apart.2.2 r hrl).2.1 (hnw b hb) hin hin'

/-- **`Sofar` across code that gives back the blocks `bl`, leaves `nb` and may build `TABLE`**: it
writes the call's bytes (`Wable`), `TABLE`'s memory of the table it leaves (`tb'`, a `TableStep`
from the `tb` at the start, in place after it: `htb'`) and bytes `Wp` that the pool's environment may write, or that were free at the entry, and that it does not
read, and may unmap bytes of `bl` (`Mem::grow` moves the pages' `Vec`); the runtime comes to own what it owned, what
was unmapped and bytes of `bl` only (`hgift`); the other live blocks stay (`hkeep`); `nb` and the blocks
of the table it built are live (`hnamed`), pairwise apart (`hdisj`), each one of `bl` or handed out (`hnew`), and so is
each other new live block (`hall`: a dispatch may leave some that the call does not name).
The function's own live blocks `own`, none of them in `bl`, stay. -/
theorem Sofar.swapE (hL : Layout c) (h : Sofar c σ (bl ++ own) tb d) {S' : Nat}
    {G : BitVec 64 → Prop} {m m' : MachineData} (hd : m.dmem = d)
    (hscR : ∀ p, scratchRet m S' p → scratchRet c.m0 (c.S + segRunFrame) p)
    (hsc : ∀ p, scratch m S' p → scratch c.m0 (c.S + segRunFrame) p)
    {Wp : BitVec 64 → Prop} (hG : ∀ p, G p → Wable c (bl ++ own) p ∨ TableMem tb' p ∨ Wp p)
    (hWpW : ∀ q, Wp q → c.E.writes c.m0 q ∨ c.σ0.own q ∨ (c.m0.dmem.get? q).isNone ∨ InRegions c.bl0 q)
    (hWpE : ∀ q, Wp q → ¬ c.E.reads (c.virt d) q) (hWpR : ∀ q, RoByte c q → ¬ Wp q)
    (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0) (hown : ∀ b ∈ own, b ∉ bl)
    (hstep : TableStep tb tb') (htb' : DlogTableAt σ' m'.dmem tb')
    (hEtab : ∀ q, c.E.reads (c.virt d) q → ¬ TableMem tb q)
    (hpost : RtPostRel c.rt S' σ σ' G (InRegions bl) m m')
    (hgift : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions bl p)
    (hhole : HoleKept m m') (hdisj : Disjoint (nb ++ tableNew tb tb'))
    (hnew : ∀ b ∈ nb ++ tableNew tb tb', b ∈ bl ∨
      Handed S' σ σ' (InRegions bl) m m' b.1 b.2)
    (hkeep : ∀ b ∈ σ.live, b ∉ bl → b ∈ σ'.live) (hnamed : ∀ b ∈ nb ++ tableNew tb tb', b ∈ σ'.live)
    (hall : ∀ b ∈ σ'.live, (b ∈ σ.live ∧ b ∉ bl) ∨ b ∈ bl ∨ Handed S' σ σ' (InRegions bl) m m' b.1 b.2) :
    Sofar c σ' (own ++ nb) tb' m'.dmem := by
  subst hd
  obtain ⟨hsv, hinv, hla, hso, -, hgot, hthr⟩ := hpost
  have hbl : ∀ b ∈ bl, b ∈ σ.live := fun b hb ↦ h.live_of_lv (List.mem_append_left _ hb)
  have hf := h.freedOf hL htb0 hown
  have hgift' : ∀ p, σ'.own p → (Top.freedOf σ bl).own p ∨ (m.dmem.get? p).isNone := fun p hp ↦
    (hgift p hp).elim (fun h ↦ .inl (.inl h)) fun h ↦ h.elim .inr fun h ↦ .inl (.inr h)
  -- from the state with `bl` given back, each block after the call is handed out
  have hand : ∀ b ∈ σ'.live, (b ∈ bl ∨ Handed S' σ σ' (InRegions bl) m m' b.1 b.2) →
      Handed S' (Top.freedOf σ bl) σ' (fun _ ↦ False) m m' b.1 b.2 := fun b hb' hsrc ↦ by
    refine ⟨(hla.2.2 b hb').1, (hla.2.2 b hb').2.1, fun i hi ↦ ⟨?_, hla.1 b hb' i hi, ?_⟩⟩
    · rcases hsrc with h1 | h1
      · exact .inl (.inr ⟨b, h1, inRange_add hi⟩)
      · rcases (h1.2.2 i hi).1 with h2 | h2 | h2
        · exact .inl (.inl h2)
        · exact .inr (.inl h2)
        · exact .inl (.inr h2)
    · rcases hsrc with h1 | h1
      · exact fun hs ↦ (h.live_safe (hbl b h1) (inRange_add hi)).2 (hscR _ hs)
      · exact (h1.2.2 i hi).2.2
  have hpos : ∀ b ∈ nb ++ tableNew tb tb', 0 < b.2 := fun b hb ↦
    (hla.2.2 b (hnamed b hb)).2.2.2.2.1
  have hnot : ∀ b ∈ nb ++ tableNew tb tb', b ∉ (Top.freedOf σ bl).live := fun b hb hx ↦ by
    rcases ((hand b (hnamed b hb) (hnew b hb)).2.2 0 (hpos b hb)).1 with h1 | h1 | h1
    · exact hf.apart.1 b hx 0 (hpos b hb) h1
    · exact isSome_isNone ((hf.apart.2.2 b hx).1 0 (hpos b hb)) h1
    · exact h1
  have hinv' : (anyRt c.rt c.σ0.tls c.σ0.thr).Inv σ' m'.dmem :=
    anyRt_inv hinv (hthr.1.trans h.threads.1) (hthr.2.trans h.threads.2)
  have r : Sofar { c with rt := anyRt c.rt c.σ0.tls c.σ0.thr } σ' (own ++ nb) tb' m'.dmem := by
    refine hf.callT (S' := S') (G := fun p ↦ Wable c own p ∨ TableMem tb' p ∨ Wp p) rfl hsc
      (fun _ h ↦ h) hWpW hWpE hWpR htb0 hstep htb' hEtab
      ⟨⟨hsv.1, fun p hp ↦ hsv.2 p fun h ↦ hp (.inl h)⟩, hinv', hla, fun p hp ↦ hso p fun hR ↦ hp ?_, fun p hp ↦ ?_, hgot, hthr⟩ hgift' hhole
      (fun b hb hn ↦ ?_) (fun b hb ↦ ⟨hnot b (List.mem_append_left _ hb), fun hb' ↦ ?_⟩)
      (fun b hb ↦ hnot b (List.mem_append_right _ hb)) fun x hx ↦ ?_
    · rcases hR with hR | hR | hR | hR
      · exact .inl (.inl hR)
      · exact .inr (.inl hR)
      · rcases hG p hR with (hs | ⟨r, hr, hin⟩) | ht | hw
        · exact .inr (.inr (.inl (.inl (.inl hs))))
        · rcases List.mem_append.mp hr with hr | hr
          · exact .inr (.inr (.inl (.inl (.inr ⟨r, List.mem_append_left _ hr, hin⟩))))
          · rcases List.mem_append.mp hr with hr | hr
            · exact .inl (.inr ⟨r, hr, hin⟩)
            · exact .inr (.inr (.inl (.inl (.inr ⟨r, List.mem_append_right _ hr, hin⟩))))
        · exact .inr (.inr (.inl (.inr (.inl ht))))
        · exact .inr (.inr (.inl (.inr (.inr hw))))
      · exact .inr (.inr (.inr hR))
    · exact (hgift' p hp).imp_right .inl
    · exact (hall b hb).elim (fun h1 ↦ absurd (mem_freedOf.mpr h1) hn) (hand b hb)
    · have h1 := (List.pairwise_append.mp hdisj.2).2.2 b hb b hb'
      have h2 := hpos b (List.mem_append_left _ hb)
      unfold Apart at h1
      omega
    · rcases hx with hx | hx | hx
      · exact hnamed x (List.mem_append_left _ hx)
      · exact hkeep x (mem_freedOf.mp hx).1 (mem_freedOf.mp hx).2
      · exact hnamed x (List.mem_append_right _ hx)
  exact ⟨hinv, r.apart, r.same, r.kept, r.threads, r.own, r.got, r.swap, r.handed, r.table, r.hole, r.pool,
    r.stackLive, ⟨r.rtPre.1, hinv, r.rtPre.2.2⟩, r.fresh, r.objsOff, r.objsLive, r.reads, r.wOk,
    r.tabReads, r.tabSrc, r.image, r.dispOff⟩

/-- **`Sofar` across a call that swaps the blocks `bl` for `nb` and may build `TABLE`** (`Sofar.swapE`, the pool left alone and the live
blocks known exactly). -/
theorem Sofar.swapT (hL : Layout c) (h : Sofar c σ (bl ++ own) tb d) {S' : Nat}
    {G : BitVec 64 → Prop} {m m' : MachineData} (hd : m.dmem = d)
    (hscR : ∀ p, scratchRet m S' p → scratchRet c.m0 (c.S + segRunFrame) p)
    (hsc : ∀ p, scratch m S' p → scratch c.m0 (c.S + segRunFrame) p)
    (hG : ∀ p, G p → Wable c (bl ++ own) p ∨ TableMem tb' p)
    (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0) (hown : ∀ b ∈ own, b ∉ bl)
    (hstep : TableStep tb tb') (htb' : DlogTableAt σ' m'.dmem tb')
    (hEtab : ∀ q, c.E.reads (c.virt d) q → ¬ TableMem tb q)
    (hpost : RtPostRel c.rt S' σ σ' G (InRegions bl) m m')
    (hgift : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions bl p)
    (hhole : HoleKept m m') (hdisj : Disjoint (nb ++ tableNew tb tb'))
    (hnew : ∀ b ∈ nb ++ tableNew tb tb', b ∈ bl ∨
      Handed S' σ σ' (InRegions bl) m m' b.1 b.2)
    (hswap : LiveSwap σ σ' bl (nb ++ tableNew tb tb')) :
    Sofar c σ' (own ++ nb) tb' m'.dmem :=
  h.swapE hL hd hscR hsc (Wp := fun _ ↦ False) (fun p hp ↦ (hG p hp).imp_right .inl) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim)
    (fun _ _ h ↦ h) htb0 hown hstep htb' hEtab hpost hgift hhole hdisj hnew (fun b hb hn ↦ (hswap b).2 (.inl ⟨hb, hn⟩))
    (fun b hb ↦ (hswap b).2 (.inr hb)) fun b hb ↦ ((hswap b).1 hb).imp_right (hnew b)

end

end ProverX64V3Clmul.Execute.SegRun.Top
