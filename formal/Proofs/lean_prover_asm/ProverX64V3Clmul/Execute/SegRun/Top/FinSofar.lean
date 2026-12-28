module

public import ProverX64V3Clmul.Execute.SegRun.Top.FinOf
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadB
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Swap
public import ProverX64V3Clmul.Pool.FinishCall.FinLeft
import ProverAsm.Heavy

/-!
# `Sofar` across `finish` (x86-64)

`FinCut.sofar`: from the cut where `finish` starts (`FinCut`) to the end of the outputs' drops (`FinLeft`), `Sofar` for the function's blocks that are
no output's and the objects' new blocks. It is `Sofar.swapE`: `finish` gives back the objects' blocks and the outputs', and its pool writes at any time what
the pool and its threads may write (`PoolB`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.WalkMem (RowsHdr RowsAt rowSetBlocks tableHdr)
open ProverX64V3Clmul.Pool.FinishCall (FinG SiteG outA live_eq live_mapped linePos inRange_first FinKept)
open ProverX64V3Clmul.Trace.Append (Tbl InLive not_own_of_live)
open ProverX64V3Clmul.Hints (GPowHdr TableMem DlogTableAt TableStep tableNew)

@[expose] public section

/-- **The bytes that a dispatch of the call may write beside its job**, at the site `F`: with two threads or more the pool's memory, what its threads write at
any time and the started threads' records; the workers' scratches; `IN_TASK`. -/
def PoolB [Kraken.Labels] (F : SiteG) (q : BitVec 64) : Prop :=
  (2 ≤ F.T ∧ (PoolMem F.p F.wp F.T F.d q ∨ LateMem F.σ F.T F.tbs q ∨
    ∃ i < F.T, WordAt F.d (onceAddr F.wp i) 4 0 ∧ InRange (threadOf F.d F.wp i) threadBytes q)) ∨
    (∃ i < F.T, InScratch (scratchCell (F.tbs i) F.off) (F.lines i) q) ∨ InRange F.it 1 q

/-- **The pool's environment and what a dispatch writes** at memory `d`: the environment may write it, does not read it, and it is
no byte of `TABLE` and no read-only byte. INPUT fact. Producer: the environment's instance for the prover's pool (`topoEnv W`, the set `W` fixed at the
entry), as for each dispatch of the call. -/
def EnvOk [Kraken.Labels] (c : Ctx) (W : BitVec 64 → Prop) (tb : Option GPowHdr) (d : DataMem) : Prop :=
  ∀ q, W q → c.E.writes c.m0 q ∧ ¬ TableMem tb q ∧ ¬ c.E.reads (c.virt d) q ∧ ¬ RoByte c q

end

public section

variable [Host] {c : Ctx} {P : PoolPlace} {σ σE : RtState} {l : Nat → BitVec 64 × Nat} {d d' : DataMem} {bl own : List Region}
  {tb : Option GPowHdr} {obl : Nat → List Region} {fx : Nat → List (BitVec 64 × Nat)} {sb : BitVec 64 → Prop} {z : StackParts} {rh : List RowsHdr}
  {Nr : Tbl → Nat} {hk : VecHdr} {nk : Nat} {hc hl : Nat → VecHdr} {X : Nat → Tbl → RowsHdr} {N : Nat → Tbl → Nat} {pcs : Nat}
  {n : Nat → Nat} {hd : Nat → List Region} {own' nb : List Region}

/-- **A live block with a byte of the pool's is the pool's**: each of its bytes is `PoolB`. -/
theorem AtSite.pool_block {lv : List Region} (S : AtSite c P σ l tb lv d) (so : Sofar c σ lv tb d) (hT : 2 ≤ c.threads) {b : Region} (hb : b ∈ σ.live)
    {q q' : BitVec 64} (hq : InRange b.1 b.2 q) (hq' : InRange b.1 b.2 q')
    (h : PoolMem P.p P.wp c.threads d q' ∨ LateMem σ c.threads P.tbs q') :
    PoolB (Top.site c P σ l d) q := by
  refine .inl ⟨hT, ?_⟩
  have la := so.apart
  obtain ⟨p1, p2, p3, p4⟩ := S.ready.1.2.2.2.2.2.2.1 hT
  have wd : ∀ {i}, i < c.threads → ThreadWord P.tbs i q' → False := fun hi hx ↦ (S.ctx.tls _ hi).2.2.2.2.2.2 _ (.inr hx) b hb hq'
  rcases h with ⟨-, h | h | ⟨i, hi, ho, h⟩⟩ | (⟨i, h0, hi, h | ⟨s, hs, h⟩⟩ | ⟨s, hs, h⟩) | ⟨i, h0, hi, h⟩
  · obtain rfl := live_eq la hb p1 hq' h
    exact .inl ⟨hT, .inl hq⟩
  · obtain rfl := live_eq la hb p2 hq' h
    exact .inl ⟨hT, .inr (.inl hq)⟩
  · have e := live_eq la hb (p3 i hi ho).1 hq'
      (BarFix.sub h (show threadParker + 4 ≤ threadBytes by decide) (show threadBytes ≤ 2 ^ 32 by decide))
    subst e
    exact .inr (.inr ⟨i, hi, ho, hq⟩)
  · obtain rfl := live_eq la hb (p4 i h0 hi).1 hq' h
    exact .inr (.inl (.inl (.inl ⟨i, h0, hi, .inl hq⟩)))
  · exact (wd hi (.inr ⟨h0, s, hs, h⟩)).elim
  · exact absurd ⟨b, hb, hq'⟩ (S.image q' (.inr (.inr ⟨hT, .inr ⟨s, hs, h⟩⟩)))
  · exact (wd hi (.inl h)).elim

namespace FinCut

variable (K : FinCut c P σ l d bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs n hd)
include K

/-- What `finish` may write of the pool's is `PoolB`. -/
theorem poolW {q : BitVec 64} (hq : (finG c P σ l d obl fx z).PoolW q) : PoolB (Top.site c P σ l d) q := by
  rcases hq with ⟨hT, h | h | ⟨b, hb, h1, q', h2, h3⟩⟩ | h
  · exact .inl ⟨hT, .inl h⟩
  · exact .inl ⟨hT, .inr (.inl h)⟩
  · exact K.site.pool_block K.so hT hb h1 h2 h3
  · exact .inr (.inl h)

/-- **The regions `rs0`**: the `RowSet`'s header and `steps`', objects of the caller; `IN_TASK`; the `RowSet`'s blocks, `steps`' and the outputs'. -/
theorem rs0_blocks {r : Region} (hr : r ∈ (finG c P σ l d obl fx z).rs0) :
    (r = (c.la, 24) ∨ r = ((Top.site c P σ l d).it, 1) ∨ r = (c.ra + 48#64, 192)) ∨
      r ∈ (rowSetBlocks rh ++ hk.block 200) ++ (finG c P σ l d obl fx z).A.Bs := by
  have e0 : (finG c P σ l d obl fx z).h0 = hk := hdrAt_vec K.lay.steps
  have V := K.lay.vals
  rcases List.mem_cons.1 hr with rfl | hr
  · exact .inl (.inl rfl)
  rcases List.mem_cons.1 hr with rfl | hr
  · exact .inl (.inr (.inl rfl))
  rcases List.mem_cons.1 hr with rfl | hr
  · exact .inl (.inr (.inr rfl))
  refine .inr ?_
  rcases List.mem_append.1 hr with hr | hr
  · rw [e0] at hr
    exact List.mem_append_left _ (List.mem_append_right _ hr)
  rcases List.mem_append.1 hr with hr | hr
  · obtain ⟨t, -, hr⟩ := List.mem_flatMap.1 hr
    refine List.mem_append_left _ (List.mem_append_left _ (FinLay.outer_run (F := finG c P σ l d obl fx z) K.lay t ?_))
    rcases List.mem_append.1 hr with hr | hr
    · have hr : r ∈ ((srcOf d (c.ra + 48#64) (ptrAt d (c.R + 24#64)) (wordOf d (c.R + 16#64) 8) obl).hc0 t).block 24 := hr
      rw [V.hc0] at hr
      exact List.mem_append_left _ hr
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
      have hi : i < (srcOf d (c.ra + 48#64) (ptrAt d (c.R + 24#64)) (wordOf d (c.R + 16#64) 8) obl).c0 t := List.mem_range.1 hi
      rw [V.c0] at hi
      show ((srcOf d (c.ra + 48#64) (ptrAt d (c.R + 24#64)) (wordOf d (c.R + 16#64) 8) obl).cp0 t i, t.cb) ∈ _
      rw [V.cp0 t i hi]
      exact List.mem_append_right _ (chunk_mem (K.lay.tabs t) t hi)
  · exact List.mem_append_right _ hr

/-- The regions `rs0`, by the call's blocks. -/
theorem rs0_kinds {r : Region} (hr : r ∈ (finG c P σ l d obl fx z).rs0) :
    (r = (c.la, 24) ∨ r = ((Top.site c P σ l d).it, 1) ∨ r = (c.ra + 48#64, 192)) ∨ r ∈ bl ++ (finG c P σ l d obl fx z).A.Bs :=
  (K.rs0_blocks hr).imp_right fun h ↦ (List.mem_append.1 h).elim (fun h ↦ List.mem_append_left _ (K.lay.blMem r h)) (List.mem_append_right _)

/-- What the outputs own is the function's. -/
theorem obs_own {b : Region} (hb : b ∈ bl ++ (List.range (wordOf d (c.R + 16#64) 8)).flatMap obl) : b ∈ bl ++ own :=
  (List.mem_append.1 hb).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (K.lay.own b (List.mem_cons_of_mem _ h))

/-- The outputs' blocks are the function's. -/
theorem bs_own {b : Region} (hb : b ∈ bl ++ (finG c P σ l d obl fx z).A.Bs) : b ∈ bl ++ own :=
  (List.mem_append.1 hb).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (K.lay.own b h)

omit K in
/-- The outputs' blocks but their array. -/
theorem bs_cases {b : Region} (hb : b ∈ bl ++ (finG c P σ l d obl fx z).A.Bs) :
    b = (ptrAt d (c.R + 24#64), 584 * wordOf d (c.R + 16#64) 8) ∨ b ∈ bl ++ (List.range (wordOf d (c.R + 16#64) 8)).flatMap obl := by
  rcases List.mem_append.1 hb with h | h
  · exact .inr (List.mem_append_left _ h)
  · exact (List.mem_cons.1 h).imp_right (List.mem_append_right _)

/-- **What a byte that `finish` may take is**: the runtime's, unmapped, of an object's header or `IN_TASK`, or of a block given back. -/
theorem mine {q : BitVec 64} (hq : (finG c P σ l d obl fx z).Mine q) : (σ.own q ∨ (d.get? q).isNone) ∨
    (InRange c.la 24 q ∨ InRange (Top.site c P σ l d).it 1 q ∨ InRange (c.ra + 48#64) 192 q) ∨
      InRegions (bl ++ (finG c P σ l d obl fx z).A.Bs) q := by
  rcases hq with h | h | ⟨r, hr, hin⟩
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  · refine .inr ((K.rs0_kinds hr).imp ?_ fun h ↦ ⟨r, h, hin⟩)
    rintro (rfl | rfl | rfl)
    · exact .inl hin
    · exact .inr (.inl hin)
    · exact .inr (.inr hin)

/-- **A byte of `TABLE`** is one that `finish` does not write. -/
theorem table_same (hE : EnvOk c (PoolB (Top.site c P σ l d)) tb d) {q : BitVec 64} (hq : TableMem tb q) : ¬ (finG c P σ l d obl fx z).Wrote q := by
  have hQ := K.site.table q hq
  have hw : ¬ Wable c (bl ++ own) q := fun h ↦ (K.so.wOk q h).2.1 hq
  have lv : ∀ {b}, b ∈ bl ++ own → ¬ InRange b.1 b.2 q := fun hb hin ↦ hw (.inr ⟨_, List.mem_append_right _ hb, hin⟩)
  have ob : ∀ {r}, r ∈ objRegions c → ¬ InRange r.1 r.2 q := fun hr hin ↦ hw (.inr ⟨_, List.mem_append_left _ hr, hin⟩)
  rintro (h | h | h | h)
  · rcases K.mine h with (h | h) | (h | h | h) | ⟨b, hb, h⟩
    · exact hQ.1.off.1 h
    · exact not_none hQ.1.m h
    · exact ob (la_obj c) h
    · exact hQ.1.it h
    · exact ob (ra_obj c) (rows_ra h)
    · exact lv (K.bs_own hb) h
  · exact hQ.1.stk h
  · obtain ⟨b, hb, h⟩ := K.pass_kind h
    exact lv (K.kind_mem hb) h
  · exact (hE q (K.poolW h)).2.1 hq

variable (L : (finG c P σ l d obl fx z).FinLeft σE d') (hrt : RtAt c.rt σE d')
include L hrt

omit hrt in
/-- **`TABLE` after `finish`.** -/
theorem table (hE : EnvOk c (PoolB (Top.site c P σ l d)) tb d) (hT : DlogTableAt σ d tb) : DlogTableAt σE d' tb := by
  have hN : ∀ {q}, TableMem tb q → ¬ (finG c P σ l d obl fx z).Mine q := fun hq h ↦ K.table_same hE hq (.inl h)
  refine WalkMem.DlogTableAt.of_rt (Hints.DlogTableAt.of_agree hT fun q hq ↦ L.same q (K.table_same hE hq)) (fun q ⟨r, hr, hin⟩ ↦ ?_) ?_
  · rw [List.mem_singleton] at hr
    subst hr
    exact (L.off q (hN (.inl hin))).2.1
  · intro g hg b hb
    have hl := table_live hT hg hb
    refine L.live0 b hl fun hr ↦ hN (q := b.1) (.inr ⟨g, hg, b, hb, ?_⟩) (.inr (.inr ⟨b, hr, ?_⟩)) <;>
      exact inRange_first (K.lay.la.2.2 b hl).2.2.2.2.1

/-- **A new live block is handed out.** -/
theorem handed {b : Region} (hb : b ∈ σE.live) (hn : b ∉ σ.live) :
    Handed (c.S + segRunFrame) σ σE (InRegions (bl ++ (List.range (wordOf d (c.R + 16#64) 8)).flatMap obl)) (c.virt d) (c.virt d') b.1 b.2 := by
  have la : LiveApart σE d' := hrt.2.1
  refine ⟨(la.2.2 b hb).1, (la.2.2 b hb).2.1, fun i hi ↦ ?_⟩
  have hin : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 i) := inRange_ofLt hi
  generalize b.1 + BitVec.ofNat 64 i = q at hin
  have src : σ.own q ∨ (d.get? q).isNone ∨ InRegions (bl ++ (List.range (wordOf d (c.R + 16#64) 8)).flatMap obl) q := by
    rcases K.mine (Classical.byContradiction fun h ↦ hn ((L.off q h).2.2 b hb hin)) with (h | h) | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact absurd ⟨b, hb, hin⟩ (L.hdrs q h).2.2
    · obtain ⟨b', hb', h⟩ := h
      rcases bs_cases hb' with rfl | hb'
      · exact absurd (live_eq la hb L.arr hin h ▸ K.lay.live_own (K.lay.own _ (.head _))) hn
      · exact .inr (.inr ⟨b', hb', h⟩)
  refine ⟨src, not_own_of_live la hb hin, fun hs ↦ ?_⟩
  obtain ⟨g1, g2⟩ := K.so.stack_good hs
  rcases src with h | h | ⟨b', hb', h⟩
  · exact g1 h
  · exact not_none g2 h
  · exact (K.so.live_safe (K.so.live_of_lv (K.obs_own hb')) h).2 hs

/-- **`Sofar` after `finish`**: for the function's blocks that no output owns (`own'`, the outputs' array among them), and the objects' blocks `nb`, each of them an old one or new. -/
theorem sofar (hLy : Layout c) (hE : EnvOk c (PoolB (Top.site c P σ l d)) tb d)
    (hole : ∀ p, InHole p → (d.get? p).isNone → (d'.get? p).isNone)
    (hown : ∀ b, b ∈ own' ↔ b ∈ own ∧ b ∉ (List.range (wordOf d (c.R + 16#64) 8)).flatMap obl) (hnd : Disjoint nb) (hnl : ∀ b ∈ nb, b ∈ σE.live)
    (hnb : ∀ b ∈ nb, b ∈ bl ∨ b ∉ σ.live) : Sofar c σE (own' ++ nb) tb d' := by
  have so := K.so
  have htb0 := K.pre.table.1
  have hT := (so.table c.tb0 htb0).1
  have e0 : tableNew tb tb = [] := by cases tb <;> rfl
  have mem : ∀ b, b ∈ (bl ++ (List.range (wordOf d (c.R + 16#64) 8)).flatMap obl) ++ own' ↔ b ∈ bl ++ own := fun b ↦ by
    have := K.lay.own b
    simp only [List.mem_append, hown]
    refine ⟨?_, ?_⟩
    · rintro ((h | h) | h)
      · exact .inl h
      · exact .inr (this (List.mem_cons_of_mem _ h))
      · exact .inr h.1
    · rintro (h | h)
      · exact .inl (.inl h)
      · by_cases hB : b ∈ (List.range (wordOf d (c.R + 16#64) 8)).flatMap obl
        · exact .inl (.inr hB)
        · exact .inr ⟨h, hB⟩
  have so' := Merge.Sofar.congr so mem
  have wab : ∀ {q}, Wable c (bl ++ own) q → Wable c ((bl ++ (List.range (wordOf d (c.R + 16#64) 8)).flatMap obl) ++ own') q := fun h ↦
    h.imp_right fun ⟨r, hr, hin⟩ ↦ ⟨r, (List.mem_append.1 hr).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ ((mem r).2 h), hin⟩
  have hdrW : ∀ {q}, InRange c.la 24 q ∨ InRange (Top.site c P σ l d).it 1 q ∨ InRange (c.ra + 48#64) 192 q →
      Wable c (bl ++ own) q ∨ PoolB (Top.site c P σ l d) q := fun h ↦ by
    rcases h with h | h | h
    · exact .inl (.inr ⟨_, List.mem_append_left _ (la_obj c), h⟩)
    · exact .inr (.inr (.inr h))
    · exact .inl (.inr ⟨_, List.mem_append_left _ (ra_obj c), rows_ra h⟩)
  have la : LiveApart σE d' := hrt.2.1
  have own1 : ∀ q, σE.own q → σ.own q ∨ (d.get? q).isNone ∨ InRegions (bl ++ (List.range (wordOf d (c.R + 16#64) 8)).flatMap obl) q := fun q hq ↦ by
    by_cases hM : (finG c P σ l d obl fx z).Mine q
    · rcases K.mine hM with (h | h) | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact absurd hq (L.hdrs q h).2.1
      · obtain ⟨b, hb, h⟩ := h
        rcases bs_cases hb with rfl | hb
        · exact absurd hq (not_own_of_live la L.arr h)
        · exact .inr (.inr ⟨b, hb, h⟩)
    · exact absurd hq (L.off q hM).2.1
  refine so'.swapE hLy (m := c.virt d) (m' := c.virt d') (S' := c.S + segRunFrame) rfl (fun _ h ↦ h) (fun _ h ↦ h)
    (G := fun q ↦ Wable c ((bl ++ (List.range (wordOf d (c.R + 16#64) 8)).flatMap obl) ++ own') q ∨ TableMem tb q ∨ PoolB (Top.site c P σ l d) q) (fun _ h ↦ h)
    (fun q hq ↦ (hE q hq).1) (fun q hq ↦ (hE q hq).2.2.1) (fun q hr hq ↦ (hE q hq).2.2.2 hr) htb0 (fun b hb hb' ↦ ?_) (fun _ ↦ rfl) (K.table L hE hT)
    (fun q hq ↦ so.tabReads q hq) ⟨⟨fun _ _ ↦ rfl, fun q hq hm ↦ ?_⟩, hrt.1, hrt.2.1, fun q hq ↦ ?_, fun q hq ↦ ?_, hrt.2.2, L.threads⟩ own1 hole
    ?_ (fun b hb ↦ ?_) (fun b hb hn ↦ ?_) (fun b hb ↦ ?_) (fun b hb ↦ ?_)
  · -- the function's other blocks are none of those given back
    obtain ⟨h1, h2⟩ := (hown b).1 hb
    exact (List.mem_append.1 hb').elim (fun h ↦ K.lay.disj b h h1) h2
  · -- kept
    by_cases hM : (finG c P σ l d obl fx z).Mine q
    · rcases K.mine hM with (h | h) | h | h
      · exact absurd (.inl h) hq
      · exact absurd h (not_none hm)
      · exact (L.hdrs q h).1
      · obtain ⟨b, hb, h⟩ := h
        rcases bs_cases hb with rfl | hb
        · exact live_mapped la L.arr h
        · exact absurd (.inr ⟨b, hb, h⟩) hq
    · exact (L.off q hM).1
  · -- the bytes that may differ
    obtain ⟨n1, hq⟩ := not_or.1 hq
    obtain ⟨n2, hq⟩ := not_or.1 hq
    obtain ⟨n3, n4⟩ := not_or.1 hq
    have nw : ¬ Wable c (bl ++ own) q := fun h ↦ n3 (.inl (wab h))
    have np : ¬ PoolB (Top.site c P σ l d) q := fun h ↦ n3 (.inr (.inr h))
    by_cases hs : scratchRet c.m0 (c.S + segRunFrame) q
    · -- the call's return address
      obtain ⟨o, ho, rfl⟩ : ∃ o < 8, q = c.R + BitVec.ofNat 64 (2440 + o) := by
        obtain ⟨-, -, e2, e3, e4⟩ := so.toNats
        have hf := segRunFrame_eq
        have e5 : (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)).toNat = (rspOf c.m0).toNat - (c.S + segRunFrame) := so.toNats.1
        have hs' : (q - (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame))).toNat < c.S + segRunFrame + 8 := hs
        have hn' : ¬ (q - (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame))).toNat < c.S + segRunFrame := n2
        have := q.isLt
        unfold NoWrap at e4
        rw [BitVec.toNat_sub, e5] at hs' hn'
        refine ⟨q.toNat - (rspOf c.m0).toNat, by omega, BitVec.eq_of_toNat_eq ?_⟩
        rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
        omega
      exact L.frame (2440 + o) (by unfold FinKept; omega) (by omega)
    · refine L.same q ?_
      rintro (h | h | h | h)
      · rcases K.mine h with (h | h) | h | ⟨b, hb, h⟩
        · exact n1 h
        · exact n4 h
        · exact (hdrW h).elim nw np
        · exact nw (.inr ⟨b, List.mem_append_right _ (K.bs_own hb), h⟩)
      · exact hs ((stk_iff c d q).1 h)
      · obtain ⟨b, hb, h⟩ := K.pass_kind h
        exact nw (.inr ⟨b, List.mem_append_right _ (K.kind_mem hb), h⟩)
      · exact np (K.poolW h)
  · -- what the runtime owns
    refine (own1 q hq).imp_right (Or.imp_right fun ⟨b, hb, h⟩ ↦ .inl (.inr ⟨b, List.mem_append_right _ (List.mem_append_left _ hb), h⟩))
  · rw [e0, List.append_nil]
    exact hnd
  · rw [e0, List.append_nil] at hb
    exact (hnb b hb).imp (List.mem_append_left _) fun h ↦ K.handed L hrt (hnl b hb) h
  · -- a live block that is not given back
    by_cases e : b = (ptrAt d (c.R + 24#64), 584 * wordOf d (c.R + 16#64) 8)
    · exact e ▸ L.arr
    refine L.live0 b hb fun hr ↦ ?_
    have hq := inRange_first (K.lay.la.2.2 b hb).2.2.2.2.1
    rcases K.rs0_kinds hr with (rfl | rfl | rfl) | h
    · exact K.obj_live (la_obj c) hq ⟨_, hb, hq⟩
    · exact K.site.image _ (.inr (.inl hq)) ⟨_, hb, hq⟩
    · exact K.obj_live (ra_obj c) (rows_ra hq) ⟨_, hb, hq⟩
    · exact (bs_cases h).elim e hn
  · rw [e0, List.append_nil] at hb
    exact hnl b hb
  · by_cases h1 : b ∈ σ.live
    · by_cases h2 : b ∈ bl ++ (List.range (wordOf d (c.R + 16#64) 8)).flatMap obl
      · exact .inr (.inl h2)
      · exact .inl ⟨h1, h2⟩
    · exact .inr (.inr (K.handed L hrt hb h1))

end FinCut

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.FinCut.sofar
