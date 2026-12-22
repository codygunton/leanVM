module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put.Setup

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back`'s `put`: the steps' glue

- `hcov_of`: an edge's dirty ranges, the frame's covered by the next cut's (a `covered` check),
  any other region's outside the frame;
- `Gh.of_gok`: the kept ghosts across an edge or a call;
- `frIn`: the piece's frame ranges `bFr` are frame bytes;
- `stepped_frame`: `Stepped` carried over the machine's writes of `bFr`'s bytes;
- `SegStep.then_writes_hdrs`, `stepped_hdrs`: as `then_writes`, `stepped_write`, into tables
  of the same blocks (an overlay cell rewritten);
- `blocks_out`: a block of the tables after a step from the entry is outer memory or was not data
  memory.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {sa : BitVec 64}
  {h h' h'' : SegHdrs} {s s' s'' : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64}
  {n : Nat} {gh : GPowHdr} {tb tb' : Option GPowHdr} {W : BitVec 64 → Prop}
  {m m1 m2 : MachineData}

/-- **A step, then the machine's own writes into tables of the same blocks**: as
`SegStep.then_writes`, the tables `h''` after the writes of `h'`'s blocks and static groups. -/
theorem SegStep.then_writes_hdrs {Y : BitVec 64 → Prop}
    (hs : SegStep rt S σ sa h s pg pgt ga n gh tb W σ' h' s' tb' m m1)
    (hl : LiveApart σ m.dmem) (hb : BlocksLive σ m.dmem h.blocks) (hr : rspOf m1 = rspOf m)
    (hk : Kept m1.dmem m2.dmem) (hw : SameOutside m1.dmem m2.dmem Y)
    (hY : ∀ p, Y p → SegW sa h' s'.seg pg n p ∨ W p) (hown : ∀ p, Y p → ¬ σ'.own p)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ Y (gotAddr l + BitVec.ofNat 64 i))
    (hbl : h''.blocks = h'.blocks) (he : ∀ c ∈ emptyCtrls h'', c ∈ emptyCtrls h')
    (hh : SegHeld σ' m2.dmem sa h'' s'' pg pgt ga n gh tb') (hg : s''.mem.g = s'.mem.g)
    (ho : s'.seg.own = s.seg.own) :
    SegStep rt S σ sa h s pg pgt ga n gh tb W σ' h'' s'' tb' m m2 := by
  have h2 : SegStep rt S σ' sa h' s' pg pgt ga n gh tb' W σ' h'' s'' tb' m1 m2 :=
    SegStep.of_writes_hdrs hs.frame.2.1 hs.frame.2.2.1 hs.frame.2.2.2.2.2 hs.held.live hk hw hY
      hown hgot hbl he hh hg
  refine (SegStep.trans hl hb hs h2 ho fun p h1 h2 ↦ absurd ?_ h2).mono fun p hp ↦ hp.elim id id
  unfold scratchRet at h1 ⊢
  rwa [hr]

end

end ProverX64V3Clmul.Execute.SegWalk

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (PCtx PPre pctx gE Gh Stepped WP FrIn keptGh
  hframe regions_rs frame_not_own frame_not_foot)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {k : Nat} {X : PCtx}

/-- **The kept ghosts across an edge or a call** whose new ghosts `σ` and results `ex` are none of
them. -/
theorem Gh.of_gok {A : Cut2} {g g' : Nat → BitVec 64} {d : MachineData} (hg : Gh X g)
    {σ : List (Nat × Sym)} {ex : List Nat} (hv : GOk σ ex (A.envAt k g d) g')
    (hσ : ∀ j ∈ keptGh, σ.lookup j = none ∧ ex.contains j = false) : Gh X g' := by
  have e : ∀ j ∈ keptGh, g' j = g j := fun j hj ↦ by
    rw [hv j (hσ j hj).2]
    simp only [sv, (hσ j hj).1, Option.getD_none]
    rfl
  exact ⟨(e 17 (by decide)).trans hg.base, (e 20 (by decide)).trans hg.sa,
    (e 30 (by decide)).trans hg.v0, (e 31 (by decide)).trans hg.v1,
    (e 32 (by decide)).trans hg.v2, (e 33 (by decide)).trans hg.t,
    (e 40 (by decide)).trans hg.own0, (e 41 (by decide)).trans hg.own1,
    (e 42 (by decide)).trans hg.own2, (e 43 (by decide)).trans hg.own3,
    (e 44 (by decide)).trans hg.used, (e 45 (by decide)).trans hg.pgt,
    (e 46 (by decide)).trans hg.n⟩

omit [Host] in
/-- New ghosts with keys `ks`, none kept, and results none of them. -/
theorem keys_ok {σ : List (Nat × Sym)} {ks ex : List Nat} (hk : σ.map Prod.fst = ks)
    (hd : ∀ j ∈ keptGh, j ∉ ks ∧ ex.contains j = false) :
    ∀ j ∈ keptGh, σ.lookup j = none ∧ ex.contains j = false := by
  intro j hj
  refine ⟨?_, (hd j hj).2⟩
  have hn := (hd j hj).1
  subst hk
  clear hd
  induction σ with
  | nil => rfl
  | cons q σ ih =>
    have hne : ¬ (j == q.1) = true := fun h ↦ by
      rw [beq_iff_eq] at h
      exact hn (h ▸ List.mem_cons_self)
    simp only [List.lookup, hne]
    exact ih fun h ↦ hn (List.mem_cons_of_mem _ h)

/-- **An edge's dirty ranges at the next cut**: a range of `A`'s frame (region 0, based at
`R - 8`, `Gh`) is in `L`, whose ranges `B`'s dirty ones cover; any other is inside a region that
is not read-only, apart from the frame. -/
theorem hcov_of {A B : Cut2} {rest : List (Nat × Nat)} (hrs : A.rs = rs ++ rest)
    {g g' : Nat → BitVec 64} {d d' : MachineData} (hg : Gh X g) {σ : List (Nat × Sym)}
    {ex : List Nat} (hv : GOk σ ex (A.envAt k g d) g') (hwf : (A.envAt k g d).WFRo)
    {lim L : List (Nat × Nat × Nat)} (hchk : L.all (covered σ ex A B) = true)
    (hL : ∀ q ∈ A.dirty ++ lim, q ∈ L ∨ (q.1 ≠ 0 ∧ q.1 ∉ A.ro ∧ q.2.2 ≤ sizeAt A.toCut q.1)) :
    ∀ a, InLim (A.envAt k g d) (A.dirty ++ lim) a ∨ Hn X g a →
      InLim (B.envAt k g' d') B.dirty a ∨ Hn X g' a := by
  intro a ha
  by_cases hF : InRange (frameReg X.c.R).1 (frameReg X.c.R).2 a
  · rcases ha with ⟨q, hq, b, sz, hb, h1, h2⟩ | ha
    · rcases hL q hq with hqL | ⟨h0, hro, hsz⟩
      · exact .inl (covered_all hv hchk ⟨q, hqL, b, sz, hb, h1, h2⟩)
      · exfalso
        have hreg := regions_rs (k := k) (B := A) hrs (g := g) (d := d)
        rw [hg.base] at hreg
        have h0' : (A.envAt k g d).regions[0]? = some (X.c.R - 8#64, 2808) := by rw [hreg]; rfl
        have hsz' : sz = sizeAt A.toCut q.1 := (sizeAt_of (c := A.toCut) hb).symm
        have hdis := hwf.disjointOf q.1 0 b _ sz 2808 hro h0 hb h0'
        have hnwF : NoWrap (X.c.R - 8#64) 2808 := hwf.noWrap 0 _ _ h0'
        have hF' : InRange (X.c.R - 8#64) 2808 a := hF
        rw [ProverX64V3Clmul.Runtime.inRange_iff hnwF] at hF'
        omega
    · exact absurd hF ha
  · exact .inr hF

/-- **The piece's frame ranges are frame bytes.** -/
theorem frIn (H : PPre X) : FrIn X bFr := by
  unfold FrIn
  intro q hq p hp
  simp only [bFr, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact (FrameAddress.frame_sub (hframe H) (j := 152) (n := 8) (by decide) (by decide)
      (by decide)).2.2 p hp
  · exact (FrameAddress.frame_sub (hframe H) (j := 216) (n := 8) (by decide) (by decide)
      (by decide)).2.2 p hp

/-- **`Stepped` over the machine's writes of frame bytes** the piece may write. -/
theorem stepped_frame (H : PPre X) {fr : List (Nat × Nat)} {s' : SegMem GPow}
    {Q : SegHdrs → Prop} {d1 d2 : MachineData} (hst : Stepped X fr s' Q d1)
    (hr : rspOf d1 = X.c.R) (hk : Kept d1.dmem d2.dmem) {Y : BitVec 64 → Prop}
    (hw : SameOutside d1.dmem d2.dmem Y)
    (hY : ∀ p, Y p → InRange (frameReg X.c.R).1 (frameReg X.c.R).2 p ∧ WP X fr p)
    (ho : s'.seg.own = X.s.seg.own) : Stepped X fr s' Q d2 :=
  Arith.Put.stepped_write H hst hr hk hw (fun p hp ↦ ⟨.inr (hY p hp).1, fun _ ↦ (hY p hp).2⟩)
    (fun _ _ _ hs hq ↦ ⟨hs.held.agree hk fun p hf ↦ hw p fun hy ↦
      frame_not_foot H hs (hY p hy).1 hf, hq⟩) rfl ho

/-- **A block of the tables after a step from the entry** is outer memory or was not data memory
at the entry. -/
theorem blocks_out {σ2 : RtState} {h2 : SegHdrs} {s' : SegMem GPow} {tb2 : Option GPowHdr}
    {W : BitVec 64 → Prop} {d : MachineData}
    (hs : SegStep X.c.rt (X.c.S + 8) X.σ1 X.c.sa X.h1 X.s X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh X.tb1
      W σ2 h2 s' tb2 X.m d) {p : BitVec 64} (hp : InRegions h2.blocks p) :
    Out (pctx X) p ∨ Unm X.m p := by
  obtain ⟨b, hb, hpb⟩ := hp
  rcases hs.handed b hb with h | hd
  · exact .inl (.inr (.inr (.inl ⟨b, h, hpb⟩)))
  · rcases (handed_byte hd hpb).1 with h | h | h
    · exact .inl (.inl h)
    · exact .inr h
    · exact .inl (.inr (.inr (.inl h)))

/-- **`Stepped` over the machine's writes of its own bytes**: memory changed only in `Y`, bytes of
the machine's regions in the step's tables that a call on the segment may write, to a machine
`s''` held in the same tables with `Q'`. -/
theorem stepped_segW (H : PPre X) {fr : List (Nat × Nat)} {s' s'' : SegMem GPow}
    {Q Q' : SegHdrs → Prop} {d1 d2 : MachineData} (hst : Stepped X fr s' Q d1)
    (hr : rspOf d1 = X.c.R) (hk : Kept d1.dmem d2.dmem) {Y : BitVec 64 → Prop}
    (hw : SameOutside d1.dmem d2.dmem Y)
    (hh : ∀ σ2 h2 tb2, SegStep X.c.rt (X.c.S + 8) X.σ1 X.c.sa X.h1 X.s X.c.pg X.c.pgt X.c.ga X.c.n
      X.c.gh X.tb1 (WP X fr) σ2 h2 s' tb2 X.m d1 → Q h2 →
      (∀ p, Y p → InRegions (segRegions X.c.sa X.c.ga X.c.pgt X.c.n X.c.pg h2 X.c.gh s'.mem.g) p ∧
        SegW X.c.sa h2 s'.seg X.c.pg X.c.n p) ∧
      SegHeld σ2 d2.dmem X.c.sa h2 s'' X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh tb2 ∧ Q' h2)
    (hg : s''.mem.g = s'.mem.g) (ho : s'.seg.own = X.s.seg.own) : Stepped X fr s'' Q' d2 := by
  obtain ⟨σ2, h2, tb2, hs, hq⟩ := hst
  obtain ⟨hY, hh2, hq'⟩ := hh σ2 h2 tb2 hs hq
  refine ⟨σ2, h2, tb2, hs.then_writes H.on.rt.2.2.1 H.on.held.live (by rw [hr, H.mid.rsp]) hk hw
    (fun p hp ↦ .inl (hY p hp).2) (fun p hp ↦ hs.held.notOwned p (hY p hp).1)
    (fun l hl i hi hp ↦ ?_) hh2 hg ho, hq'⟩
  obtain ⟨r, hr', hpr⟩ := (hY _ hp).1
  exact hs.held.got r hr' l hl i hi hpr

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put
