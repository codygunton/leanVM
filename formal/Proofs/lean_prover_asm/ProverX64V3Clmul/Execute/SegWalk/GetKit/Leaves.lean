module

public import ProverX64V3Clmul.Execute.SegWalk.GetKit.Setup
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Leaves

/-!
# An inlined `Segment::observe` of `walk::<Segment>` (x86-64): the leaves, generic in the cuts

A copy states its cuts in `PutKit`'s convention, proves its walks' checks by `decide +kernel`,
reaches the slot's cell with `PutKit`'s `pg_leaf`, `pgCell_leaf`, `over_leaf` over the observed
machine `b` (the piece's entry's `X.d.s`, or a later one with its own ranges, `hbo`), giving
`PCb X fr b` at a cut over the cell, region 2, born, and dispatches the rest to these:

- from the cell, the word's lanes `σ`'s ghosts `24`, `25`, `26` (`.load 2 0 8`, `8`, `16`):
  `keep_leaf` (kept: `so_keep`), `abandon_leaf` (`abandoned` set: `so_abandon`), `event_leaf`
  (an event to push: `evNext_of`), each writing frame ranges `limF` of the copy's `fr`;
- the event: `room_leaf`, `grow_leaf` (`grow_one<Event>`), `gret_leaf`, `evSlot_leaf`,
  `push_leaf` (`Unwritten(t)` pushed: the observe done).

`OWAt.over`, `OWAt.overC`: the word's ghosts across an edge or a call whose new ghosts are none of
them. `held_abandon`: `SegHeld.abandon` where the walk also wrote outside the machine.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.GetKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegWalk.PutKit
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (load_word lane_eval eq64_eval same_of_nil
  at2_nextO mapped_sub noWrap_sub apart_sub inRange_add inRange_sub limCall climSeg limAb
  inLim_range)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Runtime.LibcWitness (wordAt_of_write)

public section

/-! ## The machine given up, memory written elsewhere too -/

/-- **The abandoned flag set** while memory changed outside the machine's footprint too: memory
agrees on the footprint but the flag, which holds `1`. -/
theorem held_abandon [Kraken.Labels] {σ : RtState} {d d' : DataMem} {sa : BitVec 64} {h : SegHdrs}
    {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
    {tb : Option GPowHdr} (H : SegHeld σ d sa h s pg pgt ga n gh tb) (hk : Kept d d')
    (hs : ∀ p, Foot sa h s pg pgt ga n gh tb p → ¬ InRange (sa + 264#64) 1 p →
      d'.get? p = d.get? p)
    (h1 : d'.get? (sa + 264#64) = some 1) :
    SegHeld σ d' sa h s.abandon pg pgt ga n gh tb := by
  have hnwS : NoWrap sa segBytes := H.disj.1 _ List.mem_cons_self
  have hseg : ∀ p, InRange sa segBytes p → ¬ InRange (sa + 264#64) 1 p → d'.get? p = d.get? p :=
    fun p hp hn ↦ hs p (.inl ⟨_, List.mem_cons_self, hp⟩) hn
  have hout : ∀ o k, o + k ≤ segBytes → (o + k ≤ 264 ∨ 265 ≤ o) →
      AgreeAt d d' (sa + BitVec.ofNat 64 o) k := fun o k hk' hsep ↦ AgreeAt.of_inRange fun p hp ↦
    hseg p (inRange_of_off hnwS hk' hp)
      (not_both_off hnwS (o := o) (o' := 264) (k' := 1) hk' (by decide) (by omega) hp)
  have sc := Scalars.of_full H.full
  refine H.scalars hk (fun p hf hp ↦ hs p hf fun h' ↦ hp ?_) rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨WordAt.of_agree sc.used (hout 248 8 (by decide) (by decide)),
      WordAt.of_agree sc.parLo (hout 256 4 (by decide) (by decide)),
      WordAt.of_agree sc.counts (hout 260 4 (by decide) (by decide)),
      by simpa [SegMem.abandon] using wordAt1_of h1,
      WordAt.of_agree sc.nbump (hout 265 1 (by decide) (by decide))⟩
  have hb : sa + 264#64 = (sa + 248#64) + BitVec.ofNat 64 16 := by
    rw [BitVec.add_assoc]; rfl
  have hnw : NoWrap (sa + 248#64) 18 := by
    unfold NoWrap segBytes at hnwS; unfold NoWrap
    rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (i := 248) (by omega)]; omega
  rw [hb] at h'
  exact inRange_of_off hnw (by decide) h'

variable [Host] {k : Nat} {X : PCtx} {fr : List (Nat × Nat)} {os : List Nat} {b : SegMem GPow}

/-! ## The word's ghosts -/

omit [Host] in
/-- **The word's ghosts kept** across an edge whose new ghosts are none of `24`, `25`, `26`. -/
theorem OWAt.over [Kraken.Labels] {g : Nat → BitVec 64} (h : OWAt b X g)
    {σ : List (Nat × Sym)}
    (hσ : σ.lookup 24 = none ∧ σ.lookup 25 = none ∧ σ.lookup 26 = none) {env : Env}
    (hv : env.vars = g) : OWAt b X (gOf σ env) := by
  refine h.of_eq ?_ ?_ ?_ <;>
    simp only [gOf, sv, hσ.1, hσ.2.1, hσ.2.2, Option.getD_none, Sym.eval, hv]

omit [Host] in
/-- **The word's ghosts kept** across a call whose new ghosts and results are none of them. -/
theorem OWAt.overC [Kraken.Labels] {g : Nat → BitVec 64} (h : OWAt b X g)
    {σ : List (Nat × Sym)}
    (hσ : σ.lookup 24 = none ∧ σ.lookup 25 = none ∧ σ.lookup 26 = none) {env : Env}
    (hv : env.vars = g) {d2 : MachineData} : OWAt b X (gC σ [] [] env d2) := by
  refine h.of_eq ?_ ?_ ?_ <;>
    simp only [gC, List.find?_nil, sv, hσ.1, hσ.2.1, hσ.2.2, Option.getD_none, Sym.eval, hv]

/-- The lanes' loads at a cut over the slot's cell. -/
def σW : List (Nat × Sym) := [(24, .load 2 0 8), (25, .load 2 8 8), (26, .load 2 16 8)]

/-! ## From the slot's cell -/

/-- **A leaf from the slot's cell**, before the state's decision (`A`, region 2 the cell, born; its
dirty ranges `D` and the cell's) at `B` over the frame and the segment: the new ghosts `σ` load the
word's lanes into `24`, `25`, `26` (`σW`'s) and keep the kit's; the walk writes frame ranges
`limF` of the copy's `fr` and `limS`: nothing (the machine `s''` the slot's) or `abandoned`
(`s''` given up). At `B` the machine `s''`, `q`, the word read. -/
theorem cell_leaf (H : LPre X fr os) {A B : Cut2} (SA : Shape A [(22, 32)] os)
    (hAb : A.born = [2]) {D : List (Nat × Nat × Nat)}
    (hAd : ∀ x ∈ A.dirty, x ∈ D ∨ (x.1 = 2 ∧ x.2.2 ≤ 32))
    (SB : Shape B [] os) (hBa : B.aliases = []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A (PCb X fr b) g st)
    {S : SState} {σ : List (Nat × Sym)} {limF limS : List (Nat × Nat × Nat)}
    (hσ : ∀ j, KeptG j → σ.lookup j = none)
    (hσW : σ.lookup 24 = some (.load 2 0 8) ∧ σ.lookup 25 = some (.load 2 8 8) ∧
      σ.lookup 26 = some (.load 2 16 8))
    (hok : edgeOk2 σ A B 2 S (limF ++ limS) = true)
    (hcov : (D ++ (limF ++ limS)).all (covered σ [] A B) = true)
    (hlimF : ∀ x ∈ limF, x.1 = 0 ∧ 8 ≤ x.2.1 ∧ x.2.2 ≤ 2808 ∧ (x.2.1 - 8, x.2.2 - x.2.1) ∈ fr)
    {s'' : SegMem GPow}
    (hS : (limS = [] ∧ s'' = (slAt b X).2) ∨ (limS = limAb ∧ s'' = (slAt b X).2.abandon ∧
      ∀ i < 1, findWrite 1 (264 + i) S.mem = some (.lit 1, i)))
    {q : Prop} (hq : q)
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hbo : b.seg.own = X.d.s.seg.own := by rfl) :
    At2 k X.d.m0 8 (Out X.d) NoH B (fun g' m ↦ PF X fr s'' (fun _ ↦ q) g' m ∧ OWAt b X g')
      (gOf σ (A.envAt k g st.data)) st' := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, hcell, -, -⟩ := hA.p
  have hreg := cell_regions (k := k) SA hg (d := st.data)
  have hb1 : (A.envAt k g st.data).regions[1]? = some (X.d.sa, 272) := by rw [hreg]; rfl
  have hb2 : (A.envAt k g st.data).regions[2]? = some (g 22, 32) := by rw [hreg]; rfl
  have hbase : (A.envAt k g st.data).base 2 = g 22 := Env.base_eq hb2
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hr : rspOf st.data = X.d.R := SA.rsp_at hA hg
  have hg' : Gh X (gOf σ (A.envAt k g st.data)) := hg.over H.ex hσ
  -- The word's lanes, from the cell.
  have hcell' : CellAt (A.envAt k g st.data).mem0 (g 22) (slAt b X).1 := hcell
  have hOW : OWAt b X (gOf σ (A.envAt k g st.data)) := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [gOf, sv, hσW.1, Option.getD_some]
      have hc0 : WordAt (A.envAt k g st.data).mem0 (g 22 + BitVec.ofNat 64 0) 8
          (slAt b X).1.word.c0.lane.toNat := by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact hcell'.c0
      rw [load_word (o := 0) hbase hc0, lane_eval]
    · simp only [gOf, sv, hσW.2.1, Option.getD_some]
      rw [load_word (o := 8) hbase hcell'.c1, lane_eval]
    · simp only [gOf, sv, hσW.2.2, Option.getD_some]
      rw [load_word (o := 16) hbase hcell'.c2, lane_eval]
  -- What the walk wrote: the copy's frame ranges, the flag.
  have hW := hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim hok)
  have hF : ∀ p, InLim (A.envAt k g st.data) limF p →
      InRange (frameReg X.d.R).1 (frameReg X.d.R).2 p ∧ WP X fr p := by
    rintro p ⟨⟨r, lo, hi⟩, hx, b, sz, hb, h1, h2⟩
    obtain ⟨hx0, hlo, hhi, hfx⟩ := hlimF _ hx
    dsimp only at hx0 hlo hhi hfx h1 h2 hb
    subst hx0
    rw [hreg] at hb
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨hr', hf⟩ := lim0_in H.toHFrame hlo hhi h1 h2
    exact ⟨hf, .inr (.inr ⟨_, hfx, hr'⟩)⟩
  have hst : Stepped X fr (slAt b X).2 (fun _ ↦ True) st.data := ⟨σ2, h2, tb2, hs, trivial⟩
  have hstep : Stepped X fr s'' (fun _ ↦ q) st'.data := by
    rcases hS with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hab⟩
    · rw [List.append_nil] at hW
      exact stepped_withQ (stepped_frame H.toHFrame hst hr hk hW hF (sl_seg_own.trans hbo))
        fun _ _ ↦ hq
    · have hnwS : NoWrap X.d.sa segBytes := H.on.held.disj.1 _ List.mem_cons_self
      have hY : ∀ p, InLim (A.envAt k g st.data) (limF ++ limAb) p →
          (InRange (frameReg X.d.R).1 (frameReg X.d.R).2 p ∧ WP X fr p) ∨
            InRange (X.d.sa + 264#64) 1 p := by
        intro p hp
        rcases inLim_append.1 hp with h | h
        · exact .inl (hF p h)
        · exact .inr (inLim_range (r := 1) (lo := 264) (hi := 265) (sz := 272) hb1
            (H.on.held.disj.1 _ List.mem_cons_self) (by decide) h)
      have h1 : st'.data.dmem.get? (X.d.sa + 264#64) = some 1 := by
        have h := hm.bytesAt_write hb1 (o := 264) (n := 1) (by decide) hab 0 (by simp)
        rw [BitVec.add_zero] at h
        rw [h]
        simp only [List.getElem_map, List.getElem_range, Sym.eval]
        decide
      have hnotF : ∀ p, InRange (X.d.sa + 264#64) 1 p →
          ¬ InRange (frameReg X.d.R).1 (frameReg X.d.R).2 p := fun p hp hf ↦
        ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' H.frame.noWrap hnwS
          (H.frame.seg _ List.mem_cons_self) hf
          (inRange_of_off hnwS (o := 264) (k := 1) (by decide) hp)
      refine stepped_withQ (Q := fun _ ↦ True) (stepped_write H.toHFrame hst hr hk hW
        (fun p hp ↦ ?_) (fun σ3 h3 tb3 hs3 _ ↦ ⟨?_, trivial⟩) rfl (sl_seg_own.trans hbo))
        fun _ _ ↦ hq
      · rcases hY p hp with ⟨hf, hw⟩ | hf
        · exact ⟨.inr hf, fun _ ↦ hw⟩
        · exact ⟨.inl (inRange_of_off hnwS (o := 264) (k := 1) (by decide) hf),
            fun h ↦ absurd h (hnotF p hf)⟩
      · refine held_abandon hs3.held hk (fun p hf hn ↦ hW p fun hy ↦ ?_) h1
        rcases hY p hy with ⟨hfr, -⟩ | hab'
        · exact frame_not_foot H.toHFrame hs3 hfr hf
        · exact hn hab'
  refine at2_nextO (B := B) (H' := NoH) hA hm hpc hok SB.fresh
    (fun x hx ↦ by rw [hBa] at hx; cases hx) (SB.bd H hg')
    (cell_cov SA hAb (L := D ++ (limF ++ limS)) hcov hA fun a ha ↦ ?_)
    ⟨⟨hg', hm.df.trans hdf, hstep⟩, hOW⟩
  rcases inLim_append.1 ha with h | h
  · obtain ⟨x, hx, b, sz, hb, h1, h2⟩ := h
    rcases hAd x hx with hD | ⟨hx2, hx32⟩
    · exact .inl (inLim_append.2 (.inl ⟨x, hD, b, sz, hb, h1, h2⟩))
    · refine .inr ⟨(2, 0, 32), List.mem_singleton_self _, b, sz, ?_, by dsimp only; omega,
        by dsimp only; omega⟩
      rw [← hx2]; exact hb
  · exact .inl (inLim_append.2 (.inr h))

/-- **Kept**: a leaf from the slot's cell at `B`, the observe done (`so_keep`). -/
theorem keep_leaf (H : LPre X fr os) {A B : Cut2} (SA : Shape A [(22, 32)] os)
    (hAb : A.born = [2]) {D : List (Nat × Nat × Nat)}
    (hAd : ∀ x ∈ A.dirty, x ∈ D ∨ (x.1 = 2 ∧ x.2.2 ≤ 32))
    (SB : Shape B [] os) (hBa : B.aliases = []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A (PCb X fr b) g st) (hkeep : soAt b X = (slAt b X).2)
    {S : SState} {σ : List (Nat × Sym)} {limF : List (Nat × Nat × Nat)}
    (hσ : ∀ j, KeptG j → σ.lookup j = none)
    (hσW : σ.lookup 24 = some (.load 2 0 8) ∧ σ.lookup 25 = some (.load 2 8 8) ∧
      σ.lookup 26 = some (.load 2 16 8))
    (hok : edgeOk2 σ A B 2 S limF = true)
    (hcov : (D ++ limF).all (covered σ [] A B) = true)
    (hlimF : ∀ x ∈ limF, x.1 = 0 ∧ 8 ≤ x.2.1 ∧ x.2.2 ≤ 2808 ∧ (x.2.1 - 8, x.2.2 - x.2.1) ∈ fr)
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hbo : b.seg.own = X.d.s.seg.own := by rfl) :
    AtP k X B (ODAt b X fr) st' := by
  have h := cell_leaf (limS := []) H SA hAb hAd SB hBa hA hσ hσW (by rwa [List.append_nil])
    (by rwa [List.append_nil]) hlimF (.inl ⟨rfl, hkeep⟩) trivial hm hpc hbo
  exact ⟨_, h⟩

/-- **Given up**: a leaf from the slot's cell at `B` that sets `abandoned`, the observe done
(`so_abandon`). -/
theorem abandon_leaf (H : LPre X fr os) {A B : Cut2} (SA : Shape A [(22, 32)] os)
    (hAb : A.born = [2]) {D : List (Nat × Nat × Nat)}
    (hAd : ∀ x ∈ A.dirty, x ∈ D ∨ (x.1 = 2 ∧ x.2.2 ≤ 32))
    (SB : Shape B [] os) (hBa : B.aliases = []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A (PCb X fr b) g st)
    (hab : soAt b X = (slAt b X).2.abandon)
    {S : SState} {σ : List (Nat × Sym)} {limF : List (Nat × Nat × Nat)}
    (hσ : ∀ j, KeptG j → σ.lookup j = none)
    (hσW : σ.lookup 24 = some (.load 2 0 8) ∧ σ.lookup 25 = some (.load 2 8 8) ∧
      σ.lookup 26 = some (.load 2 16 8))
    (hok : edgeOk2 σ A B 2 S (limF ++ limAb) = true)
    (hcov : (D ++ (limF ++ limAb)).all (covered σ [] A B) = true)
    (hlimF : ∀ x ∈ limF, x.1 = 0 ∧ 8 ≤ x.2.1 ∧ x.2.2 ≤ 2808 ∧ (x.2.1 - 8, x.2.2 - x.2.1) ∈ fr)
    (hw : ∀ i < 1, findWrite 1 (264 + i) S.mem = some (.lit 1, i))
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hbo : b.seg.own = X.d.s.seg.own := by rfl) :
    AtP k X B (ODAt b X fr) st' :=
  ⟨_, cell_leaf H SA hAb hAd SB hBa hA hσ hσW hok hcov hlimF (.inr ⟨rfl, hab, hw⟩) trivial hm
    hpc hbo⟩

/-- **An event to push**: a leaf from the slot's cell at `B` (`evNext_of`). -/
theorem event_leaf (H : LPre X fr os) {A B : Cut2} (SA : Shape A [(22, 32)] os)
    (hAb : A.born = [2]) {D : List (Nat × Nat × Nat)}
    (hAd : ∀ x ∈ A.dirty, x ∈ D ∨ (x.1 = 2 ∧ x.2.2 ≤ 32))
    (SB : Shape B [] os) (hBa : B.aliases = []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A (PCb X fr b) g st) (hev : EvNextAt b X)
    {S : SState} {σ : List (Nat × Sym)} {limF : List (Nat × Nat × Nat)}
    (hσ : ∀ j, KeptG j → σ.lookup j = none)
    (hσW : σ.lookup 24 = some (.load 2 0 8) ∧ σ.lookup 25 = some (.load 2 8 8) ∧
      σ.lookup 26 = some (.load 2 16 8))
    (hok : edgeOk2 σ A B 2 S limF = true)
    (hcov : (D ++ limF).all (covered σ [] A B) = true)
    (hlimF : ∀ x ∈ limF, x.1 = 0 ∧ 8 ≤ x.2.1 ∧ x.2.2 ≤ 2808 ∧ (x.2.1 - 8, x.2.2 - x.2.1) ∈ fr)
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hbo : b.seg.own = X.d.s.seg.own := by rfl) :
    AtP k X B (OEAt b X fr) st' := by
  have h := cell_leaf (limS := []) H SA hAb hAd SB hBa hA hσ hσW (by rwa [List.append_nil])
    (by rwa [List.append_nil]) hlimF (.inl ⟨rfl, rfl⟩) hev hm hpc hbo
  exact ⟨_, h⟩

/-! ## The event -/

omit [Host] in
/-- `OG`'s facts at tables `h2`. -/
theorem og_facts {g : Nat → BitVec 64} {h2 : SegHdrs} (hev : EvNextAt b X)
    (h38 : g 38 = BitVec.ofNat 64 (slAt b X).2.seg.events.size)
    (hlt : (slAt b X).2.seg.events.size < h2.x.events.cap.toNat) :
    EvNextAt b X ∧ g 38 = BitVec.ofNat 64 (slAt b X).2.seg.events.size ∧
      (slAt b X).2.seg.events.size < h2.x.events.cap.toNat :=
  ⟨hev, h38, hlt⟩

/-- **Room for the event**, a leaf from `A` (an event to push) at `B`, the length (`.load 1 16 8`)
its new ghost 38. -/
theorem room_leaf (H : LPre X fr os) {A B : Cut2} (SA : Shape A [] os) (SB : Shape B [] os)
    (hBa : B.aliases = []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A (OEAt b X fr) g st)
    {S : SState} {a38 : Sym} (h38 : a38 = .load 1 16 8)
    (hok : edgeOk2 [(38, a38)] A B 2 S [] = true)
    (hcov : A.dirty.all (covered [(38, a38)] [] A B) = true)
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hroom : CmpOp.apply .eq .W64 ((Sym.load 1 16 8).eval (A.envAt k g st.data))
      ((Sym.load 1 0 8).eval (A.envAt k g st.data)) = false)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hbo : b.seg.own = X.d.s.seg.own := by rfl) :
    AtP k X B (OGAt b X fr) st' := by
  obtain ⟨⟨hg, hdf, σ2, h2, tb2, hs, hev⟩, hw⟩ := hA.p
  have hb1 : (A.envAt k g st.data).base 1 = X.d.sa :=
    Env.base_eq (by rw [regions_eq (B := A) (rest := []) SA.rs hg]; rfl)
  obtain ⟨ecap, -, elen, hle⟩ := ev_words hs.held hb1 rfl
  have hlt : (slAt b X).2.seg.events.size < h2.x.events.cap.toNat := by
    rw [elen, ecap, eq64_eval, decide_eq_false_iff_not] at hroom
    exact Nat.lt_of_le_of_ne hle fun he ↦ hroom (by rw [he])
  have hg' : Gh X (gOf [(38, a38)] (A.envAt k g st.data)) :=
    hg.over H.ex (lookup_none (ks := [38]) rfl (by decide))
  have h38' : gOf [(38, a38)] (A.envAt k g st.data) 38 =
      BitVec.ofNat 64 (slAt b X).2.seg.events.size := by
    show a38.eval _ = _
    rw [h38, elen]
  have hstep := stepped_keep H.toHFrame (Q := fun h ↦ h = h2) (Q' := fun h ↦
      EvNextAt b X ∧ gOf [(38, a38)] (A.envAt k g st.data) 38 =
        BitVec.ofNat 64 (slAt b X).2.seg.events.size ∧
      (slAt b X).2.seg.events.size < h.x.events.cap.toNat) ⟨σ2, h2, tb2, hs, rfl⟩
    (SA.rsp_at hA hg) (hm.kept_ro hA.wf)
    (same_of_nil hA.wf hm (FrameAddress.edgeOk2_lim hok)) (sl_seg_own.trans hbo)
    fun _ e ↦ by subst e; exact og_facts hev h38' hlt
  exact ⟨_, hA.next (B := B) (P' := OGAt b X fr) (H' := NoH) hm hpc hok SB.fresh
    (fun q hq ↦ by rw [hBa] at hq; cases hq) (SB.bd H hg')
    (fun a ha ↦ .inl (covered_all (σ := [(38, a38)]) (ex := []) (fun _ _ ↦ rfl) hcov
      (by rw [List.append_nil] at ha; exact ha.elim id False.elim)))
    ⟨⟨hg', hm.df.trans hdf, hstep⟩, hw.over ⟨rfl, rfl, rfl⟩ rfl⟩⟩

/-- **The events' `Vec` full: `grow_one<Event>`**, a leaf from `A` (an event to push) at the call
(RDI the events' `Vec`), the length its new ghost 38; at `B` after the call, or a stop entry. -/
theorem grow_leaf {E : RunCfg} (hF : E.Full) (hI : HIn E X.d) (hG : GrowOneE E
      ProverAsm.Statement.RawVec.eventGrowOneSym 32 8 X.d.rt X.d.S) (H : LPre X fr os)
    {A B : Cut2} (SA : Shape A [] os) (hAb : A.born = []) (SB : Shape B [] os)
    (hBa : B.aliases = []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A (OEAt b X fr) g st)
    {S : SState} {a38 : Sym} (h38 : a38 = .load 1 16 8)
    (hok : callOk2 [(38, a38)] [] [] A B 2 S limCall climSeg [] = true)
    (hlim : writesWithin S limCall = true)
    (hcov : (A.dirty ++ limCall ++ climSeg).all (covered [(38, a38)] [] A B) = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hrdi : S.reg .rdi = some (.ptr 1 0))
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hfull : CmpOp.apply .eq .W64 ((Sym.load 1 16 8).eval (A.envAt k g st.data)) ((Sym.load 1 0 8).eval (A.envAt k g st.data)) = true)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1
      (.call ProverAsm.Statement.RawVec.eventGrowOneSym B.i))
    (hbo : b.seg.own = X.d.s.seg.own := by rfl) (hbe : b.seg.events.size = X.d.s.seg.events.size ∨ Room E b 1 1 := by exact .inl rfl) :
    Eventually E.tr (fun st' ↦ AtP k X B (OGAt b X fr) st' ∨ E.Stp st') st1 := by
  obtain ⟨⟨hg, hdf, hst⟩, hw⟩ := hA.p
  obtain ⟨σ0, h0, tb0, hs0, hev⟩ := hst
  have hreg := regions_eq (k := k) (B := A) (rest := []) SA.rs hg (d := st.data)
  have hb1 : (A.envAt k g st.data).base 1 = X.d.sa := Env.base_eq (by rw [hreg]; rfl)
  have hrdi1 : reg st1.data .rdi = X.d.sa + BitVec.ofNat 64 SegVec.events.off := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show (A.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
    rw [hb1]
    rfl
  have hfit := hbe.elim
    (fun hbe ↦ hI.room.eventsFit (n := 0) (s' := (slAt b X).2)
      ((congrArg Array.size (ProverAsm.Model.Segments.SegMem.slot_events b X.t)).trans hbe) (PutKit.ev_full hs0.held hb1 rfl hfull))
    fun hr ↦ hr.eventsFit (n := 0) (s' := (slAt b X).2) (congrArg Array.size (ProverAsm.Model.Segments.SegMem.slot_events b X.t))
      (PutKit.ev_full hs0.held hb1 rfl hfull)
  have hS := growVec_seg .events hG
  have hg' : Gh X (gC [(38, a38)] [] [] (A.envAt k g st.data) st1.data) :=
    hg.overC H.ex (lookup_none (ks := [38]) rfl (by decide)) (fun q hq ↦ by cases hq)
  have hnwS : NoWrap X.d.sa segBytes := H.on.held.disj.1 _ List.mem_cons_self
  refine (seg_call hF hI (B := B) (rest := []) H.toHFrame H.frIn (by rw [SA.rs, List.append_nil]) hAb
    SB.rs hBa H.osOk SB.bounds hA hg hdf
    (Q := fun h ↦ h = h0 ∧ _) ⟨σ0, h0, tb0, hs0, rfl, hev⟩ (SA.rsp_at hA hg)
    (sl_seg_own.trans hbo) hm hpc rfl hok hlim hcov hrsp
    (Pc := fun σ2 h2 tb2 m ↦ (SegCallPre X.d.rt X.d.S σ2 X.d.sa h2 (slAt b X).2 X.d.pg X.d.pgt
      X.d.ga X.d.n X.d.gh tb2 m ∧ reg m .rdi = X.d.sa + BitVec.ofNat 64 SegVec.events.off) ∧ GrowIn E σ2 X.d.S SegVec.events.size (SegVec.events.hdr h2.x) m)
    (Qc := fun σ2 h2 tb2 m m' ↦ SegCallPost X.d.rt X.d.S σ2 X.d.sa h2 (slAt b X).2 X.d.pg X.d.pgt
      X.d.ga X.d.n X.d.gh tb2 (slAt b X).2 (fun _ ↦ False)
      (fun h' _ ↦ GrownVec .events h2 (slAt b X).2.seg h') m m')
    (P' := OGAt b X fr)
    (fun σ2 h2 tb2 m hm' ↦
      hS σ2 X.d.sa h2 (slAt b X).2 X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2 m hm')
    (fun σ2 h2 tb2 hq _ hpre hr ↦ ⟨⟨hpre, hrdi1⟩, hI.growIn hnwS hr .events hrdi1 hpre.toSegOn hs0.g (hq.1 ▸ hfit)⟩) ?_).monoR fun _ h ↦ h.imp (fun h ↦ ⟨_, h⟩) id
  rintro σ2 h2 tb2 d2 ⟨rfl, -⟩ hq
  refine ⟨(slAt b X).2, _, hq, fun σ3 h3 tb3 hs3 hret hdf2 ↦ ⟨hg', SB.fresh, ⟨hg', hdf2,
    σ3, h3, tb3, hs3, ?_⟩, hw.overC ⟨rfl, rfl, rfl⟩ rfl⟩⟩
  obtain ⟨y, rfl, -, hlty⟩ := hret
  obtain ⟨-, -, elen, -⟩ := ev_words hs0.held hb1 rfl
  refine og_facts (g := gC [(38, a38)] [] [] (A.envAt k g st.data) d2)
    (h2 := SegVec.events.setHdr h2 y) hev ?_ hlty
  show a38.eval _ = _
  rw [h38, elen]

/-- **Back from `grow_one`**: a leaf from `A` at `B`, nothing written. -/
theorem gret_leaf (H : LPre X fr os) {A B : Cut2} (SA : Shape A [] os) (SB : Shape B [] os)
    (hBa : B.aliases = []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A (OGAt b X fr) g st) {S : SState}
    (hok : edgeOk2 [] A B 2 S [] = true) (hcov : A.dirty.all (covered [] [] A B) = true)
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hbo : b.seg.own = X.d.s.seg.own := by rfl) :
    AtP k X B (OGAt b X fr) st' := by
  obtain ⟨⟨hg, hdf, hst⟩, hw⟩ := hA.p
  have hg' : Gh X (gOf [] (A.envAt k g st.data)) :=
    hg.over H.ex (lookup_none (ks := []) rfl (by decide))
  exact ⟨_, hA.next (B := B) (P' := OGAt b X fr) (H' := NoH) hm hpc hok SB.fresh
    (fun q hq ↦ by rw [hBa] at hq; cases hq) (SB.bd H hg')
    (fun a ha ↦ .inl (covered_all (σ := []) (ex := []) (fun _ _ ↦ rfl) hcov
      (by rw [List.append_nil] at ha; exact ha.elim id False.elim)))
    ⟨⟨hg', hm.df.trans hdf, stepped_keep H.toHFrame hst (SA.rsp_at hA hg) (hm.kept_ro hA.wf)
      (same_of_nil hA.wf hm (FrameAddress.edgeOk2_lim hok)) (sl_seg_own.trans hbo) fun _ h ↦ h⟩,
      hw.over ⟨rfl, rfl, rfl⟩ rfl⟩⟩

/-- **The event's place**: a leaf from `A` (the events' `Vec` with room) at `B` (region 2 the new
event's 32 bytes in the events' block, ghost 23, born), the events' pointer (`.load 1 8 8`) its
new ghost 39. -/
theorem evSlot_leaf (H : LPre X fr os) {A B : Cut2} (SA : Shape A [] os)
    (SB : Shape B [(23, 32)] os)
    (hBa : B.aliases = [(mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5)), 2, 0)])
    (hBb : B.born = [2]) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A (OGAt b X fr) g st) {S : SState} {a39 aof : Sym}
    (ha39 : a39 = .load 1 8 8) (haof : aof = .bin .shl .W64 (.var 38) (.lit 5))
    (hok : edgeOk2 [(23, mkAdd64 a39 aof), (39, a39)] A B 2 S [] = true)
    (hcov : A.dirty.all (covered [(23, mkAdd64 a39 aof), (39, a39)] [] A B) = true)
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hbo : b.seg.own = X.d.s.seg.own := by rfl) :
    AtP k X B (OVAt b X fr) st' := by
  obtain ⟨⟨hg, hdf, σ2, h2, tb2, hs, hev, h38, hlt⟩, hw⟩ := hA.p
  have hb1 : (A.envAt k g st.data).base 1 = X.d.sa :=
    Env.base_eq (by rw [regions_eq (B := A) (rest := []) SA.rs hg]; rfl)
  obtain ⟨-, eptr, -, -⟩ := ev_words hs.held hb1 rfl
  have hblk := Arith.Put.events_block hlt
  have hnwB : NoWrap h2.x.events.ptr (32 * h2.x.events.cap.toNat) :=
    hs.held.disj.1 _ (mem_segRegions hblk)
  have hoff : 32 * (slAt b X).2.seg.events.size + 32 ≤ 32 * h2.x.events.cap.toNat := by omega
  have hsz : 32 * (slAt b X).2.seg.events.size < 2 ^ 64 := by
    unfold NoWrap at hnwB; omega
  have hshl : BinOp.apply .shl .W64 (g 38) (BitVec.ofNat 64 5) =
      BitVec.ofNat 64 (32 * (slAt b X).2.seg.events.size) := by
    rw [h38]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_shiftLeft,
      shiftCount, shiftMask]
    rw [show (BitVec.setWidth 8 (BitVec.ofNat 64 5)).toNat &&& 63 = 5 from rfl,
      toNat_ofNat_lt (by omega), toNat_ofNat_lt hsz, Nat.shiftLeft_eq]
    omega
  have h39 : gOf [(23, mkAdd64 a39 aof), (39, a39)] (A.envAt k g st.data) 39 =
      h2.x.events.ptr := by
    show a39.eval _ = _
    rw [ha39, eptr]
  have h23 : gOf [(23, mkAdd64 a39 aof), (39, a39)] (A.envAt k g st.data) 23 =
      h2.x.events.ptr + BitVec.ofNat 64 (32 * (slAt b X).2.seg.events.size) := by
    show (mkAdd64 a39 aof).eval _ = _
    rw [eval_mkAdd64, ha39, haof, eptr]
    show _ + BinOp.apply .shl .W64 (g 38) (BitVec.ofNat 64 5) = _
    rw [hshl]
  have hg' : Gh X (gOf [(23, mkAdd64 a39 aof), (39, a39)] (A.envAt k g st.data)) :=
    hg.over H.ex (lookup_none (ks := [23, 39]) rfl (by decide))
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hF := (FrameOk.of_step H.on H.frame H.lookupsOff hs).1
  have hfr : Fresh2 X.d.m0 st'.data (Out X.d) B
      (gOf [(23, mkAdd64 a39 aof), (39, a39)] (A.envAt k g st.data)) 2 := by
    refine fresh3 (B := B) (j := 23) (n := 32) SB.rs hg' ?_ ?_ ?_ ?_
      (fun h ↦ absurd (by rw [hBb]; exact List.mem_singleton_self 2) h) ?_
    all_goals rw [h23]
    · exact fun i hi ↦ hk _ (mapped_sub (hs.held.live _ hblk).2.1 hoff i hi)
    · exact noWrap_sub hnwB hoff (by decide)
    · exact apart_sub hnwB hoff (by decide) (apart_symm (hF.seg _ (mem_segRegions hblk)))
    · exact apart_sub hnwB hoff (by decide)
        (apart_symm ((List.pairwise_cons.1 hs.held.disj.2).1
          (h2.x.events.ptr, 32 * h2.x.events.cap.toNat) (by simp [hblk])))
    · intro _ i hi
      exact (blocks_out hs ⟨_, hblk, inRange_sub hnwB hoff (inRange_add hi)⟩).imp_right
        Option.isNone_iff_eq_none.mp
  have hstep := stepped_keep H.toHFrame (Q := fun h ↦ h = h2) (Q' := fun h ↦
      EvNextAt b X ∧ gOf [(23, mkAdd64 a39 aof), (39, a39)] (A.envAt k g st.data) 38 =
        BitVec.ofNat 64 (slAt b X).2.seg.events.size ∧
      (slAt b X).2.seg.events.size < h.x.events.cap.toNat ∧
      gOf [(23, mkAdd64 a39 aof), (39, a39)] (A.envAt k g st.data) 39 = h.x.events.ptr ∧
      gOf [(23, mkAdd64 a39 aof), (39, a39)] (A.envAt k g st.data) 23 =
        h.x.events.ptr + BitVec.ofNat 64 (32 * (slAt b X).2.seg.events.size))
    ⟨σ2, h2, tb2, hs, rfl⟩ (SA.rsp_at hA hg) hk
    (same_of_nil hA.wf hm (FrameAddress.edgeOk2_lim hok)) (sl_seg_own.trans hbo)
    fun _ e ↦ by subst e; exact ⟨hev, h38, hlt, h39, h23⟩
  refine ⟨_, hA.next (B := B) (P' := OVAt b X fr) (H' := NoH) hm hpc hok hfr ?_ (SB.bd H hg')
    (fun a ha ↦ .inl (covered_all (σ := [(23, mkAdd64 a39 aof), (39, a39)]) (ex := [])
      (fun _ _ ↦ rfl) hcov (by rw [List.append_nil] at ha; exact ha.elim id False.elim)))
    ⟨⟨hg', hm.df.trans hdf, hstep⟩, hw.over ⟨rfl, rfl, rfl⟩ rfl⟩⟩
  intro q hq'
  rw [hBa, List.mem_singleton] at hq'
  subst hq'
  show (mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5))).eval _ = _ + BitVec.ofInt 64 0
  rw [base2 (k := k) (B := B) (j := 23) (n := 32) SB.rs, show BitVec.ofInt 64 0 = 0#64 from rfl,
    BitVec.add_zero, eval_mkAdd64]
  show gOf [(23, mkAdd64 a39 aof), (39, a39)] (A.envAt k g st.data) 39 +
    BinOp.apply .shl .W64 (gOf [(23, mkAdd64 a39 aof), (39, a39)] (A.envAt k g st.data) 38)
      (BitVec.ofNat 64 5) = _
  rw [h39, h23,
    show gOf [(23, mkAdd64 a39 aof), (39, a39)] (A.envAt k g st.data) 38 = g 38 from rfl, hshl]

/-- **`Unwritten(t)` pushed: the observe done**, a leaf from `A` (the new event's slot, born) at
`B`: the walk writes the event's tag `2` and the cell `t`, and the length plus one. -/
theorem push_leaf (H : LPre X fr os) {A B : Cut2} (SA : Shape A [(23, 32)] os)
    (hAb : A.born = [2]) (SB : Shape B [] os) (hBa : B.aliases = []) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k X.d.m0 8 (Out X.d) NoH A (OVAt b X fr) g st) {S : SState}
    (hok : edgeOk2 [] A B 2 S [(1, 16, 24), (2, 0, 32)] = true)
    (hcov : (A.dirty ++ [(1, 16, 24)]).all (covered [] [] A B) = true)
    (p0 : ∀ i < 8, findWrite 1 (16 + i) S.mem = some (.bin .add .W64 (.var 38) (.lit 1), i))
    (p1 : ∀ i < 4, findWrite 2 (0 + i) S.mem = some (.lit 2, i))
    (p2 : ∀ i < 4, findWrite 2 (4 + i) S.mem = some (.un .trunc .W32 (.var 33), i))
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hbo : b.seg.own = X.d.s.seg.own := by rfl) :
    AtP k X B (ODAt b X fr) st' := by
  obtain ⟨⟨hg, hdf, σ2, h2, tb2, hs, hev, h38, hlt, h39, h23⟩, hw⟩ := hA.p
  have hc : X.t < 2 ^ 28 := H.tlt
  have hreg := regions_eq (k := k) (B := A) (rest := [(23, 32)]) SA.rs hg (d := st.data)
  have hb1 : (A.envAt k g st.data).regions[1]? = some (X.d.sa, 272) := by rw [hreg]; rfl
  have hb2 : (A.envAt k g st.data).regions[2]? = some (g 23, 32) := by rw [hreg]; rfl
  have hblk := Arith.Put.events_block hlt
  have hnwB : NoWrap h2.x.events.ptr (32 * h2.x.events.cap.toNat) :=
    hs.held.disj.1 _ (mem_segRegions hblk)
  have hsz : 32 * (slAt b X).2.seg.events.size + 32 ≤ 32 * h2.x.events.cap.toNat := by omega
  have hnwS : NoWrap X.d.sa segBytes := H.on.held.disj.1 _ List.mem_cons_self
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hnw23 : NoWrap (g 23) 32 := hA.wf.noWrap 2 (g 23) 32 hb2
  have hwY : SameOutside st.data.dmem st'.data.dmem (fun p ↦ InRange (X.d.sa + 16#64) 8 p ∨
      InRange (h2.x.events.ptr + BitVec.ofNat 64 (32 * (slAt b X).2.seg.events.size)) 32 p) :=
    fun p hp ↦ hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim hok) p fun h ↦ hp (by
      obtain ⟨q, hq, b, sz, hb, h1, h2'⟩ := h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact .inl (inLim_range hb1 hnwS (by decide)
          ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2'⟩)
      · refine .inr ?_
        rw [← h23]
        have := inLim_range (r := 2) (lo := 0) (hi := 32) hb2 hnw23 le_rfl
          ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2'⟩
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this)
  have hlen : WordAt st'.data.dmem (X.d.sa + 16#64) 8 ((slAt b X).2.seg.events.size + 1) := by
    refine wordAt_of_write hm hb1 (o := 16) (n := 8) (by decide) p0 ?_
    show (BinOp.apply .add .W64 (g 38) (BitVec.ofNat 64 1)).toNat % 2 ^ 64 = _
    have hl : (slAt b X).2.seg.events.size + 1 < 2 ^ 64 := by unfold NoWrap at hnwB; omega
    rw [h38, Nat.mod_eq_of_lt (BitVec.isLt _)]
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_add]
    rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by decide), Nat.mod_eq_of_lt hl]
  have he : EventAt st'.data.dmem
      (h2.x.events.ptr + BitVec.ofNat 64 (32 * (slAt b X).2.seg.events.size)) (.unwritten X.t) := by
    rw [← h23]
    refine ⟨?_, ?_⟩
    · have := wordAt_of_write hm hb2 (o := 0) (n := 4) (by decide) p1 (x := 2) rfl
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    · refine wordAt_of_write hm hb2 (o := 4) (n := 4) (by decide) p2 ?_
      show (UnOp.apply .trunc .W32 (g 33)).toNat % 2 ^ 32 = X.t
      rw [hg.t]
      simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth]
      rw [toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hY : ∀ p, (InRange (X.d.sa + 16#64) 8 p ∨
      InRange (h2.x.events.ptr + BitVec.ofNat 64 (32 * (slAt b X).2.seg.events.size)) 32 p) →
      ∃ r ∈ segRegions X.d.sa X.d.ga X.d.pgt X.d.n X.d.pg h2 X.d.gh (slAt b X).2.mem.g,
        InRange r.1 r.2 p ∧ (InRange X.d.sa segBytes p ∨ InRegions h2.blocks p) := by
    rintro p (hp | hp)
    · have := inRange_of_off hnwS (o := 16) (k := 8) (by decide) hp
      exact ⟨_, List.mem_cons_self, this, .inl this⟩
    · have := inRange_sub hnwB hsz hp
      exact ⟨_, mem_segRegions hblk, this, .inr ⟨_, hblk, this⟩⟩
  have hstep : Stepped X fr (soAt b X) (fun _ ↦ True) st'.data := by
    rw [hev]
    refine stepped_write' H.toHFrame (Q := fun h ↦ h = h2) ⟨σ2, h2, tb2, hs, rfl⟩
      (SA.rsp_at hA hg) hk hwY ?_ rfl (sl_seg_own.trans hbo)
      (fun p hp ↦ by
        obtain ⟨r, hr, hin, -⟩ := hY p hp; exact hs.held.isSome_of_regions ⟨r, hr, hin⟩)
    intro σ3 h3 tb3 hs3' e
    subst e
    refine ⟨fun p hp ↦ .inl ?_, fun p hp ↦ ?_, fun l hl i hi hp ↦ ?_, h3, rfl, fun _ h ↦ h,
      hs3'.held.event hk hlt (fun p _ h1 h2' ↦ hwY p fun h ↦ h.elim h1 h2') hlen he, trivial⟩
    · obtain ⟨-, -, -, h⟩ := hY p hp
      exact h.elim (fun h ↦ .inl h) fun h ↦ .inr (.inl h)
    · obtain ⟨r, hr, hin, -⟩ := hY p hp
      exact hs3'.held.notOwned p ⟨r, hr, hin⟩
    · obtain ⟨r, hr, hin, -⟩ := hY _ hp
      exact hs3'.held.got r hr l hl i hi hin
  have hg' : Gh X (gOf [] (A.envAt k g st.data)) :=
    hg.over H.ex (lookup_none (ks := []) rfl (by decide))
  refine ⟨_, at2_nextO (B := B) (P' := ODAt b X fr) (H' := NoH) hA hm hpc hok SB.fresh
    (fun q hq ↦ by rw [hBa] at hq; cases hq) (SB.bd H hg') ?_
    ⟨⟨hg', hm.df.trans hdf, hstep⟩, hw.over ⟨rfl, rfl, rfl⟩ rfl⟩⟩
  rintro a (ha | ha)
  · obtain ⟨q, hq, b, sz, hb, h1, h2'⟩ := ha
    have hq' : q ∈ A.dirty ++ [(1, 16, 24)] ∨ q = (2, 0, 32) := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      tauto
    rcases hq' with hq' | rfl
    · exact .inl (covered_all (σ := []) (ex := []) (fun _ _ ↦ rfl) hcov
        ⟨q, hq', b, sz, hb, h1, h2'⟩)
    · rw [hb2, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inr (.inr (born_out hA (r := 2) (by rw [hAb]; exact List.mem_singleton_self 2) hb2
        (by omega) h2'))
  · exact ha.elim

end

end ProverX64V3Clmul.Execute.SegWalk.GetKit
