module

public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Leaves

/-!
# An inlined `Machine::put` of `walk::<Segment>` (x86-64): edges between a piece's cuts

- `frame_leaf`: a leaf that writes only frame ranges of the piece's `fr`, the machine unchanged;
- `hint_leaf`, `hintF_leaf`: the hint read again (with the machine carried across, `frame_leaf`).

A bit or limb handler drops the hint's region on its way through an inlined `observe` or `put`
(their cuts are over the frame and the segment), then reads the hint again. `hint_leaf` re-opens
it: a leaf from a cut over the frame and the segment at a cut whose region 2 is the first `n`
bytes of the hint (its ghost `j`, kept, the hint's address), read-only, its alias the ghost. The
region is new at the edge (`Fresh2`, from the handler's `HintOk`), so the cut states none of its
words: the code's reads of the hint are the walk's loads of region 2, which the hint's memory, the
entry's, evaluates.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.PutKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH out_hint apart_shrink)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {k : Nat} {X : PCtx} {fr : List (Nat × Nat)} {os : List Nat}

/-- **A leaf that writes frame ranges**: from `A` (the frame, the segment, then `restA`; RSP `R`;
the machine stepped to `s'`) at `B`, the walk writing only the frame ranges `lim` of the piece's
`fr`; the machine stepped to `s'` there, its new ghosts `σ` keeping the kit's. -/
theorem frame_leaf (H : LPre X fr os) {A B : Cut2} {restA : List (Nat × Nat)}
    (hArs : A.rs = rs ++ restA) (hArsp : A.S.reg .rsp = some (.ptr 0 8))
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A P g st) {s' : SegMem GPow} {Q : SegHdrs → Prop}
    (hPF : P g st.data → PF X fr s' Q g st.data) (hso : s'.seg.own = X.d.s.seg.own)
    {S : SState} {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} {p : Nat}
    (hok : edgeOk2 σ A B p S lim = true)
    (hcov : (A.dirty ++ lim).all (covered σ [] A B) = true)
    (hlimF : ∀ q ∈ lim, q.1 = 0 ∧ 8 ≤ q.2.1 ∧ q.2.2 ≤ 2808 ∧ (q.2.1 - 8, q.2.2 - q.2.1) ∈ fr)
    (hg' : Gh X (gOf σ (A.envAt k g st.data)))
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i))
    (hfr : Fresh2 X.d.m0 st'.data (Out X.d) B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hP : PF X fr s' Q (gOf σ (A.envAt k g st.data)) st'.data →
      P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k X.d.m0 8 (Out X.d) NoH B P' (gOf σ (A.envAt k g st.data)) st' := by
  obtain ⟨hg, hdf, hst⟩ := hPF hA.p
  have hreg := regions_eq (k := k) (B := A) (rest := restA) hArs hg (d := st.data)
  have hW := hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim hok)
  have hY : ∀ q, InLim (A.envAt k g st.data) lim q →
      InRange (frameReg X.d.R).1 (frameReg X.d.R).2 q ∧ WP X fr q := by
    rintro q ⟨⟨r, lo, hi⟩, hq, b, sz, hb, h1, h2⟩
    obtain ⟨hq0, hlo, hhi, hfq⟩ := hlimF _ hq
    dsimp only at hq0 hlo hhi hfq h1 h2 hb
    subst hq0
    rw [hreg] at hb
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨hr, hf⟩ := lim0_in H.toHFrame hlo hhi h1 h2
    exact ⟨hf, .inr (.inr ⟨_, hfq, hr⟩)⟩
  have hstep : Stepped X fr s' Q st'.data :=
    stepped_frame H.toHFrame hst (cut_rsp hArs hArsp hA hg) (hm.kept_ro hA.wf) hW hY hso
  exact hA.next (B := B) (P' := P') (H' := NoH) hm hpc hok hfr hal hbd
    (fun a ha ↦ .inl (covered_all (σ := σ) (ex := []) (fun _ _ ↦ rfl) hcov
      (ha.elim id False.elim))) (hP ⟨hg', hm.df.trans hdf, hstep⟩)

/-- **The hint re-opened**: a leaf from `A` (over the frame and the segment) at `B` (then the
hint's first `n` bytes, ghost `j`, read-only, aliased by the ghost, none born); the leaf's new
ghosts `σ` keep the kept ones, `j` the hint's address; at `B` the facts `P'`. -/
theorem hint_leaf (H : LPre X fr os) (Hh : HandlerPre X.d) {A B : Cut2}
    {j n : Nat} (SB : Shape B [(j, n)] os) (hn : n ≤ hintBytes)
    (hBa : B.aliases = [(.var j, 2, 0)]) (hBb : B.born = [])
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A P g st) (hg : Gh X g)
    {S : SState} {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hσ : ∀ i, KeptG i → σ.lookup i = none)
    (hj : gOf σ (A.envAt k g st.data) j = X.d.q)
    (hok : edgeOk2 σ A B 2 S lim = true)
    (hcov : (A.dirty ++ lim).all (covered σ [] A B) = true)
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k X.d.m0 8 (Out X.d) NoH B P' (gOf σ (A.envAt k g st.data)) st' := by
  have hg' : Gh X (gOf σ (A.envAt k g st.data)) := hg.over H.ex hσ
  have hk0 : Kept X.d.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hnwQ := Hh.hint.noWrap
  have hfr : Fresh2 X.d.m0 st'.data (Out X.d) B (gOf σ (A.envAt k g st.data)) 2 := by
    refine fresh3 (B := B) (j := j) (n := n) SB.rs hg' ?_ ?_ ?_ ?_ ?_
      (fun h ↦ by rw [hBb] at h; cases h)
    all_goals rw [hj]
    · exact fun i hi ↦ hk0 _ (Hh.hint.mapped i (by omega))
    · unfold NoWrap at hnwQ ⊢; omega
    · exact apart_shrink Hh.hint.frame hn
    · exact apart_shrink (Hh.hint.seg (X.d.sa, segBytes) List.mem_cons_self) hn
    · exact fun _ i hi ↦ out_hint Hh i (by omega)
  refine hA.next (B := B) (P' := P') (H' := NoH) hm hpc hok hfr ?_ (SB.bd H hg')
    (fun a ha ↦ .inl (covered_all (σ := σ) (ex := []) (fun _ _ ↦ rfl) hcov
      (ha.elim id False.elim))) hP
  intro q hq
  rw [hBa, List.mem_singleton] at hq
  subst hq
  show gOf σ (A.envAt k g st.data) j = _ + BitVec.ofInt 64 0
  rw [base2 (k := k) (B := B) (j := j) (n := n) SB.rs, show BitVec.ofInt 64 0 = 0#64 from rfl,
    BitVec.add_zero]


/-- **The hint re-opened, the machine carried**: a leaf from `A` (the frame, the segment, then
`restA`; the machine stepped to `s'`) at `B` (then the hint's first `n` bytes, ghost `j`,
read-only, aliased by the ghost, none born) writing only frame ranges `lim` of the piece's `fr`;
its new ghosts `σ` keep the kept ones, `j` the hint's address; at `B` the facts `P'` from the
machine stepped to `s'` there (`frame_leaf`). -/
theorem hintF_leaf (H : LPre X fr os) (Hh : HandlerPre X.d) {A B : Cut2}
    {restA : List (Nat × Nat)} (hArs : A.rs = rs ++ restA) (hArsp : A.S.reg .rsp = some (.ptr 0 8))
    {j n : Nat} (SB : Shape B [(j, n)] os) (hn : n ≤ hintBytes)
    (hBa : B.aliases = [(.var j, 2, 0)]) (hBb : B.born = [])
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A P g st) {s' : SegMem GPow} {Q : SegHdrs → Prop}
    (hPF : P g st.data → PF X fr s' Q g st.data) (hso : s'.seg.own = X.d.s.seg.own)
    {S : SState} {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hσ : ∀ i, KeptG i → σ.lookup i = none)
    (hj : gOf σ (A.envAt k g st.data) j = X.d.q)
    (hok : edgeOk2 σ A B 2 S lim = true)
    (hcov : (A.dirty ++ lim).all (covered σ [] A B) = true)
    (hlimF : ∀ q ∈ lim, q.1 = 0 ∧ 8 ≤ q.2.1 ∧ q.2.2 ≤ 2808 ∧ (q.2.1 - 8, q.2.2 - q.2.1) ∈ fr)
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i))
    (hP : PF X fr s' Q (gOf σ (A.envAt k g st.data)) st'.data →
      P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k X.d.m0 8 (Out X.d) NoH B P' (gOf σ (A.envAt k g st.data)) st' := by
  have hg : Gh X g := (hPF hA.p).1
  have hg' : Gh X (gOf σ (A.envAt k g st.data)) := hg.over H.ex hσ
  have hk0 : Kept X.d.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hnwQ := Hh.hint.noWrap
  have hfr : Fresh2 X.d.m0 st'.data (Out X.d) B (gOf σ (A.envAt k g st.data)) 2 := by
    refine fresh3 (B := B) (j := j) (n := n) SB.rs hg' ?_ ?_ ?_ ?_ ?_
      (fun h ↦ by rw [hBb] at h; cases h)
    all_goals rw [hj]
    · exact fun i hi ↦ hk0 _ (Hh.hint.mapped i (by omega))
    · unfold NoWrap at hnwQ ⊢; omega
    · exact apart_shrink Hh.hint.frame hn
    · exact apart_shrink (Hh.hint.seg (X.d.sa, segBytes) List.mem_cons_self) hn
    · exact fun _ i hi ↦ out_hint Hh i (by omega)
  refine frame_leaf H hArs hArsp hA hPF hso hok hcov hlimF hg' hm hpc hfr ?_ (SB.bd H hg') hP
  intro q hq
  rw [hBa, List.mem_singleton] at hq
  subst hq
  show gOf σ (A.envAt k g st.data) j = _ + BitVec.ofInt 64 0
  rw [base2 (k := k) (B := B) (j := j) (n := n) SB.rs, show BitVec.ofInt 64 0 = 0#64 from rfl,
    BitVec.add_zero]

end

end ProverX64V3Clmul.Execute.SegWalk.PutKit
