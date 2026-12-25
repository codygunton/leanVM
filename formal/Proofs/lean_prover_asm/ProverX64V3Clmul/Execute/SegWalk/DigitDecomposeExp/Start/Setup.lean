module

public import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Obs.Tail
public import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Start.Walks
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Move
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Loop
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Bits
import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Observe

/-!
# `walk::<Segment>`'s `DigitDecomposeExp` handler (x86-64), the start: the second observe's piece

The start cell's observe runs as a `PutKit` piece over the handler's context `c` (`X2`): its cell
`t = fp + start_cell`, the machine it observes the value's observe's (`GetKit.slAt`'s `b`), its own
ghosts `Obs`'s (`ObsKit.obsEx`) and the value's logarithm `n`'s lanes (`70`, `71`, `nEx`), which
the frame keeps at `24(%rsp)` and `144(%rsp)`.

- `nEx`, `X2`: the piece; `X2_exOk`, `lpre2`: its facts;
- `gh_obs`: its ghosts as `Obs`'s piece's (`ObsKit.X`) at the same cell;
- `stepped_retarget`: a step across pieces of the same context (`Stepped` reads only the
  context); `frame_leafX`, `hintF_leafX`: `PutKit.frame_leaf`, `hintF_leaf` from a cut of one
  piece to a cut of another of the same context;
- `own_eq`: a machine with `c.s`'s own ranges owns `c.s`'s cells;
- `observe_next`, `At2.withWords`, `segWords_at`: the second observe's own test reads the
  segment's words, which the hint's cut before it does not state; they are the machine's
  segment's (`SegHeld` at the machine the piece stepped to), added to the cut.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Start

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF LPre ExOk Stepped WP Shape regions_eq
  lim0_in cut_rsp stepped_frame fresh3 base2 rs)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH out_hint apart_shrink)
open ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Obs (DHint fs fr fr_ok)
open ProverAsm.Model.Execute (maxCells wordOf)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The value's logarithm** `n`'s lanes, the second observe's ghosts `70`, `71`. -/
def nEx (n : Nat) : List (Nat × BitVec 64) :=
  [(70, BitVec.ofNat 64 (n % 2 ^ 64)), (71, BitVec.ofNat 64 (n / 2 ^ 64))]

/-- **The second observe's piece**: the handler's context, the cell `t`, `Obs`'s ghosts and the
logarithm's. -/
def X2 (c : HCtx) (y : DHint) (t n : Nat) : PCtx :=
  ⟨c, t, wordOf 0, ObsKit.obsEx c (fs y) ++ nEx n⟩

end

public section

variable {c : HCtx} {y : DHint} {t n : Nat}

theorem X2_exOk : ExOk (X2 c y t n) := by
  have hnd : ((ObsKit.obsEx c (fs y) ++ nEx n).map Prod.fst).Nodup := by
    simp only [ObsKit.obsEx, fs, nEx, List.map_append, List.map_cons, List.map_nil, List.map_map,
      List.length_cons, List.length_nil, Function.comp_def]
    decide
  intro p hp
  refine ⟨?_, ObsKit.lookup_of_nodup hnd hp⟩
  simp only [X2, ObsKit.obsEx, fs, nEx, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_map, List.mem_range, List.length_cons, List.length_nil] at hp
  rcases hp with ((rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, -, rfl⟩) | rfl | rfl <;>
    dsimp only <;> omega

/-- **The second observe's facts**, the cell below `MAX_CELLS`. -/
theorem lpre2 [Host] (H : HFrame c) (ht : t < maxCells) : LPre (X2 c y t n) fr [] where
  toHFrame := H
  ex := X2_exOk
  tlt := by simp only [X2, maxCells] at ht ⊢; omega
  frIn := PutKit.frIn_of H fr_ok
  osOk := by simp

/-- **The ghosts of the second observe** are `Obs`'s piece's at the same cell. -/
theorem gh_obs {g : Nat → BitVec 64} (hg : Gh (X2 c y t n) g) :
    Gh (ObsKit.X c t (fs y)) g :=
  { hg with ex := fun p hp ↦ hg.ex p (List.mem_append_left _ hp) }

/-- **The logarithm's ghosts** of the second observe. -/
theorem gh_n {g : Nat → BitVec 64} (hg : Gh (X2 c y t n) g) :
    g 70 = BitVec.ofNat 64 (n % 2 ^ 64) ∧ g 71 = BitVec.ofNat 64 (n / 2 ^ 64) :=
  ⟨hg.ex _ (List.mem_append_right _ List.mem_cons_self),
    hg.ex _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩

/-- **A step of the machine across pieces** of the same context. -/
theorem stepped_retarget [Kraken.Labels] {X X' : PCtx} (hd : X'.d = X.d) {fr : List (Nat × Nat)}
    {s' : SegMem GPow} {Q : SegHdrs → Prop} {m : MachineData}
    (h : Stepped X fr s' Q m) : Stepped X' fr s' Q m := by
  obtain ⟨d, t, v, ex⟩ := X
  obtain ⟨d', t', v', ex'⟩ := X'
  dsimp only at hd
  subst hd
  exact h

/-- A ghost no new ghost of `σ` names. -/
theorem lookup_ne {σ : List (Nat × Sym)} {j : Nat} (h : ∀ q ∈ σ, q.1 ≠ j) : σ.lookup j = none := by
  induction σ with
  | nil => rfl
  | cons q σ ih =>
    obtain ⟨a, v⟩ := q
    have hne : (j == a) = false := beq_eq_false_iff_ne.2 (Ne.symm (h _ List.mem_cons_self))
    simp only [List.lookup, hne]
    exact ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq)

/-- **A ghost an edge does not give** is the cut's. -/
theorem gOf_ne [Kraken.Labels] {σ : List (Nat × Sym)} {j : Nat} (h : ∀ q ∈ σ, q.1 ≠ j)
    {env : Env} : gOf σ env j = env.vars j := by
  simp only [gOf, sv, lookup_ne h, Option.getD_none]
  rfl

/-- The keys of `Obs`'s piece's own ghosts: `50` to `67`. -/
theorem obsEx_keys {p : Nat × BitVec 64} (hp : p ∈ ObsKit.obsEx c (fs y)) :
    50 ≤ p.1 ∧ p.1 < 68 := by
  simp only [ObsKit.obsEx, fs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range, List.length_cons, List.length_nil] at hp
  rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, hi, rfl⟩ <;> dsimp only <;> omega

/-- A machine with `c.s`'s own ranges owns `c.s`'s cells. -/
theorem own_eq {b s : SegMem GPow} (h : b.seg.own = s.seg.own) : b.own = s.own := by
  funext x
  simp only [SegMem.own, h]

/-- **`observe` keeps the next segment's first frame.** -/
theorem observe_next (s : SegMem GPow) (t : Nat) : (s.observe t).2.seg.next = s.seg.next := by
  cases h : s.own t
  · rw [Arith.Back.observe_over h]
    have ho : (s.over t).2.seg.next = s.seg.next := by
      unfold SegMem.over
      by_cases hf : s.foreign t = true <;> cases ho : s.seg.overlay t <;>
        simp [hf, ho, SegMem.abandon]
    dsimp only
    split <;> (try split) <;> simp_all [SegMem.abandon, SegMem.event]
  · rw [Arith.Back.observe_own h]
    dsimp only
    split <;> simp [SegMem.abandon]

/-- **A cut with more words**: at `B'`, words `ws` the machine holds, at `B'` with `ws` added. -/
theorem _root_.NativeRustcX64.Sym.Cfg.At2.withWords [Host] {k : Nat} {m0 : MachineData}
    {fsz : Nat} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {B' B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz Out H B' P g st) {ws : List Write}
    (hB : B = { B' with words := B'.words ++ ws })
    (hw : ∀ w ∈ ws, ∀ i < w.n,
      st.data.dmem.get? ((B'.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (Sym.byteOf (w.v.eval (B'.envAt k g st.data)) i)) :
    At2 k m0 fsz Out H B P g st := by
  subst hB
  exact
    { hA with
      m := { hA.m with
        known := fun w hw' i hi ↦ (List.mem_append.1 hw').elim (fun h ↦ hA.m.known w h i hi)
          fun h ↦ hw w h i hi } }

end

public section

variable [Host] {k : Nat} {c : HCtx} {fr : List (Nat × Nat)}

/-- **The segment's words the observe reads** (`ObsKit.segWords`), at a cut over the frame and
the segment of a piece `X` over `c`: the machine stepped to `s'` (with `c.s`'s own ranges and next
segment's first frame), RSP `R`, holds them (`SegHeld` at `c.at … d`). -/
theorem segWords_at (H : HFrame c) {X : PCtx} (hXd : X.d = c) (hfr : PutKit.FrIn X fr)
    {s' : SegMem GPow} (hown : s'.seg.own = c.s.seg.own) (hnext : s'.seg.next = c.s.seg.next)
    {B : Cut2} {rest : List (Nat × Nat)} (hrs : B.rs = rs ++ rest) {g : Nat → BitVec 64}
    {d : MachineData} (hg : Gh X g) (h58 : g 58 = BitVec.ofNat 64 c.s.seg.next.1)
    (h59 : g 59 = BitVec.ofNat 64 c.s.seg.next.2) {Q : SegHdrs → Prop}
    (hst : Stepped X fr s' Q d) (hr : rspOf d = c.R) (hdf : d.df = false) :
    ∀ w ∈ ObsKit.segWords, ∀ i < w.n,
      d.dmem.get? ((B.envAt k g d).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (Sym.byteOf (w.v.eval (B.envAt k g d)) i) := by
  obtain ⟨σ2, h2, tb2, hs, -⟩ := hst
  have b1 : (B.envAt k g d).base 1 = c.sa := by
    rw [(PutKit.base_rs (k := k) (B := B) (rest := rest) hrs).2, hg.sa, hXd]
  rcases X with ⟨d0, t, v, ex⟩
  dsimp only at hXd hg hfr hs
  subst hXd
  have HF := HFrame.at H (hs.mono fun _ h ↦ ObsKit.wp_W H hfr h) hr hdf hown
  have hS := HF.on.held.full
  intro w hw i hi
  simp only [ObsKit.segWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at hi ⊢ <;>
    rw [b1]
  · exact FrameAddress.known_of_wordAt hS.seg.own.1
      (by show (g 40).toNat = _; rw [hg.own0, ← hown]
          exact FrameAddress.toNat_ofNat_of_wordAt hS.seg.own.1 (by decide)) i hi
  · exact FrameAddress.known_of_wordAt hS.seg.own.2.1
      (by show (g 41).toNat = _; rw [hg.own1, ← hown]
          exact FrameAddress.toNat_ofNat_of_wordAt hS.seg.own.2.1 (by decide)) i hi
  · exact FrameAddress.known_of_wordAt hS.seg.own.2.2.1
      (by show (g 42).toNat = _; rw [hg.own2, ← hown]
          exact FrameAddress.toNat_ofNat_of_wordAt hS.seg.own.2.2.1 (by decide)) i hi
  · exact FrameAddress.known_of_wordAt hS.seg.own.2.2.2
      (by show (g 43).toNat = _; rw [hg.own3, ← hown]
          exact FrameAddress.toNat_ofNat_of_wordAt hS.seg.own.2.2.2 (by decide)) i hi
  · exact FrameAddress.known_of_wordAt hS.pages.1 (by show (g 45).toNat = _; rw [hg.pgt]; rfl) i hi
  · exact FrameAddress.known_of_wordAt hS.pages.2
      (by show (g 46).toNat = _; rw [hg.n]
          exact FrameAddress.toNat_ofNat_of_wordAt hS.pages.2 le_rfl) i hi
  · exact FrameAddress.known_of_wordAt hS.seg.next.1
      (by show (g 58).toNat = _; rw [h58, ← hnext]
          exact FrameAddress.toNat_ofNat_of_wordAt hS.seg.next.1 (by decide)) i hi
  · exact FrameAddress.known_of_wordAt hS.seg.next.2
      (by show (g 59).toNat = _; rw [h59, ← hnext]
          exact FrameAddress.toNat_ofNat_of_wordAt hS.seg.next.2 (by decide)) i hi

end

public section

variable [Host] {k : Nat} {X X' : PCtx} {fr : List (Nat × Nat)} {os : List Nat}

/-- **A leaf that writes frame ranges, to another piece's cut** (`PutKit.frame_leaf`): from `A` of
the piece `X` at `B` of the piece `X'` of the same context, the new ghosts `σ` giving `X'`'s. -/
theorem frame_leafX (hd : X'.d = X.d) (H : LPre X fr os) {A B : Cut2} {restA : List (Nat × Nat)}
    (hArs : A.rs = rs ++ restA) (hArsp : A.S.reg .rsp = some (.ptr 0 8))
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A P g st) {s' : SegMem GPow} {Q : SegHdrs → Prop}
    (hPF : P g st.data → PF X fr s' Q g st.data) (hso : s'.seg.own = X.d.s.seg.own)
    {S : SState} {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} {p : Nat}
    (hok : edgeOk2 σ A B p S lim = true)
    (hcov : (A.dirty ++ lim).all (covered σ [] A B) = true)
    (hlimF : ∀ q ∈ lim, q.1 = 0 ∧ 8 ≤ q.2.1 ∧ q.2.2 ≤ 2808 ∧ (q.2.1 - 8, q.2.2 - q.2.1) ∈ fr)
    (hg' : Gh X' (gOf σ (A.envAt k g st.data)))
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i))
    (hfr : Fresh2 X.d.m0 st'.data (Out X.d) B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hP : PF X' fr s' Q (gOf σ (A.envAt k g st.data)) st'.data →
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
      (ha.elim id False.elim)))
    (hP ⟨hg', hm.df.trans hdf, stepped_retarget hd hstep⟩)

/-- **The hint re-opened, to another piece's cut** (`PutKit.hintF_leaf`). -/
theorem hintF_leafX (hd : X'.d = X.d) (H : LPre X fr os) (H' : LPre X' fr os)
    (Hh : HandlerPre X.d) {A B : Cut2}
    {restA : List (Nat × Nat)} (hArs : A.rs = rs ++ restA) (hArsp : A.S.reg .rsp = some (.ptr 0 8))
    {j n : Nat} (SB : Shape B [(j, n)] os) (hn : n ≤ hintBytes)
    (hBa : B.aliases = [(.var j, 2, 0)]) (hBb : B.born = [])
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A P g st) {s' : SegMem GPow} {Q : SegHdrs → Prop}
    (hPF : P g st.data → PF X fr s' Q g st.data) (hso : s'.seg.own = X.d.s.seg.own)
    {S : SState} {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hg' : Gh X' (gOf σ (A.envAt k g st.data)))
    (hj : gOf σ (A.envAt k g st.data) j = X.d.q)
    (hok : edgeOk2 σ A B 2 S lim = true)
    (hcov : (A.dirty ++ lim).all (covered σ [] A B) = true)
    (hlimF : ∀ q ∈ lim, q.1 = 0 ∧ 8 ≤ q.2.1 ∧ q.2.2 ≤ 2808 ∧ (q.2.1 - 8, q.2.2 - q.2.1) ∈ fr)
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i))
    (hP : PF X' fr s' Q (gOf σ (A.envAt k g st.data)) st'.data →
      P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k X.d.m0 8 (Out X.d) NoH B P' (gOf σ (A.envAt k g st.data)) st' := by
  have hk0 : Kept X.d.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hnwQ := Hh.hint.noWrap
  have hfr' : Fresh2 X'.d.m0 st'.data (Out X'.d) B (gOf σ (A.envAt k g st.data)) 2 := by
    refine fresh3 (B := B) (j := j) (n := n) SB.rs hg' ?_ ?_ ?_ ?_ ?_
      (fun h ↦ by rw [hBb] at h; cases h)
    all_goals (rw [hj]; try rw [hd])
    · exact fun i hi ↦ hk0 _ (Hh.hint.mapped i (by omega))
    · unfold NoWrap at hnwQ ⊢; omega
    · exact apart_shrink Hh.hint.frame hn
    · exact apart_shrink (Hh.hint.seg (X.d.sa, segBytes) List.mem_cons_self) hn
    · exact fun _ i hi ↦ out_hint Hh i (by omega)
  rw [hd] at hfr'
  refine frame_leafX hd H hArs hArsp hA hPF hso hok hcov hlimF hg' hm hpc hfr' ?_ (SB.bd H' hg') hP
  intro q hq
  rw [hBa, List.mem_singleton] at hq
  subst hq
  show gOf σ (A.envAt k g st.data) j = _ + BitVec.ofInt 64 0
  rw [base2 (k := k) (B := B) (j := j) (n := n) SB.rs, show BitVec.ofInt 64 0 = 0#64 from rfl,
    BitVec.add_zero]

end

end ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Start
