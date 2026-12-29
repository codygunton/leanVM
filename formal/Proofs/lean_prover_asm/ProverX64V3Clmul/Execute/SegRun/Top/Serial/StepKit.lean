module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.State
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.TwoMod

/-!
# `segments::run`'s serial part (x86-64): the cursors' steps, the state of the loop

- `PHeld.nextW`: a leaf that writes the frame and one window of an own block, to a template whose windows are read after it;
- `Mid`: the pass at iteration 2, `frame1` and the cursors; `Bas`: that with the machine at a template; `Sta`: the first `j` steps of the
  cursors in the block `(pp, 8 cp)`; `Bas.next`: a leaf that writes the frame only keeps it.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr Disjoint)
open ProverAsm.Commit.X64 (not_inRange_of_apart')
open ProverAsm.Model.Execute (WalkState Stream)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Trace (Emit)
open ProverX64V3Clmul.Hints (GPowHdr inRange_off inRange_off0)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (FrLim)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred (PCore PHeld WinS Same region0)

public section

/-! ## A leaf that writes a window -/

section
variable [Host] {c : Ctx} {it : BitVec 64} {w : WalkState GPow} {es : List Emit} {bl own : List Region} {tb : Option GPowHdr}
  {σ : RtState} {A B : Cut2} {g : Nat → BitVec 64} {st st' : MachineState}

/-- **A leaf that writes the frame (`limF`) and `n` bytes at region 13**, a window of the own block `(b, N)` at `x`. -/
theorem PHeld.nextW (hL : Layout c) (h : PHeld c it w es bl own tb σ A g st) {ra : List (Nat × Nat)} (hra : A.rs = baseRs ++ ra)
    {S : SState} (hm : Match (A.envAt c.k g st.data) S st'.data) {rest : List (Nat × Nat)} (hrs : B.rs = baseRs ++ rest)
    {bd : List (Sym × Nat)} (hbd : B.bounds = spillAligned ++ bd) (hborn : ∀ i < rest.length, 13 + i ∈ B.born)
    (hone : rest.length ≤ 1 ∨ ∀ i < rest.length, 13 + i ∈ B.ro) (hpc : st'.pc = Host.addrOf (c.k + B.i))
    {σs : List (Nat × Sym)} (hσ : ∀ q ∈ σs, 45 ≤ q.1) {limF : List (Nat × Nat × Nat)} (hF : FrLim limF)
    (h64 : (limF.all fun q ↦ decide (q.2.2 ≤ 72 ∨ 80 ≤ q.2.1)) = true) {b : BitVec 64} {N x n s : Nat} (hb : (b, N) ∈ own)
    (hn : 0 < n) (hx : x + n ≤ N) (hr : (A.envAt c.k g st.data).regions[13]? = some (b + BitVec.ofNat 64 x, s))
    (hok : edgeOk2 σs A B 13 S (limF ++ [(13, 0, n)]) = true)
    (hcv : (A.dirty ++ limF).all (covered σs [] A B) = true)
    (hW : PCore c w es bl own tb σ st'.data.dmem → ∀ q ∈ rest,
      WinS c st'.data.dmem (gOf σs (A.envAt c.k g st.data) q.1) q.2)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt c.k (gOf σs (A.envAt c.k g st.data)) st'.data) =
      (B.envAt c.k (gOf σs (A.envAt c.k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbds : ∀ q ∈ bd, (q.1.eval (B.envAt c.k (gOf σs (A.envAt c.k g st.data)) st'.data)).toNat < q.2) :
    PHeld c it w es bl own tb σ B (gOf σs (A.envAt c.k g st.data)) st' ∧ Same c σ σ [(b, N)] st.data.dmem st'.data.dmem ∧
      ∀ k < N, (k < x ∨ x + n ≤ k) → st'.data.dmem.get? (b + BitVec.ofNat 64 k) = st.data.dmem.get? (b + BitVec.ofNat 64 k) := by
  have hso := h.core.sofar
  have hlv := hso.live_of_lv (List.mem_append_right bl hb)
  have hnw := (hso.apart.2.2 _ hlv).2.1
  have hr0 : (A.envAt c.k g st.data).regions[0]? = some (c.R - 8#64, 2456) := region0 h.baseG hra
  have hw := edgeOk2_writes hok
  have hsoL := hm.sameOutside_within h.at2.wf hw
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro h.at2.wf
  have hsc : ∀ p, InLim (A.envAt c.k g st.data) limF p → scratch c.m0 (c.S + segRunFrame) p := fun p hp ↦
    Merge.frameLim_scratch hso hr0 (fun q hq ↦ ⟨(hF q hq).1, by have := (hF q hq).2; omega⟩) hp
  have hwin : ∀ p, InLim (A.envAt c.k g st.data) [(13, 0, n)] p → InRange b N p := fun p hp ↦ win_in hnw hr hn hx hp
  have hsame : SameOutside st.data.dmem st'.data.dmem fun p ↦ scratch c.m0 (c.S + segRunFrame) p ∨ InRegions [(b, N)] p :=
    fun p hp ↦ hsoL p fun hc ↦ hp ((inLim_append.mp hc).imp (hsc p) fun h ↦ ⟨_, List.mem_singleton_self _, hwin p h⟩)
  have hoff : ∀ p, Safe c σ st.data.dmem p → ¬ InLim (A.envAt c.k g st.data) limF p := fun p hp hc ↦
    hp.2 (scratchRet_of_scratch (hsc p hc))
  have h64' : WordAt st'.data.dmem (c.R + BitVec.ofNat 64 64) 8 (itOf c).toNat :=
    h.core.site.inTask.of_agree fun i hi ↦ hsoL _ fun hc ↦ by
      have e : c.R + BitVec.ofNat 64 64 + BitVec.ofNat 64 i = c.R + BitVec.ofNat 64 (64 + i) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rcases inLim_append.mp hc with ⟨q, hq, b', sz, hb', h1, h2⟩ | hc
      · rw [(hF q hq).1] at hb'
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hr0.symm.trans hb'))
        have hq' := of_decide_eq_true (List.all_eq_true.mp h64 q hq)
        rw [e, Prep.win_toNat hL (by omega)] at h1 h2
        omega
      · exact (hso.live_safe hlv (hwin _ hc)).2 (Prep.win_stack hso (a := 64) (n := 8) (by decide) (inRange_off0 hi))
  have hc : PCore c w es bl own tb σ st'.data.dmem := h.core.wrote hL (ws := [(b, N)])
    (fun y hy ↦ by rw [List.mem_singleton] at hy; subst hy; exact hb) hk hsame h64'
  refine ⟨h.edge hL hm hrs hbd hborn hone hpc hσ hok (fun p hp ↦ ?_) (hW hc) hal hbds hc, fun p hp hn ↦ ?_, fun k hk' ho ↦ ?_⟩
  · have key : InLim (A.envAt c.k g st.data) (A.dirty ++ limF) p →
        InLim (B.envAt c.k (gOf σs (A.envAt c.k g st.data)) st'.data) B.dirty p := fun h ↦
      (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (fun _ _ ↦ rfl) hcv (fun _ h ↦ h) p (.inl h)).elim id False.elim
    rcases inLim_append.mp hp with hp | hp
    · exact .inl (key (inLim_append.mpr (.inl hp)))
    · rcases inLim_append.mp hp with hp | hp
      · exact .inl (key (inLim_append.mpr (.inr hp)))
      · exact .inr (hso.out_of_live hL hlv (hwin p hp))
  · have hno : ¬ InLim (A.envAt c.k g st.data) (limF ++ [(13, 0, n)]) p := fun hc ↦
      (inLim_append.mp hc).elim (hoff p hp) fun h ↦ hn ⟨_, List.mem_singleton_self _, hwin p h⟩
    exact ⟨⟨⟨hp.1.1, hk p hp.1.2⟩, hp.2⟩, hsoL p hno⟩
  · exact hsoL _ fun hc ↦ (inLim_append.mp hc).elim (hoff _ (hso.live_safe hlv (inRange_off0 hk')))
      (off_win hnw hr hn hx hk' ho)

/-- **The other own blocks' bytes across a step** off the first one's. -/
theorem PCore.keepRest {b : Region} {L bs : List Region} {σ' : RtState} {d d' : DataMem}
    (h : PCore c w es bl ([b] ++ L) tb σ d) (hs : Same c σ σ' bs d d') (hbs : ∀ x ∈ bs, x = b) :
    ∀ q, InRegions L q → d'.get? q = d.get? q := fun q ⟨r, hr, hq⟩ ↦ by
  have hrl : r ∈ bl ++ ([b] ++ L) := List.mem_append_right _ (List.mem_append_right _ hr)
  have hbl : b ∈ bl ++ ([b] ++ L) := List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton_self _))
  refine (hs q (h.sofar.live_safe (h.sofar.live_of_lv hrl) hq) fun ⟨x, hx, hin⟩ ↦ ?_).2
  rw [hbs x hx] at hin
  have hap := (List.pairwise_append.mp (List.pairwise_append.mp h.apart.2).2.1).2.2 b (List.mem_singleton_self _) r hr
  exact not_inRange_of_apart' hap (h.apart.1 b hbl) (h.apart.1 r hrl) hin hq

end

/-! ## The state -/

/-- A cursor's step. -/
@[expose] def stp [Kraken.Labels] (c : Ctx) (t u : WalkState GPow) (i : Nat) : Nat := curs c u i - curs c t i

/-- The ghosts that no step from 549 to 704 changes. -/
@[expose] def stGh : List Nat := [47, 51, 55, 56, 57, 58, 61, 62, 64, 65, 90, 101, 102, 105, 106, 108, 109]

/-- The own blocks but the steps'. -/
@[expose] def ownR (N : Nat) (g : Nat → BitVec 64) (fb : List Region) : List Region :=
  [(g 109, 8 * N)] ++ (fb ++ [(g 65, 8 * N)])

/-- The pass: the states at the loop's head, the mark, the iterations 1 and 2, the marked stream, the steps there, the objects' blocks,
`TABLE`, `frame1`'s block. -/
structure Ps where
  s : WalkState GPow
  y : WalkState GPow
  t : WalkState GPow
  u : WalkState GPow
  mark : Nat
  e : BitVec 64 × Nat
  sm : Stream
  es' : List Emit
  bl : List Region
  tb : Option GPowHdr
  fb : List Region

/-- The number of streams. -/
@[expose] def Ps.N (p : Ps) : Nat := p.t.2.1.streams.size

/-- **What every cut from 549 to 704 has**: the pass, `frame1`, the cursors at 109. -/
structure Mid [Kraken.Labels] (c : Ctx) (p : Ps) (g : Nat → BitVec 64) (d : DataMem) : Prop where
  tw : Tw c p.s p.y p.t p.u p.mark p.e p.sm p.es' g
  f1 : F1Own c p.y p.t g p.fb d
  cur : Fill (g 109) (curs c p.u) p.N d

/-- **At the template `A`**, with the blocks `sb` besides `frame1`'s and the cursors'. -/
structure Bas [Host] (c : Ctx) (p : Ps) (sb : List Region) (A : Cut2) (σ : RtState) (g : Nat → BitVec 64) (st : MachineState) :
    Prop where
  mid : Mid c p g st.data.dmem
  held : PHeld c (itOf c) p.u (c.es0 ++ it2Es c p.s p.y p.t p.mark p.es') p.bl (sb ++ ownR p.N g p.fb) p.tb σ A g st

/-- **At the template `A`** with the first `j` steps in the block `(pp, 8 cp)`. -/
structure Sta [Host] (c : Ctx) (p : Ps) (A : Cut2) (j : Nat) (cp pp : BitVec 64) (σ : RtState) (g : Nat → BitVec 64)
    (st : MachineState) : Prop where
  bas : Bas c p [(pp, 8 * cp.toNat)] A σ g st
  cnt : g 132 = BitVec.ofNat 64 p.N
  cap : j ≤ cp.toNat
  cap4 : 4 ≤ cp.toNat
  fill : Fill pp (stp c p.t p.u) j st.data.dmem
  /-- The tests so far passed: the frame grew, `next_free` and the first `j` cursors did not go down. -/
  fpLt : p.t.2.1.fp < p.u.2.1.fp
  nfLe : p.t.2.1.nextFree ≤ p.u.2.1.nextFree
  le : ∀ i < j, curs c p.t i ≤ curs c p.u i

section
variable [Host] {c : Ctx} {p : Ps} {g g' : Nat → BitVec 64} {d d' : DataMem}

omit [Host] in
theorem ownR_congr {N : Nat} {fb : List Region} (hg : ∀ j ∈ stGh, g' j = g j) : ownR N g' fb = ownR N g fb := by
  unfold ownR
  rw [hg 109 (by decide), hg 65 (by decide)]

/-- The cut's facts where the other own blocks keep their bytes. -/
theorem Mid.keep (h : Mid c p g d) (hg : ∀ j ∈ stGh, g' j = g j) (hd : ∀ q, InRegions (ownR p.N g p.fb) q → d'.get? q = d.get? q) :
    Mid c p g' d' where
  tw := h.tw.congr fun j hj ↦ hg j (by
    simp only [stGh, List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
    omega)
  f1 := h.f1.congr (fun j hj ↦ hg j (by
    simp only [stGh, List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
    omega)) fun q ⟨r, hr, hq⟩ ↦ hd q ⟨r, List.mem_append_right _ hr, hq⟩
  cur := by
    rw [hg 109 (by decide)]
    exact h.cur.keep fun q hq ↦ hd q ⟨_, List.mem_append_left _ (List.mem_singleton_self _), hq⟩

theorem Mid.nPos (h : Mid c p g d) : 0 < p.N := h.tw.one.it1.pos

theorem Mid.nLt (h : Mid c p g d) : p.N < 2 ^ 64 := by
  rw [show p.N = (g 64).toNat from h.tw.one.it1.count.symm]
  exact (g 64).isLt

theorem Mid.g64 (h : Mid c p g d) : g 64 = BitVec.ofNat 64 p.N := by
  rw [show p.N = (g 64).toNat from h.tw.one.it1.count.symm, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem Mid.mkLt (h : Mid c p g d) : p.mark < p.N := h.tw.one.mkLt

/-- Iteration 1's cursors. -/
theorem Mid.cur1 (h : Mid c p g d) : Fill (g 65) (curs c p.t) p.N d := h.f1.data.1

omit [Host] in
/-- A cursor's word is below `2 ^ 64`. -/
theorem fill_lt {b : BitVec 64} {v : Nat → Nat} {n i : Nat} (h : Fill b v n d) (hi : i < n) : v i < 2 ^ 64 :=
  Merge.wordAt8_lt (h i hi)

/-- The iterations' cursors' headers' blocks. -/
theorem Mid.blk (h : Mid c p g d) : (⟨g 108, g 109⟩ : VecHdr).block 8 = [(g 109, 8 * p.N)] ∧
    (⟨g 64, g 65⟩ : VecHdr).block 8 = [(g 65, 8 * p.N)] := by
  have h8 : (g 108).toNat = p.N := by
    rw [h.tw.cnt2]
    exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt h.nLt)
  have h6 : (g 64).toNat = p.N := h.tw.one.it1.count
  have hp := h.nPos
  refine ⟨?_, ?_⟩
  · rw [Pred.block_one (h := ⟨g 108, g 109⟩) (fun h0 ↦ by
      have : g 108 = 0#64 := h0
      rw [this] at h8
      exact absurd h8 (Nat.ne_of_lt hp))]
    show [(g 109, 8 * (g 108).toNat)] = _
    rw [h8]
  · rw [Pred.block_one (h := ⟨g 64, g 65⟩) (fun h0 ↦ by
      have : g 64 = 0#64 := h0
      rw [this] at h6
      exact absurd h6 (Nat.ne_of_lt hp))]
    show [(g 65, 8 * (g 64).toNat)] = _
    rw [h6]

end

section
variable [Host] {c : Ctx} {p : Ps} {sb : List Region} {A B : Cut2} {σ σ' : RtState} {g g' : Nat → BitVec 64} {st st' : MachineState}
  {j : Nat} {cp pp : BitVec 64} {bs : List Region} {d d' : DataMem} {S : SState}

theorem Bas.own_mem (_h : Bas c p sb A σ g st) {b : Region} (hb : b ∈ ownR p.N g p.fb) :
    b ∈ p.bl ++ (sb ++ ownR p.N g p.fb) := List.mem_append_right _ (List.mem_append_right _ hb)

/-- The iterations' cursors' blocks. -/
theorem Bas.mem (h : Bas c p sb A σ g st) : (g 109, 8 * p.N) ∈ p.bl ++ (sb ++ ownR p.N g p.fb) ∧
    (g 65, 8 * p.N) ∈ p.bl ++ (sb ++ ownR p.N g p.fb) :=
  ⟨h.own_mem (by simp [ownR]), h.own_mem (by simp [ownR])⟩

/-- **The streams' array fits the address space.** -/
theorem Bas.small (G : Lib c) (h : Bas c p sb A σ g st) : 40 * p.N ≤ 2 ^ 64 := by
  have hpre := h.held.core.pre G.pre G.layout
  have hsz : p.u.2.1.streams.size = p.N := h.mid.tw.two.size
  obtain ⟨hs, -, hle, hb, -⟩ := streams_block hpre (hsz ▸ h.mid.nPos)
  have := (h.held.core.sofar.apart.2.2 _ (h.held.core.sofar.live_of_lv (List.mem_append_left _ hb))).2.1
  unfold NoWrap at this
  dsimp only at this
  omega

/-- **A leaf that writes the frame only**, to a template whose windows are given. -/
theorem Bas.next (G : Lib c) (h : Bas c p sb A σ g st) {ra : List (Nat × Nat)} (hra : A.rs = baseRs ++ ra)
    (hm : Match (A.envAt c.k g st.data) S st'.data) {rest : List (Nat × Nat)} (hrs : B.rs = baseRs ++ rest)
    (hbd : B.bounds = spillAligned ++ []) (hborn : ∀ i < rest.length, 13 + i ∈ B.born)
    (hone : rest.length ≤ 1 ∨ ∀ i < rest.length, 13 + i ∈ B.ro) (hpc : st'.pc = Host.addrOf (c.k + B.i)) {σs : List (Nat × Sym)}
    (hσ : ∀ q ∈ σs, 45 ≤ q.1) (hgs : ∀ j ∈ stGh, sv σs j = .var j) (hok : edgeOk2 σs A B 13 S Pred.limA = true)
    (hcv : (A.dirty ++ Pred.limA).all (covered σs [] A B) = true)
    (hW : ∀ q ∈ rest, WinS c st.data.dmem (gOf σs (A.envAt c.k g st.data) q.1) q.2)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt c.k (gOf σs (A.envAt c.k g st.data)) st'.data) =
      (B.envAt c.k (gOf σs (A.envAt c.k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2) :
    Bas c p sb B σ (gOf σs (A.envAt c.k g st.data)) st' ∧ Same c σ σ [] st.data.dmem st'.data.dmem := by
  have hg : ∀ j ∈ stGh, gOf σs (A.envAt c.k g st.data) j = g j := fun j hj ↦ by
    show (sv σs j).eval _ = _
    rw [hgs j hj]
    rfl
  obtain ⟨h1, h2⟩ := h.held.next G.pre G.layout hra hm hrs hbd hborn hone hpc hσ Pred.limA_fr Pred.limA_64 hok hcv hW hal
    fun _ hq ↦ absurd hq List.not_mem_nil
  refine ⟨⟨h.mid.keep hg fun q ⟨r, hr, hq⟩ ↦ (h2 q (h.held.core.sofar.live_safe (h.held.core.sofar.live_of_lv (h.own_mem hr)) hq)
    fun ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil).2, ?_⟩, h2⟩
  rw [ownR_congr hg]
  exact h1

/-- The steps' block keeps its words where nothing of it is written. -/
theorem Sta.fillKeep (h : Sta c p A j cp pp σ g st) (hs : Same c σ σ' [] st.data.dmem d') : Fill pp (stp c p.t p.u) j d' :=
  h.fill.keep fun q hq ↦ (hs q (h.bas.held.core.sofar.live_safe (h.bas.held.core.sofar.live_of_lv
    (List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton_self _))))
    (by
      have hc := h.cap
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
      exact inRange_off0 (by show i < 8 * cp.toNat; omega))) fun ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil).2

/-- `Bas.next` with the steps. -/
theorem Sta.next (G : Lib c) (h : Sta c p A j cp pp σ g st) {ra : List (Nat × Nat)} (hra : A.rs = baseRs ++ ra)
    (hm : Match (A.envAt c.k g st.data) S st'.data) {rest : List (Nat × Nat)} (hrs : B.rs = baseRs ++ rest)
    (hbd : B.bounds = spillAligned ++ []) (hborn : ∀ i < rest.length, 13 + i ∈ B.born)
    (hone : rest.length ≤ 1 ∨ ∀ i < rest.length, 13 + i ∈ B.ro) (hpc : st'.pc = Host.addrOf (c.k + B.i)) {σs : List (Nat × Sym)}
    (hσ : ∀ q ∈ σs, 45 ≤ q.1) (hgs : ∀ j ∈ 132 :: stGh, sv σs j = .var j) (hok : edgeOk2 σs A B 13 S Pred.limA = true)
    (hcv : (A.dirty ++ Pred.limA).all (covered σs [] A B) = true)
    (hW : ∀ q ∈ rest, WinS c st.data.dmem (gOf σs (A.envAt c.k g st.data) q.1) q.2)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt c.k (gOf σs (A.envAt c.k g st.data)) st'.data) =
      (B.envAt c.k (gOf σs (A.envAt c.k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2) :
    Sta c p B j cp pp σ (gOf σs (A.envAt c.k g st.data)) st' ∧ Same c σ σ [] st.data.dmem st'.data.dmem := by
  obtain ⟨h1, h2⟩ := h.bas.next G hra hm hrs hbd hborn hone hpc hσ (fun j hj ↦ hgs j (List.mem_cons_of_mem _ hj)) hok hcv hW hal
  refine ⟨⟨h1, ?_, h.cap, h.cap4, h.fillKeep h2, h.fpLt, h.nfLe, h.le⟩, h2⟩
  show (sv σs 132).eval _ = _
  rw [hgs 132 List.mem_cons_self]
  exact h.cnt

/-- **A leaf that stores step `j`** in the window at region 13. -/
theorem Sta.store (G : Lib c) (h : Sta c p A j cp pp σ g st) {ra : List (Nat × Nat)} (hra : A.rs = baseRs ++ ra) (hj : j < cp.toNat)
    (hle : curs c p.t j ≤ curs c p.u j)
    (hm : Match (A.envAt c.k g st.data) S st'.data) {s : Nat} (h8 : 8 ≤ s)
    (hr : (A.envAt c.k g st.data).regions[13]? = some (pp + BitVec.ofNat 64 (8 * j), s)) {x : Sym}
    (hw : ∀ i < 8, findWrite 13 (0 + i) S.mem = some (x, i)) (hx : x.eval (A.envAt c.k g st.data) = BitVec.ofNat 64 (stp c p.t p.u j))
    (hlt : stp c p.t p.u j < 2 ^ 64) {rest : List (Nat × Nat)} (hrs : B.rs = baseRs ++ rest)
    (hbd : B.bounds = spillAligned ++ []) (hborn : ∀ i < rest.length, 13 + i ∈ B.born)
    (hone : rest.length ≤ 1 ∨ ∀ i < rest.length, 13 + i ∈ B.ro) (hpc : st'.pc = Host.addrOf (c.k + B.i)) {σs : List (Nat × Sym)}
    (hσ : ∀ q ∈ σs, 45 ≤ q.1) (hgs : ∀ j ∈ stGh, sv σs j = .var j)
    (hok : edgeOk2 σs A B 13 S (Pred.limA ++ [(13, 0, 8)]) = true) (hcv : (A.dirty ++ Pred.limA).all (covered σs [] A B) = true)
    (h132 : gOf σs (A.envAt c.k g st.data) 132 = BitVec.ofNat 64 p.N)
    (hW : ∀ q ∈ rest, ∃ b N x, (b, N) ∈ p.bl ++ ([(pp, 8 * cp.toNat)] ++ ownR p.N g p.fb) ∧ 0 < q.2 ∧ x + q.2 ≤ N ∧
      gOf σs (A.envAt c.k g st.data) q.1 = b + BitVec.ofNat 64 x)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt c.k (gOf σs (A.envAt c.k g st.data)) st'.data) =
      (B.envAt c.k (gOf σs (A.envAt c.k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2) :
    Sta c p B (j + 1) cp pp σ (gOf σs (A.envAt c.k g st.data)) st' := by
  have hg : ∀ j ∈ stGh, gOf σs (A.envAt c.k g st.data) j = g j := fun j hj ↦ by
    show (sv σs j).eval _ = _
    rw [hgs j hj]
    rfl
  have hmem : (pp, 8 * cp.toNat) ∈ [(pp, 8 * cp.toNat)] ++ ownR p.N g p.fb := List.mem_append_left _ (List.mem_singleton_self _)
  obtain ⟨h1, h2, h3⟩ := PHeld.nextW G.layout h.bas.held hra hm hrs hbd hborn hone hpc hσ Pred.limA_fr Pred.limA_64 hmem
    (x := 8 * j) (n := 8) (by decide) (by omega) hr hok hcv (fun hc q hq ↦ by
      obtain ⟨b, N, x, hb, h0, hx, e⟩ := hW q hq
      rw [e]
      exact hc.win G.layout hb h0 hx) hal fun _ hq ↦ absurd hq List.not_mem_nil
  refine ⟨⟨h.bas.mid.keep hg (PCore.keepRest h.bas.held.core h2 fun _ hx ↦ List.mem_singleton.mp hx), by rw [ownR_congr hg]; exact h1⟩,
    h132, hj, h.cap4, fun i hi ↦ ?_, h.fpLt, h.nfLe, fun i hi ↦
      (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (h.le i) fun e ↦ e ▸ hle⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · exact (h.fill i hi).of_agree fun k hk ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact h3 _ (by omega) (.inl (by omega))
  · have := ProverAsm.Runtime.LibcWitness.wordAt_of_write hm hr (o := 0) (n := 8) (by omega) hw (x := stp c p.t p.u i) (by
      rw [hx, BitVec.toNat_ofNat]
      omega)
    rwa [BitVec.add_zero] at this

end

/-! ## Conditions and values -/

section
variable [Kraken.Labels] {E : Env} {x y : Sym} {a b : Nat} {r : Bool}

/-- `<` in 64 bits. -/
theorem ult64 (hx : x.eval E = BitVec.ofNat 64 a) (hy : y.eval E = BitVec.ofNat 64 b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : (SBool.cmp .ult .W64 x y).eval E = r) : a < b ↔ r = true := by
  subst h
  show _ ↔ CmpOp.apply .ult .W64 (x.eval E) (y.eval E) = true
  simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq, hx, hy, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb]

/-- `=` in 64 bits. -/
theorem eq64' (hx : x.eval E = BitVec.ofNat 64 a) (hy : y.eval E = BitVec.ofNat 64 b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : (SBool.cmp .eq .W64 x y).eval E = r) : a = b ↔ r = true := by
  subst h
  show _ ↔ CmpOp.apply .eq .W64 (x.eval E) (y.eval E) = true
  rw [hx, hy, ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.eq64 ha hb, decide_eq_true_eq]

/-- A value tested against itself. -/
theorem nz64 (h : (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval E = r) : x.eval E = 0#64 ↔ r = true := by
  subst h
  show _ ↔ (low .W64 (BinOp.apply .and .W64 (x.eval E) (x.eval E)) == low .W64 (BitVec.ofNat 64 0)) = true
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq]

/-- An 8-byte load of a word. -/
theorem load8 {i : Nat} (h : WordAt E.mem0 (E.base i) 8 a) : (Sym.load i 0 8).eval E = BitVec.ofNat 64 a :=
  ProverX64V3Clmul.Trace.eval_load (by rw [BitVec.add_zero]; exact h)

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
