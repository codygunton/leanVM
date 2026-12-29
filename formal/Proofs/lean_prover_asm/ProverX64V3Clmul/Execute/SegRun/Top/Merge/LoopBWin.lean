module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LoopB

/-!
# `merge`'s head in `segments::run` (x86-64): the B copy loops' windows and edges

The copy loops' templates (`cVecB16`, `cVecB4`, `cOneB`) have two windows at entry `i`
(`VecB16P`, …): region `14` over the streams (`40` bytes each, read-only, at the ghost `46`),
region `15` over `start_of(r)`'s block `B` (`8` bytes each, at the ghost `47`). This module proves
an edge into one of them (`loopB_next`, by `At2.next_out`: `B`'s bytes the loops write are outer
memory) and into a template with no window (`out_next`: `cCmp`), and a leaf's store
(`store_pair`):

- `fresh_loopB`: the windows are fresh (`Fresh2` from region `14`): windows of live blocks of the
  function (`win_of_live`): the streams' (`StrWin`, apart from output `j`'s region) and `B`
  (`HeadB`'s extra block, apart from the function's own);
- `store_pair`: entry `u`'s store is the streams' window's word at `40 u + 32`, a word of the
  leaf's source memory (`load_eq_wordOf'`), at `B`'s window's `8 u`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg)

open ProverX64V3Clmul.Hints (GPowHdr inRange_off0)

open ProverX64V3Clmul.Trace (ofNat_toNat' load_eq_wordOf')

open ProverX64V3Clmul.Execute.SegRun (slot outBytes)

public section

/-! ## A leaf's store -/

section

variable [Kraken.Labels]

/-- **A store of a copy loop's leaf**: with the streams' window (region `14`, at `bw`) and `B`'s
(region `15`, at `bb`), the leaf's eight bytes at `8 u` of `B`'s window are the load at `40 u + 32`
of the streams' window: a word `v` of the source memory there, and at the leaf's memory. -/
theorem store_pair {E : Env} {S : SState} {d' : MachineData} (hm : Match E S d') (hwf : E.WFRo)
    {bw bb : BitVec 64} {sw sb : Nat} (h14 : E.regions[14]? = some (bw, sw))
    (h15 : E.regions[15]? = some (bb, sb)) {u : Nat} (hu : 40 * u + 40 ≤ sw) (hub : 8 * u + 8 ≤ sb)
    (hst : ∀ i < 8, findWrite 15 (8 * u + i) S.mem = some (.load 14 (40 * u + 32) 8, i)) :
    ∃ v, WordAt E.mem0 (bw + BitVec.ofNat 64 (40 * u + 32)) 8 v ∧
      WordAt d'.dmem (bb + BitVec.ofNat 64 (8 * u)) 8 v := by
  have hb14 : E.base 14 = bw := Env.base_eq h14
  have hmap : Mapped E.mem0 (bw + BitVec.ofNat 64 (40 * u + 32)) 8 := fun t ht ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hwf.mapped 14 bw sw h14 _ (by omega)
  have hw0 : WordAt E.mem0 (bw + BitVec.ofNat 64 (40 * u + 32)) 8
      (wordOf E.mem0 (bw + BitVec.ofNat 64 (40 * u + 32)) 8) := ⟨hmap, rfl⟩
  refine ⟨(E.load 14 (40 * u + 32) 8).toNat, ⟨hmap, ?_⟩,
    ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf (hm.bytesAt_write h15 hub hst)⟩
  rw [load_eq_wordOf', hb14, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordAt8_lt hw0)]

end

/-! ## The windows are fresh -/

section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {tb : Option GPowHdr}
  {lines : Nat → BitVec 64 × Nat}

/-- **The B copy loops' windows are fresh** (`Fresh2` from region `14`) at a template with the
streams' window (`sw` bytes at stream `x`, the streams at the ghost `51`) and `B`'s (`sb` bytes at
entry `x`, `B` the ghost `73`), output `j` (ghost `45`) at the frame's word `176`, with `HeadB` at
the memory, `B` its last extra block. -/
theorem fresh_loopB [ObPin] (hL : Layout c) {it : BitVec 64} {g : Nat → BitVec 64} (hg : BaseG c it g)
    {B : Cut2} {i : Nat} {regs : List (Reg64 × Sym)} {al : List (Sym × Nat × Int)} {sw sb : Nat}
    (hB : B = Serial.sc i regs hw [outR, (46, sw), (47, sb)] al [14])
    {σ : RtState} {ab : List Region} {m : MachineData}
    (hH : HeadB c s t yp p n j es' bl own (ab ++ [(g 73, 8 * (g 52).toNat)]) σ tb m.dmem)
    (h176 : WordAt m.dmem (c.R + 176#64) 8 (g 45).toNat)
    (hSW : StrWin own (g 45) (g 51) (g 52).toNat) {x : Nat} (hsw : 0 < sw) (hsb : 0 < sb)
    (hxw : 40 * x + sw ≤ 40 * (g 52).toNat) (hxb : 8 * x + sb ≤ 8 * (g 52).toNat)
    (g46 : g 46 = g 51 + BitVec.ofNat 64 (40 * x)) (g47 : g 47 = g 73 + BitVec.ofNat 64 (8 * x)) :
    Fresh2 c.m0 m (Out c) B g 14 := by
  subst hB
  have hso := hH.sofar
  obtain ⟨N, hK, hKN, hKO⟩ := hSW
  obtain ⟨_, gs, _, _, ob, _, -, -, hgj, -, -, -, -, hob, -, -, -, -, -, h176'⟩ := hH.model
  have e45 : g 45 = slot ob j := BitVec.eq_of_toNat_eq (h176.2.symm.trans h176'.2)
  have hj : j < gs.length := (List.getElem?_eq_some_iff.mp hgj).1
  have hBx : (g 73, 8 * (g 52).toNat) ∈ ab ++ [(g 73, 8 * (g 52).toNat)] :=
    List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨hnwL, hpw⟩ := hH.objs.1
  have hpw1 := List.pairwise_append.mp hpw
  have nwK : NoWrap (g 51) N := hnwL _ (List.mem_append_left _ (List.mem_append_right _ hK))
  have nwB : NoWrap (g 73) (8 * (g 52).toNat) := hnwL _ (List.mem_append_right _ hBx)
  have nwO : NoWrap ob (outBytes * gs.length) :=
    hnwL _ (List.mem_append_left _ (List.mem_append_right _ hob))
  have hxN : 40 * x + sw ≤ N := by omega
  -- the two windows: of the streams' block and of `B`
  have wS := win_of_live hL hso (List.mem_append_right _ (List.mem_append_right _ hK))
    (hH.ownLive _ (List.mem_append_left _ hK)).1 (hH.wrs_own hK) hsw hxN
  have wB := win_of_live hL hso (List.mem_append_left _ hBx)
    (hH.ownLive _ (List.mem_append_right _ hBx)).1 (hH.wrs_xb hBx) hsb hxb
  -- output `j`'s region, a window of the outputs' block
  have hOw : 584 * j + 584 ≤ outBytes * gs.length := by
    show 584 * j + 584 ≤ 584 * gs.length
    omega
  have hS13 : Apart (g 51 + BitVec.ofNat 64 (40 * x)) sw (slot ob j) 584 := by
    rw [← e45]
    exact apart_win nwK hsw hxN hKO
  have hB13 : Apart (g 73 + BitVec.ofNat 64 (8 * x)) sb (slot ob j) 584 :=
    apart_win nwB hsb hxb (apart_swap (apart_win nwO (by decide) hOw
      (hpw1.2.2 _ (List.mem_append_right _ hob) _ hBx)))
  have hSB : Apart (g 51 + BitVec.ofNat 64 (40 * x)) sw (g 73 + BitVec.ofNat 64 (8 * x)) sb :=
    apart_swap (apart_win nwB hsb hxb (apart_swap (apart_win nwK hsw hxN
      (hpw1.2.2 _ (List.mem_append_right _ hK) _ hBx))))
  -- the template's regions
  have hR := hg.regions i regs hw [outR, (46, sw), (47, sb)] al [14] [] [] 0 [] [] []
  have hbase : ∀ r2 b2 n2, r2 < 13 →
      ((Serial.sc i regs hw [outR, (46, sw), (47, sb)] al [14]).regions g)[r2]? = some (b2, n2) →
      (b2, n2) ∈ Top.baseRegions c := fun r2 b2 n2 hr2 h2 ↦ by
    rw [hR, List.getElem?_append_left (by rw [baseRegions_length]; exact hr2)] at h2
    exact List.mem_of_getElem? h2
  have hown : ∀ r2 b2 n2, 13 ≤ r2 →
      ((Serial.sc i regs hw [outR, (46, sw), (47, sb)] al [14]).regions g)[r2]? = some (b2, n2) →
      (r2 = 13 ∧ b2 = slot ob j ∧ n2 = 584) ∨
        (r2 = 14 ∧ b2 = g 51 + BitVec.ofNat 64 (40 * x) ∧ n2 = sw) ∨
        (r2 = 15 ∧ b2 = g 73 + BitVec.ofNat 64 (8 * x) ∧ n2 = sb) := fun r2 b2 n2 hr2 h2 ↦ by
    rw [hR, List.getElem?_append_right (by rw [baseRegions_length]; exact hr2),
      baseRegions_length] at h2
    have h2' : [(g 45, 584), (g 46, sw), (g 47, sb)][r2 - 13]? = some (b2, n2) := h2
    rw [e45, g46, g47] at h2'
    rcases (show r2 - 13 = 0 ∨ r2 - 13 = 1 ∨ r2 - 13 = 2 ∨ 3 ≤ r2 - 13 by omega) with e | e | e | e
    · rw [e] at h2'
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h2'
      obtain ⟨rfl, rfl⟩ := h2'
      exact .inl ⟨by omega, rfl, rfl⟩
    · rw [e] at h2'
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at h2'
      obtain ⟨rfl, rfl⟩ := h2'
      exact .inr (.inl ⟨by omega, rfl, rfl⟩)
    · rw [e] at h2'
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at h2'
      obtain ⟨rfl, rfl⟩ := h2'
      exact .inr (.inr ⟨by omega, rfl, rfl⟩)
    · rw [List.getElem?_eq_none (by simp; omega)] at h2'
      cases h2'
  have bornW : ∀ r < 16, 14 ≤ r →
      r ∈ Serial.baseBorn ++ (List.range 3).map (13 + ·) ++ ([] : List Nat) := by decide
  intro r hr b' n' hb'
  rcases hown r b' n' (by omega) hb' with ⟨rfl, -, -⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact absurd hr (by decide)
  · -- the streams' window (read-only)
    refine ⟨wS.1, wS.2.1, fun r2 b2 n2 hne h2 _ ↦ ?_,
      fun h ↦ absurd (bornW 14 (by decide) le_rfl) h, fun _ i hi ↦ .inl (wS.2.2.2 i hi)⟩
    by_cases hr2 : r2 < 13
    · exact wS.2.2.1 _ (hbase r2 b2 n2 hr2 h2)
    · rcases hown r2 b2 n2 (by omega) h2 with ⟨-, rfl, rfl⟩ | ⟨e, -, -⟩ | ⟨-, rfl, rfl⟩
      · exact hS13
      · exact absurd e hne
      · exact hSB
  · -- `B`'s window
    refine ⟨wB.1, wB.2.1, fun r2 b2 n2 hne h2 _ ↦ ?_,
      fun h ↦ absurd (bornW 15 (by decide) (by decide)) h, fun _ i hi ↦ .inl (wB.2.2.2 i hi)⟩
    by_cases hr2 : r2 < 13
    · exact wB.2.2.1 _ (hbase r2 b2 n2 hr2 h2)
    · rcases hown r2 b2 n2 (by omega) h2 with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨e, -, -⟩
      · exact hB13
      · exact apart_swap hSB
      · exact absurd e hne

/-! ## The edges -/

/-- **A leaf into a B copy loop's template** `B` (`cVecB16`, `cVecB4` or `cOneB`: the streams'
window of `sw` bytes at RDX less `off` (ghost `75`), `B`'s of `sb` bytes at `B + 8 i`, `i` the
ghost `74`): `At2` at `B` from `LoopB` at the leaf's memory at entry `x`, the windows at stream
`x` and entry `x`, the edge `hok` and its cover `hcov`. -/
theorem loopB_next [ObPin] (hL : Layout c) {it : BitVec 64} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hg : BaseG c it g) (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH A P g st c.rel) {S : SState}
    (hm : Match (A.envAt c.k g st.data) S st'.data) {B : Cut2} {i : Nat}
    {regs : List (Reg64 × Sym)} {off sw sb : Nat}
    (hB : B = Serial.sc i regs hw [outR, (46, sw), (47, sb)]
      [outAl, (.var 75, 14, (off : Int)), (.bin .add .W64 bS (x8 (.var 74)), 15, 0)] [14])
    (hpc : st'.pc = Host.addrOf (c.k + B.i)) {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, 45 ≤ q.1)
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B 14 S lim = true)
    (hcov : ∀ a, InLim (A.envAt c.k g st.data) (A.dirty ++ lim) a ∨ NoH g a →
      InLim (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data) B.dirty a ∨
        NoH (gOf σ (A.envAt c.k g st.data)) a ∨ Out c a)
    {x : Nat} (hsw : 0 < sw) (hsb : 0 < sb)
    (hxw : 40 * x + sw ≤ 40 * ((gOf σ (A.envAt c.k g st.data)) 52).toNat)
    (hxb : 8 * x + sb ≤ 8 * ((gOf σ (A.envAt c.k g st.data)) 52).toNat)
    (hX : (gOf σ (A.envAt c.k g st.data)) 75 =
      (gOf σ (A.envAt c.k g st.data)) 46 + BitVec.ofNat 64 off)
    (h74 : ((gOf σ (A.envAt c.k g st.data)) 74).toNat = x)
    (g46 : (gOf σ (A.envAt c.k g st.data)) 46 =
      (gOf σ (A.envAt c.k g st.data)) 51 + BitVec.ofNat 64 (40 * x))
    (g47 : (gOf σ (A.envAt c.k g st.data)) 47 =
      (gOf σ (A.envAt c.k g st.data)) 73 + BitVec.ofNat 64 (8 * x))
    (hLB : LoopB c s t yp p n j es' bl own tb lines x (gOf σ (A.envAt c.k g st.data)) st'.data)
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP : P' (gOf σ (A.envAt c.k g st.data)) st'.data) :
    At2 c.k c.m0 Serial.frameSize (Out c) NoH B P' (gOf σ (A.envAt c.k g st.data)) st' c.rel := by
  have hg' : BaseG c it (gOf σ (A.envAt c.k g st.data)) := hg.of_gOf hσ fun _ ↦ rfl
  obtain ⟨_σ', _ab, hH, -, -, h176, hSW⟩ := hLB.now hL
  have hR : B.regions (gOf σ (A.envAt c.k g st.data)) = Top.baseRegions c ++
      [((gOf σ (A.envAt c.k g st.data)) 45, 584), ((gOf σ (A.envAt c.k g st.data)) 46, sw),
        ((gOf σ (A.envAt c.k g st.data)) 47, sb)] := by
    subst hB
    exact hg'.regions i regs hw _ _ [14] [] [] 0 [] [] []
  have hal : B.aliases =
      [outAl, (.var 75, 14, (off : Int)), (.bin .add .W64 bS (x8 (.var 74)), 15, 0)] := by
    subst hB
    rfl
  have hbd : B.bounds = Serial.spillAligned ++ [] := by
    subst hB
    rfl
  have hbs : ∀ r b' n', (B.regions (gOf σ (A.envAt c.k g st.data)))[r]? = some (b', n') →
      (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data).base r = b' :=
    fun _ _ _ h ↦ Env.base_eq h
  have hb0 := hbs 0 (c.R - 8#64) 2456 (by rw [hR]; rfl)
  have hb13 := hbs 13 ((gOf σ (A.envAt c.k g st.data)) 45) 584 (by rw [hR]; rfl)
  have hb14 := hbs 14 ((gOf σ (A.envAt c.k g st.data)) 46) sw (by rw [hR]; rfl)
  have hb15 := hbs 15 ((gOf σ (A.envAt c.k g st.data)) 47) sb (by rw [hR]; rfl)
  have e0 : ∀ y : BitVec 64, y + BitVec.ofInt 64 0 = y := fun y ↦ BitVec.add_zero y
  refine hA.next_out hm hpc hok (fresh_loopB hL hg' hB hH h176 hSW hsw hsb hxw hxb g46 g47)
    (fun q hq ↦ ?_) (fun q hq ↦ ?_) hcov hP
  · -- the aliases: output `j` at the frame's word `176`, the windows at RDX and at `B + 8 i`
    rw [hal] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · show (B.envAt c.k _ st'.data).load 0 (176 + 8) 8 = (B.envAt c.k _ st'.data).base 13 +
        BitVec.ofInt 64 0
      rw [frame_load hb0 h176, hb13, ofNat_toNat', e0]
    · show (gOf σ (A.envAt c.k g st.data)) 75 =
        (B.envAt c.k _ st'.data).base 14 + BitVec.ofInt 64 (off : Int)
      rw [hb14, BitVec.ofInt_natCast, hX]
    · show BinOp.apply .add .W64 ((gOf σ (A.envAt c.k g st.data)) 73)
          (BinOp.apply .mul .W64 ((gOf σ (A.envAt c.k g st.data)) 74) (BitVec.ofNat 64 8)) =
        (B.envAt c.k _ st'.data).base 15 + BitVec.ofInt 64 0
      rw [mul8_eval, h74, Trace.add_apply, hb15, g47, e0]
  · -- the bounds: the spills' and the constants' alignment
    rw [hbd, List.append_nil] at hq
    have h0 : ∀ r, r < 13 → (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data).regions[r]? =
        (Top.baseRegions c)[r]? := fun r hr ↦ by
      show (B.regions (gOf σ (A.envAt c.k g st.data)))[r]? = _
      rw [hR, List.getElem?_append_left (by rw [baseRegions_length]; exact hr)]
    exact spill_ok hg' hL ((h0 0 (by decide)).trans rfl) ((h0 10 (by decide)).trans rfl)
      ((h0 11 (by decide)).trans rfl) q hq

/-- **A leaf at a template with output `j`'s region and no window** (`cCmp`), from a template
with output `j` (ghost `45`) at the frame's word `176` of the leaf's memory: `At2.next_out` with
the bounds (`spill_ok`), the alias and the cover `hcov`. As `steps_next`. -/
theorem out_next (hL : Layout c) {it : BitVec 64} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hg : BaseG c it g) (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH A P g st c.rel) {S : SState}
    (hm : Match (A.envAt c.k g st.data) S st'.data) {B : Cut2} {i ret : Nat}
    {regs : List (Reg64 × Sym)} (hB : B = Serial.sc i regs hw [outR] [outAl] [] [] [] ret)
    (hpc : st'.pc = Host.addrOf (c.k + B.i)) {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, 45 ≤ q.1)
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B 14 S lim = true)
    (hcov : ∀ a, InLim (A.envAt c.k g st.data) (A.dirty ++ lim) a ∨ NoH g a →
      InLim (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data) B.dirty a ∨
        NoH (gOf σ (A.envAt c.k g st.data)) a ∨ Out c a)
    (h176 : WordAt st'.data.dmem (c.R + 176#64) 8 ((gOf σ (A.envAt c.k g st.data)) 45).toNat)
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP : P' (gOf σ (A.envAt c.k g st.data)) st'.data) :
    At2 c.k c.m0 Serial.frameSize (Out c) NoH B P' (gOf σ (A.envAt c.k g st.data)) st' c.rel := by
  have hg' : BaseG c it (gOf σ (A.envAt c.k g st.data)) := hg.of_gOf hσ fun _ ↦ rfl
  have hR : B.regions (gOf σ (A.envAt c.k g st.data)) =
      Top.baseRegions c ++ [((gOf σ (A.envAt c.k g st.data)) 45, 584)] := by
    subst hB
    exact hg'.regions i regs hw [outR] [outAl] [] [] [] ret [] [] []
  have hb0 : (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data).base 0 = c.R - 8#64 :=
    Env.base_eq (n := 2456) (show (B.regions _)[0]? = _ by rw [hR]; rfl)
  have hb13 : (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data).base 13 =
      (gOf σ (A.envAt c.k g st.data)) 45 :=
    Env.base_eq (n := 584) (show (B.regions _)[13]? = _ by rw [hR]; rfl)
  have hal : B.aliases = [outAl] := by
    subst hB
    rfl
  have hbd : B.bounds = Serial.spillAligned ++ [] := by
    subst hB
    rfl
  have hrs : B.rs.length ≤ 14 := by
    subst hB
    show (Serial.baseRs ++ [outR]).length ≤ 14
    decide
  refine hA.next_out hm hpc hok (fresh2_none hrs) (fun q hq ↦ ?_) (fun q hq ↦ ?_) hcov hP
  · rw [hal] at hq
    obtain rfl : q = outAl := List.mem_singleton.mp hq
    show (B.envAt c.k _ st'.data).load 0 (176 + 8) 8 =
      (B.envAt c.k _ st'.data).base 13 + BitVec.ofInt 64 0
    rw [frame_load hb0 h176, hb13, ofNat_toNat', show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl,
      BitVec.add_zero]
  · rw [hbd, List.append_nil] at hq
    have h0 : ∀ r, r < 13 → (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data).regions[r]? =
        (Top.baseRegions c)[r]? := fun r hr ↦ by
      show (B.regions (gOf σ (A.envAt c.k g st.data)))[r]? = _
      rw [hR, List.getElem?_append_left (by rw [baseRegions_length]; exact hr)]
    exact spill_ok hg' hL ((h0 0 (by decide)).trans rfl) ((h0 10 (by decide)).trans rfl)
      ((h0 11 (by decide)).trans rfl) q hq

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
