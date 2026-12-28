module

public import ProverX64V3Clmul.Execute.SegRun.Own.EntryStep

/-!
# `Prediction::own` (x86-64): the loops' windows

The four cursor loops (`vecA`, `oneA`, `vecB`, `oneB`) carry three window regions past the base
ones (`winRs w sz`): `sz` bytes at offset `o` of the steps (region 6), of the cursors (7) and of the
block being filled (8, born). `WinAt c g w sz blk o` says the ghosts `w`, `w + 1`, `w + 2` are
those windows and they lie in the cursors' `8 n` bytes.

- `BaseG`: the base regions' ghosts (`cut_ghosts`), kept by an edge that does not give them;
- `win_regions`: a loop cut's nine regions;
- `fresh_win`: the windows are fresh at an edge into a loop cut (`Fresh2` from region 6);
- `regsOk_win`: a loop cut's regions are `RegsOk` (clean, or in the block);
- `win_heap`, `cov_win`: a leaf's writes to the block's window are heapish, so they need no dirty
  range at the next cut;
- `RtNow.leaf_win`: the runtime after a loop's leaf, which writes in the frame and the block's window;
- `On.cut_win`: a loop cut's regions are the run's.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Own

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

@[expose] public section

variable {A : Type}

/-- The base regions' ghosts: the frame, the result, the prediction, the GOT slots, `LOW`. -/
structure BaseG [Kraken.Labels] (c : Call A) (g : Nat → BitVec 64) : Prop where
  g17 : g 17 = c.base
  rdi : g Reg64.rdi.idx = c.out
  rsi : g Reg64.rsi.idx = c.pr
  g18 : g 18 = gotAddr "malloc"
  g19 : g 19 = gotAddr "free"
  g20 : g 20 = addrOf ownLowLabel

/-- The windows at ghosts `w`, `w + 1`, `w + 2`: `sz` bytes at offset `o` of the steps, the
cursors and the block `blk`, inside the cursors' `8 n` bytes. -/
structure WinAt [Kraken.Labels] (c : Call A) (g : Nat → BitVec 64) (w sz : Nat) (blk : BitVec 64)
    (o : Nat) : Prop where
  win : Win c g w blk (BitVec.ofNat 64 o)
  pos : 0 < sz
  le : o + sz ≤ c.blk

end

public section

variable {A : Type} {c : Call A}

section
variable [Kraken.Labels]

/-- An edge keeps the base ghosts it does not give. -/
theorem BaseG.keep {g g' : Nat → BitVec 64} (h : BaseG c g)
    (hk : ∀ j ∈ [17, Reg64.rdi.idx, Reg64.rsi.idx, 18, 19, 20], g' j = g j) : BaseG c g' :=
  ⟨by rw [hk 17 (by simp)]; exact h.g17, by rw [hk _ (by simp)]; exact h.rdi,
    by rw [hk _ (by simp)]; exact h.rsi, by rw [hk 18 (by simp)]; exact h.g18,
    by rw [hk 19 (by simp)]; exact h.g19, by rw [hk 20 (by simp)]; exact h.g20⟩

/-- A loop cut's regions. -/
theorem win_regions {B : Cut2} {w sz : Nat} (hrs : B.rs = baseRs ++ winRs w sz)
    {g : Nat → BitVec 64} (hb : BaseG c g) :
    B.regions g = [(c.base, frameSize + 8), (c.out, 16), (c.pr, 96), (gotAddr "malloc", 8),
      (gotAddr "free", 8), (addrOf ownLowLabel, 4), (g w, sz), (g (w + 1), sz), (g (w + 2), sz)] := by
  simp only [Cut.regions, hrs, baseRs, winRs, List.cons_append, List.nil_append, List.map_cons,
    List.map_nil, hb.g17, hb.rdi, hb.rsi, hb.g18, hb.g19, hb.g20]

/-- A window of the block is in the block. -/
theorem WinAt.within {g : Nat → BitVec 64} {w sz : Nat} {blk : BitVec 64} {o : Nat}
    (hw : WinAt c g w sz blk o) {σ' : RtState} {bl : List (BitVec 64 × Nat)} {d : MachineData}
    (hrt : RtNow c σ' bl d) (hq : (blk, c.blk) ∈ bl) : Within (g (w + 2)) sz (blk, c.blk) := by
  rw [hw.win.2.2]
  exact within_of (hrt.handed _ hq).2.1 hw.le hw.pos

end

section
variable [Kraken.Labels] (he : Entry c)
include he

/-- The steps' window is clean. -/
theorem WinAt.dcur {g : Nat → BitVec 64} {w sz : Nat} {blk : BitVec 64} {o : Nat}
    (hw : WinAt c g w sz blk o) : Clean c (g w) sz := by
  rw [hw.win.1]; exact dcur_win he hw.le hw.pos

/-- The cursors' window is clean. -/
theorem WinAt.curs {g : Nat → BitVec 64} {w sz : Nat} {blk : BitVec 64} {o : Nat}
    (hw : WinAt c g w sz blk o) : Clean c (g (w + 1)) sz := by
  rw [hw.win.2.1]; exact curs_win he hw.le hw.pos

/-- The base regions are clean, of positive size. -/
theorem base_list_clean :
    ∀ r < 6, ∀ b n, ([(c.base, frameSize + 8), (c.out, 16), (c.pr, 96), (gotAddr "malloc", 8),
      (gotAddr "free", 8), (addrOf ownLowLabel, 4)] : List (BitVec 64 × Nat))[r]? = some (b, n) →
      Clean c b n ∧ 0 < n := by
  intro r hr b n hb
  match r, hr, hb with
  | 0, _, hb => cases hb; exact ⟨he.frame_clean, by decide⟩
  | 1, _, hb => cases hb; exact ⟨he.out_clean, by decide⟩
  | 2, _, hb => cases hb; exact ⟨he.pred_clean, by decide⟩
  | 3, _, hb => cases hb; exact ⟨he.got_clean (by decide), by decide⟩
  | 4, _, hb => cases hb; exact ⟨he.got_clean (by decide), by decide⟩
  | 5, _, hb => cases hb; exact ⟨he.low_clean, by decide⟩

/-- **The windows are fresh** at an edge into a loop cut: the steps' and the cursors' windows are
clean and read-only, the block's is in the block, heapish, born. -/
theorem fresh_win {B : Cut2} {w sz : Nat} (hrs : B.rs = baseRs ++ winRs w sz)
    (hro : B.ro = baseRo ++ [6, 7]) (hborn : B.born = [8]) {g' : Nat → BitVec 64}
    (hb : BaseG c g') {blk : BitVec 64} {o : Nat} (hw : WinAt c g' w sz blk o) {σ' : RtState}
    {bl : List (BitVec 64 × Nat)} {d : MachineData} (hrt : RtNow c σ' bl d)
    (hq : (blk, c.blk) ∈ bl) (hk : c.fr.Keeps d) : Fresh2 c.m0 d (Out c) B g' 6 := by
  have hreg := win_regions hrs hb
  have cD := hw.dcur he
  have cC := hw.curs he
  have hW := hw.within hrt hq
  have hin := hrt.within hq hW
  have hpos := hw.pos
  -- every region but the block's window is clean
  have hcl : ∀ r < 8, ∀ b n, (B.regions g')[r]? = some (b, n) → Clean c b n ∧ 0 < n := by
    intro r hr b n hbn
    rw [hreg] at hbn
    by_cases h6 : r < 6
    · refine base_list_clean he r h6 b n ?_
      rw [← hbn]
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rcases (show r = 6 ∨ r = 7 by omega) with rfl | rfl
      · cases hbn; exact ⟨cD, hpos⟩
      · cases hbn; exact ⟨cC, hpos⟩
  have apB : ∀ r2 b2 n2, r2 ≠ 8 → (B.regions g')[r2]? = some (b2, n2) →
      Apart (g' (w + 2)) sz b2 n2 := fun r2 b2 n2 hne hb2 => by
    have hr2 : r2 < 9 := by have := regions_lt (B := B.toCut) hb2; rw [hrs] at this; simpa [baseRs, winRs] using this
    obtain ⟨hc2, hn2⟩ := hcl r2 (by omega) b2 n2 hb2
    exact within_apart hrt hq hW hpos hc2 hn2
  have hro' : ∀ r, r ∈ B.ro ↔ r ∈ [2, 3, 4, 5, 6, 7] := fun r => by rw [hro]; rfl
  intro r hr b n hbn
  have hr9 : r < 9 := by have := regions_lt (B := B.toCut) hbn; rw [hrs] at this; simpa [baseRs, winRs] using this
  -- the other region of an apart pair, not read-only: the frame, the result, the block's window
  have other : ∀ r2 b2 n2, (B.regions g')[r2]? = some (b2, n2) → r2 ∉ B.ro →
      (b2, n2) = (c.base, frameSize + 8) ∨ (b2, n2) = (c.out, 16) ∨ r2 = 8 := fun r2 b2 n2 hb2 hn => by
    have hr2 : r2 < 9 := by have := regions_lt (B := B.toCut) hb2; rw [hrs] at this; simpa [baseRs, winRs] using this
    rw [hro'] at hn
    rw [hreg] at hb2
    match r2, hr2, hb2, hn with
    | 0, _, hb2, _ => cases hb2; exact .inl rfl
    | 1, _, hb2, _ => cases hb2; exact .inr (.inl rfl)
    | 8, _, _, _ => exact .inr (.inr rfl)
    | 2, _, _, hn => exact absurd (by decide) hn
    | 3, _, _, hn => exact absurd (by decide) hn
    | 4, _, _, hn => exact absurd (by decide) hn
    | 5, _, _, hn => exact absurd (by decide) hn
    | 6, _, _, hn => exact absurd (by decide) hn
    | 7, _, _, hn => exact absurd (by decide) hn
  have hnb : ∀ r, r ≠ 8 → r ∉ B.born := fun r h hr => by rw [hborn] at hr; simp at hr; omega
  rw [hreg] at hbn
  match r, hr, hr9, hbn with
  | 6, _, _, hbn =>
    cases hbn
    have hd := dcur_apart he hw.le hpos
    rw [← hw.win.1] at hd
    refine ⟨fun i hi => cD.mapped hk i hi, cD.1, fun r2 b2 n2 hne hb2 hro2 => ?_,
      fun _ => cD.2.2, fun h => absurd h (hnb 6 (by decide))⟩
    have hro2 : r2 ∉ B.ro := hro2.resolve_left (by rw [hro']; decide)
    rcases other r2 b2 n2 hb2 hro2 with h | h | rfl
    · cases h; exact hd.1
    · cases h; exact hd.2
    · rw [hreg] at hb2; cases hb2
      exact Apart.symm' (apB 6 _ _ (by decide) (by rw [hreg]; rfl))
  | 7, _, _, hbn =>
    cases hbn
    have hd := curs_apart he hw.le hpos
    rw [← hw.win.2.1] at hd
    refine ⟨fun i hi => cC.mapped hk i hi, cC.1, fun r2 b2 n2 hne hb2 hro2 => ?_,
      fun _ => cC.2.2, fun h => absurd h (hnb 7 (by decide))⟩
    have hro2 : r2 ∉ B.ro := hro2.resolve_left (by rw [hro']; decide)
    rcases other r2 b2 n2 hb2 hro2 with h | h | rfl
    · cases h; exact hd.1
    · cases h; exact hd.2
    · rw [hreg] at hb2; cases hb2
      exact Apart.symm' (apB 7 _ _ (by decide) (by rw [hreg]; rfl))
  | 8, _, _, hbn =>
    cases hbn
    have hnwq := (hrt.handed _ hq).2.1
    obtain ⟨hW1, hW2⟩ := hW
    unfold NoWrap at hnwq ⊢
    refine ⟨fun i hi => (hin i hi).2.2, by simp only at hW2 hnwq; omega,
      fun r2 b2 n2 hne hb2 _ => apB r2 b2 n2 hne hb2, fun h => absurd (by rw [hborn]; simp) h,
      fun _ i hi => ?_⟩
    rcases (hin i hi).1 with h | h
    · exact .inl (.inl h)
    · exact .inr (Option.isNone_iff_eq_none.mp h)

end

section
variable [Host]

/-- **A loop cut's regions are `RegsOk`**: the base ones and the steps' and cursors' windows clean,
the block's window in the block. -/
theorem regsOk_win (he : Entry c) {B : Cut2} {w sz : Nat} (hrs : B.rs = baseRs ++ winRs w sz)
    {g : Nat → BitVec 64} (hb : BaseG c g) {blk : BitVec 64} {o : Nat} (hw : WinAt c g w sz blk o)
    {σ' : RtState} {bl : List (BitVec 64 × Nat)} {d d' : MachineData} (hrt : RtNow c σ' bl d)
    (hq : (blk, c.blk) ∈ bl) {k : Nat} : RegsOk c bl (B.envAt k g d') := fun r b n hbn => by
  change (B.regions g)[r]? = some (b, n) at hbn
  rw [win_regions hrs hb] at hbn
  have hr9 : r < 9 := by
    by_contra h
    rw [List.getElem?_eq_none (by simp; omega)] at hbn
    cases hbn
  by_cases h6 : r < 6
  · refine .inl (base_list_clean he r h6 b n ?_).1
    rw [← hbn]
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rcases (show r = 6 ∨ r = 7 ∨ r = 8 by omega) with rfl | rfl | rfl
    · cases hbn; exact .inl (hw.dcur he)
    · cases hbn; exact .inl (hw.curs he)
    · cases hbn; exact .inr ⟨_, hq, hw.within hrt hq⟩

end

/-! ## Writes to the block's window -/

section
variable [Kraken.Labels]

/-- **A write to the block's window is heapish.** -/
theorem win_heap {E : Env} {b : BitVec 64} {sz : Nat} (hE : E.regions[8]? = some (b, sz))
    {σ' : RtState} {bl : List (BitVec 64 × Nat)} {d : MachineData} (hrt : RtNow c σ' bl d)
    {q : BitVec 64 × Nat} (hq : q ∈ bl) (hW : Within b sz q) {a : BitVec 64}
    (h : InLim E [(8, 0, sz)] a) : Heapish c a := by
  obtain ⟨q', hq', b', sz', hb', h1, h2⟩ := h
  rw [List.mem_singleton] at hq'
  subst hq'
  rw [hE] at hb'
  cases hb'
  obtain ⟨i, hi, rfl⟩ := addr_of_range (n := sz) (by simpa using h1) h2
  exact (hrt.within hq hW i hi).1

/-- **A loop leaf's writes are covered**: the frame's by the next cut's dirty range, the block
window's by the heap. -/
theorem cov_win {E E' : Env} {sz : Nat} {l : List (Nat × Nat × Nat)}
    (hl : ∀ a, InLim E [(0, 0, frameSize)] a → InLim E' l a)
    {b : BitVec 64} (hE : E.regions[8]? = some (b, sz))
    {σ' : RtState} {bl : List (BitVec 64 × Nat)} {d : MachineData} (hrt : RtNow c σ' bl d)
    {q : BitVec 64 × Nat} (hq : q ∈ bl) (hW : Within b sz q) {H : BitVec 64 → Prop}
    (hH : ∀ a, Heapish c a → H a) :
    ∀ a, InLim E ([(0, 0, frameSize)] ++ [(0, 0, frameSize), (8, 0, sz)]) a ∨ Heapish c a →
      InLim E' l a ∨ H a := by
  intro a h
  rcases h with ⟨q', hq', hr⟩ | h
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl | rfl
    · exact .inl (hl a ⟨_, List.mem_singleton_self _, hr⟩)
    · exact .inl (hl a ⟨_, List.mem_singleton_self _, hr⟩)
    · exact .inr (hH _ (win_heap hE hrt hq hW ⟨_, List.mem_singleton_self _, hr⟩))
  · exact .inr (hH _ h)

end

/-! ## The measure and the aliases -/

/-- A later phase has a lower measure. -/
theorem ph_lt {j j' : Nat} (h : j < j') (hj' : j' ≤ 9) {x : Nat} (hx : x ≤ 2 ^ 64) (y : Nat) :
    ph j' + x < ph j + y := by
  have hN : 2 ^ 64 < 2 ^ 66 := Nat.pow_lt_pow_right (by decide) (by decide)
  show (9 - j') * 2 ^ 66 + x < (9 - j) * 2 ^ 66 + y
  generalize 2 ^ 66 = N at hN ⊢
  generalize 2 ^ 64 = M at hN hx
  have : (9 - j') * N + N ≤ (9 - j) * N := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- A later phase has a lower measure (into a cut without a loop). -/
theorem ph_lt0 {j j' : Nat} (h : j < j') (hj' : j' ≤ 9) (y : Nat) : ph j' < ph j + y := by
  have := ph_lt (x := 0) h hj' (Nat.zero_le _) y
  rwa [Nat.add_zero] at this

/-- A loop's next turn has a lower measure. -/
theorem ph_loop (j : Nat) {x x' : Nat} (h : x < x') (hx' : x' ≤ 2 ^ 64) :
    ph j + (2 ^ 64 - x') < ph j + (2 ^ 64 - x) :=
  Nat.add_lt_add_left (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le h hx') h) _

section
variable [Host] {k : Nat}

omit [Host] in
/-- A loop cut's region `6 + i` is its window ghost `w + i`. -/
theorem win_get {B : Cut2} {w sz : Nat} (hrs : B.rs = baseRs ++ winRs w sz) (g : Nat → BitVec 64)
    {i : Nat} (hi : i < 3) : (B.regions g)[6 + i]? = some (g (w + i), sz) := by
  rw [Cut.regions_get, hrs]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> rfl

/-- An alias `p + j` of a region whose base is `g p + g j`. -/
theorem alias_add {B : Cut2} {g : Nat → BitVec 64} {d : MachineData} {p j r n : Nat}
    {b : BitVec 64} (hreg : (B.regions g)[r]? = some (b, n)) (hb : b = g p + g j) :
    (Sym.bin .add .W64 (.var p) (.var j)).eval (B.envAt k g d) =
      (B.envAt k g d).base r + BitVec.ofInt 64 0 := by
  rw [Env.base_eq (show (B.envAt k g d).regions[r]? = some (b, n) from hreg), hb,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  show BinOp.apply .add .W64 (g p) (g j) = _
  simp only [BinOp.apply, low_W64, ext_W64]

/-- An alias `p + 8 j` of a region whose base is `g p + 8 g j`. -/
theorem alias_at8 {B : Cut2} {g : Nat → BitVec 64} {d : MachineData} {p j r n : Nat}
    {b : BitVec 64} (hreg : (B.regions g)[r]? = some (b, n)) (hb : b = g p + g j * 8#64) :
    (at8 p (.var j)).eval (B.envAt k g d) = (B.envAt k g d).base r + BitVec.ofInt 64 0 := by
  rw [Env.base_eq (show (B.envAt k g d).regions[r]? = some (b, n) from hreg), hb,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  show BinOp.apply .add .W64 (g p) (BinOp.apply .mul .W64 (g j) (BitVec.ofNat 64 8)) = _
  simp only [BinOp.apply, low_W64, ext_W64]

/-- **The aliases of a vector loop's cut**: the windows at byte offset ghost `j`. -/
theorem aliases_add {B : Cut2} {w sz j blk : Nat} (hrs : B.rs = baseRs ++ winRs w sz)
    (hal : B.aliases = [(.bin .add .W64 (.var 24) (.var j), 6, 0),
      (.bin .add .W64 (.var 23) (.var j), 7, 0), (.bin .add .W64 (.var blk) (.var j), 8, 0)])
    {g : Nat → BitVec 64} (h1 : g w = g 24 + g j) (h2 : g (w + 1) = g 23 + g j)
    (h3 : g (w + 2) = g blk + g j) {d : MachineData} :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rw [hal] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact alias_add (win_get hrs g (i := 0) (by decide)) h1
  · exact alias_add (win_get hrs g (i := 1) (by decide)) h2
  · exact alias_add (win_get hrs g (i := 2) (by decide)) h3

/-- **The aliases of a scalar loop's cut** (or `B`'s vector loop): the windows at entry ghost `j`. -/
theorem aliases_at8 {B : Cut2} {w sz j blk : Nat} (hrs : B.rs = baseRs ++ winRs w sz)
    (hal : B.aliases = [(at8 24 (.var j), 6, 0), (at8 23 (.var j), 7, 0), (at8 blk (.var j), 8, 0)])
    {g : Nat → BitVec 64} (h1 : g w = g 24 + g j * 8#64) (h2 : g (w + 1) = g 23 + g j * 8#64)
    (h3 : g (w + 2) = g blk + g j * 8#64) {d : MachineData} :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rw [hal] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact alias_at8 (win_get hrs g (i := 0) (by decide)) h1
  · exact alias_at8 (win_get hrs g (i := 1) (by decide)) h2
  · exact alias_at8 (win_get hrs g (i := 2) (by decide)) h3

end

/-! ## The windows' ghosts -/

section
variable [Kraken.Labels]

theorem eval_addv (E : Env) (p : Nat) (s : Sym) :
    (Sym.bin .add .W64 (.var p) s).eval E = E.vars p + s.eval E := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]

theorem eval_at8 (E : Env) (p : Nat) (s : Sym) : (at8 p s).eval E = E.vars p + s.eval E * 8#64 := by
  simp only [at8, Sym.eval, BinOp.apply, low_W64, ext_W64]

end

/-- An entry's byte offset: `i * 8` as `8 i`. -/
theorem mul8 (i : BitVec 64) (h : 8 * i.toNat < 2 ^ 64) : i * 8#64 = BitVec.ofNat 64 (8 * i.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
    show 8 % 2 ^ 64 = 8 from rfl, Nat.mul_comm, Nat.mod_eq_of_lt h]

/-! ## The cursors' count -/

/-- A mask of the bits `m` to `k - 1` keeps the multiple of `2 ^ m` below. -/
theorem and_mask (x k m : Nat) (hm : m ≤ k) (hx : x < 2 ^ k) :
    x &&& (2 ^ k - 2 ^ m) = 2 ^ m * (x / 2 ^ m) := by
  have hs : 2 ^ k - 2 ^ m = 2 ^ m * (2 ^ (k - m) - 1) := by
    rw [Nat.mul_sub, Nat.mul_one, ← Nat.pow_add, Nat.add_sub_cancel' hm]
  rw [hs]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul,
    Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
  by_cases hi : m ≤ i
  · rw [Nat.sub_add_cancel hi]
    by_cases hk : i < k
    · simp [hi, show i - m < k - m by omega]
    · have : x.testBit i = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this]
  · simp [hi]

section
variable [Kraken.Labels] {E : Env} {n : Nat}

/-- `8 n`, `malloc`'s argument. -/
theorem eval_n8 (h : E.vars 22 = BitVec.ofNat 64 n) (hn : n < 2 ^ 60) :
    (n8S.eval E).toNat = 8 * n := by
  show (BinOp.apply .mul .W64 (E.vars 22) (BitVec.ofNat 64 8)).toNat = _
  simp only [BinOp.apply, low_W64, ext_W64, h, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), show 8 % 2 ^ 64 = 8 from rfl,
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- `64 ⌊n / 8⌋`, the vector loop's end over `A`. -/
theorem eval_endA (h : E.vars 22 = BitVec.ofNat 64 n) (hn : n < 2 ^ 60) :
    endAS.eval E = BitVec.ofNat 64 (64 * (n / 8)) := by
  show BinOp.apply .and .W64 (BitVec.ofNat 64 9223372036854775744) (n8S.eval E) = _
  have h8 := eval_n8 h hn
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, h8, BitVec.toNat_ofNat]
  rw [show 9223372036854775744 % 2 ^ 64 = 2 ^ 63 - 2 ^ 6 from rfl, Nat.land_comm,
    and_mask _ _ _ (by decide) (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- `8 ⌊n / 8⌋`, as `n & 0x0fff_ffff_ffff_fff8`. -/
theorem eval_n8floor (h : E.vars 22 = BitVec.ofNat 64 n) (hn : n < 2 ^ 60) :
    n8floorS.eval E = BitVec.ofNat 64 (8 * (n / 8)) := by
  show BinOp.apply .and .W64 (E.vars 22) (BitVec.ofNat 64 1152921504606846968) = _
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, h, BitVec.toNat_ofNat]
  rw [show 1152921504606846968 % 2 ^ 64 = 2 ^ 60 - 2 ^ 3 from rfl,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), and_mask _ _ _ (by decide) hn,
    show 2 ^ 3 = 8 from rfl, Nat.mod_eq_of_lt (by omega)]

/-- `8 ⌊n / 8⌋`, as `0x0fff_ffff_ffff_fff8 & n`. -/
theorem eval_endB (h : E.vars 22 = BitVec.ofNat 64 n) (hn : n < 2 ^ 60) :
    endBS.eval E = BitVec.ofNat 64 (8 * (n / 8)) := by
  rw [← eval_n8floor h hn]
  show BinOp.apply .and .W64 _ _ = BinOp.apply .and .W64 _ _
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_comm]

end

/-! ## Writes an edge's check bounds -/

theorem edgeOk2_within {σ : List (Nat × Sym)} {A0 B : Cut2} {p : Nat} {S : SState}
    {lim : List (Nat × Nat × Nat)} (h : edgeOk2 σ A0 B p S lim = true) :
    writesWithin S lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact h.1.1.2

theorem callOk2_within {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {resM : List (Nat × Nat × Nat)} {A0 B : Cut2} {p : Nat} {S : SState}
    {lim clim cp : List (Nat × Nat × Nat)} (h : callOk2 σ res resM A0 B p S lim clim cp = true) :
    writesWithin S lim = true := by
  simp only [callOk2, Bool.and_eq_true] at h
  exact h.1.1.1.1.2

/-! ## Edges into a loop cut -/

/-- `σ` gives no ghost below all of its own. -/
theorem lookup_lt {σ : List (Nat × Sym)} {m : Nat} (h : ∀ q ∈ σ, m ≤ q.1) {j : Nat} (hj : j < m) :
    σ.lookup j = none := by
  induction σ with
  | nil => rfl
  | cons q t ih =>
    have hq := h q (List.mem_cons_self ..)
    simp only [List.lookup, show (j == q.1) = false from by simp only [beq_eq_false_iff_ne]; omega]
    exact ih fun q' hq' => h q' (List.mem_cons_of_mem _ hq')

/-- A ghost below every one `σ` gives is kept. -/
theorem gOf_lt [Kraken.Labels] {σ : List (Nat × Sym)} {m : Nat} (h : ∀ q ∈ σ, m ≤ q.1) {j : Nat}
    (hj : j < m) (env : Env) : gOf σ env j = env.vars j :=
  gOf_keep' (lookup_lt h hj)

section
variable [Host] {k : Nat}

/-- The base ghosts at a cut. -/
theorem BaseG.of {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    (hlab : B.labels = baseLabels) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) H B P g st c.fr.rel) : BaseG c g :=
  let ⟨h1, h2, h3, h4, h5, h6⟩ := cut_ghosts hrs hlab hA
  ⟨h1, h2, h3, h4, h5, h6⟩

omit [Host] in
/-- An edge whose ghosts are all from `21` keeps the base ghosts. -/
theorem BaseG.gOf [Kraken.Labels] {g : Nat → BitVec 64} (hb : BaseG c g) {σ : List (Nat × Sym)}
    (hσ : ∀ q ∈ σ, 21 ≤ q.1) {env : Env} (henv : env.vars = g) : BaseG c (gOf σ env) :=
  hb.keep fun j hj => by
    rw [gOf_lt hσ (by simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> decide), henv]

/-- **The runtime after a loop's leaf**: its writes are in the frame and the block's window. -/
theorem RtNow.leaf_win (he : Entry c) {B : Cut2} {w sz : Nat} (hrs : B.rs = baseRs ++ winRs w sz)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 frameSize (Out c) H B P g st c.fr.rel)
    {σ' : RtState} {bl : List (BitVec 64 × Nat)} (hrt : RtNow c σ' bl st.data) {blk : BitVec 64}
    {o : Nat} (hw : WinAt c g w sz blk o) (hq : (blk, c.blk) ∈ bl) {S : SState} {d' : MachineData}
    (hm : Match (B.envAt k g st.data) S d')
    (hW : writesWithin S [(0, 0, frameSize), (8, 0, sz)] = true) : RtNow c σ' bl d' := by
  refine RtNow.leaf hA hrt hm hW fun q hq' b n hb => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
  rcases hq' with rfl | rfl
  · exact frame_writes he hrs hA hrt _ (List.mem_singleton_self _) b n hb
  · have h8 : (B.envAt k g st.data).regions[8]? = some (g (w + 2), sz) := win_get hrs g (i := 2) (by decide)
    rw [h8] at hb
    cases hb
    refine ⟨le_refl _, writes_safe he hrs hA hrt (.inr (.inr fun b n hb => ?_)) h8⟩
    rw [h8] at hb
    cases hb
    exact ⟨_, hq, hw.within hrt hq⟩

/-- **A leaf at a loop cut**: `At2.next` with the windows fresh, their aliases and the spills'
alignment. -/
theorem At2.next_win (he : Entry c) {A0 B : Cut2} {H H' : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) H A0 P g st c.fr.rel) {S : SState}
    (hm : Match (A0.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A0 B 6 S lim = true)
    {w sz : Nat} (hrs : B.rs = baseRs ++ winRs w sz) (hro : B.ro = baseRo ++ [6, 7])
    (hborn : B.born = [8]) (hbd : B.bounds = spillAligned)
    (hbg : BaseG c (gOf σ (A0.envAt k g st.data))) {blk : BitVec 64} {o : Nat}
    (hw : WinAt c (gOf σ (A0.envAt k g st.data)) w sz blk o) {σ' : RtState}
    {bl : List (BitVec 64 × Nat)} (hrt : RtNow c σ' bl st'.data) (hq : (blk, c.blk) ∈ bl)
    (hk : c.fr.Keeps st'.data)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A0.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A0.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hcov : ∀ a, InLim (A0.envAt k g st.data) (A0.dirty ++ lim) a ∨ H g a →
      InLim (B.envAt k (gOf σ (A0.envAt k g st.data)) st'.data) B.dirty a ∨
        H' (gOf σ (A0.envAt k g st.data)) a)
    (hP : P' (gOf σ (A0.envAt k g st.data)) st'.data) :
    At2 k c.m0 frameSize (Out c) H' B P' (gOf σ (A0.envAt k g st.data)) st' c.fr.rel :=
  At2.next hA hm hpc hok (fresh_win he hrs hro hborn hbg hw hrt hq hk) hal
    (by rw [hbd]; exact align_ok he (reg0_of hrs hbg.g17)) hcov hP

/-- **The regions of a loop's cut are the run's**: the steps' and the cursors' windows to read, the block's to write. -/
theorem On.cut_win {ρ : RunCfg} (hρ : On ρ c) (he : Entry c) {B : Cut2} {w sz j : Nat} (hrs : B.rs = baseRs ++ winRs w sz)
    (hlab : B.labels = baseLabels) (hro : B.ro = baseRo ++ [6, 7]) (hdirty : B.dirty = [(0, 0, frameSize)])
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) (heap c j) B P g st c.fr.rel) {blk : BitVec 64} {o : Nat} (hw : WinAt c g w sz blk o)
    {σ' : RtState} {bl : List (BitVec 64 × Nat)} (hrt : RtNow c σ' bl st.data) (hq : (blk, c.blk) ∈ bl) :
    B.In (ρ.Rd st.data.dmem) (ρ.Wr st.data.dmem) g := by
  refine hρ.cut he hrs hlab (fun r h => by rw [hro]; exact List.mem_append_left _ h) hA fun r h6 b n hb i hi => ?_
  have hle := hw.le
  simp only [Call.blk] at hle
  have hc := nn_le_cl c
  have hd := nn_le_dl c
  rw [win_regions hrs (BaseG.of hrs hlab hA)] at hb
  match r, h6, hb with
  | 6, _, hb =>
    cases hb
    exact ⟨by rw [hw.win.1, addr_add]; exact hρ.dcur _ _ (inRange_of_lt _ (by omega)), fun h => absurd (by rw [hro]; decide) h⟩
  | 7, _, hb =>
    cases hb
    exact ⟨by rw [hw.win.2.1, addr_add]; exact hρ.curs _ _ (inRange_of_lt _ (by omega)), fun h => absurd (by rw [hro]; decide) h⟩
  | 8, _, hb =>
    cases hb
    exact (hρ.window (cut_same he hrs hA fun q hq => .inl (by rw [hdirty] at hq; exact List.mem_singleton.mp hq)) hrt hq
      (hw.within hrt hq) i hi).imp_right fun h _ => h
  | r + 9, _, hb => simp at hb

end

end

end ProverX64V3Clmul.Execute.SegRun.Own
