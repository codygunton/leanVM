module

public import ProverX64V3Clmul.Whir.Project.Body.PatFacts

/-!
# The closure of `Terms::project`: the facts at the cuts of the patterns' pass

- `AtPt`: before pattern `p` of sweep `s`. `AtB`: pattern `p` at block `h`, the projection `P`. `AtD`: its dot after `m` packs of eight words.
- `AtSw.num`: a sweep's numbers. `gOf_out`: an edge keeps the ghosts that it does not set.
- `goodB` …: what `Good` asks of these cuts.
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk
open ProverX64V3Clmul.Whir.ChunkWalk
open ProverX64V3Clmul.Whir.InduceBasis (xs xs_congr wd)
open ProverAsm.Model.Whir.StackOpen (Projection lowDot)
open ProverAsm.Contract.Whir (pairs8)
open ProverAsm.Field.Lanes (red pl ph)

/-- An address, by its number. -/
macro "adr" : tactic => `(tactic| (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

@[expose] public section

section
variable [Kraken.Labels] (y : Project.Lay) (t : Nat) (o : BitVec 64) (b : Pt)

/-- **Before pattern `p`** of sweep `s`. -/
structure AtPt (s p : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  rg : AtRg y t o b s (PP y t s p) g d
  hp : p < y.P
  v116 : (g 116).toNat = p

/-- **Pattern `p` at block `h`**, with the projection `P`. -/
structure AtB (s p h : Nat) (P : Projection) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  rg : AtRg y t o b s P g d
  hp : p < y.P
  lo : sLo s ≤ h
  hi : h < sHi y t s
  v106 : g 106 = b.d + BitVec.ofNat 64 (32 * p + 8)
  v110 : (g 110).toNat = p + 1
  v118 : (g 118).toNat = h
  v119 : g 119 = y.pp + BitVec.ofNat 64 (120 * p)
  v120 : g 120 = b.d + BitVec.ofNat 64 (32 * p)
  v121 : (g 121).toNat = p * len y t

/-- Limb `l` of the dot's first `n` products, `f` a half of a product. -/
def ps (p h l : Nat) (f : BitVec 64 → BitVec 64 → BitVec 64) (n : Nat) : BitVec 64 := xs (fun i ↦ f (limb ((y.pat p).low.getD i 0) l) ((bk y t h).getD i 0).lane.toBitVec) n

/-- The place of block `h`'s words. -/
def bA (h : Nat) : BitVec 64 := y.sp + BitVec.ofNat 64 (8 * (w1 y t + 1024 * h))

/-- **The dot after `m` packs.** -/
structure AtD (s p h : Nat) (P : Projection) (m : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  at_ : AtB y t o b s p h P g d
  hm : m < 128
  v125 : g 125 = y.wps p + BitVec.ofNat 64 (192 * m + 160)
  v126 : g 126 = bA y t h
  v127 : (g 127).toNat = m
  v128 : (g 128).toNat = 128 - m
  v129 : g 129 = y.wps p + BitVec.ofNat 64 (192 * m)
  v130 : g 130 = bA y t h + BitVec.ofNat 64 (64 * m)
  sum : ∀ l < 3, g (133 + 4 * l) ^^^ g (131 + 4 * l) = ps y t p h l pl (8 * m) ∧ g (134 + 4 * l) ^^^ g (132 + 4 * l) = ps y t p h l ph (8 * m)

end

/-- The ghosts that a block's steps keep. -/
def keepL : List Nat := [106, 110, 113, 114, 115, 117, 118, 119, 120, 121]
def keeps (σ : List (Nat × Sym)) : Bool := σ.all fun p ↦ Nat.ble 93 p.1 && !keepL.contains p.1

end

public section

section
variable {σ : List (Nat × Sym)} {E : Env}

theorem gOf_out [Kraken.Labels] {j : Nat} (h : ∀ p ∈ σ, p.1 ≠ j) : gOf σ E j = E.vars j := by
  show (sv σ j).eval E = _
  unfold sv
  have : σ.lookup j = none := by
    rw [List.lookup_eq_none_iff]
    intro p hp
    have := h p hp
    simpa using Ne.symm this
  rw [this]; rfl

theorem keeps_out [Kraken.Labels] (h : keeps σ = true) {j : Nat} (hj : j < 93 ∨ j ∈ keepL) : gOf σ E j = E.vars j := by
  simp only [keeps, List.all_eq_true, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
  refine gOf_out fun p hp e ↦ ?_
  obtain ⟨h1, h2⟩ := h p hp
  rw [e] at h1 h2
  exact hj.elim (fun h ↦ by omega) h2

end

section
variable [Kraken.Labels] {y : Project.Lay} {t : Nat} {o : BitVec 64} {b : Pt} {s p h m : Nat} {P P' : Projection} {g g' : Nat → BitVec 64} {d d' : MachineData}

theorem AtRg.to (H : AtRg y t o b s P g d) (hg : ∀ j, j < 93 ∨ j ∈ [113, 114, 115, 117] → g' j = g j) (hj : Pj y t b P' d'.dmem) : AtRg y t o b s P' g' d' :=
  ⟨fun j h1 h2 ↦ (hg j (.inl h2)).trans (H.gh j h1 h2), H.lt, by rw [hg _ (.inr (by decide))]; exact H.v113, by rw [hg _ (.inr (by decide))]; exact H.v114,
    by rw [hg _ (.inr (by decide))]; exact H.v115, by rw [hg _ (.inr (by decide))]; exact H.v117, hj⟩

theorem AtB.to (H : AtB y t o b s p h P g d) (hg : ∀ j, j < 93 ∨ j ∈ keepL → g' j = g j) (hj : Pj y t b P' d'.dmem) : AtB y t o b s p h P' g' d' :=
  ⟨H.rg.to (fun j h ↦ hg j (h.imp_right fun h ↦ by revert h; simp only [keepL, List.mem_cons, List.not_mem_nil, or_false]; omega)) hj, H.hp, H.lo, H.hi, by rw [hg _ (.inr (by decide))]; exact H.v106,
    by rw [hg _ (.inr (by decide))]; exact H.v110, by rw [hg _ (.inr (by decide))]; exact H.v118, by rw [hg _ (.inr (by decide))]; exact H.v119, by rw [hg _ (.inr (by decide))]; exact H.v120,
    by rw [hg _ (.inr (by decide))]; exact H.v121⟩

omit [Kraken.Labels] in
/-- A sweep begins before the range's end. -/
theorem sw_num (hs : s < nS y t) : sLo s < sHi y t s ∧ sHi y t s ≤ len y t ∧ sHi y t s ≤ 32 * s + 32 ∧ sLo s = 32 * s := by
  unfold nS at hs; unfold sLo sHi; omega

end

/-! ## The regions -/

section
variable [Host] {x : Fx} {k kf ka kd : Nat} {y : Project.Lay} {t : Nat} {o : BitVec 64} {b : Pt} {s p h m : Nat} {P : Projection}

omit [Host] in
theorem dot_bl (hp : p < y.P) : Bl (five y t b) (b.d + BitVec.ofNat 64 (32 * p)) 32 := Bl.part (c := (b.d, 32 * y.P)) mem_d (by show _ ≤ 32 * y.P; omega) (by decide)

omit [Host] in
theorem q_lt (hp : p < y.P) (hh : h < Body.len y t) : p * Body.len y t + h < y.P * Body.len y t := by
  have : (p + 1) * Body.len y t ≤ y.P * Body.len y t := Nat.mul_le_mul_right _ hp
  rw [Nat.succ_mul] at this; omega

/-- **The cuts of a block with the pending dot alone.** -/
theorem goodB (T : Tk x k kf ka kd y t o) {B : Cut2} (hs : Walk.Shape { L0 with words := [] } [] [] [(120, 32)] B) (ha : B.aliases = [tagA] ++ jobA) :
    Good x k B (five y t b) (AtB y t o b s p h P) := T.good hs ha fun g d _ H ↦ ⟨H.rg.gh, by simp, by
  intro q hq; obtain rfl := List.mem_singleton.mp hq; show Bl _ (g 120) 32; rw [H.v120]; exact dot_bl H.hp, List.pairwise_singleton _ _, by
  intro q hq; obtain rfl := List.mem_singleton.mp hq; exact ⟨_, rfl, by decide, (BitVec.add_zero _).symm⟩⟩

/-- **The cuts without a region of the blocks.** -/
theorem good0 (T : Tk x k kf ka kd y t o) {B : Cut2} (hs : Walk.Shape { L0 with words := [] } [] [] [] B) (ha : B.aliases = [] ++ jobA) {F : (Nat → BitVec 64) → MachineData → Prop}
    (h : ∀ g d, F g d → Gh y t o b g) : Good x k B (five y t b) F := T.good hs ha fun g d _ H ↦ ⟨h g d H, by simp, by simp, List.Pairwise.nil, by simp⟩

/-! ## The data of a pattern -/

omit [Host] in
theorem objs_pat (hp : p < y.P) {q : BitVec 64 × List Nat} (hq : q ∈ [(y.pp + BitVec.ofNat 64 (120 * p + 32), [(y.cps p).toNat, (y.pat p).claims.length]),
    (y.pp + BitVec.ofNat 64 (120 * p + 80), [(y.wps p).toNat, 128]), (y.pp + BitVec.ofNat 64 (120 * p + 104), [(y.acs p).toNat, y.T.nBlocks]), (y.cps p, (y.pat p).claims)]) : q ∈ y.objs :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, List.mem_range.mpr hp, hq⟩)

theorem regs_pat (hp : p < y.P) {q : BitVec 64 × List UInt8} (hq : q ∈ [(y.wps p, pairs8 (y.pat p).low), (y.acs p, Project.Lay.bools (y.pat p).active.toList)]) : q ∈ y.regs :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, List.mem_range.mpr hp, hq⟩))

theorem regs_sp : (y.sp, y.stack.toList.flatMap K.toBytes) ∈ y.regs := List.mem_append_left _ (List.mem_append_left _ (by simp))
theorem regs_rep : (y.repp, Project.Lay.bools y.T.repeats.toList) ∈ y.regs := List.mem_append_left _ (List.mem_append_left _ (by simp))

/-- The pack's region: `192` bytes of the table. -/
theorem Tk.wpsIn (T : Tk x k kf ka kd y t o) (hp : p < y.P) (hm : m < 128) : In x.Rd (y.wps p + BitVec.ofNat 64 (192 * m)) 192 ∧ (y.pat p).low.size = 1024 := by
  obtain ⟨nL, hS⟩ := T.sh
  obtain ⟨h1, -, -⟩ := hS.pat p hp
  have hl : (pairs8 (y.pat p).low).length = 192 * 128 := by
    have e : pairs8 (y.pat p).low = (List.range ((y.pat p).low.size / 8)).flatMap fun g ↦ InducePacked.packBytes fun i ↦ (y.pat p).low.getD (8 * g + i) 0 := rfl
    rw [e, h1]; simp [List.length_flatMap, InduceBasis.length_packBytes]
  have := regIn T.inm T.rd (regs_pat hp (List.mem_cons_self ..)) (by rw [hl]; decide)
  rw [hl] at this
  exact ⟨this.part (by omega) (by decide), h1⟩

/-- The tags of the active blocks. -/
theorem Tk.acsIn (T : Tk x k kf ka kd y t o) (hp : p < y.P) {i : Nat} (hi : i < nB y) : In x.Rd (y.acs p + BitVec.ofNat 64 i) 1 ∧
    x.m0.dmem.get? (y.acs p + BitVec.ofNat 64 i) = some (if (y.pat p).active.getD i false then 1 else 0) := by
  obtain ⟨nL, hS⟩ := T.sh
  obtain ⟨-, h1, -⟩ := hS.pat p hp
  have hl : (Project.Lay.bools (y.pat p).active.toList).length = nB y := by simp [Project.Lay.bools, h1, nB]
  have hm := regs_pat hp (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have := regIn T.inm T.rd hm (by rw [hl]; omega)
  rw [hl] at this
  have h2 := bools_byte (T.inm.regs _ hm).2 (i := i) (by rw [Array.length_toList, h1]; exact hi)
  rw [ProverAsm.Model.Whir.Induce.array_getD_toList _ _ false] at h2
  exact ⟨this.part (by omega) (by decide), h2⟩

/-- A block's repeat tag. -/
theorem Tk.repIn (T : Tk x k kf ka kd y t o) (n : Nums y t) (hh : h < nRep y t) : In x.Rd (repP y t + BitVec.ofNat 64 h) 1 ∧
    x.m0.dmem.get? (repP y t + BitVec.ofNat 64 h) = some (if rep y t h then 1 else 0) := by
  have hl : (Project.Lay.bools y.T.repeats.toList).length = y.T.repeats.size := by simp [Project.Lay.bools]
  by_cases hr : hasRep y t
  swap
  · unfold nRep at hh; rw [ite_eq_right hr] at hh; omega
  have hr' : ln y t * nB y + hi y t ≤ y.T.repeats.size := hr
  have hh' : h < Body.len y t := by unfold nRep at hh; rwa [ite_eq_left hr] at hh
  have e1 := ((rep_tag n hh').1 hh).1
  have hlo := n.lohi
  unfold Body.len at hh'
  have e : repP y t + BitVec.ofNat 64 h = y.repp + BitVec.ofNat 64 (ln y t * nB y + lo y t + h) := by unfold repP; rw [ite_eq_left hr, shift_add]
  have := regIn T.inm T.rd regs_rep (by rw [hl]; omega)
  rw [hl] at this
  have h2 := bools_byte (T.inm.regs _ regs_rep).2 (i := ln y t * nB y + lo y t + h) (by rw [Array.length_toList]; omega)
  rw [ProverAsm.Model.Whir.Induce.array_getD_toList _ _ false] at h2
  rw [e, e1]
  exact ⟨this.part (by omega) (by decide), h2⟩

/-- A word of a block. -/
theorem Tk.blkIn (T : Tk x k kf ka kd y t o) (n : Nums y t) (hh : h < Body.len y t) : In x.Rd (bA y t h) 8192 ∧
    ∀ i < 1024, W8 x.m0.dmem (bA y t h + BitVec.ofNat 64 (8 * i)) ((bk y t h).getD i 0).lane.toBitVec := by
  obtain ⟨nL, hS⟩ := T.sh
  have hl : (y.stack.toList.flatMap K.toBytes).length = 8 * y.stack.size := by simp [List.length_flatMap, length_kBytes, Nat.mul_comm]
  have hb := (block_get n hS.low hh).2
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := n
  unfold Body.len at hh
  have hw : w1 y t + 1024 * h + 1024 ≤ y.stack.size := by unfold w1; omega
  have := regIn T.inm T.rd regs_sp (by rw [hl]; omega)
  rw [hl] at this
  refine ⟨this.part (by omega) (by decide), fun i hi ↦ ?_⟩
  have := stack_word (T.inm.regs _ regs_sp).1 (T.inm.regs _ regs_sp).2 (i := w1 y t + 1024 * h + i) (by omega)
  rw [hb i hi]
  unfold bA
  rwa [shift_add, ← Nat.mul_add]

/-- A word that the claim only reads. -/
theorem Hp.readW {d : MachineData} {new : List (BitVec 64 × Nat)} (hp : Hp x new d) (hx : Ok x) {a v : BitVec 64} {n i : Nat} (hi : In x.Rd a n) (h8 : i + 8 ≤ n) (h : W8 x.m0.dmem (a + BitVec.ofNat 64 i) v) :
    W8 d.dmem (a + BitVec.ofNat 64 i) v := h.same fun u hu ↦ by rw [shift_add]; exact hp.read hx (hi.2.2 _ (by omega))

end

/-! ## The tags' conditions -/

section
variable [Kraken.Labels] {env : Env} {r : Nat} {a : BitVec 64} {B : Bool}

theorem tag_eq (hb : env.base r = a) (h : env.mem0.get? a = some (if B then 1 else 0)) :
    (SBool.cmp .eq .W8 (.load r 0 1) (.lit 0)).eval env = !B ∧ (SBool.cmp .eq .W8 (.load r 0 1) (.lit 1)).eval env = B := by
  have hl := load1 (env := env) (r := r) (o := 0) (b := a) hb (by rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a]; exact h)
  simp only [SBool.eval, Sym.eval] at hl ⊢
  rw [hl]
  cases B <;> decide

omit [Kraken.Labels] in
theorem tag_w (h : W8 env.mem0 a (if B then 1#64 else 0#64)) : env.mem0.get? a = some (if B then 1 else 0) := by
  have := h 0 (by decide)
  rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at this
  rw [this]; cases B <;> rfl

end

end

end ProverX64V3Clmul.Whir.Project.Body
