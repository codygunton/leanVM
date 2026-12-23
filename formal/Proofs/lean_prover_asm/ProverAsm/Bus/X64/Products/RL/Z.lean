module

public import ProverAsm.Bus.X64.Products.RL.Step

/-!
# `gkr::prove_products_with`: `RL`'s windows placed by an alias

A cut of `RL` may hold a window, its own region 1 (region 26), in a block the part holds (`WinIn`).
A window an alias places (`RCX + RDX` at a tags' loop's cut, the block plus the offset at a slot's)
gets no new ghost from `σOf` on an edge from a cut that holds the same ghost: `σOf` keeps the
source's region on it. `zσ ws` is `σOf` with the window's ghost the alias's sum at each cut that
`ws` names (`winσ`). `zEdge`, `zOk` and `zLk` check a walk's edges and the ghosts it gives under
`zσ`; `z_edge` is such an edge, by `rl_fresh`: its writes in the source's window or `IN_TASK`'s
byte, the target's window new in its block (`fresh2_win`), the part's facts `X` carried. Parts b
(the slots' tags of each tree) and e (the slots' tags and the reduction) use it.
-/

namespace ProverAsm.Bus.X64.Products.RL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64
open R BIN

@[expose] public section

/-! ### The ghosts of an edge -/

/-- A window an alias places: at the cut at directive `i` (`.1`), its ghost `w` is ghost `a` plus
ghost `b` (`.2`). -/
abbrev ZWin := Nat × Nat × Nat × Nat

/-- Ghosts `σ` with the window's ghost `w` the sum of ghosts `a` and `b` after them. -/
def winσ (w a b : Nat) (σ : List (Nat × Sym)) : List (Nat × Sym) :=
  (w, .bin .add .W64 (Cfg.sv σ a) (Cfg.sv σ b)) :: σ.filter (·.1 != w)

/-- The ghosts of an edge from `A` to `B`: `σOf`'s, and at a cut `ws` names its window's ghost as
the alias places it (`winσ`). -/
def zσ (ws : List ZWin) (A B : Cut2) (S : SState) : List (Nat × Sym) :=
  match ws.find? (·.1 == B.i) with
  | some (_, w, a, b) => winσ w a b (σOf [] A B S)
  | none => σOf [] A B S

theorem filter_lookup {l : List (Nat × Sym)} {a j : Nat} (h : j ≠ a) :
    (l.filter (·.1 != a)).lookup j = l.lookup j := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    obtain ⟨u, s⟩ := q
    by_cases hu : u = a
    · subst hu
      have : (j == u) = false := by simpa using h
      simp [List.lookup_cons, this, ih]
    · have : (u != a) = true := by simpa using hu
      simp only [List.filter_cons, this, ↓reduceIte, List.lookup_cons]
      split <;> simp_all

/-- Under `winσ` the window's ghost `w` is ghost `a` plus ghost `b`. -/
theorem gOf_winσ [Kraken.Labels] {w a b : Nat} {σ : List (Nat × Sym)} (ha : a ≠ w) (hb : b ≠ w) (env : Env) :
    gOf (winσ w a b σ) env w = gOf (winσ w a b σ) env a + gOf (winσ w a b σ) env b := by
  have e : ∀ j, j ≠ w → (winσ w a b σ).lookup j = σ.lookup j := fun j hj => by
    simp only [winσ, List.lookup_cons, show (j == w) = false by simpa using hj]
    exact filter_lookup hj
  have e3 : Cfg.sv (winσ w a b σ) a = Cfg.sv σ a := by unfold Cfg.sv; rw [e a ha]
  have e4 : Cfg.sv (winσ w a b σ) b = Cfg.sv σ b := by unfold Cfg.sv; rw [e b hb]
  unfold gOf
  rw [e3, e4]
  simp only [Cfg.sv, winσ, List.lookup_cons, BEq.rfl, Option.getD_some, Sym.eval, BinOp.apply, low_W64, ext_W64]

/-- At a cut `ws` names, the window's ghost `w` is ghost `a` plus ghost `b` (`zσ`). -/
theorem zσ_win [Kraken.Labels] {ws : List ZWin} {A B : Cut2} {S : SState} {i w a b : Nat}
    (hf : ws.find? (·.1 == B.i) = some (i, w, a, b)) (ha : a ≠ w) (hb : b ≠ w) (env : Env) :
    gOf (zσ ws A B S) env w = gOf (zσ ws A B S) env a + gOf (zσ ws A B S) env b := by
  simp only [zσ, hf]
  exact gOf_winσ ha hb env

/-! ### The check of an edge and of a walk -/

/-- An edge from `A` to `B` under `zσ ws`: `edgeOk2` with `B`'s regions from 26 on new, its ghosts
none of the base ones, `rlKeep`'s or `keep`'s, its ranges `limsE`'s with the regions `hs A.i` in
the heap part, its writes the stack's, the window's (region 26) or `IN_TASK`'s byte, the ranges on
region 26 inside it. -/
def zEdge (ws : List ZWin) (keep : Nat → Bool) (hs : Nat → List Nat) (A B : Cut2) (S : SState) : Bool :=
  edgeOk2 (zσ ws A B S) A B 26 S (limOf S) && KeepsBase (zσ ws A B S) &&
    (zσ ws A B S).all (fun q => !(rlKeep q.1 || keep q.1)) && limsE (zσ ws A B S) [] A B (hs A.i) (limOf S) &&
    (limOf S).all (fun q => StackLim q || q.1 == 26 || q == (24, 0, 1)) &&
    (A.dirty.tail ++ limOf S).all fun q => q.1 != 26 || decide (q.2.2 ≤ sizeAt A.toCut 26)

/-- A walk from `A`: every leaf at a cut of `Bs`, by `zEdge`. -/
def zOk (ws : List ZWin) (keep : Nat → Bool) (hs : Nat → List Nat) (A : Cut2) (Bs : List Cut2) :
    Option (List Leaf) → Bool
  | some lv => lv.all fun l => match l.stop with
    | .at n => Bs.any fun B => B.i == n && zEdge ws keep hs A B l.S
    | _ => false
  | none => false

theorem lookup_none_of_all {p : Nat → Bool} {σ : List (Nat × Sym)} (h : σ.all (fun q => !p q.1) = true)
    {j : Nat} (hj : p j = true) : σ.lookup j = none := by
  induction σ with
  | nil => rfl
  | cons q σ ih =>
    obtain ⟨u, s⟩ := q
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    have : (j == u) = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl; rw [hj] at h; exact absurd h.1 (by decide)
    simp only [List.lookup_cons, this]
    exact ih h.2

section
variable {ws : List ZWin} {keep : Nat → Bool} {hs : Nat → List Nat}

theorem zOk_leaf {A : Cut2} {Bs : List Cut2} {lv : List Leaf} (h : zOk ws keep hs A Bs (some lv) = true)
    {l : Leaf} (hl : l ∈ lv) : ∃ B ∈ Bs, l.stop = .at B.i ∧ zEdge ws keep hs A B l.S = true := by
  have h' := List.all_eq_true.mp h l hl
  cases hs' : l.stop with
  | «at» n =>
    simp only [hs', List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h'
    obtain ⟨B, hB, hi, he⟩ := h'
    exact ⟨B, hB, by rw [hi], he⟩
  | _ => simp [hs'] at h'

theorem zEdge_parts {A B : Cut2} {S : SState} (h : zEdge ws keep hs A B S = true) :
    edgeOk2 (zσ ws A B S) A B 26 S (limOf S) = true ∧ KeepsBase (zσ ws A B S) = true ∧
      (∀ j, rlKeep j = true → (zσ ws A B S).lookup j = none) ∧ (∀ j, keep j = true → (zσ ws A B S).lookup j = none) ∧
      limsE (zσ ws A B S) [] A B (hs A.i) (limOf S) = true ∧
      (∀ q ∈ limOf S, StackLim q = true ∨ q.1 = 26 ∨ q = (24, 0, 1)) ∧
      ∀ q ∈ A.dirty.tail ++ limOf S, q.1 = 26 → q.2.2 ≤ sizeAt A.toCut 26 := by
  simp only [zEdge, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, fun j hj => lookup_none_of_all (p := fun j => rlKeep j || keep j) h3 (by simp [hj]),
    fun j hj => lookup_none_of_all (p := fun j => rlKeep j || keep j) h3 (by simp [hj]), h4,
    fun q hq => by simpa [or_assoc] using List.all_eq_true.mp h5 q hq,
    fun q hq h26 => by simpa [h26] using List.all_eq_true.mp h6 q hq⟩

end

/-- A leaf at directive `n`. -/
def atN (n : Nat) : Stop → Bool
  | .at m => m == n
  | _ => false

/-- A walk's conditions and ghosts: each leaf at a target `B` of `spec` holds `B`'s conditions and
sets (`zσ ws`) `B`'s ghosts as `spec` gives (`none`: keeps it). -/
def zLk (ws : List ZWin) (A : Cut2) (spec : List (Cut2 × List (SBool × Bool) × List (Nat × Option Sym))) :
    Option (List Leaf) → Bool
  | some lv => lv.all fun l => spec.all fun p => !atN p.1.i l.stop ||
      (p.2.1.all fun c => l.conds.contains c) && p.2.2.all fun q => (zσ ws A p.1 l.S).lookup q.1 == q.2
  | none => false

theorem zLk_leaf {ws : List ZWin} {A : Cut2} {spec : List (Cut2 × List (SBool × Bool) × List (Nat × Option Sym))}
    {lv : List Leaf} (h : zLk ws A spec (some lv) = true) {l : Leaf} (hl : l ∈ lv) {B : Cut2}
    {cs : List (SBool × Bool)} {ls : List (Nat × Option Sym)} (hp : (B, cs, ls) ∈ spec) (hs : l.stop = .at B.i) :
    (∀ c ∈ cs, c ∈ l.conds) ∧ ∀ q ∈ ls, (zσ ws A B l.S).lookup q.1 = q.2 := by
  have h' := List.all_eq_true.mp (List.all_eq_true.mp h l hl) _ hp
  simp only [hs, atN, BEq.rfl, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true,
    List.contains_iff_mem, beq_iff_eq] at h'
  exact h'

/-! ### `RL`'s regions to the `ProverState`'s -/

/-- `RL`'s regions to the `ProverState`'s, under ghosts that keep theirs, at two cuts that start with
them. -/
theorem regs26 {A B : Cut2} (hA : ∃ t, A.rs = baseRs ++ constRs ++ (taskG, 1) :: psR ++ t)
    (hB : ∃ t, B.rs = baseRs ++ constRs ++ (taskG, 1) :: psR ++ t) {g g' : Nat → BitVec 64}
    (hg : ∀ p ∈ baseRs ++ constRs ++ (taskG, 1) :: psR, g' p.1 = g p.1) :
    ∀ r < 26, (B.regions g')[r]? = (A.regions g)[r]? := by
  obtain ⟨tA, eA⟩ := hA
  obtain ⟨tB, eB⟩ := hB
  intro r hr
  have hl : (baseRs ++ constRs ++ (taskG, 1) :: psR).length = 26 := by
    rw [List.length_append, baseRs_constRs_length]; rfl
  rw [Cut.regions_get, Cut.regions_get, eA, eB,
    List.getElem?_append_left (l₁ := baseRs ++ constRs ++ (taskG, 1) :: psR) (by omega),
    List.getElem?_append_left (l₁ := baseRs ++ constRs ++ (taskG, 1) :: psR) (by omega)]
  cases hp : (baseRs ++ constRs ++ (taskG, 1) :: psR)[r]? with
  | none => rfl
  | some p => simp only [Option.map_some, hg p (List.mem_of_getElem? hp)]

/-- The ghosts of `RL`'s regions to the `ProverState`'s: base ones or `IN_TASK`'s byte's. -/
theorem rsP_ghost {p : Nat × Nat} (hp : p ∈ baseRs ++ constRs ++ (taskG, 1) :: psR) : BaseG p.1 ∨ p.1 = 41 := by
  rcases List.mem_append.mp hp with hp | hp
  · exact .inl (baseRs_ghosts p hp)
  · simp only [psR, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact .inr rfl
    · exact .inl (.inl (by decide))

/-- The `ProverState`'s alias at a cut whose regions start with `RL`'s. -/
theorem psA_alias [Host] {k : Nat} {c : Cut2} (hrs : ∃ t, c.rs = baseRs ++ constRs ++ (taskG, 1) :: psR ++ t)
    (g : Nat → BitVec 64) (d : MachineData) :
    ∀ q ∈ psA, q.1.eval (c.envAt k g d) = (c.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [psA, List.mem_singleton] at hq
  subst hq
  obtain ⟨t, ht⟩ := hrs
  have e : (c.envAt k g d).regions[25]? = some (g 3, 288) := by
    show (c.regions g)[25]? = _
    rw [Cut.regions_get, ht, rsP_25]; rfl
  simp only [Env.base, own, e, Option.map_some, Option.getD_some, Sym.eval, BitVec.ofInt_ofNat]
  exact (BitVec.add_zero _).symm

/-! ### A window in a block -/

/-- **A window in a block**: `C`'s region 26 (`n` bytes from the ghost `u`), if it has one, within a
live block that `bk` allows, at ghosts `g`. -/
def WinIn (bk : BitVec 64 × Nat → Prop) (σ : RtState) (g : Nat → BitVec 64) (C : Cut2) : Prop :=
  ∀ u n, C.rs[26]? = some (u, n) →
    ∃ b ∈ σ.live, bk b ∧ b.1.toNat ≤ (g u).toNat ∧ (g u).toNat + n ≤ b.1.toNat + b.2

/-- A cut with no window has its block. -/
theorem winIn_none {bk : BitVec 64 × Nat → Prop} {σ : RtState} {g : Nat → BitVec 64} {C : Cut2}
    (h : C.rs.length ≤ 26) : WinIn bk σ g C := fun _ _ hr => by
  rw [List.getElem?_eq_none h] at hr; cases hr

/-- **A byte of the window**: a byte of a range of `A`'s region 26 within its size is in its block. -/
theorem winIn_byte [Host] {k : Nat} {bk : BitVec 64 × Nat → Prop} {σ : RtState} {A : Cut2}
    {g : Nat → BitVec 64} {d : MachineData} (hw : WinIn bk σ g A) (hnw : ∀ b ∈ σ.live, NoWrap b.1 b.2)
    {q : Nat × Nat × Nat} (hq1 : q.1 = 26) (hq : q.2.2 ≤ sizeAt A.toCut 26) {x : BitVec 64}
    (hxq : InLim (A.envAt k g d) [q] x) : ∃ b ∈ σ.live, bk b ∧ InRange b.1 b.2 x := by
  obtain ⟨q', hq', b, sz, hb, h1, h2⟩ := hxq
  rw [List.mem_singleton] at hq'
  subst hq'
  have hb' : (A.regions g)[q'.1]? = some (b, sz) := hb
  rw [hq1, Cut.regions_get] at hb'
  cases hr : A.rs[26]? with
  | none => rw [hr] at hb'; cases hb'
  | some p =>
    rw [hr] at hb'
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    have e : sizeAt A.toCut 26 = p.2 := by
      unfold sizeAt; rw [show A.toCut.rs = A.rs from rfl, hr]; rfl
    rw [e] at hq
    obtain ⟨c, hlv, hbk, hlo, hhi⟩ := hw p.1 p.2 hr
    have hn := hnw c hlv
    unfold NoWrap at hn
    exact ⟨c, hlv, hbk, (inRange_iff hn).mpr (by omega)⟩

/-! ### An edge -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **An edge under `zσ`** (`zEdge`): `rl_fresh` with the writes in `A`'s window, a live `Blk`
(`hwA`), or `IN_TASK`'s byte; `B`'s window, if any, new in its block (`hwB`, `fresh2_win`); `B`'s
aliases past the `ProverState`'s (`hal`) and the part's facts at `B` (`hX`) given. -/
theorem z_edge {ws : List ZWin} {keep : Nat → Bool} {hs : Nat → List Nat}
    (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} (hAs : Std A) (hArs : ∃ t, A.rs = baseRs ++ constRs ++ (taskG, 1) :: psR ++ t)
    (hAb : ∀ r ∈ A.born, r = 8 ∨ r = 9 ∨ 26 ≤ r) (hhs : ∀ r ∈ hs A.i, r = 26)
    (hBs : Std B) (hBrs' : ∃ t, B.rs = baseRs ++ constRs ++ (taskG, 1) :: psR ++ t)
    (hBrs : B.rs.length ≤ 26 ∨ ∃ u n, B.rs = baseRs ++ constRs ++ (taskG, 1) :: psR ++ [(u, n)] ∧ 0 < n ∧
      26 ∈ B.born)
    (hBal : ∃ al, B.aliases = (.ptr 8 (-8), 9, 0) :: psA ++ al) (hBbd : B.bounds.drop 17 = [])
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (he : zEdge ws keep hs A B Sy = true)
    (hwA : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st.data → X σr g st.data →
      WinIn (Blk σ0 m0 T pool wp cell sc a) σr g A)
    (hwB : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st.data → X σr g st.data →
      WinIn (Blk σ0 m0 T pool wp cell sc a) σr (gOf (zσ ws A B Sy) (A.envAt k g st.data)) B)
    (hal : ∀ q ∈ B.aliases.drop 2,
      q.1.eval (B.envAt k (gOf (zσ ws A B Sy) (A.envAt k g st.data)) st'.data) =
        (B.envAt k (gOf (zσ ws A B Sy) (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hX : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st'.data → X σr g st.data →
      (∀ x, PoolFoot T pool wp cell sc x → st'.data.dmem.get? x = st.data.dmem.get? x) →
      X' σr (gOf (zσ ws A B Sy) (A.envAt k g st.data)) st'.data) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X' g d)
      (gOf (zσ ws A B Sy) (A.envAt k g st.data)) st' := by
  obtain ⟨hok, hkeys, hrl, -, hL, hlim, hsz⟩ := zEdge_parts he
  have h41 : g 41 = sc.tbs 0 + dtpoff := hA.p.2.inTask.2
  have hk1 : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  obtain ⟨σ1, hrt1, -, -, hx1⟩ := hA.p.2.rt
  have hnw1 : ∀ b ∈ σ1.live, NoWrap b.1 b.2 := fun b hb => (hrt1.2.1.1.2.2 b hb).2.1
  refine rl_fresh hpre hS hAs hBs hA hm hpc hok hkeys hL (fun σr hrt hx q hq hst x hxq => ?_)
    (fun j hj => hrl j (rlKeep_PRG hj)) (fun q hq hh x hxq => ?_) ?_ ?_
    (fun q hq => by rw [hBbd] at hq; cases hq) hX
  · /- the writes: the window's, a live block's, or `IN_TASK`'s byte -/
    rcases (hlim q hq).resolve_left (by rw [hst]; decide) with hq1 | rfl
    · obtain ⟨b, hb, hbk, hin⟩ := winIn_byte (hwA σr hrt hx) (fun b hb => (hrt.2.1.1.2.2 b hb).2.1) hq1
        (hsz q (List.mem_append_right _ hq) hq1) hxq
      exact .inr ⟨⟨b, hb, hin⟩, (hbk.1 x hin).1⟩
    · exact .inl ((task_eq_rs hArs hxq).trans h41)
  · /- the heap part: the window's bytes -/
    have hq1 := hhs _ hh
    obtain ⟨b, -, hbk, hin⟩ := winIn_byte (hwA σ1 hrt1 hx1) hnw1 hq1 (hsz q hq hq1) hxq
    exact hbk.hp hin g
  · /- `B`'s window new -/
    rcases hBrs with hBrs | ⟨u, n', hBrs, hn, hb26⟩
    · exact fresh2_none hBrs
    · have hl26 : (baseRs ++ constRs ++ (taskG, 1) :: psR).length = 26 := by
        rw [List.length_append, baseRs_constRs_length]; rfl
      have h26' : B.rs[26]? = some (u, n') := by
        rw [hBrs, List.getElem?_append_right (by rw [hl26]), hl26]; rfl
      obtain ⟨b, hlv, hbk, hlo, hhi⟩ := hwB σ1 hrt1 hx1 u n' h26'
      exact fresh2_win hpre hS hAs hArs hAb hA h41 hBrs hb26
        (regs26 hArs ⟨_, hBrs⟩ fun p hp => (rsP_ghost hp).elim (fun h => gOf_base hkeys h)
          fun h => by rw [h]; exact gOf_keep (hrl 41 (by decide)))
        hbk (fun i hi => hk1 _ ((hrt1.2.1.1.2.2 _ hlv).1 i hi)) (hnw1 b hlv) hn ⟨hlo, hhi⟩
  · /- `B`'s aliases -/
    obtain ⟨al, hal'⟩ := hBal
    intro q hq'
    rw [hal', List.cons_append, List.tail_cons] at hq'
    rcases List.mem_append.mp hq' with hq' | hq'
    · exact psA_alias hBrs' _ _ q hq'
    · exact hal q (by rw [hal']; exact hq')

end

end

end ProverAsm.Bus.X64.Products.RL
