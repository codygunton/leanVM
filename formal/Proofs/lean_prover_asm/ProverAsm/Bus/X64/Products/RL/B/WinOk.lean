module

public import ProverAsm.Bus.X64.Products.RL.B.Edge

/-!
# `RL`'s scalar message (part b): the check of a walk into or out of a window

A cut of part b may hold a window (own region 1, region 26) in a block part b holds: a `coarsen`'s
`malloc(64)` block (`bkC`) or the slot it pushes into (`stC`, placed by an alias). `winOk A Bs` checks
each leaf of a walk from `A` at a cut `B` of `Bs`: `B`'s aliases past the `ProverState`'s hold under
the leaf's ghosts (`alOk`: each a region's base ghost the leaf sets to the alias's term), the leaf
keeps `PR`'s ghosts and `A`'s regions up to the `ProverState`, and writes only the stack, `IN_TASK`'s
byte and region 26 within its size.
-/

namespace ProverAsm.Bus.X64.Products.RL.B

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open R BIN

@[expose] public section

/-- `B`'s aliases past the `ProverState`'s under `σ`: each at offset `0`, a region's base ghost `σ`
sets to the alias's term under `σ`. -/
def alOk (σ : List (Nat × Sym)) (B : Cut2) : Bool :=
  (B.aliases.drop 2).all fun q => q.2.2 == 0 && match B.rs[q.2.1]?, substσ σ q.1 with
    | some (u, _), some s => σ.lookup u == some s
    | _, _ => false

/-- A cut `b_win` takes: `Plain`'s regions and at most a born window after them, `cutL`'s labels,
aliases, bounds and dirty ranges. -/
structure WinCut (c : Cut2) : Prop where
  std : Std c
  rs' : ∃ t, c.rs = baseRs ++ constRs ++ (taskG, 1) :: psR ++ t
  rs : c.rs.length ≤ 26 ∨ ∃ u n, c.rs = baseRs ++ constRs ++ (taskG, 1) :: psR ++ [(u, n)] ∧ 0 < n ∧ 26 ∈ c.born
  born : ∀ r ∈ c.born, r = 8 ∨ r = 9 ∨ 26 ≤ r
  al : ∃ al, c.aliases = (.ptr 8 (-8), 9, 0) :: psA ++ al
  bounds : c.bounds.drop 17 = []
  dirty : c.dirty = [(0, 0, 48), (24, 0, 1)]

/-- `c` is a `WinCut` (`isWin_winCut`). -/
def isWin (c : Cut2) : Bool :=
  (c.rs == baseRs ++ constRs ++ (taskG, 1) :: psR ||
    (c.rs.take 26 == baseRs ++ constRs ++ (taskG, 1) :: psR && c.rs.length == 27 &&
      (c.rs.drop 26).all (fun p => decide (0 < p.2)) && c.born.contains 26)) &&
  c.born.all (fun r => r == 8 || r == 9 || decide (26 ≤ r)) && c.labels == labs ++ constLabs 10 &&
  c.aliases.take 2 == (.ptr 8 (-8), 9, 0) :: psA && c.bounds == alignB ++ constAl 10 &&
  c.dirty == [(0, 0, 48), (24, 0, 1)]

theorem isWin_winCut {c : Cut2} (h : isWin c = true) : WinCut c := by
  simp only [isWin, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨hrs, hb⟩, hl⟩, hal⟩, hbd⟩, hd⟩ := h
  have hl26 : (baseRs ++ constRs ++ (taskG, 1) :: psR).length = 26 := by
    rw [List.length_append, baseRs_constRs_length]; rfl
  have hal' : c.aliases = (.ptr 8 (-8), 9, 0) :: psA ++ c.aliases.drop 2 := by
    conv_lhs => rw [← List.take_append_drop 2 c.aliases]
    rw [hal]
  have hrs' : ∃ t, c.rs = baseRs ++ constRs ++ (taskG, 1) :: psR ++ t := by
    rcases hrs with hrs | ⟨⟨⟨ht, -⟩, -⟩, -⟩
    · exact ⟨[], by rw [hrs, List.append_nil]⟩
    · exact ⟨c.rs.drop 26, by rw [← ht, List.take_append_drop]⟩
  refine ⟨⟨hrs'.elim fun t ht => ⟨_, by rw [ht, List.append_assoc]⟩, hl, ⟨_, hal'⟩,
      ⟨[], by rw [hbd, List.append_nil]⟩, ⟨_, hd⟩⟩, hrs', ?_, fun r hr => ?_, ⟨_, hal'⟩,
    by rw [hbd]; simp [alignB, constAl, consts_length], hd⟩
  · rcases hrs with hrs | ⟨⟨⟨ht, h27⟩, hpos⟩, h26⟩
    · exact .inl (by rw [hrs, hl26])
    · refine .inr ?_
      obtain ⟨p, hp⟩ : ∃ p, c.rs.drop 26 = [p] := by
        have : (c.rs.drop 26).length = 1 := by rw [List.length_drop, h27]
        match h : c.rs.drop 26, this with
        | [p], _ => exact ⟨p, rfl⟩
      refine ⟨p.1, p.2, by rw [← ht, ← hp, List.take_append_drop], hpos p (by rw [hp]; exact List.mem_singleton_self _), h26⟩
  · rcases hb r hr with (h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)

/-- A leaf of a walk from `A` at a cut of `Bs`: at one of `outs`, a `WinCut` (`isWin`), `alOk`, `PR`'s
ghosts kept, `A`'s regions up to the `ProverState`'s inherited, its writes the stack's, `IN_TASK`'s
byte or region 26's within its size. -/
def winLeaf (A : Cut2) (Bs : List Cut2) (outs : List Nat) (l : Leaf) : Bool :=
  match l.stop with
  | .at n => match Bs.find? (·.i == n) with
    | some B =>
      outs.contains n && isWin B && alOk (σOf [] A B l.S) B && prgFree ((σOf [] A B l.S).map (·.1)) &&
        decide (26 ≤ pOf (σOf [] A B l.S) [] A B) &&
        (limOf l.S).all fun q => StackLim q || q == (24, 0, 1) || (q.1 == 26 && decide (q.2.2 ≤ sizeAt A.toCut 26))
    | none => true
  | .call _ _ => false
  | _ => true

/-- `A` a `WinCut` and every leaf of its walk `winLeaf` (none a call). -/
def winOk (A : Cut2) (Bs : List Cut2) (outs : List Nat) : Option (List Leaf) → Bool
  | some lv => isWin A && lv.all (winLeaf A Bs outs)
  | none => false

theorem winOk_src {A : Cut2} {Bs : List Cut2} {outs : List Nat} {lv : List Leaf}
    (h : winOk A Bs outs (some lv) = true) : WinCut A := by
  simp only [winOk, Bool.and_eq_true] at h
  exact isWin_winCut h.1

theorem winOk_leaf {A : Cut2} {Bs : List Cut2} {outs : List Nat} {lv : List Leaf}
    (h : winOk A Bs outs (some lv) = true) {l : Leaf}
    (hl : l ∈ lv) {n : Nat} (hs : l.stop = .at n) {B : Cut2} (hB : Bs.find? (·.i == n) = some B) :
    n ∈ outs ∧ WinCut B ∧ alOk (σOf [] A B l.S) B = true ∧ prgFree ((σOf [] A B l.S).map (·.1)) = true ∧
      26 ≤ pOf (σOf [] A B l.S) [] A B ∧ ∀ q ∈ limOf l.S,
        StackLim q = true ∨ q = (24, 0, 1) ∨ (q.1 = 26 ∧ q.2.2 ≤ sizeAt A.toCut 26) := by
  simp only [winOk, Bool.and_eq_true] at h
  have h' := List.all_eq_true.mp h.2 l hl
  simp only [winLeaf, hs, hB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, List.contains_iff_mem] at h'
  obtain ⟨⟨⟨⟨⟨h0, hw⟩, h1⟩, h2⟩, h3⟩, h4⟩ := h'
  exact ⟨h0, isWin_winCut hw, h1, h2, h3, fun q hq => (h4 q hq).elim (·.elim .inl (.inr ∘ .inl)) (.inr ∘ .inr)⟩

theorem winOk_call {A : Cut2} {Bs : List Cut2} {outs : List Nat} {lv : List Leaf}
    (h : winOk A Bs outs (some lv) = true) {l : Leaf}
    (hl : l ∈ lv) {lb : Label} {n : Nat} (hs : l.stop = .call lb n) : False := by
  simp only [winOk, Bool.and_eq_true] at h
  have h' := List.all_eq_true.mp h.2 l hl
  simp [winLeaf, hs] at h'

/-- The targets of the `coarsen`s' walks with no call, by their source's directive. -/
def wOuts (i : Nat) : List Nat :=
  match i with
  | 6399 => [6413] | 6413 => [6416, 6498] | 6416 => [6413, 6427] | 6431 => [6433] | 6433 => [6438]
  | 6438 => [6441, 6498] | 6441 => [6438, 6486, 6453] | 6480 => [6486] | 6486 => [6438] | 6498 => [6504]
  | 6504 => [6507, 6589] | 6507 => [6504, 6518] | 6522 => [6524] | 6524 => [6529] | 6529 => [6532, 6589]
  | 6532 => [6529, 6577, 6544] | 6571 => [6577] | 6577 => [6529]
  | _ => []

/-- The `coarsen`s' walks with no call. -/
def winI : List Nat := [6399, 6413, 6416, 6431, 6433, 6438, 6441, 6480, 6486, 6498, 6504, 6507, 6522, 6524, 6529, 6532, 6571, 6577]

/-- The `coarsen`s' walks with a call: the allocations'. -/
def plI : List Nat := [6427, 6453, 6475, 6476, 6518, 6544, 6566, 6567]

/-- Their targets. -/
def pOuts (i : Nat) : List Nat :=
  match i with
  | 6427 => [6431]
  | 6453 => [6475, 6476]
  | 6475 => [6480]
  | 6476 => [6480]
  | 6518 => [6522]
  | 6544 => [6566, 6567]
  | 6566 => [6571]
  | 6567 => [6571]
  | _ => []

/-- The target, the ghosts and the results a leaf of tree `t` from `A` gives a cut of `Bs`: at a cut
the edge's (`σOf`), at a call's return those besides the callee's results. -/
def leafσ (t : Nat) (A : Cut2) (Bs : List Cut2) (l : Leaf) : Option (Cut2 × List (Nat × Sym) × List Nat) :=
  match l.stop with
  | .at n => (Bs.find? (·.i == n)).map fun B => (B, σOf [] A B l.S, [])
  | .call _ n => (Bs.find? (·.i == n)).map fun B =>
      (B, σOf (exOf (callee t n).res (callee t n).resM) A B l.S, exOf (callee t n).res (callee t n).resM)
  | _ => none

/-- **A leaf's ghosts as given**: each leaf of tree `t` from `A` into a cut `n` of `spec` holds `spec`'s
conditions, and its ghosts `spec` names are the given ones (`none`: kept), none a call's result. -/
def lkOk (t : Nat) (A : Cut2) (Bs : List Cut2) (spec : List (Nat × List (SBool × Bool) × List (Nat × Option Sym))) :
    Option (List Leaf) → Bool
  | some lv => lv.all fun l => match leafσ t A Bs l with
    | some (B, σ, ex) => spec.all fun p => p.1 != B.i || ((p.2.1.all fun c => l.conds.contains c) &&
        p.2.2.all fun q => σ.lookup q.1 == q.2 && !ex.contains q.1)
    | none => true
  | none => false

theorem lkOk_leaf {t : Nat} {A : Cut2} {Bs : List Cut2} {spec : List (Nat × List (SBool × Bool) × List (Nat × Option Sym))}
    {lv : List Leaf} (h : lkOk t A Bs spec (some lv) = true) {l : Leaf} (hl : l ∈ lv) {B : Cut2}
    {σ : List (Nat × Sym)} {ex : List Nat} (hσ : leafσ t A Bs l = some (B, σ, ex))
    {cs : List (SBool × Bool)} {ls : List (Nat × Option Sym)} (hp : (B.i, cs, ls) ∈ spec) :
    (∀ c ∈ cs, c ∈ l.conds) ∧ ∀ q ∈ ls, σ.lookup q.1 = q.2 ∧ ex.contains q.1 = false := by
  have h' := List.all_eq_true.mp h l hl
  simp only [hσ] at h'
  have h2 := List.all_eq_true.mp h' _ hp
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    beq_iff_eq, Bool.not_eq_true'] at h2
  exact h2

theorem leafσ_at {t : Nat} {A : Cut2} {Bs : List Cut2} {l : Leaf} {n : Nat} (hs : l.stop = .at n) {B : Cut2}
    (hB : Bs.find? (·.i == n) = some B) : leafσ t A Bs l = some (B, σOf [] A B l.S, []) := by
  simp [leafσ, hs, hB]

theorem leafσ_call {t : Nat} {A : Cut2} {Bs : List Cut2} {l : Leaf} {lb : Label} {n : Nat}
    (hs : l.stop = .call lb n) {B : Cut2} (hB : Bs.find? (·.i == n) = some B) :
    leafσ t A Bs l = some (B, σOf (exOf (callee t n).res (callee t n).resM) A B l.S,
      exOf (callee t n).res (callee t n).resM) := by
  simp [leafσ, hs, hB]

/-! ### What a leaf of the `coarsen`s' walks gives -/

/-- A `coarsen`'s source `Vec`: its capacity, pointer and length ghosts. -/
structure Src where
  cp : Nat
  pp : Nat
  lp : Nat

/-- The first `coarsen`'s: tree `t`'s runs. -/
def src1 (t : Nat) : Src := ⟨1703 + 10 * t, 1704 + 10 * t, 1705 + 10 * t⟩

/-- The second's: the first's runs (`R1`). -/
def src2 : Src := ⟨1126, 1127, 1128⟩

/-- The source's ghosts and the end, kept. -/
def kp (s : Src) : List (Nat × Option Sym) := [(1114, none), (s.cp, none), (s.pp, none), (s.lp, none)]

/-- The run 16 bytes past the window's (region 26). -/
def p16 : Option Sym := some (.ptr 26 16)

/-- The bytes left not `0`. -/
def c12 : SBool × Bool := (.cmp .eq .W64 (.bin .and .W64 (.var 1112) (.var 1112)) (.lit 0), false)

/-- The run not the end. -/
def c19 : SBool × Bool := (.cmp .eq .W64 (.var 1119) (.var 1114), false)

/-- The ghosts kept but `kp`'s and the next run. -/
def kN (s : Src) : List (Nat × Option Sym) := (1118, none) :: kp s

/-- A `coarsen`'s edges from its cut at `b + k`, its first loop's head `b` (6413 or 6504), the source
`s`. -/
def lkO (s : Src) (b : Nat) : Nat → List (Nat × List (SBool × Bool) × List (Nat × Option Sym))
  | 0 => [(b + 3, [c12], (1112, none) :: (1113, none) :: kp s)]
  | 3 => [(b, [], (1113, p16) :: (1112, some (.bin .add .W64 (.lit 18446744073709551600) (.var 1112))) :: kp s),
    (b + 14, [], (1118, p16) :: kp s)]
  | 14 => [(b + 18, [], kN s)]
  | 18 => [(b + 20, [], kN s)]
  | 40 => [(b + 62, [], kN s), (b + 63, [], kN s)]
  | 62 => [(b + 67, [], kN s)]
  | 63 => [(b + 67, [], kN s)]
  | 67 => [(b + 73, [], kN s)]
  | 20 => [(b + 25, [], (1119, some (.var 1118)) :: kp s)]
  | 73 => [(b + 25, [], (1119, some (.var 1118)) :: kp s)]
  | 25 => [(b + 28, [c19], (1119, none) :: kp s)]
  | 28 => [(b + 25, [], (1119, p16) :: kp s), (b + 73, [], (1118, p16) :: kp s), (b + 40, [], (1118, p16) :: kp s)]
  | _ => []

/-- A `coarsen`'s edges from its cut at directive `i`. -/
def lkC (s : Src) (b i : Nat) : List (Nat × List (SBool × Bool) × List (Nat × Option Sym)) :=
  if b ≤ i then lkO s b (i - b) else []

/-- The entry into a `coarsen` (6399 into 6413, 6498 into 6504), the source `s`. -/
def lkE (s : Src) (b : Nat) : List (Nat × List (SBool × Bool) × List (Nat × Option Sym)) :=
  [(b, [], [(1114, some (.bin .add .W64 (.var s.pp) (.bin .shl .W64 (.var s.lp) (.lit 4)))),
    (1113, some (.var s.pp)), (1112, some (.bin .shl .W64 (.var s.lp) (.lit 4))), (s.cp, none), (s.pp, none),
    (s.lp, none)])]

/-- **What a leaf from tree `t`'s cut at directive `i` gives the `coarsen`s' cuts.** -/
def lkS (t i : Nat) : List (Nat × List (SBool × Bool) × List (Nat × Option Sym)) :=
  if i = 6399 then lkE (src1 t) 6413 else if i = 6498 then lkE src2 6504
  else if i < 6504 then lkC (src1 t) 6413 i else lkC src2 6504 i

section
variable [Kraken.Labels]

/-- A term with its ghosts by `σ` (`substσ`): its value is the term's at ghosts `gOf σ env`. -/
theorem substσ_eval {σ : List (Nat × Sym)} {env env' : Env} (hv : ∀ j, env'.vars j = gOf σ env j) :
    ∀ {a s : Sym}, substσ σ a = some s → s.eval env = a.eval env'
  | .lit _, _, h => by cases h; rfl
  | .var j, _, h => by cases h; exact (hv j).symm
  | .label _, _, h => by cases h; rfl
  | .bin op w a b, s, h => by
    unfold substσ at h
    cases ha : substσ σ a with
    | none => rw [ha] at h; cases h
    | some a' =>
      cases hb : substσ σ b with
      | none => rw [ha, hb] at h; cases h
      | some b' =>
        rw [ha, hb] at h
        cases h
        simp only [Sym.eval, substσ_eval hv ha, substσ_eval hv hb]
  | .un op w a, s, h => by
    unfold substσ at h
    cases ha : substσ σ a with
    | none => rw [ha] at h; cases h
    | some a' =>
      rw [ha] at h
      cases h
      simp only [Sym.eval, substσ_eval hv ha]
  | .reg _, _, h => by cases h
  | .ptr _ _, _, h => by cases h
  | .load _ _ _, _, h => by cases h
  | .loadx _ _ _ _, _, h => by cases h
  | .retAddr, _, h => by cases h
  | .vreg _ _, _, h => by cases h
  | .tern _ _ _ _ _, _, h => by cases h
  | .ite _ _ _, _, h => by cases h

/-- **`B`'s aliases past the `ProverState`'s** under the ghosts `gOf σ env` (`alOk`). -/
theorem alOk_alias {σ : List (Nat × Sym)} {B : Cut2} (h : alOk σ B = true) {env : Env} {ret : BitVec 64}
    {d : MachineData} :
    ∀ q ∈ B.aliases.drop 2, q.1.eval (B.env (gOf σ env) d ret) =
      (B.env (gOf σ env) d ret).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  have h' := List.all_eq_true.mp h q hq
  simp only [Bool.and_eq_true, beq_iff_eq] at h'
  obtain ⟨ho, h'⟩ := h'
  cases hr : B.rs[q.2.1]? with
  | none => rw [hr] at h'; cases h'
  | some p =>
    cases hs : substσ σ q.1 with
    | none => rw [hr, hs] at h'; cases h'
    | some s =>
      rw [hr, hs] at h'
      simp only [beq_iff_eq] at h'
      have hb : (B.env (gOf σ env) d ret).base q.2.1 = gOf σ env p.1 := by
        show (((B.regions (gOf σ env))[q.2.1]?).map (·.1)).getD 0 = _
        rw [Cut.regions_get, hr]; rfl
      rw [ho, hb, ← substσ_eval (env' := B.env (gOf σ env) d ret) (fun _ => rfl) hs]
      simp only [BitVec.ofInt_ofNat, BitVec.add_zero, gOf, Cfg.sv, h', Option.getD_some]

end

end

end ProverAsm.Bus.X64.Products.RL.B
