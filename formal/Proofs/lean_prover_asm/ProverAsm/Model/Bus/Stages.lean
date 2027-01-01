module

public import ProverAsm.Contract.Bus.Equiv
public import ProverAsm.Model.Bus.Balance.Equiv
public import ProverAsm.Model.Whir.Recursive.LevelAt
import ProverAsm.Model.KeccakGkr.Layer.Pack
import ProverAsm.Script.Basic
import ProverAsm.Heavy

/-!
# The honest prover's state inside the bus and the table sumcheck

What the specification's prover (`Spec/Prover/{Prove,Bus,Gkr,Table}.lean`) holds at a place inside a phase, for the contracts of the machine code that stop there. Each
state is built from the pieces that the specification's script is made of, and each has the lemma that the script is this beginning and then a rest:

- `opened`: after the sizes, the stack's commitment and its out-of-domain value, where the bus starts (`opened_spec`);
- `busAt l`: after `l` steps of `busFast`: the draws, the product trees' walk, the framework's five values, the bytecode's share (`busFast_at`);
- `gkrAt j`: after `j` whole steps of `gkrA`, with `leftAt D j` levels left (`gkrA_at`); `gkrRoundsAt j r`: after `r` rounds more, inside the next step (`gkrA_roundsAt`);
- `tableAt r`: after `r` rounds of the table sumcheck (`tableRounds_at`).
-/

namespace ProverAsm.Model.Bus.Stages

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Prover
open ProverAsm.Statement.Bus (productsA)
open ProverAsm.Model.Bus.Balance (specLeaves)
open ProverAsm.Model.Transcript (ProverState proveFrom)
open ProverAsm.Model.Whir.Recursive (play Lock lock_sampleN)

@[expose] public section

/-! ## The commitment -/

/-- The stack's tree of the witness `W` at the rate `ρ`. -/
def stackTreeOf (π : KeccakState → KeccakState) (W : Witness) (ρ ht : Nat) : Tree :=
  Id.run (buildTreeM (m := Id) π ht (stackWordFast W.layout.stackLog ρ W.stack))

/-- **The prover's state where the bus starts**, from the seeded state `ps`: the sizes announced, the root of the stack's tree sent, the out-of-domain value sent; the
out-of-domain point and the value. -/
def opened (π : KeccakState → KeccakState) (W : Witness) (ρ ht : Nat) (ps : ProverState) : Option ((List E × E) × ProverState) :=
  play π (oodFast W.layout.stackLog W.stack) ((ps.addScalars π (W.announce ρ)).addRoot π (stackTreeOf π W ρ ht).root)

/-! ## The bus -/

/-- What the bus's prover holds: the slot weights and `β`; after the product trees' walk, its point and the three trees' values there. -/
structure BusState where
  w : List E
  beta : E
  point : List E
  values : List E

/-- The depth of the product trees. -/
def busDepth (L : Layout) : Nat := (busLayout [0, L.logMemory, L.logBytecode] L.push).depth

/-- The leaves of the three trees, push, pull and count, at the weights `w` and `β`. -/
def sideLeaves (L : Layout) (cols : Array (Array K)) (w : List E) (beta : E) : Fin 3 → Array E :=
  ![(specLeaves L cols w beta).1, (specLeaves L cols w beta).2.1, (specLeaves L cols w beta).2.2]

/-- The framework's five values at the point: the memory's three limbs, its final counts, the bytecode's. -/
def frameworkValues (L : Layout) (cols : Array (Array K)) (point : List E) : List E :=
  [mleK (cols.getD memory0 #[]) (point.take L.logMemory), mleK (cols.getD memory1 #[]) (point.take L.logMemory), mleK (cols.getD memory2 #[]) (point.take L.logMemory),
    mleK (cols.getD memoryFinalCounters #[]) (point.take L.logMemory), mleK (cols.getD bytecodeFinalCounters #[]) (point.take L.logBytecode)]

/-- **Step `l` of the bus after the draws**: `0` the product trees' walk, `1` the framework's values, `2` the bytecode's share; no step after them. -/
def busStep (L : Layout) (cols : Array (Array K)) : Nat → BusState → Script BusState
  | 0, s => (productsA (busDepth L) (sideLeaves L cols s.w s.beta)).bind fun g ↦ .ret { s with point := g.1, values := g.2 }
  | 1, s => (Script.sendList (frameworkValues L cols s.point)).bind fun _ ↦ .ret s
  | 2, s => (bytecodeShareA s.w (bytecodeSlotsA L.bytecode.toArray L.logBytecode (s.point.take L.logBytecode))).bind fun _ ↦ .ret s
  | _, s => .ret s

/-- **The bus's prover after the draws and `l` steps.** -/
def busAt (L : Layout) (cols : Array (Array K)) : Nat → Script BusState
  | 0 => (Script.sampleN (2 ^ busBits)).bind fun w ↦ Script.sampleE.bind fun beta ↦ .ret ⟨w, beta, [], []⟩
  | l + 1 => (busAt L cols l).bind (busStep L cols l)

/-- `n` steps from step `l` on. -/
def busSteps (L : Layout) (cols : Array (Array K)) : Nat → Nat → BusState → Script BusState
  | 0, _, s => .ret s
  | n + 1, l, s => (busStep L cols l s).bind (busSteps L cols n (l + 1))

/-! ## The product trees' walk -/

/-- The levels of the next step, with `n` left: one where `n` is odd, else two. -/
def stepHeight (n : Nat) : Nat := if n % 2 = 1 then 1 else 2

/-- The levels left after `j` steps from `D`. -/
def leftAt (D : Nat) : Nat → Nat
  | 0 => D
  | j + 1 => leftAt D j - stepHeight (leftAt D j)

section
variable (A₀ A₁ A₂ : List (Array E)) (D : Nat)

/-- Step `j` of the walk; no step where no level is left. -/
def gkrNext (j : Nat) (s : GkrState) : Script GkrState :=
  if leftAt D j = 0 then .ret s
  else gkrStepA (A₀.getD (leftAt D (j + 1)) #[]) (A₁.getD (leftAt D (j + 1)) #[]) (A₂.getD (leftAt D (j + 1)) #[]) (stepHeight (leftAt D j)) s

/-- **The state after the two roots and `j` whole steps of the walk.** -/
def gkrAt : Nat → Script GkrState
  | 0 => (Script.sendE ((A₀.getD D #[]).getD 0 0)).bind fun _ ↦ (Script.sendE ((A₂.getD D #[]).getD 0 0)).bind fun _ ↦
    .ret ⟨[(A₀.getD D #[]).getD 0 0, (A₀.getD D #[]).getD 0 0, (A₂.getD D #[]).getD 0 0], []⟩
  | j + 1 => (gkrAt j).bind (gkrNext A₀ A₁ A₂ D j)

/-- The prover inside a step: the state `s` at the step's start, the combiner `c`, the challenges `rs` of the rounds so far, the three folded layers with the point's
coordinates that are left. -/
structure RoundState where
  s : GkrState
  c : E
  rs : List E
  fold : GkrFold

/-- `r` rounds of a step of `h` levels on the layers `t₀, t₁, t₂`, from the step's start `s`. -/
def stepRounds (t₀ t₁ t₂ : Array E) (h r : Nat) (s : GkrState) : Script RoundState :=
  Script.sampleE.bind fun c ↦ (sumcheckBy (gkrRound h c) (gkrFold h) ((s.point.take r).map some) ⟨t₀, t₁, t₂, s.point⟩).bind fun x ↦ .ret ⟨s, c, x.1, x.2⟩

/-- What a step does after `r` rounds: its other rounds, the children, the fresh coordinates. -/
def stepRest (h r : Nat) (x : RoundState) : Script GkrState :=
  (sumcheckBy (gkrRound h x.c) (gkrFold h) ((x.s.point.drop r).map some) x.fold).bind fun y ↦
    (Script.sendList y.2.t₀.toList).bind fun _ ↦ (Script.sendList y.2.t₁.toList).bind fun _ ↦ (Script.sendList y.2.t₂.toList).bind fun _ ↦
    (Script.sampleN h).bind fun z ↦
    .ret ⟨[multilinearEval y.2.t₀.toList z, multilinearEval y.2.t₁.toList z, multilinearEval y.2.t₂.toList z], z ++ (x.rs ++ y.1)⟩

/-- **The state after `j` whole steps and `r` rounds of the next.** -/
def gkrRoundsAt (j r : Nat) : Script RoundState :=
  (gkrAt A₀ A₁ A₂ D j).bind (stepRounds (A₀.getD (leftAt D (j + 1)) #[]) (A₁.getD (leftAt D (j + 1)) #[]) (A₂.getD (leftAt D (j + 1)) #[]) (stepHeight (leftAt D j)) r)

end

/-! ## The table sumcheck -/

/-- **The state after `r` rounds of the table sumcheck**: the challenges in the order received, the folded columns, the weights. -/
def tableAt (zeta : List E) (logs : List Nat) (terms : Array (List (List Nat × E))) (F : Array (Array (Array E))) (r : Nat) : Script (List E × TableState) :=
  sumcheckBy (tableRound zeta logs terms (tableSigmas zeta logs terms F)) (tableFold zeta logs) (List.replicate r none) ⟨F, Array.replicate 6 1, logs.foldl max 0⟩

end

/-! ## The specification's scripts begin so -/

public section

open ProverAsm.Model.Gkr (script_bind_assoc script_ret_bind)

theorem sendList_append : ∀ xs ys : List E, Script.sendList (xs ++ ys) = (Script.sendList xs).bind fun _ ↦ Script.sendList ys
  | [], _ => rfl
  | x :: xs, ys => by rw [List.cons_append, Script.sendList, sendList_append xs ys]; rfl

/-- A sumcheck's first rounds, then the others. -/
theorem sumcheck_split {σ : Type} (round : σ → List E) (fold : σ → E → σ) (m1 m2 : List (Option E)) (st : σ) :
    sumcheckBy round fold (m1 ++ m2) st = (sumcheckBy round fold m1 st).bind fun x ↦ (sumcheckBy round fold m2 x.2).bind fun y ↦ .ret (x.1 ++ y.1, y.2) := by
  induction m1 generalizing st with
  | nil => exact (ProverAsm.Script.bind_ret _).symm
  | cons m m1 ih =>
    simp only [List.cons_append, sumcheckBy, script_bind_assoc, ih]
    rfl

section
variable (L : Layout) (cols : Array (Array K))

theorem busSteps_bind : ∀ n l (s : BusState), busSteps L cols (n + 1) l s = (busStep L cols l s).bind (busSteps L cols n (l + 1)) := fun _ _ _ ↦ rfl

/-- **The specification's bus phase is `busAt l` and then the steps from `l` on.** -/
theorem busFast_at {l : Nat} (hl : l ≤ 3) : busFast L cols = (busAt L cols l).bind fun s ↦ (busSteps L cols (3 - l) l s).bind fun _ ↦ .ret () := by
  have h0 : busFast L cols = (busAt L cols 0).bind fun s ↦ (busSteps L cols 3 0 s).bind fun _ ↦ .ret () := by
    simp only [busFast, busAt, busSteps, busStep, productsA, script_bind_assoc, script_ret_bind, frameworkValues]
    refine congrArg _ (funext fun w ↦ congrArg _ (funext fun beta ↦ congrArg _ (funext fun g ↦ ?_)))
    simp only [Script.sendList, Script.sendE, Script.bind, Script.bind_ret_unit]
  have key : ∀ m, m ≤ 3 → (busAt L cols 0).bind (fun s ↦ (busSteps L cols 3 0 s).bind fun _ ↦ Script.ret ()) =
      (busAt L cols m).bind fun s ↦ (busSteps L cols (3 - m) m s).bind fun _ ↦ .ret () := by
    intro m
    induction m with
    | zero => exact fun _ ↦ rfl
    | succ m ih =>
      intro hm
      rw [ih (by omega), show 3 - m = (3 - (m + 1)) + 1 by omega]
      simp only [busAt, busSteps, script_bind_assoc]
  exact h0.trans (key l hl)

end

section
variable (A₀ A₁ A₂ : List (Array E)) (D : Nat)

/-- One step of the specification's walk is `gkrNext`. -/
theorem layers_step (j : Nat) (s : GkrState) :
    gkrLayersA A₀ A₁ A₂ (leftAt D j) s = (gkrNext A₀ A₁ A₂ D j s).bind (gkrLayersA A₀ A₁ A₂ (leftAt D (j + 1))) := by
  unfold gkrNext
  rw [leftAt]
  generalize leftAt D j = n
  match n with
  | 0 => simp only [gkrLayersA, ↓reduceIte, script_ret_bind, stepHeight, Nat.zero_sub]
  | 1 => rfl
  | n + 2 =>
    rw [ite_eq_right (by omega), gkrLayersA]
    by_cases h : n % 2 = 1
    · rw [ite_eq_left h, stepHeight, ite_eq_left (by omega)]; rfl
    · rw [ite_eq_right h, stepHeight, ite_eq_right (by omega)]; rfl

/-- **The specification's product walk is `gkrAt j` and then the rest of the walk.** -/
theorem gkrA_at (j : Nat) : gkrA D A₀ A₁ A₂ =
    (gkrAt A₀ A₁ A₂ D j).bind fun s ↦ (gkrLayersA A₀ A₁ A₂ (leftAt D j) s).bind fun s ↦ .ret ((A₂.getD D #[]).getD 0 0, s.point, s.values) := by
  induction j with
  | zero => simp only [gkrA, gkrAt, script_bind_assoc, script_ret_bind, leftAt]
  | succ j ih =>
    rw [ih, gkrAt, script_bind_assoc]
    refine congrArg _ (funext fun s ↦ ?_)
    rw [layers_step, script_bind_assoc]

/-- A step is its first `r` rounds and the rest. -/
theorem step_split (t₀ t₁ t₂ : Array E) (h r : Nat) (s : GkrState) : gkrStepA t₀ t₁ t₂ h s = (stepRounds t₀ t₁ t₂ h r s).bind (stepRest h r) := by
  simp only [gkrStepA, stepRounds, stepRest, script_bind_assoc, script_ret_bind]
  refine congrArg _ (funext fun c ↦ ?_)
  rw [show s.point.map some = (s.point.take r).map some ++ (s.point.drop r).map some by rw [← List.map_append, List.take_append_drop], sumcheck_split]
  simp only [script_bind_assoc, script_ret_bind]

/-- **The specification's product walk is `gkrRoundsAt j r`, the rest of that step, and the rest of the walk.** -/
theorem gkrA_roundsAt {j : Nat} (hj : leftAt D j ≠ 0) (r : Nat) : gkrA D A₀ A₁ A₂ =
    (gkrRoundsAt A₀ A₁ A₂ D j r).bind fun x ↦ (stepRest (stepHeight (leftAt D j)) r x).bind fun s ↦
      (gkrLayersA A₀ A₁ A₂ (leftAt D (j + 1)) s).bind fun s ↦ .ret ((A₂.getD D #[]).getD 0 0, s.point, s.values) := by
  rw [gkrA_at A₀ A₁ A₂ D j, gkrRoundsAt, script_bind_assoc]
  refine congrArg _ (funext fun s ↦ ?_)
  rw [layers_step, script_bind_assoc, gkrNext, ite_eq_right hj, step_split _ _ _ _ r, script_bind_assoc]

/-- The levels left: all at the start; an odd depth's single level goes first, then two a step. -/
theorem leftAt_succ (j : Nat) : leftAt D (j + 1) = 2 * ((D + 1) / 2 - (j + 1)) := by
  induction j with
  | zero => rw [leftAt, leftAt, stepHeight]; rcases Nat.mod_two_eq_zero_or_one D with h | h <;> simp only [h, ↓reduceIte, Nat.zero_ne_one] <;> omega
  | succ j ih =>
    rw [leftAt, ih, stepHeight, ite_eq_right (by omega)]
    omega

/-- **The walk has `⌈D / 2⌉` steps.** -/
theorem leftAt_eq_zero {j : Nat} : leftAt D j = 0 ↔ (D + 1) / 2 ≤ j := by
  cases j with
  | zero => simp only [leftAt]; omega
  | succ j => rw [leftAt_succ]; omega

end

/-- **The table sumcheck's rounds are `tableAt r` and then the others.** -/
theorem tableRounds_at (zeta : List E) (logs : List Nat) (terms : Array (List (List Nat × E))) (F : Array (Array (Array E))) {r : Nat} (hr : r ≤ logs.foldl max 0) :
    tableRounds zeta logs terms F = (tableAt zeta logs terms F r).bind fun x ↦
      (sumcheckBy (tableRound zeta logs terms (tableSigmas zeta logs terms F)) (tableFold zeta logs) (List.replicate (logs.foldl max 0 - r) none) x.2).bind fun y ↦ .ret (x.1 ++ y.1, y.2) := by
  rw [tableRounds, show List.replicate (logs.foldl max 0) (none : Option E) = List.replicate r none ++ List.replicate (logs.foldl max 0 - r) none by
    rw [List.replicate_append_replicate]; congr 1; omega, sumcheck_split]
  rfl

/-! ### The commitment -/

theorem lock_sendList : ∀ xs : List E, Lock (fun (a : List E) (_ : Unit) ↦ a = xs) (VerifierProgram.readScalars xs.length) (Script.sendList xs)
  | [] => .ret rfl
  | x :: xs => .read (by
    have h := (lock_sendList xs).bind (R' := fun (a : List E) (_ : Unit) ↦ a = x :: xs) (f := fun ys ↦ .ret (x :: ys)) (g := fun _ ↦ .ret ()) fun _ _ h ↦ .ret (congrArg (x :: ·) h)
    rwa [Script.bind_ret_unit] at h)

theorem play_sendList (π : KeccakState → KeccakState) : ∀ (xs : List E) (ps : ProverState), play π (Script.sendList xs) ps = some ((), ps.addScalars π xs)
  | [], _ => rfl
  | x :: xs, ps => by
    rw [Script.sendList, play, play_sendList, ProverState.addScalars, ProverState.addScalars, List.foldl_cons]

theorem play_ood (π : KeccakState → KeccakState) (stack : Array K) : ∀ (n : Nat) (ps : ProverState) (k : List E → List E),
    play π ((Script.sampleN n).bind fun z ↦ (Script.sendE (mleK stack (k z))).bind fun _ ↦ .ret (k z, mleK stack (k z))) ps ≠ none
  | 0, _, _ => fun h ↦ nomatch h
  | n + 1, ps, k => by rw [Script.sampleN_succ_bind]; exact play_ood π stack n _ fun z ↦ k (_ :: z)

/-- The sizes `xs`, a commitment to `word`, and the out-of-domain value of `stack`. -/
theorem opened_run {π : KeccakState → KeccakState} {α β : Type} (xs : List E) (word : Word) (stack : Array K) (μ wd ht row : Nat) (ps : ProverState)
    (f : List E → StackClaim → VerifierProgram α) (g : List E × E → Script β) {root : Tree} (hroot : Id.run (buildTreeM (m := Id) π ht word) = root) :
    ∃ z ps', play π (oodFast μ stack) ((ps.addScalars π xs).addRoot π root.root) = some ((z, mleK stack z), ps') ∧
      proveFrom π ((VerifierProgram.readScalars xs.length).bind fun a ↦ .commit ht wd row ((readOod μ).bind (f a)))
        (some ((Script.sendList xs).bind fun _ ↦ .commit word ((oodFast μ stack).bind g))) ps [] =
        proveFrom π (f xs (fun x ↦ eqEval z x, mleK stack z)) (some (g (z, mleK stack z))) ps' [(root, row)] := by
  have L2 : Lock (fun (a : StackClaim) (b : List E × E) ↦ a = (fun x ↦ eqEval b.1 x, b.2) ∧ b.2 = mleK stack b.1) (readOod μ) (oodFast μ stack) :=
    (lock_sampleN _).bind fun a b h ↦ by subst h; exact .read (.ret ⟨rfl, rfl⟩)
  rcases (lock_sendList xs).run (π := π) (fun a ↦ .commit ht wd row ((readOod μ).bind (f a))) (fun _ ↦ .commit word ((oodFast μ stack).bind g)) ps [] with
    ⟨h1, -⟩ | ⟨a, u, ps1, h1, rfl, h2⟩
  · rw [play_sendList] at h1; cases h1
  rw [play_sendList] at h1
  obtain rfl : ps.addScalars π a = ps1 := congrArg Prod.snd (Option.some.inj h1)
  rw [h2.run]
  show ∃ z ps', _ ∧ proveFrom π ((readOod μ).bind (f a)) (some ((oodFast μ stack).bind g)) ((ps.addScalars π a).addRoot π (Id.run (buildTreeM (m := Id) π ht word)).root)
    ([] ++ [(Id.run (buildTreeM (m := Id) π ht word), row)]) = _
  rw [hroot, List.nil_append]
  rcases L2.run (π := π) (f a) g ((ps.addScalars π a).addRoot π root.root) [(root, row)] with ⟨h3, -⟩ | ⟨c, ⟨z, v⟩, ps2, h3, ⟨rfl, hv⟩, h4⟩
  · exact absurd h3 (play_ood π stack μ _ id)
  · obtain rfl : v = mleK stack z := hv
    exact ⟨z, ps2, h3, h4.run⟩

/-- **The specification's prover comes to the bus in the state `opened`.** Beside a verifier that reads the sizes, the stack's commitment and the out-of-domain value, and
goes on with `f`, its run is the run from `opened` on, with the stack's tree. -/
theorem opened_spec {π : KeccakState → KeccakState} {α β : Type} (W : Witness) (ρ wd ht row : Nat) (ps : ProverState)
    (f : List E → StackClaim → VerifierProgram α) (g : List E × E → Script β) :
    ∃ z ps', opened π W ρ ht ps = some ((z, mleK W.stack z), ps') ∧
      proveFrom π ((VerifierProgram.readScalars (W.announce ρ).length).bind fun a ↦ .commit ht wd row ((readOod W.layout.stackLog).bind (f a)))
        (some ((Script.sendList (W.announce ρ)).bind fun _ ↦ .commit (stackWordFast W.layout.stackLog ρ W.stack) ((oodFast W.layout.stackLog W.stack).bind g))) ps [] =
        proveFrom π (f (W.announce ρ) (fun x ↦ eqEval z x, mleK W.stack z)) (some (g (z, mleK W.stack z))) ps' [(stackTreeOf π W ρ ht, row)] :=
  opened_run (W.announce ρ) _ W.stack _ wd ht row ps f g rfl

#guard_axioms busFast_at
#guard_axioms gkrA_at
#guard_axioms gkrA_roundsAt
#guard_axioms leftAt_eq_zero
#guard_axioms tableRounds_at
#guard_axioms opened_spec

end

end ProverAsm.Model.Bus.Stages
