module

public import ProverX64V3Clmul.Whir.Project.Body.Fill

/-!
# The closure of `Terms::project`: what its stretches hand to each other

- `Pj`: a `Projection` of the model in the five blocks. `five`: these blocks. `words`, `rep`: the task's words and its repeat tags, as the model has them.
- `P0`, `prS`, `prM`: the projection before the sweeps, after `s` sweeps, and after the patterns' pass of sweep `s`.
- The stretches, to prove: `Setup` (entry to `c3316`, five allocations), `Patterns` (`c3370` to `c3546`), `Rings` (`c3546` to `c3362`), and the finish from `c4007` on. `AtSw`, `AtRg`: the facts at a
  sweep's first cut and between its two passes.
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk
open ProverAsm.Model.Whir.StackOpen (Projection Pattern Ring)

@[expose] public section

/-- The five blocks of a projection, the newest first. -/
def five (y : Project.Lay) (t : Nat) (b : Pt) : List (BitVec 64 × Nat) := [(b.m, 24), (b.f, 1544), (b.d, 32 * y.P), (b.s, 1536), (b.q, 24 * (y.P * len y t))]

/-- **The projection `P` in the five blocks.** -/
structure Pj (y : Project.Lay) (t : Nat) (b : Pt) (P : Projection) (d : DataMem) : Prop where
  start : P.start = lo y t
  len : P.len = len y t
  qs : P.q.size = y.P * Body.len y t
  ss : P.sigmas.size = 64
  ds : P.dots.size = y.P
  fs : P.folds.size = 1
  ms : P.masses.size = 1
  q : Els d b.q (y.P * Body.len y t) fun i ↦ P.q.getD i 0
  s : Els d b.s 64 fun i ↦ P.sigmas.getD i 0
  dt : ∀ i < y.P, W8 d (b.d + BitVec.ofNat 64 (32 * i)) (if (P.dots.getD i none).isSome then 1#64 else 0#64)
  dv : ∀ i < y.P, ∀ e, P.dots.getD i none = some e → Els d (b.d + BitVec.ofNat 64 (32 * i + 8)) 1 fun _ ↦ e
  ft : W8 d b.f (if (P.folds.getD 0 none).isSome then 1#64 else 0#64)
  fv : ∀ a, P.folds.getD 0 none = some a → Els d (b.f + 8#64) 64 fun i ↦ a.getD i 0
  m : Els d b.m 1 fun _ ↦ P.masses.getD 0 0

section
variable (y : Project.Lay) (t : Nat)

def words : Array K := taskWords y.T y.stack y.per y.nR t
def rep (h : Nat) : Bool := (taskReps y.T y.per y.nR t).getD h false

/-- The number of sweeps. -/
def nS : Nat := (len y t + 31) / 32

def P0 : Projection := Projection.new y.T (lo y t) (len y t)
/-- After `s` sweeps. -/
def prS (s : Nat) : Projection := (List.range s).foldl (Projection.sweepStep y.T (words y t) (rep y t) (len y t)) (P0 y t)
/-- Sweep `s` begins and ends here. -/
def sLo (s : Nat) : Nat := 32 * s
def sHi (s : Nat) : Nat := min (32 * s + 32) (len y t)
/-- After the patterns' pass of sweep `s`. -/
def prM (s : Nat) : Projection := y.T.patterns.zipIdx.foldl (Projection.patternPass y.T (words y t) (rep y t) (sLo s) (sHi y t s)) (prS y t s)

end

section
variable [Kraken.Labels] (y : Project.Lay) (t : Nat) (o : BitVec 64) (b : Pt)

/-- **Before sweep `s`.** -/
structure AtSw (s : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  gh : Gh y t o b g
  lt : s < nS y t
  v113 : (g 113).toNat = nS y t - s
  v114 : (g 114).toNat = 32 * s + 32
  v115 : (g 115).toNat = 32 * s
  pj : Pj y t b (prS y t s) d.dmem

/-- **A projection `P` inside sweep `s`**, between its passes. -/
structure AtRg (s : Nat) (P : Projection) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  gh : Gh y t o b g
  lt : s < nS y t
  v113 : (g 113).toNat = nS y t - s
  v114 : (g 114).toNat = 32 * s + 32
  v115 : (g 115).toNat = 32 * s
  v117 : (g 117).toNat = sHi y t s
  pj : Pj y t b P d.dmem

/-- The facts at the setup's end, and before the row: the projection `P`. -/
def AtP (P : Projection) (g : Nat → BitVec 64) (d : MachineData) : Prop := Gh y t o b g ∧ Pj y t b P d.dmem

end

section
variable [Host] (x : Fx) (k : Nat) (y : Project.Lay) (t : Nat) (o : BitVec 64)

/-- **To prove: the setup.** What goes on from `c3316` goes on from the entry, five calls of `malloc` later. -/
def Setup : Prop := ∀ n g st, HAt x k c0 [] (fun g _ ↦ Gh y t o {} g) g st →
  (∀ b g st, HAt x k c3316 (five y t b) (AtP y t o b (P0 y t)) g st → x.c.Go n (five y t b ++ x.old) st) → x.c.Go (n + 5) x.old st

/-- **To prove: the patterns' pass** of a sweep. -/
def Patterns : Prop := ∀ b s g st, HAt x k c3370 (five y t b) (AtSw y t o b s) g st →
  Eventually (x.c.tr (five y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k c3546 (five y t b) (AtRg y t o b s (prM y t s)) g' st') st

/-- **To prove: the rings' pass** of a sweep. -/
def Rings : Prop := ∀ b s g st, HAt x k c3546 (five y t b) (AtRg y t o b s (prM y t s)) g st →
  Eventually (x.c.tr (five y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k c3362 (five y t b) (AtRg y t o b s (prS y t (s + 1))) g' st') st

/-- **To prove: all sweeps**, from the setup's end to the row's allocation. -/
def Sweeps : Prop := ∀ b g st, HAt x k c3316 (five y t b) (AtP y t o b (P0 y t)) g st →
  Eventually (x.c.tr (five y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k c4007 (five y t b) (AtP y t o b (prS y t (nS y t))) g' st') st

end

end

public section

theorem prS_succ (y : Project.Lay) (t s : Nat) :
    prS y t (s + 1) = Projection.ringPass y.T (words y t) (rep y t) (sLo s) (sHi y t s) (prM y t s) := by
  unfold prS prM
  rw [List.range_succ, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, Projection.sweepStep, ProverAsm.Model.Whir.StackOpen.sweep, sLo, sHi, Nat.mul_comm _ 32]
  rfl

end

end ProverX64V3Clmul.Whir.Project.Body
