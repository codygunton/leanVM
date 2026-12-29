module

public import ProverAsm.Whir.X64.Lift.Weights.Cuts
public import ProverAsm.Bus.X64.Products.Chunks.Facts
public import ProverAsm.Model.Whir.StackOpen.Lift
public import ProverAsm.Whir.X64.FoldRows.Contract
public import Bridge.ProverAsm.Statement.Whir.Layout
public import Bridge.ProverAsm.Statement.Runtime.Pool

/-!
# `Terms::lift`'s first job: its contract

`Terms::lift` (`stack_open/basis.rs`) first weighs each pattern on each block:
`g[h * nPatterns + p] = Σ_c a[c] * gamma[c * nBlocks + h]` over the pattern's claims `c`
(`parallel::chunks_mut`, a chunk of `nPatterns` entries for each block). This is the contract of the trampoline that
runs a claim on the pool: the runtime statement's `JobSpec`, over a `for_each_chunks_mut` view (`ChunksView`) whose
chain is every word the closure reads: its captures, the terms' fields, each pattern's claims.

`Job` holds the addresses and the values, `Job.Ok` the shape `initial_basis` gives them: each claim is below the row's
length and has its `nBlocks` values in `gamma`. The dispatch in `Terms::lift` proves it from `TermsAt` and the shape
that `BasisSpec` gives the terms. `patternWeights_eq` relates the job's rows to the model's `Terms.patternWeights`.
-/

namespace ProverAsm.Whir.X64.Lift.Weights

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Bus.X64.Products (ChunksView)
open ProverAsm.Statement.Whir (EsAt)
open ProverAsm.Model.Whir.StackOpen (Terms)

@[expose] public section

/-- The sum over the claims `cs` on block `t`, left to right from zero. -/
def claimSum (a gamma : List E) (nB t : Nat) (cs : List Nat) : E :=
  cs.foldl (fun s c ↦ s + a.getD c 0 * gamma.getD (c * nB + t) 0) 0

/-- The job: the environment's word at `data` holds `w0`, whose words are the closure's capture `c` and the view `v`;
`c` holds the captures' address `cap`; there are the terms `terms` and the row `a` at `ap`. In the terms: `gamma` at
`gp`, the patterns at `pp`, a pattern's claims' address and value in `pats`, the counts of variables. The result is at
`dst`. -/
structure Job where
  data : BitVec 64
  w0 : BitVec 64
  v : BitVec 64
  c : BitVec 64
  cap : BitVec 64
  terms : BitVec 64
  ap : BitVec 64
  gp : BitVec 64
  pp : BitVec 64
  dst : BitVec 64
  a : List E
  gamma : List E
  laneVars : Nat
  lowVars : Nat
  pats : List (BitVec 64 × List Nat)

namespace Job

/-- The blocks. -/
def nBlocks (j : Job) : Nat := 2 ^ (j.laneVars - j.lowVars)

/-- The words of pattern `i`: its claims' address and number, then the claims. -/
def patWords (j : Job) (i : Nat) (q : BitVec 64 × List Nat) : List (BitVec 64 × Nat) :=
  [(off j.pp (120 * i + 32), q.1.toNat), (off j.pp (120 * i + 40), q.2.length)] ++
    q.2.mapIdx fun k c ↦ (off q.1 (8 * k), c)

/-- The words of the closure's captures and of the terms. -/
def headWords (j : Job) : List (BitVec 64 × Nat) :=
  [(j.w0, j.c.toNat), (j.c, j.cap.toNat), (j.cap, j.terms.toNat), (off j.cap 8, j.ap.toNat),
    (off j.cap 16, j.a.length), (off j.terms 8, j.gp.toNat), (off j.terms 16, j.gamma.length), (off j.terms 56, j.pp.toNat),
    (off j.terms 64, j.pats.length), (off j.terms 120, j.laneVars), (off j.terms 128, j.lowVars)]

/-- The chunks' view: `nBlocks` chunks of an entry for each pattern. -/
def view (j : Job) : ChunksView where
  data := j.data
  w0 := j.w0
  v := j.v
  dst := j.dst
  width := j.pats.length
  len := j.nBlocks * j.pats.length
  chain := j.headWords ++ (j.pats.mapIdx j.patWords).flatten

/-- The entries of block `t`. -/
def row (j : Job) (t : Nat) : List E := j.pats.map fun q ↦ claimSum j.a j.gamma j.nBlocks t q.2

/-- What task `t` writes: block `t`'s entries, nothing past the last block. -/
def vals (j : Job) (t : Nat) : List E := if t < j.nBlocks then j.row t else []

/-- The shape: some pattern; each claim below the row's length, its values within `gamma`; the variables' counts; the
ranges the words lie in do not wrap around. -/
structure Ok (j : Job) : Prop where
  pos : 0 < j.pats.length
  low : j.lowVars ≤ j.laneVars
  lane : j.laneVars < 2 ^ 32
  small : j.laneVars - j.lowVars < 64
  row : ∀ q ∈ j.pats, ∀ c ∈ q.2, c < j.a.length
  gamma : ∀ q ∈ j.pats, ∀ c ∈ q.2, (c + 1) * j.nBlocks ≤ j.gamma.length
  capNw : NoWrap j.cap 24
  termsNw : NoWrap j.terms 136
  ppNw : NoWrap j.pp (120 * j.pats.length)
  claimsNw : ∀ q ∈ j.pats, NoWrap q.1 (8 * q.2.length)

/-- The bytes read besides the words: the terms' 136 bytes, the row, `gamma`, the byte shuffle. -/
def Reads [Kraken.Labels] (j : Job) (p : BitVec 64) : Prop :=
  InRange j.terms 136 p ∨ InRange j.ap (24 * j.a.length) p ∨ InRange j.gp (24 * j.gamma.length) p ∨ InRange (addrOf tabLabel) 16 p

/-- The invariant: the words, the terms, the row, `gamma` and the shuffle in place, apart from the result. -/
def Inv [Kraken.Labels] (j : Job) (d : DataMem) : Prop :=
  j.view.Inv d ∧ Mapped d j.terms 136 ∧ EsAt d j.ap j.a ∧ EsAt d j.gp j.gamma ∧
    BytesAt d (addrOf tabLabel) ProverAsm.Whir.X64.FoldRows.shuffleA ∧
    (addrOf tabLabel).toNat % 16 = 0 ∧ NoWrap (addrOf tabLabel) 16 ∧ ∀ p, j.Reads p → ¬ j.view.Dst p

/-- The job's bytes. -/
def J [Kraken.Labels] (j : Job) (p : BitVec 64) : Prop := j.view.J p ∨ j.Reads p

end Job

/-- **The trampoline's contract**, with `S` bytes of stack: on each claim of the job's `nBlocks` tasks, task `t`
writes `Job.row t` at chunk `t`. -/
def JobSpec [Host] (rt : Runtime) (S off' : Nat) (cell : BitVec 64) : Prop :=
  ∀ (j : Job) (vt : BitVec 64) (T : Nat) (tbs : Nat → BitVec 64), j.Ok →
    ProverAsm.Runtime.JobSpec rt S T tbs off' ⟨j.data, vt, j.view.tasks, Kraken.label! jobLabel⟩ cell j.Inv j.J
      (fun _ _ ↦ True) (j.view.eff j.vals) Eq (fun _ ↦ [])

end

public section

theorem Job.length_row (j : Job) (t : Nat) : (j.row t).length = j.pats.length := List.length_map _

/-- The tasks are the blocks. -/
theorem Job.tasks_eq {j : Job} (h : 0 < j.pats.length) : j.view.tasks = j.nBlocks := by
  show (j.nBlocks * j.pats.length + j.pats.length - 1) / j.pats.length = _
  rw [show j.nBlocks * j.pats.length + j.pats.length - 1 = (j.pats.length - 1) + j.pats.length * j.nBlocks by
    rw [Nat.mul_comm]; omega, Nat.add_mul_div_left _ _ h, Nat.div_eq_of_lt (by omega), Nat.zero_add]

/-- Chunk `t` is block `t`'s entries. -/
theorem Job.chunk_eq (j : Job) {t : Nat} (ht : t < j.nBlocks) :
    j.view.chunk t = (j.pats.length * t, j.pats.length) := by
  have := Nat.mul_le_mul_left j.pats.length (show t + 1 ≤ j.nBlocks by omega)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm _ j.nBlocks] at this
  show (j.pats.length * t, min j.pats.length (j.nBlocks * j.pats.length - j.pats.length * t)) = _
  rw [Nat.min_eq_left (by omega)]

theorem Job.fits (j : Job) : j.view.Fits j.vals := fun t ↦ by
  unfold vals
  split
  · rename_i ht
    rw [j.chunk_eq ht, j.length_row]
  · rename_i ht
    have := Nat.mul_le_mul_left j.pats.length (show j.nBlocks ≤ t by omega)
    show 0 = min j.pats.length (j.nBlocks * j.pats.length - j.pats.length * t)
    rw [Nat.mul_comm j.nBlocks]
    omega

/-- **The job's rows are the model's weights**: `Terms.patternWeights`, block after block, for the terms whose
patterns' claims, `gamma` and variables are the job's. -/
theorem patternWeights_eq (j : Job) (T : Terms) (hg : T.gamma = j.gamma.toArray) (hl : T.laneVars = j.laneVars)
    (hv : T.lowVars = j.lowVars) (hp : T.patterns.map (·.claims) = j.pats.map (·.2)) :
    (T.patternWeights j.a.toArray).toList = (List.range j.nBlocks).flatMap j.row := by
  have hn : T.nBlocks = j.nBlocks := by unfold Terms.nBlocks Job.nBlocks; rw [hl, hv]
  have hrow : ∀ h, (T.patterns.map fun p ↦
      p.claims.foldl (fun s c ↦ s + j.a.toArray.getD c 0 * T.gammaAt c h) 0) = j.row h := fun h ↦ by
    have : (T.patterns.map (·.claims)).map (claimSum j.a j.gamma j.nBlocks h) =
        (j.pats.map (·.2)).map (claimSum j.a j.gamma j.nBlocks h) := by rw [hp]
    rw [List.map_map, List.map_map] at this
    refine Eq.trans (List.map_congr_left fun p _ ↦ ?_) this
    simp only [Function.comp_apply, claimSum, Terms.gammaAt, hg, hn, Array.getD_eq_getD_getElem?,
      List.getElem?_toArray, List.getD_eq_getElem?_getD]
  unfold Terms.patternWeights
  rw [Array.toList_flatMap, Array.toList_range, hn]
  exact List.flatMap_congr fun h _ ↦ by simpa using hrow h

end

end ProverAsm.Whir.X64.Lift.Weights
