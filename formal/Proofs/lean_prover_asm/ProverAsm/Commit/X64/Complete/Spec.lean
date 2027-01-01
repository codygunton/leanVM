module

public import ProverAsm.Commit.X64.Complete.Step2
public import ProverAsm.Commit.X64.Complete.Step10r
public import ProverAsm.Commit.X64.Complete.Step12

/-!
# `MerkleBuilder::complete`'s contract

`complete_spec`: the ingested code placed on the host meets `CompleteSpec` at the tier's batch width `4`,
given `hash_many_from_state_uninit`'s contract with `S0` bytes of stack and `fsz + hashManyStack S0` bytes
for `complete`. From the entry (`entry_step`) the cuts as a table (`node`, `fact`), each step strictly
decreasing `μ`: a group's round (`Call.rnd`: two per level to the root, one more under eight nodes, which
the arrival at the next unit lowers), then the cut's place in the round, the climb's loop by the levels
left (ghost 29); the whole level's climb below every round.
-/

namespace ProverAsm.Commit.X64.Complete

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.Merkle
open ProverX64V3Clmul.Commit.MerkleBuilderComplete ProverAsm.Statement.Keccak

set_option Elab.async false

@[expose] public section

/-- The cuts. -/
def node : Nat → Cut2
  | 0 => c8 | 1 => c10 | 2 => c10r | 3 => c12 | 4 => c15 | 5 => cX | 6 => c2 | 7 => c5 | _ => c5r

/-- The cuts' facts. -/
def fact (c : Call) : Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => c.P8 | 1 => c.P10 | 2 => c.P10r | 3 => c.P12 | 4 => c.P15 | 5 => c.PX | 6 => c.P2 | 7 => c.P5
  | _ => c.P5r

/-- The measure: a group's round, then the cut's place in it; the whole level's climb below. -/
def μ (c : Call) : Nat → (Nat → BitVec 64) → MachineData → Nat
  | 0, g, _ => 300 * (c.rnd g + 1) + 200
  | 1, g, _ => 300 * (c.rnd g + 1) + 2 * (g 29).toNat + 4
  | 2, g, _ => 300 * (c.rnd g + 1) + 2 * (g 29).toNat + 3
  | 3, g, _ => 300 * (c.rnd g + 1) + 2
  | 4, g, _ => 300 * (c.rnd g + 1) + 1
  | 5, g, _ => 300 * (c.rnd g + 1)
  | 6, _, _ => 200
  | 7, g, _ => 2 * (g 29).toNat + 1
  | _, g, _ => 2 * (g 29).toNat

theorem rnd_keep {c : Call} {g g' : Nat → BitVec 64} (h : Keep g g') : c.rnd g' = c.rnd g := by
  obtain ⟨h20, h21, -, -⟩ := h
  unfold Call.rnd
  rw [h20, h21]

/-- The whole level's levels left: at most `63`. -/
theorem Call.p5_29 {c : Call} {g : Nat → BitVec 64} {d : MachineData} (h : c.P5 g d) : (g 29).toNat ≤ 63 := by
  obtain ⟨t, -, -, h29, -⟩ := h
  have : Nat.log2 (g 20).toNat < 64 := by
    rcases Nat.eq_zero_or_pos (g 20).toNat with h0 | h0
    · rw [h0]; decide
    · exact (Nat.log2_lt (by omega)).mpr (g 20).isLt
  omega

/-- A call that pins nothing takes the facts of one that does, at the outer loop's head. -/
theorem Call.P8_top {c : Call} {q : Builder → Prop} (htop : ∀ s, c.pin s) {g : Nat → BitVec 64} {d : MachineData}
    (h : ({ c with pin := q } : Call).P8 g d) : c.P8 g d := by
  obtain ⟨hdf, h42, fuel, stc, hM, hF, a, b, c1, d1, e, f, g1, h1, -⟩ := h
  exact ⟨hdf, h42, fuel, stc, hM, hF, a, b, c1, d1, e, f, g1, h1, htop _⟩

/-- A call that pins nothing takes the facts of one that does, at the whole level's climb. -/
theorem Call.P2_top {c : Call} {q : Builder → Prop} (htop : ∀ s, c.pin s) {g : Nat → BitVec 64} {d : MachineData}
    (h : ({ c with pin := q } : Call).P2 g d) : c.P2 g d := by
  obtain ⟨hdf, h42, stc, hM, hF, a, b, c1, d1, e, -⟩ := h
  exact ⟨hdf, h42, stc, hM, hF, a, b, c1, d1, e, htop _⟩

section
variable [Host] {k : Nat} {c : Call}

/-- The climb's levels left: at most `62`. -/
theorem PreC.p10_29 (hp : PreC c) {g : Nat → BitVec 64} {d : MachineData} (h : c.P10 g d) :
    (g 29).toNat ≤ 62 := by
  obtain ⟨t, ⟨-, -, fuel, stc, hG, h23, -⟩, -, -, h29, -⟩ := h
  obtain ⟨-, hh, -, -, hH⟩ := hp.group_bounds hG
  omega

/-- **A step of `complete` but its `lock xadd`**, under any step relation that takes the steps within
`complete`'s accesses and in which `hash_many_from_state_uninit` meets its contract: from each cut but `cX`
(`node 5`) to the return or a cut of smaller measure. A group's cuts (`0` to `4`) go to a group's cut
(`1` to `5`) keeping its ghosts (`Keep`); the whole level's (`6` on) stay the whole level's, with its ghosts too. The
nodes' bytes are any set `Nd` that holds the nodes of the group's climb at `node 1` and of the whole level's at
`node 7`. -/
theorem complete_stepN {Nd : BitVec 64 → Prop} {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : LiftN c Nd tr) (hk : Placed code k) (hp : PreC c) (hHM : HashManyN c.rt c Nd tr) (j : Nat) (hj : j ≠ 5)
    (g : Nat → BitVec 64) (st : MachineState) (hA : At2 k c.m0 fsz c.Out c.Hx (node j) (fact c j) g st)
    (hN1 : c.P10 g st.data → j = 1 →
      ∀ q, c.groupNd (g 21).toNat (g 22).toNat (g 20).toNat (climbHeight 4 (g 20).toNat) q → Nd q)
    (hN7 : c.P5 g st.data → j = 7 → ∀ q, c.groupNd (g 21).toNat 0 (g 20).toNat (Nat.log2 (g 20).toNat) q → Nd q) :
    Eventually tr (fun st' => (5 ≤ j ∧ c.Done st') ∨ ∃ j' g',
      At2 k c.m0 fsz c.Out c.Hx (node j') (fact c j') g' st' ∧ μ c j' g' st'.data < μ c j g st.data ∧
        (j ≤ 4 → j' ≤ 5 ∧ Keep g g') ∧ (6 ≤ j → 6 ≤ j' ∧ Keep g g')) st := by
  match j, hA, hN1, hN7 with
  | 0, hA, _, _ =>
    refine Eventually.monoR (c8_stepN hlift hk hp hA) fun s h => ?_
    rcases h with ⟨g', h, hK⟩ | ⟨g', h, hK⟩
    · have := hp.p10_29 h.p
      refine .inr ⟨1, g', h, ?_, fun _ => ⟨by decide, hK⟩, fun h => absurd h (by decide)⟩
      show 300 * (c.rnd g' + 1) + 2 * (g' 29).toNat + 4 < 300 * (c.rnd g + 1) + 200
      rw [rnd_keep hK]; omega
    · refine .inr ⟨3, g', h, ?_, fun _ => ⟨by decide, hK⟩, fun h => absurd h (by decide)⟩
      show 300 * (c.rnd g' + 1) + 2 < 300 * (c.rnd g + 1) + 200
      rw [rnd_keep hK]; omega
  | 1, hA, hN1, _ =>
    refine Eventually.monoR (c10_stepN hlift hk hp hHM hA (hN1 hA.p rfl)) fun s ⟨g', h, hK, h29⟩ =>
      .inr ⟨2, g', h, ?_, fun _ => ⟨by decide, hK⟩, fun h => absurd h (by decide)⟩
    show 300 * (c.rnd g' + 1) + 2 * (g' 29).toNat + 3 < 300 * (c.rnd g + 1) + 2 * (g 29).toNat + 4
    rw [rnd_keep hK, h29]; omega
  | 2, hA, _, _ =>
    refine Eventually.monoR (c10r_stepN hlift hk hp hA) fun s h => ?_
    rcases h with ⟨g', h, hK, hlt⟩ | ⟨g', h, hK⟩
    · refine .inr ⟨1, g', h, ?_, fun _ => ⟨by decide, hK⟩, fun h => absurd h (by decide)⟩
      show 300 * (c.rnd g' + 1) + 2 * (g' 29).toNat + 4 < 300 * (c.rnd g + 1) + 2 * (g 29).toNat + 3
      rw [rnd_keep hK]; omega
    · refine .inr ⟨3, g', h, ?_, fun _ => ⟨by decide, hK⟩, fun h => absurd h (by decide)⟩
      show 300 * (c.rnd g' + 1) + 2 < 300 * (c.rnd g + 1) + 2 * (g 29).toNat + 3
      rw [rnd_keep hK]; omega
  | 3, hA, _, _ =>
    refine Eventually.monoR (c12_stepN hlift hk hp hA) fun s h => ?_
    obtain ⟨g', h, hK⟩ := h
    · refine .inr ⟨4, g', h, ?_, fun _ => ⟨by decide, hK⟩, fun h => absurd h (by decide)⟩
      show 300 * (c.rnd g' + 1) + 1 < 300 * (c.rnd g + 1) + 2
      rw [rnd_keep hK]; omega
  | 4, hA, _, _ =>
    refine Eventually.monoR (c15_stepN hlift hk hp hA) fun s h => ?_
    obtain ⟨g', h, hK⟩ := h
    · refine .inr ⟨5, g', h, ?_, fun _ => ⟨by decide, hK⟩, fun h => absurd h (by decide)⟩
      show 300 * (c.rnd g' + 1) < 300 * (c.rnd g + 1) + 1
      rw [rnd_keep hK]; omega
  | 5, _, _, _ => exact absurd rfl hj
  | 6, hA, _, _ =>
    refine Eventually.monoR (c2_stepN hlift hk hp hA) fun s h => ?_
    rcases h with h | ⟨g', h, hK⟩
    · exact .inl ⟨by decide, h⟩
    · have := Call.p5_29 h.p
      refine .inr ⟨7, g', h, ?_, fun h => absurd h (by decide), fun _ => ⟨by decide, hK⟩⟩
      show 2 * (g' 29).toNat + 1 < 200
      omega
  | 7, hA, _, hN7 =>
    refine Eventually.monoR (c5_stepN hlift hk hp hHM hA (hN7 hA.p rfl)) fun s ⟨g', h, hK, h29⟩ =>
      .inr ⟨8, g', h, ?_, fun h => absurd h (by decide), fun _ => ⟨by decide, hK⟩⟩
    show 2 * (g' 29).toNat < 2 * (g 29).toNat + 1
    rw [h29]; omega
  | j + 8, hA, _, _ =>
    refine Eventually.monoR (c5r_stepN hlift hk hp hA) fun s h => ?_
    rcases h with h | ⟨g', h, hK, hlt⟩
    · exact .inl ⟨by omega, h⟩
    · refine .inr ⟨7, g', h, ?_, fun h => absurd h (by omega), fun _ => ⟨by decide, hK⟩⟩
      show 2 * (g' 29).toNat + 1 < 2 * (g 29).toNat
      omega

/-- `complete_stepN` for the whole nodes' buffer. -/
theorem complete_stepR {tr : MachineState → (MachineState → Prop) → Prop} (hlift : Lift c tr)
    (hk : Placed code k) (hp : PreC c) (hHM : HashManyR c.rt c tr) (j : Nat) (hj : j ≠ 5)
    (g : Nat → BitVec 64) (st : MachineState) (hA : At2 k c.m0 fsz c.Out c.Hx (node j) (fact c j) g st) :
    Eventually tr (fun st' => (5 ≤ j ∧ c.Done st') ∨ ∃ j' g',
      At2 k c.m0 fsz c.Out c.Hx (node j') (fact c j') g' st' ∧ μ c j' g' st'.data < μ c j g st.data ∧
        (j ≤ 4 → j' ≤ 5 ∧ Keep g g') ∧ (6 ≤ j → 6 ≤ j')) st :=
  (complete_stepN (Nd := c.buf) hlift hk hp hHM j hj g st hA (fun h _ => hp.p10_buf h) (fun h _ => hp.p5_buf h)).monoR
    fun _ h => h.imp id fun ⟨j', g', h, hlt, hK4, h6⟩ => ⟨j', g', h, hlt, hK4, fun hj' => (h6 hj').1⟩

/-- **A step of `complete`**: from each cut to the return or a cut of smaller measure; the
`lock xadd` (`node 5`) one machine step (`cX_xadd`), then the arrival's end (`cXa_step`), the others
`complete_stepR`. -/
theorem complete_step (hk : Placed code k) (hp : PreC c) (hHM : HashManySpec c.rt c.S0) (j : Nat)
    (g : Nat → BitVec 64) (st : MachineState) (htop : j = 5 → ∀ s, c.pin s)
    (hA : At2 k c.m0 fsz c.Out c.Hx (node j) (fact c j) g st) :
    Eventually (step1 Host.exe) (fun st' => (5 ≤ j ∧ c.Done st') ∨ ∃ j' g',
      At2 k c.m0 fsz c.Out c.Hx (node j') (fact c j') g' st' ∧ μ c j' g' st'.data < μ c j g st.data ∧
        (j ≤ 4 → j' ≤ 5 ∧ Keep g g') ∧ (6 ≤ j → 6 ≤ j')) st := by
  by_cases h5 : j = 5
  · subst h5
    have hlt := hp.rnd_xadd hA.p
    refine NativeRustcX64.Eventually.bind (.one (cX_xadd hk hp hA)) fun s ⟨gx, hX, hgx⟩ => ?_
    refine Eventually.mono (cXa_step (c := { c with pin := c.arrivePin g }) hk (hp.repin _) hX) fun s h => ?_
    rcases h with ⟨h, -⟩ | ⟨g', h, h21, -, h20, hu, -⟩ | ⟨g', h, -⟩
    · exact .inl ⟨by decide, h⟩
    · refine .inr ⟨0, g', { h with p := Call.P8_top (htop rfl) h.p }, ?_, fun h => absurd h (by decide),
        fun h => absurd h (by decide)⟩
      show 300 * (c.rnd g' + 1) + 200 < 300 * (c.rnd g + 1)
      have : c.rnd g' = 2 * (Nat.log2 c.N - (g 24).toNat) := by
        unfold Call.rnd
        rw [h21, h20, hgx 24 (by decide), ite_eq_right (by rw [hu]; decide)]
        rfl
      omega
    · refine .inr ⟨6, g', { h with p := Call.P2_top (htop rfl) h.p }, ?_, fun h => absurd h (by decide),
        fun h => absurd h (by decide)⟩
      show 200 < 300 * (c.rnd g + 1)
      omega
  · exact complete_stepR lift_step1 hk hp hHM.toR j h5 g st hA

/-- **`complete`'s contract without a stop**: each panic of the code is past an index or a zero that the precondition
excludes. `CompleteSpec` is the same with a stop. -/
def CompleteRuns (rt : Runtime) (S lanes : Nat) : Prop :=
  ∀ st np up ups fp level first n, Spec (Kraken.label! completeLabel)
    (CompletePre rt S lanes st np up ups fp level first n) (CompletePost S lanes st np up ups fp level first n)

/-- The contract with a stop. -/
theorem CompleteRuns.spec {rt : Runtime} {S lanes : Nat} (h : CompleteRuns rt S lanes) : CompleteSpec rt S lanes :=
  fun st np up ups fp level first n m hm => (h st np up ups fp level first n m hm).mono fun _ => .inl

/-- **`MerkleBuilder::complete` returns, with its postcondition,** at the batch width `4`, with
`hash_many_from_state_uninit`'s contract for `S0` bytes of stack and `fsz + hashManyStack S0` bytes for
`complete`. -/
theorem complete_runs {rt : Runtime} (hk : Placed code k) {S0 S : Nat} (hHM : HashManySpec rt S0)
    (hS : fsz + hashManyStack S0 ≤ S) : CompleteRuns rt S 4 := by
  intro st np up ups fp level first n m hpre
  let c : Call := ⟨S, S0, rt, m, st, np, up, ups, fp, level, first, n, fun _ => True⟩
  have hp : Pre c := Pre.of hpre hS trivial
  have hl : Kraken.label! completeLabel = Host.addrOf (k + 0) := hk.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  have hstep : ∀ j g st, At2 k c.m0 fsz c.Out c.Hx (node j) (fact c j) g st →
      Eventually (step1 Host.exe) (fun st' => c.Done st' ∨ ∃ j' g',
        At2 k c.m0 fsz c.Out c.Hx (node j') (fact c j') g' st' ∧ μ c j' g' st'.data < μ c j g st.data) st :=
    fun j g st hA => (complete_step hk hp.toPreC hHM j g st (fun _ _ => trivial) hA).mono
      fun _ h => h.imp And.right fun ⟨j', g', h, hlt, _⟩ => ⟨j', g', h, hlt⟩
  refine Eventually.mono (p := c.Done)
    (Eventually.bind (entry_step hk hp) fun s hs => ?_) fun _ ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩
  rcases hs with ⟨g, hA, -⟩ | ⟨g, hA⟩
  · exact Cfg.spec2 node (fun _ => c.Hx) (fact c) (μ c) (Q := c.Done) hstep
      (j := 0) hA
  · exact Cfg.spec2 node (fun _ => c.Hx) (fact c) (μ c) (Q := c.Done) hstep
      (j := 6) hA

/-- **`MerkleBuilder::complete` meets its contract** (`complete_runs`). -/
theorem complete_spec {rt : Runtime} (hk : Placed code k) {S0 S : Nat} (hHM : HashManySpec rt S0)
    (hS : fsz + hashManyStack S0 ≤ S) : CompleteSpec rt S 4 := (complete_runs hk hHM hS).spec

end

end

/-- info: 'ProverAsm.Commit.X64.Complete.complete_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms complete_spec

end ProverAsm.Commit.X64.Complete
