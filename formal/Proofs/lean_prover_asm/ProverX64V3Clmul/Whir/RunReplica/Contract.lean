module

public import ProverX64V3Clmul.Whir.RunReplica.Cuts
public import ProverX64V3Clmul.Whir.RunReplica.Tile
public import ProverX64V3Clmul.Whir.SumStrips.Contract

/-!
# `run_replica`: what it finds, its bytes, and the numbers of its walk

- `RepAt`: the closure's environment, the strip's word and the tile, besides the job's places. `repFix`, `repOwn`: the bytes that the call only reads, and the
  tile. `RepInv`: what it finds.
- `Nums`: the numbers, and their limits. `Gj`: the constant ghosts. `TW`: the tile holds the words `w`.
- `tileAfter`: the model's tile.
-/

namespace ProverX64V3Clmul.Whir.RunReplica

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.SumStrips
open ProverX64V3Clmul.Whir.FnWalk (Fx)
open ProverAsm.Model.Whir.Induce (runReplica)

@[expose] public section

/-- The places of a call: the job's, the closure's environment, the strip's word, and the tile. -/
structure RepAt where
  A : SumAt
  env : BitVec 64
  cP : BitVec 64
  tile : BitVec 64

/-- The bytes that the call only reads. -/
def repFix [Kraken.Labels] (R : RepAt) (D : SumData) (q : BitVec 64) : Prop :=
  InRange R.env 64 q ∨ InRange R.cP 8 q ∨ InRange (gotAddr "memcpy") 8 q ∨ sumRd R.A D q

/-- The tile. -/
def repOwn (R : RepAt) (D : SumData) (q : BitVec 64) : Prop := InRange R.tile (384 * D.rows) q

/-- **What the call finds**, strip `c`. The environment holds eight addresses. -/
structure RepInv [Kraken.Labels] (R : RepAt) (D : SumData) (c : Nat) (d : DataMem) : Prop where
  fit : D.Fit
  place : SumPlace R.A D
  src : SumSrc R.A D d
  env : ∀ i v, [R.A.stripP, R.A.occV, R.A.rowsP, R.A.stageV, R.A.keepP, R.cP, R.A.kP, R.A.lay][i]? = some v →
    WordAt d (R.env + BitVec.ofNat 64 (8 * i)) 8 v.toNat
  c : WordAt d R.cP 8 c
  got : WordAt d (gotAddr "memcpy") 8 (Kraken.label! "memcpy").toBitVec.toNat
  envN : NoWrap R.env 64
  cN : NoWrap R.cP 8
  gotN : NoWrap (gotAddr "memcpy") 8
  tileN : NoWrap R.tile (384 * D.rows)

/-- The call. -/
abbrev Cx [Kraken.Labels] (R : RepAt) (D : SumData) (m0 : MachineData) (S : Nat) : Fx := ⟨m0, S, repFix R D, repOwn R D⟩

/-- **The model's tile** after the call, which is the same for every tile before it. -/
def tileAfter (D : SumData) (c rep : Nat) : Array E :=
  runReplica D.occ D.stage D.plans D.k D.rows D.keep 16 c (Array.replicate (D.rows * 16) 0) rep

/-- The tile's first `n` words are `w`'s. -/
def TW (R : RepAt) (w : Nat → BitVec 64) (n : Nat) (d : DataMem) : Prop := ∀ i < n, WordAt d (R.tile + BitVec.ofNat 64 (8 * i)) 8 (w i).toNat

/-- **The constant ghosts.** -/
def Gj [Kraken.Labels] (R : RepAt) (D : SumData) (c : Nat) : Nat → BitVec 64
  | 18 => addrOf ".LCPI695_0"
  | 19 => gotAddr "memcpy"
  | 20 => R.env
  | 21 => R.A.stripP
  | 22 => R.A.occV
  | 23 => R.A.rowsP
  | 24 => R.A.stageV
  | 25 => R.A.keepP
  | 26 => R.cP
  | 27 => R.A.kP
  | 28 => R.A.lay
  | 29 => R.A.kl
  | 30 => R.A.planV
  | 31 => R.A.endsV
  | 32 => R.A.occB
  | 33 => R.A.stageB
  | 34 => R.A.planB
  | 35 => R.A.endsB
  | 38 => BitVec.ofNat 64 D.rows
  | 39 => BitVec.ofNat 64 D.k
  | 40 => BitVec.ofNat 64 c
  | 41 => BitVec.ofNat 64 D.occ.size
  | 42 => BitVec.ofNat 64 D.stage.size
  | 43 => BitVec.ofNat 64 D.steps.flatten.length
  | 44 => BitVec.ofNat 64 (D.steps.length + 1)
  | 46 => BitVec.ofNat 64 D.keep
  | _ => 0

/-- **The numbers**, for replica `rep` and strip `c`. -/
structure Nums (D : SumData) (c rep : Nat) : Prop where
  rows0 : 0 < D.rows
  occ : rep * D.rows + D.rows ≤ D.occ.size
  occ64 : D.occ.size ≤ 2 ^ 64
  stage : rep * D.keep + D.keep ≤ D.stage.size
  stage64 : 24 * D.stage.size ≤ 2 ^ 64
  c64 : c < 64
  steps : rep * D.k + D.k ≤ D.steps.length
  steps64 : 8 * (D.steps.length + 1) ≤ 2 ^ 64
  plan64 : 16 * D.steps.flatten.length ≤ 2 ^ 64
  plan : (D.plans.getD rep []).length = D.k

end

public section

theorem flatten_length {α : Type} {k : Nat} : ∀ {l : List (List α)}, (∀ p ∈ l, p.length = k) → l.flatten.length = l.length * k
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatten_cons, List.length_append, flatten_length fun p hp ↦ h p (List.mem_cons_of_mem _ hp), h a List.mem_cons_self, List.length_cons, Nat.succ_mul,
      Nat.add_comm]

theorem nums [Kraken.Labels] {R : RepAt} {D : SumData} {c rep : Nat} {d : DataMem} (h : RepInv R D c d) (hc : c < 64) (hr : rep < 2 ^ D.R) : Nums D c rep := by
  have f := h.fit
  have p := h.place
  have up : ∀ n : Nat, rep * n + n ≤ 2 ^ D.R * n := fun n ↦ by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
  have e : ∀ {b : BitVec 64} {n : Nat}, NoWrap b n → n ≤ 2 ^ 64 := fun h ↦ by unfold NoWrap at h; omega
  have hs : D.steps.length = 2 ^ D.R * D.k := by rw [SumData.steps, flatten_length f.plans.2, f.plans.1]
  refine ⟨Nat.two_pow_pos _, by rw [f.occ]; exact up _, e p.occ, by rw [f.stage]; exact up _, e p.stage, hc, by rw [hs]; exact up _, e p.ends, e p.plan, ?_⟩
  have hl : rep < D.plans.length := by rw [f.plans.1]; exact hr
  rw [List.getD_eq_getElem _ _ hl]
  exact f.plans.2 _ (List.getElem_mem hl)

end

end ProverX64V3Clmul.Whir.RunReplica
