module

public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.EffectWrite
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverAsm.Model.KeccakGkr.Callees.BucketSums

/-!
# What the closure's run on a claim leaves (x86-64)

The interface between the run (from the closure's entry to its return) and the contract's effect
(`part_contract_of_run`): the memory and the runtime's state at the return.

- `claimSums_zero`: a claim's sums past the `1536`th are zero, as a slot's state reads them.
- `NewOut`: an empty slot's new blocks, at the return.
- `ClaimOut`: the return's memory and runtime state.
- `PartRun`: on every claim, from `JobSpec`'s precondition, a stop or a return with `ClaimOut`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Buckets

open NativeRustcX64 ProverAsm.Runtime ProverAsm.FieldE ProverAsm.Model.KeccakGkr
open ProverAsm.Model.KeccakGkr.Callees (sumsLoop sumsLoop_eq addTask)
open ProverX64V3Clmul.KeccakGkr (Frame)

@[expose] public section

/-- **An empty slot's new blocks at `pl`**, at the closure's return `m'` from its entry `m`, the
runtime from `σ` to `σ'`: live in `σ'`; each nonzero, not wrapping around, its bytes the runtime's
or unmapped at `m`, and not the runtime's in `σ'`; pairwise apart; the slot's nine words. -/
structure NewOut (σ σ' : RtState) (E : PartEnv) (w : Nat) (pl : Place) (m m' : MachineData) :
    Prop where
  live : ∀ b ∈ pl.blocks, b ∈ σ'.live
  ne : ∀ b ∈ pl.blocks, b.1 ≠ 0
  noWrap : ∀ b ∈ pl.blocks, NoWrap b.1 b.2
  fresh : ∀ b ∈ pl.blocks, ∀ j < b.2, σ.own (b.1 + BitVec.ofNat 64 j) ∨
    (m.dmem.get? (b.1 + BitVec.ofNat 64 j)).isNone
  notOwn : ∀ b ∈ pl.blocks, ∀ j < b.2, ¬ σ'.own (b.1 + BitVec.ofNat 64 j)
  apart : pl.blocks.Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2)
  slotW : ∀ t < 9, WordAt m'.dmem (slotAddr E w + BitVec.ofNat 64 (8 * t)) 8 (slotWords pl t).toNat

/-- **The closure's return `m'` on the claim `c`**, from its entry `m` (its stack of `S` bytes),
the runtime from `σ` to `σ'`, the worker's slot at the placement `pl`: the callee-saved registers
and the mapped bytes kept, the direction flag clear; memory changed (`Frame`, giving the runtime
nothing) only below the entry's RSP, in the placement's blocks, and on an empty slot in the slot's
words; the runtime keeps its live blocks live; a full slot keeps its placement, an empty one gets
new blocks (`NewOut`), and a block live in `σ'` and not in `σ` is one of them; the sums the claim's
model's (`claimSums`). -/
structure ClaimOut [Kraken.Labels] (rt : Runtime) (S : Nat) (E : PartEnv) (M : PartModel)
    (σ σ' : RtState) (pl : Place) (c : Claim) (m m' : MachineData) : Prop where
  saved : Saved m m'
  df : m'.df = false
  frame : Frame rt σ σ' (fun p ↦ scratch m S p ∨ (∃ b ∈ pl.blocks, InRange b.1 b.2 p) ∨
      (¬ SlotFull m.dmem E c.worker ∧ InRange (slotAddr E c.worker) slotBytes p))
    (fun _ ↦ False) m m'
  live : ∀ b ∈ σ.live, b ∈ σ'.live
  slot : (SlotFull m.dmem E c.worker ∧ pl = slotPlace m.dmem E c.worker) ∨
    (¬ SlotFull m.dmem E c.worker ∧ NewOut σ σ' E c.worker pl m m')
  newLive : ∀ b ∈ σ'.live, b ∉ σ.live → ¬ SlotFull m.dmem E c.worker ∧ b ∈ pl.blocks
  sums : ∀ n < 1536, UnredAt m'.dmem (pl.sums + BitVec.ofNat 64 (48 * n))
    (claimSums M (slotAbs m.dmem E c.worker) c n)

/-- **The closure's run** on every claim, from `JobSpec`'s precondition with the runtime at `σ`
and the scratches holding `lines`: a stop, or the return with `ClaimOut` at some `σ'` and
placement. -/
def PartRun [Host] (rt : Runtime) (S : Nat) (tbs : Nat → BitVec 64) (off : Nat) (E : PartEnv)
    (M : PartModel) (vt : BitVec 64) (WitInv : DataMem → Prop) (WitFp Keep : BitVec 64 → Prop)
    (Ready : Claim → DataMem → Prop) : Prop :=
  let J := PartJ E M WitFp Keep
  ∀ c, ClaimOf M.T M.tasks c → ∀ σ lines, SpecOrStop (partJob E M vt).entry
    (fun m ↦ ClaimPre S (partJob E M vt) E.cell (PartInv E M WitInv WitFp Keep) J Ready c m ∧
      HeapPre S σ M.T tbs off lines (partHeap E M) m ∧ RtAt rt σ m.dmem ∧
      TlsScratch σ M.T tbs off lines m.dmem ∧ ∀ p, J p ∨ scratchRet m S p → OffRt σ M.T tbs off lines p)
    (fun m m' ↦ ∃ σ' pl, ClaimOut rt S E M σ σ' pl c m m')

end

public section

/-- A task keeps the sums past the `1536`th. -/
theorem partTask_high (M : PartModel) (sums : ℕ → F192Unreduced) (task : Nat) {n : Nat}
    (hn : 1536 ≤ n) : partTask M sums task n = sums n := by
  unfold partTask
  rw [sumsLoop_eq, addTask, ite_eq_right (by omega)]

theorem foldl_partTask_high (M : PartModel) {n : Nat} (hn : 1536 ≤ n) :
    ∀ (l : List ℕ) (sums : ℕ → F192Unreduced), (l.foldl (partTask M) sums) n = sums n
  | [], _ => rfl
  | t :: l, sums => by
    rw [List.foldl_cons, foldl_partTask_high M hn l, partTask_high M sums t hn]

/-- **A claim's sums past the `1536`th are zero**, from a slot's state that reads them zero. -/
theorem claimSums_zero (M : PartModel) {v : Option (ℕ → F192Unreduced)}
    (hv : ∀ s, v = some s → ∀ n, 1536 ≤ n → s n = ⟨0, 0, 0⟩) (c : Claim) {n : Nat} (hn : 1536 ≤ n) :
    claimSums M v c n = ⟨0, 0, 0⟩ := by
  unfold claimSums
  rw [foldl_partTask_high M hn]
  cases v with
  | none => rfl
  | some s => exact hv s rfl n hn

/-- A slot's state reads its sums zero past the `1536`th. -/
theorem slotAbs_high {d : DataMem} {E : PartEnv} {i : Nat} :
    ∀ s, slotAbs d E i = some s → ∀ n, 1536 ≤ n → s n = ⟨0, 0, 0⟩ := by
  intro s hs n hn
  unfold slotAbs at hs
  split_ifs at hs
  obtain rfl := Option.some.inj hs
  exact ite_eq_right (by omega)

end

end ProverX64V3Clmul.KeccakGkr.Layer.Buckets
