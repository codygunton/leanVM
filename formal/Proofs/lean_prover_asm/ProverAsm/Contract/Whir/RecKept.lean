module

public import ProverAsm.Contract.Whir.RecEntry

/-!
# The words of the recursive prover's frame that no later code writes

Before its first level `recursive_prover_with_prepared_basis` writes into its frame what the levels read again and again: sizes, addresses in the configuration, constants, and the words
of the committed witness. No instruction after the setup stores to one of them. `RecKept` is that part of the frame invariant; it is the same at each cut from the first level on, so a
proof of one stretch carries it as one fact. The words that change from level to level are not here.
-/

@[expose] public section

namespace ProverAsm.Contract.Whir

open NativeRustcX64 Kraken.X64
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64

/-- A number as a machine word, for one that may be negative. -/
def wordOfInt (i : Int) : Nat := (BitVec.ofInt 64 i).toNat

/-- The kept words by their offset from the body's RSP, for `n` lanes of the stack. First the sizes, then the addresses, then the vector constants `4`, `63`, `12`, `8`, four words each. -/
def recKept (a : RecArgs) : List (Nat × Nat) :=
  let n := a.nLanes
  [(368, n), (536, (2 ^ 63 - 1) / 24), (672, n % 4), (680, 8 * n), (728, a.levels.length - 1), (736, 64), (832, 64 - n), (920, n + 1), (928, a.levels.length), (2016, 8 * 64),
    (2024, 8 * (n / 16 * 16)), (2032, 8 * (n / 4 * 4)), (2040, a.levels.length), (2048, a.levels.length - 1),
    (2056, 2 ^ ((a.levels.map (·.logInvRate)).headD 0 + a.μ - (a.levels.map (·.fold)).headD 0)), (2584, wordOfInt (96 - 8 * n)), (2592, n / 16 * 16), (2600, n / 4 * 4),
    (2608, wordOfInt (-n)), (2624, wordOfInt (64 - n - 1)), (2632, wordOfInt (-(n % 4 : Nat))), (2640, n - 1),
    (280, (off a.ps 8).toNat), (2072, a.config.toNat), (2080, a.configBufs.folds.toNat), (2616, a.configBufs.queries.toNat), (2648, a.configBufs.rates.toNat)] ++
  (List.range 4).flatMap fun i ↦ [(2976 + 8 * i, 4), (3008 + 8 * i, 63), (3040 + 8 * i, 12), (3072 + 8 * i, 8)]

/-- The words of the committed witness that the setup copies: the offset in the frame, the offset in the `ProverData`. -/
def recWitnessWords : List (Nat × Nat) :=
  [(2928, 8), (2936, 16), (2944, 24), (2952, 32), (2960, 40), (592, 48), (808, 56), (2912, 64), (2920, 72), (912, 72), (816, 80), (2896, 88), (2904, 96), (896, 96), (824, 104),
    (2880, 112), (2888, 120), (904, 120), (208, 128), (3104, 136), (3112, 144), (3120, 152), (3128, 160)]

/-- **The kept part of the frame** at a state `m` of the body, RSP at the frame's start, for the call that entered at `m0`. -/
structure RecKept (a : RecArgs) (m0 m : MachineData) : Prop where
  rsp : rspOf m = rspOf m0 - BitVec.ofNat 64 recFrame
  words : ∀ w ∈ recKept a, WordAt m.dmem (off (rspOf m) w.1) 8 w.2
  witness : ∀ w ∈ recWitnessWords, WordAt m.dmem (off (rspOf m) w.1) 8 (wordOf m0.dmem (off a.data w.2) 8)

/-- A step that leaves RSP and the kept words keeps `RecKept`. -/
theorem RecKept.mono {a : RecArgs} {m0 m m' : MachineData} (h : RecKept a m0 m) (rsp : rspOf m' = rspOf m)
    (same : ∀ o v, (o ∈ (recKept a).map (·.1) ∨ o ∈ recWitnessWords.map (·.1)) → WordAt m.dmem (off (rspOf m) o) 8 v → WordAt m'.dmem (off (rspOf m) o) 8 v) :
    RecKept a m0 m' where
  rsp := rsp.trans h.rsp
  words w hw := rsp ▸ same _ _ (.inl (List.mem_map_of_mem hw)) (h.words w hw)
  witness w hw := rsp ▸ same _ _ (.inr (List.mem_map_of_mem hw)) (h.witness w hw)

end ProverAsm.Contract.Whir

end
