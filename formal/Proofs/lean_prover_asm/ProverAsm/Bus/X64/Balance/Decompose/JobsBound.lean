module

public import ProverAsm.Bus.X64.Balance.Decompose.Coords

/-!
# `prove_balance`'s blocks loop: at most 48 jobs a side

Only a block with no owner adds jobs, at most one for each of its coordinates, and it is one of the first three of its side (`owner_none_fw`): a framework block, of at most sixteen coordinates (`fw_len`).
So a side has at most 48 jobs (`kJobs_len`), and no growth of their buffer overflows.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance
open ProverAsm.Model.Bus.Balance LeanVM.Protocol.Verifier LeanVM.Parameters LeanVM.Prover

@[expose] public section

/-- **A block with no owner is a framework block**: on the push or the pull side, one of the first three. -/
theorem owner_none_fw {a : BalanceArgs} {s b : Nat} (hs : s < 3) (hb : b < (sideBlks a s).length)
    (hn : (sideOwners a s).getD b none = none) : s < 2 ∧ b < 3 := by
  have hbo : b < (sideOwners a s).length := (sideOwners_len a hs).symm ▸ hb
  rcases Nat.lt_or_ge s 2 with h2 | h2
  · refine ⟨h2, Nat.lt_of_not_le fun h3 => ?_⟩
    obtain ⟨bbs, e⟩ : ∃ bbs, sideOwners a s = ownersOf 3 bbs := by
      obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
      exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
    rw [e] at hn hbo
    simp only [ownersOf, List.length_append, List.length_replicate, List.length_map] at hbo
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 3 := ⟨b - 3, by omega⟩
    have hc : c < bbs.length := by omega
    simp [ownersOf, List.getD_eq_getElem?_getD, hc] at hn
  · obtain rfl : s = 2 := by omega
    exact absurd hn (count_owned hbo)

/-- **A framework block has at most sixteen coordinates.** -/
theorem fw_len {a : BalanceArgs} {s b : Nat} (hs : s < 2) (hb3 : b < 3) (hb : b < (sideBlks a s).length) : ((sideBlks a s)[b]'hb).coords.length ≤ 16 := by
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  all_goals
    interval_cases b <;>
    simp [sideBlks, push, pull, sidesOf, frameworkPush, frameworkPull, bytecodeBlock, Block.full, memory0, memory1, memory2, memoryFinalCounters, bytecodeFinalCounters, show busBits = 4 from rfl]

/-- A coordinate adds at most one job. -/
theorem foldl_coordJob_len {cl : List ColumnClaim} {pt : List E} {κ : Nat} : ∀ (cs : List Coord) (js : List (Nat × Nat)), (cs.foldl (coordJob cl pt κ) js).length ≤ js.length + cs.length
  | [], _ => Nat.le_refl _
  | c :: cs, js => by
    have h : (coordJob cl pt κ js c).length ≤ js.length + 1 := by
      cases c <;> simp only [coordJob] <;> first | omega | (split <;> simp)
    have := foldl_coordJob_len (cl := cl) (pt := pt) (κ := κ) cs (coordJob cl pt κ js c)
    simp only [List.foldl_cons, List.length_cons]
    omega

/-- **The first `b` blocks add at most 48 jobs.** -/
theorem blocksRun_len {a : BalanceArgs} {r : List E × E × List E} {s : Nat} {cs0 : List ColumnClaim} (hs : s < 3) :
    ∀ b ≤ (sideBlks a s).length, (blocksRun a r s cs0 b).2.length ≤ 16 * min b 3
  | 0, _ => by simp [blocksRun]
  | b + 1, hb => by
    have ih := blocksRun_len (a := a) (r := r) (cs0 := cs0) hs b (by omega)
    rw [blocksRun_succ (by omega)]
    unfold decomposeStep
    split
    · show (blocksRun a r s cs0 b).2.length ≤ _
      omega
    · rename_i hn
      obtain ⟨hs2, hb3⟩ := owner_none_fw hs (by omega) hn
      have h1 := foldl_coordJob_len (cl := cs0) (pt := r.2.2.take ((sideBlks a s)[b]).kappa) (κ := ((sideBlks a s)[b]).kappa) ((sideBlks a s)[b]).coords (blocksRun a r s cs0 b).2
      have h2 : ((sideBlks a s)[b]).coords.length ≤ 16 := fw_len (a := a) hs2 hb3 (by omega)
      refine Nat.le_trans h1 ?_
      omega

/-- **The jobs at a coordinate of a block with no owner**: at most 48. -/
theorem kJobs_len {a : BalanceArgs} {r : List E × E × List E} {s : Nat} {cs : List ColumnClaim} {b i : Nat} (hs : s < 3) (hb : b < (sideBlks a s).length) (hn : (sideOwners a s).getD b none = none) :
    (kJobs a r s cs b i).length ≤ 48 := by
  obtain ⟨hs2, hb3⟩ := owner_none_fw hs hb hn
  have h1 := blocksRun_len (a := a) (r := r) (cs0 := cs) hs b (by omega)
  have h2 := foldl_coordJob_len (cl := cs) (pt := r.2.2.take (blkOf a s b).kappa) (κ := (blkOf a s b).kappa) ((blkOf a s b).coords.take i) (blocksRun a r s cs b).2
  have h3 : ((blkOf a s b).coords.take i).length ≤ 16 := by
    have := fw_len (a := a) hs2 hb3 hb
    rw [List.length_take, blkOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
    omega
  refine Nat.le_trans h2 ?_
  have h4 : 16 * min b 3 ≤ 32 := by omega
  omega

end

end ProverAsm.Bus.X64.Balance.Decompose
