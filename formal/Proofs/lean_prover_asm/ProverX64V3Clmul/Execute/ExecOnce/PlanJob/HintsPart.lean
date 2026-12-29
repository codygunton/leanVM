module

public import ProverX64V3Clmul.Execute.ExecOnce.PartsStartPart
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.StatePart
public import ProverAsm.Heavy

/-!
# Part of `Hints` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Hints`:
`EoHints`, `eoLists_get`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (RHint)
open ProverAsm.Model.End (HintIn ReadsIn)
open ProverX64V3Clmul.Execute.WalkMem (hintTag)
open ProverX64V3Clmul.Execute.SegRun (inRange_addr)
open ProverX64V3Clmul.Execute.ExecOnce

@[expose] public section

/-- **The hints at the entry**: event `i`'s hints at `hp i`, the pointer of the `i`-th bucket's `Vec`,
not null; their 40 bytes each and their names' bytes areas of the entry; each hint's tag and stream
name, the name shorter than `2 ^ 63` bytes; fewer than `2 ^ 32` in all. `EoHints.of_map` gives it. -/
structure EoHints [Kraken.Labels] (c : Call) (nc : Nat) (hs : List (Nat × List RHint))
    (ctrl : BitVec 64) (N : Nat) (hp : Nat → BitVec 64) : Prop where
  ptr : ∀ i < hs.length, WordAt c.m0.dmem (bucketAt c ctrl N i + 16#64) 8 (hp i).toNat
  nz : ∀ i < hs.length, hp i ≠ 0#64
  noWrap : ∀ i (hi : i < (eoLists nc hs).length), NoWrap (hp i) (40 * (eoLists nc hs)[i].1.length)
  area : ∀ i (hi : i < (eoLists nc hs).length), 0 < (eoLists nc hs)[i].1.length →
    c.fr.Area (hp i) (40 * (eoLists nc hs)[i].1.length)
  hint : ∀ i (hi : i < (eoLists nc hs).length), ∀ j (hj : j < (eoLists nc hs)[i].1.length),
    WordAt c.m0.dmem (hp i + BitVec.ofNat 64 (40 * j)) 4 (hintTag (eoLists nc hs)[i].1[j]) ∧
      HintNameAt c.m0.dmem (hp i + BitVec.ofNat 64 (40 * j)) (eoLists nc hs)[i].1[j]
  names : ∀ i (hi : i < (eoLists nc hs).length), ∀ j (hj : j < (eoLists nc hs)[i].1.length), ∀ s,
    (eoLists nc hs)[i].1[j].streamName = some s → ∀ p : BitVec 64,
      WordAt c.m0.dmem (hp i + BitVec.ofNat 64 (40 * j) + 24#64) 8 p.toNat →
        0 < s.utf8ByteSize → c.fr.Area p s.utf8ByteSize
  nameLt : ∀ i (hi : i < (eoLists nc hs).length), ∀ j (hj : j < (eoLists nc hs)[i].1.length), ∀ s,
    (eoLists nc hs)[i].1[j].streamName = some s → s.utf8ByteSize < 2 ^ 63
  count : ((eoLists nc hs).flatMap (·.1)).length < 2 ^ 32

end

public section

section
variable {nc : Nat} {hs : List (Nat × List RHint)}

/-- List `i`'s hints are entry `i`'s. -/
theorem eoLists_get {i : Nat} (hi : i < (eoLists nc hs).length) :
    ∃ hi' : i < hs.length, (eoLists nc hs)[i].1 = hs[i].2 := by
  have hlen : (eoLists nc hs).length = hs.length := hmFold_len (Nat.le_refl _)
  have hi' : i < hs.length := hlen ▸ hi
  obtain ⟨_, h⟩ := List.getElem?_eq_some_iff.mp (hmFold_get (nc := nc) (hs := hs) (Nat.le_refl _) hi')
  exact ⟨hi', congrArg Prod.fst h⟩

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
