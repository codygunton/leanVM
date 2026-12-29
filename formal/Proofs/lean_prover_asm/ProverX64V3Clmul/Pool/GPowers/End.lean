module

public import ProverX64V3Clmul.Pool.GPowers.Local
public import ProverAsm.Runtime.ClaimIn

/-!
# `g_powers`' buffer after its dispatch (x86-64)

`gPowers_end`: from `DrainEnd`, each byte outside `drain`'s unstated bytes is the buffer's word's or as at `drain`'s
call.
-/

namespace ProverX64V3Clmul.Pool.GPowers

open NativeRustcX64 ProverAsm.Runtime
open Classical

public section

/-- **Memory after the dispatch**, but for `drain`'s stack, the pool's counts, `Free` and the runtime's memory. -/
theorem gPowers_end [Kraken.Labels] {rt : Runtime} {S T n : Nat} {data vt base cell : BitVec 64} {Free : BitVec 64 →
    Prop} {σ σ' : RtState}
    {tbs : Nat → BitVec 64} {off : Nat} {lines lines' : Nat → BitVec 64 × Nat} {m m' : MachineData} (gw : Nat →
        BitVec 64)
    (hb : base.toNat + 8 * n < 2 ^ 64) (hcell : ∀ i < 8, ¬ InRange base (8 * n) (cell + BitVec.ofNat 64 i))
    (h : DrainEnd S T (gPowersJob data vt n) 0 (gPowersEff gw base n) Free rt σ tbs off lines m m' σ' lines')
        {p : BitVec 64}
    (hp : ¬ (scratch m (S + drainFrame) p ∨ (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 p ∨ Counts
        (reg m .rdi) p) ∨ Free p ∨
      RtMem σ T lines m.dmem p)) :
    m'.dmem.get? p = if InRange base (8 * n) p then some (gByte gw base p) else m.dmem.get? p := by
  obtain ⟨⟨cs, d, ht, rfl, hso⟩, -⟩ := (h.post (Keep := True)).inOrder (upToBlocks_eq _)
      (gPowers_commute gw hb hcell).upTo
  rw [hso p hp, gPowersEff, ht.runClaims_loop, Nat.sub_zero, get?_gPowersTasks gw hb]
  have hiff : InTasks base n 0 (0 + (gPowersJob data vt n).tasks) p ↔ InRange base (8 * n) p := by
    simp only [InTasks, InRange, gLo, gPowersJob]
    omega
  by_cases h : InRange base (8 * n) p
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' ↦ h (hiff.mp h')), ite_eq_right h]

#guard_axioms gPowers_end

end

end ProverX64V3Clmul.Pool.GPowers
