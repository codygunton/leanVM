module

public import ProverAsm.Contract.Prove.LateLink
public import Bridge.ProverAsm.Statement.Runtime.Setup
import ProverAsm.Heavy

/-!
# The writable statics that `layout::build` leaves alone

`layout::build` writes neither std's lock of the environment nor the statics of `hashmap_random_keys`. This follows from
`BuildEndAt`'s frame, so the contract has no clause for it: `env_of_build`, `random_of_build`. `QuietAt` is what they
ask of a static at 118: the image's facts give it.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout
open ProverAsm.Commit.X64.Keep (OffHeap)

@[expose] public section

section
variable [Kraken.Labels] {rt rt₀ : Runtime} {H : HoldSet} {S T : Nat} {σ σ1 σ2 : RtState} {pool wp cell tb : BitVec 64}
  {sc : Scratches} {me mx d m1 m2 : MachineData} {a : BuildArgs} {lines' : Nat → BitVec 64 × Nat}

/-- The `n` bytes at `x` are data memory at 118 in no heap block, off the stack and the frame's slots, and not held. -/
def QuietAt (H : HoldSet) (S : Nat) (σ1 : RtState) (m1 : MachineData) (x : BitVec 64) (n : Nat) : Prop :=
  ∀ q, InRange x n q → (m1.dmem.get? q).isSome ∧ OffHeap σ1 q ∧ ¬ scratch m1 S q ∧ ¬ H.F q ∧
    ¬ InRegions (proveBuildLoc.frame m1) q

/-- **The build keeps a word of a quiet static.** -/
theorem At118At.word (h : At118At none rt H me S σ T pool wp cell tb sc mx d σ1 m1)
    (hB : BuildPreAt none rt₀ S σ1 T pool wp cell tb sc proveBuildLoc a m1)
    (hE : BuildEndAt rt S σ1 σ2 T pool wp cell tb sc lines' a m1 m2) {x : BitVec 64} {n k v : Nat}
    (hq : QuietAt H S σ1 m1 x n) (hk : k ≤ n) (hw : WordAt m1.dmem x k v) : WordAt m2.dmem x k v :=
  hw.of_agree fun _ hi ↦
    have ⟨h1, h2, h3, h4, h5⟩ := hq _ (inRange_add (Nat.lt_of_lt_of_le hi hk))
    (h.quiet hB hE h1 h2 h3 h4 h5).1

/-- **`ENV_LOCK` is free after the build**, as before it. -/
theorem env_of_build (h : At118At none rt H me S σ T pool wp cell tb sc mx d σ1 m1)
    (hB : BuildPreAt none rt₀ S σ1 T pool wp cell tb sc proveBuildLoc a m1)
    (hE : BuildEndAt rt S σ1 σ2 T pool wp cell tb sc lines' a m1 m2) (hq : QuietAt H S σ1 m1 (addrOf envLockLabel) 12)
    (hw : WordAt m1.dmem (addrOf envLockLabel) 4 0) : WordAt m2.dmem (addrOf envLockLabel) 4 0 :=
  h.word hB hE hq (by decide) hw

/-- **The statics of `hashmap_random_keys` are usable after the build**, as before it. -/
theorem random_of_build (h : At118At none rt H me S σ T pool wp cell tb sc mx d σ1 m1)
    (hB : BuildPreAt none rt₀ S σ1 T pool wp cell tb sc proveBuildLoc a m1)
    (hE : BuildEndAt rt S σ1 σ2 T pool wp cell tb sc lines' a m1 m2)
    (hq : ∀ l ∈ [(hrkAvail, 1), (hrkInsecure, 1), (hrkDevice, 8)], QuietAt H S σ1 m1 (addrOf l.1) l.2)
    (hr : RandomStatics m1.dmem) : RandomStatics m2.dmem := by
  obtain ⟨⟨b1, hb1, h1⟩, ⟨b2, hb2, h2⟩, h3⟩ := hr
  have q1 := hq (hrkAvail, 1) (by simp)
  have q2 := hq (hrkInsecure, 1) (by simp)
  have q3 := hq (hrkDevice, 8) (by simp)
  exact ⟨⟨b1, hb1, h.word hB hE q1 (by decide) h1⟩, ⟨b2, hb2, h.word hB hE q2 (by decide) h2⟩,
    h3.imp (h.word hB hE q3 (by decide)) (h.word hB hE q3 (by decide))⟩

end

end

#guard_axioms env_of_build
#guard_axioms random_of_build

end ProverAsm.Contract.Prove.EntryImage
