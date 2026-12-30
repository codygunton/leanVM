module

public import ProverAsm.Layout.X64.Build.PoolStart
public import ProverAsm.Contract.Prove.Hold
public import ProverAsm.Contract.Prove.ImageReturn
public import ProverAsm.Heavy
import ProverAsm.Heavy
public import ProverAsm.Commit.X64.Keep.ImageSource
public import ProverAsm.Contract.Prove.ImageListsAll

/-!
# The held bytes of the image up to a later state

`HeldTo` says that the run from Prove's entry to a state of `prove_execution` left the bytes that the image fixes
alone, and that they are off the memory that the code there writes. `HeldTo.of_at` gives it from `Held` and `HeldAt`,
up to the first dispatch (directive 118).
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Contract.Layout (PoolAtStart)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (InRegions Scratches DispatchMem)
open ProverAsm.Commit.X64.Keep (OffHeap)

@[expose] public section

section
variable {cold : Option Nat}
variable [Kraken.Labels] {σ σ0 : RtState} {tb cell : BitVec 64} {off n unit S T : Nat} {R : BitVec 64 → Prop}
  {buf : BitVec 64} {cap : Nat} {m m0 : MachineData} {sc : Scratches}

/-- A byte that the image fixes: read-only data, a GOT slot or a `tls_index`. -/
def FixedByte (q : BitVec 64) : Prop := InRegions proveImageAll.fixed q

/-- **What the run gives at a state `m0` of `prove_execution`'s body**, with the runtime at `σ0`, for the bytes that
the image fixes. `S` is the stack below its frame.

- `same`: they are as at Prove's entry `m`;
- `heap`: they are none of the runtime's and in no live heap block;
- `stack`: they are not in the stack and the frame;
- `workers`: they are not in a thread-local byte of the pool's threads. -/
structure HeldTo (m : MachineData) (S : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) : Prop where
  same : ∀ q, FixedByte q → m0.dmem.get? q = m.dmem.get? q
  heap : ∀ q, FixedByte q → OffHeap σ0 q
  stack : ∀ q, FixedByte q → ¬ scratch m0 S q ∧ ¬ Fragment.InFrag m0 2888 q
  workers : ∀ i < T, ∀ q, TlsByte sc i q → ¬ FixedByte q

/-- **`HeldTo` from the held set `H`**, which has the image's bytes and hides no block with one of them. `mx` is a
state at the entry of the function whose stack has the frame. -/
theorem HeldTo.of_at {H : HoldSet} {σx : RtState} {mx : MachineData} {Sx : Nat} (hx : HeldAt H Sx σx mx)
    (h : ProverAsm.Runtime.Held H σ0 m0.dmem) (hd : H.d₀ = m.dmem) (hF : ∀ q, FixedByte q → H.F q ∧ ¬ InHole q)
    (hL : ∀ b ∈ H.L, ∀ q, FixedByte q → ¬ InRange b.1 b.2 q)
    (hs : ∀ q, scratch m0 S q ∨ Fragment.InFrag m0 2888 q → scratchRet mx Sx q)
    (hw : ∀ i < T, ∀ q, TlsByte sc i q → ¬ FixedByte q) : HeldTo m S σ0 T sc m0 where
  same q hq := hd ▸ h.same q (hF q hq).1
  heap q hq := ⟨h.own q (hF q hq).1 (hF q hq).2, fun b hb ↦ by
    by_cases hbL : b ∈ H.L
    · exact hL b hbL q hq
    · exact h.not_live hb hbL (hF q hq).1⟩
  stack q hq := ⟨fun hx' ↦ hx.stack q (hF q hq).1 (hs q (.inl hx')), fun hx' ↦ hx.stack q (hF q hq).1 (hs q (.inr hx'))⟩
  workers := hw

theorem fixedByte_isSome (h : CallImage proveImageAll σ tb off n unit R buf cap m) {q : BitVec 64} (hq : FixedByte q) :
    (m.dmem.get? q).isSome := by
  obtain ⟨r, hr, hq⟩ := hq
  exact BarFix.mapped (h.held.held r (List.mem_append_left _ hr)).1 hq

theorem HeldTo.isSome (hR : HeldTo m S σ0 T sc m0) (h : CallImage proveImageAll σ tb off n unit R buf cap m)
    {q : BitVec 64} (hq : FixedByte q) : (m0.dmem.get? q).isSome := by
  rw [hR.same q hq]
  exact fixedByte_isSome h hq

/-! ## Across a stage that dispatches -/

/-- **A dispatch writes no byte that the image fixes.** `pool` and `wp` are the warm pool's. -/
theorem fixed_off_dispatch (h : CallImage proveImageAll σ tb off n unit R buf cap m) (hR : HeldTo m S σ0 T sc m0)
    {pool wp : BitVec 64} (hP : PoolAtStart cold σ0 T pool wp cell sc m0.dmem) {q : BitVec 64} (hq : FixedByte q) :
    ¬ DispatchMem S σ0 pool wp T sc m0 q := by
  have hlive := (hR.heap q hq).2
  have hline : ∀ i < T, ¬ InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q := fun i hi hx ↦ by
    by_cases h0 : 0 < (sc.lines i).2
    · exact hlive _ ((hP.tls i hi).2.1 h0) hx
    · have : (lineBlock (sc.lines i)).2 = 0 := by
        show lineBytes * (sc.lines i).2 = 0
        rw [Nat.eq_zero_of_not_pos h0, Nat.mul_zero]
      unfold InRange at hx
      omega
  rintro (hx | hx | hx | ((⟨hT, hx⟩ | ⟨hT, hx⟩)) | hx)
  · exact (hR.stack q hq).1 hx
  · exact (hR.heap q hq).1 hx
  · exact ProverAsm.Runtime.not_none_of_some (hR.isSome h hq) hx
  · obtain ⟨h1, h2, h3, -⟩ := hP.live hT
    rcases hx with hx | hx | ⟨i, hi, ho, hx⟩
    · exact hlive _ h1 hx
    · exact hlive _ h2 hx
    · exact hlive _ (h3 i hi ho).1 (inRange_parker hx)
  · obtain ⟨-, -, -, h4⟩ := hP.live hT
    rcases hx with (⟨i, h0, hi, hx | hx⟩ | ⟨l, hl, hx⟩) | ⟨i, h0, hi, hx⟩
    · exact hlive _ (h4 i h0 hi).1 hx
    · exact hR.workers i hi q (.inr (.inr ⟨h0, hx⟩)) hq
    · obtain ⟨r, hr, hin⟩ := hq
      exact h.link.off r hr (addrOf l.1, l.2) (List.mem_map.mpr ⟨l, (by decide +kernel :
        ∀ l ∈ startStatics, l ∈ proveImageAll.statics) l hl, rfl⟩) q hin hx
    · exact hR.workers i hi q (.inr (.inl hx)) hq
  · rcases hx with ⟨i, hi, hx | hx⟩ | hx | hx
    · exact hR.workers i hi q (.inl hx) hq
    · exact hline i hi hx
    · exact (hR.heap q hq).1 hx
    · exact ProverAsm.Runtime.not_none_of_some (hR.isSome h hq) hx

end

end

#guard_axioms HeldTo.of_at

end ProverAsm.Contract.Prove.EntryImage
