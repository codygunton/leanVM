module

public import ProverX64V3Clmul.Runtime.Register
public import ProverAsm.Runtime.RtCuts
public import ProverAsm.Runtime.ClaimIn
public import ProverAsm.Commit.X64.Mem
public import ProverAsm.Runtime.Realize
public import ProverAsm.Heavy
public import ProverAsm.Runtime.ThereOf
import ProverAsm.Heavy

/-!
# A claim's segments that end at the allocator

`SegQuiet` serves a segment whose code wrote only the claim's stack, and whose call keeps the live blocks. Here the
code may have written any byte of the claim's footprint (`jWr`: its rows, its stack, its worker's `SCRATCH` cell, the
blocks in its worker's hands), and the call may be `posix_memalign` or `free`. All of it holds for any job.

- `RtCuts.posix_cut`: the ghost clauses of a `posix_memalign` that gave a block, as `RtCuts.malloc_cut` is `malloc`'s.
- `foot_facts`: each byte of the footprint is data memory, none of the runtime's, in no GOT slot and no worker's
  number.
- `SegCall`, `SegCall.of`: the claim's code is at a call, and since the segment's start it wrote only its footprint.
- `SegCall.here`, `SegCall.posixIn`, `SegCall.free`: a segment with no call, `AlignedIn` at `posix_memalign`, and
`FreeIn`, given the next boundary at each return.
- `post_keep`: a byte that a call leaves as it was.
-/

namespace ProverAsm.Runtime.RtCuts

open NativeRustcX64

public section

/-- **`posix_memalign`** that gave the block `(q, n)` and wrote its address at `out`, which the claim may write. The
block is `w`'s. -/
theorem posix_cut [Kraken.Labels] {rt : Runtime} {T S w : Nat} {γ : Ghost} {σ' : RtState} {d : DataMem}
    {m m' : MachineData} {X : BitVec 64 → Prop} {out q : BitVec 64} {n : Nat} (hg : GhostOk rt T γ d)
    (hk : Kept d m.dmem) (hs : SameOutside d m.dmem X) (hX : ∀ p, scratch m S p ∨ InRange out 8 p → X p)
    (ho : Mapped m.dmem out 8) (ho' : Mapped m'.dmem out 8) (h : RtPost rt S γ.rt σ' (InRange out 8) m m')
    (hng : NoGift γ.rt σ' m) (hH : Handed S γ.rt σ' (fun _ ↦ False) m m' q n) (hlive : σ'.live = (q, n) :: γ.rt.live) :
    CutOk rt T w γ (handOut γ w (q, n) σ') d m'.dmem X (fun _ ↦ False) := by
  obtain ⟨⟨-, hk'⟩, hinv, hla, hso, -, hgot, hth⟩ := h
  -- the memory at the call, with the out word as the call leaves it
  let d2 : DataMem := writeBytes m.dmem out (fun i ↦ (m'.dmem.get? (out + BitVec.ofNat 64 i)).getD 0) 8
  have hin : ∀ p, InRange out 8 p → d2.get? p = m'.dmem.get? p := fun p hp ↦ by
    show (writeBytes _ _ _ 8).get? p = _
    rw [get?_writeBytes _ _ _ _ _ (by decide), ite_eq_left (show (p - out).toNat < 8 from hp), BarFix.at_off]
    have back : ∀ x : Option UInt8, x.isSome → some (x.getD 0) = x := fun x hx ↦ by cases x <;> simp_all
    exact back _ (BarFix.mapped ho' hp)
  have hout : ∀ p, ¬ InRange out 8 p → d2.get? p = m.dmem.get? p := fun p hp ↦ by
    show (writeBytes _ _ _ 8).get? p = _
    rw [get?_writeBytes _ _ _ _ _ (by decide)]
    exact ite_eq_right hp
  have hk2 : Kept m.dmem d2 := kept_writeBytes _ _ _ _
  have none2 : ∀ p, (m.dmem.get? p).isNone → (d2.get? p).isNone := fun p hp ↦ by
    rw [hout p fun h ↦ not_isSome hp (BarFix.mapped ho h)]
    exact hp
  refine malloc_core (S := S) (m := { m with dmem := d2 }) hg (fun p hp ↦ hk2 p (hk p hp)) (fun p hp ↦ ?_)
    (fun p hp ↦ hX p (.inl hp)) (fun p hp hm ↦ ?_) ⟨hinv, hla, hgot⟩ (fun p hp ↦ ?_)
    (fun p hp ↦ (hng p hp).imp_right fun h ↦ .inl (none2 p h)) hth hlive fun p hp ↦ ?_
  · exact (hout p fun h ↦ hp (hX p (.inr h))).trans (hs p hp)
  · by_cases hi : InRange out 8 p
    · exact BarFix.mapped ho' hi
    · have hm : (d2.get? p).isSome := hm
      rw [hout p hi] at hm
      exact hk' p (fun h ↦ h.elim hp False.elim) hm
  · by_cases hi : InRange out 8 p
    · exact (hin p hi).symm
    · refine (hso p ?_).trans (hout p hi).symm
      rintro (h | h | h | h)
      · exact hp (.inl h)
      · exact hp (.inr (.inl h))
      · exact hi h
      · exact hp (.inr (.inr (.inr (none2 p h))))
  · exact (handed_src hH hp).imp_right (Or.imp_left (none2 p))

end

end ProverAsm.Runtime.RtCuts

namespace ProverX64V3Clmul.Runtime.SegAlloc

open NativeRustcX64 ProverAsm.Runtime

set_option Elab.async false

@[expose] public section

end

public section

section
variable [Host] {D : Disp} {U A : Prop} {R W : Claim → BitVec 64 → Prop}
  {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {n : Claim → Nat}
  {B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop} {c : Claim} {m0 : MachineData}
  {γ : Ghost} {S i : Nat}

end

end

#guard_axioms ProverAsm.Runtime.RtCuts.posix_cut

end ProverX64V3Clmul.Runtime.SegAlloc
