module

public import ProverAsm.Runtime.X64.OnceRoom
public import ProverAsm.Commit.X64.Absorb.OnceInit
public import ProverAsm.Runtime.OnceOwner

/-!
# `initialize`'s call of `Once::call` as a begin and an end

`once_call_in` takes the call as one step (`OnceCallIn`), which has the `Once` word in its write set. On the pool's
machine the call is two moves, with the closure's own segments between them:

- the begin (`once_begin`): at the entry of `Once::call` with the word INCOMPLETE, the move `OnceBeginIn` to the
  closure's entry, where the word is RUNNING and the closure's precondition holds;
- the end: at the closure's return, the move `OnceEndIn` to the state right after `Once::call`. It is not here.

The begin's footprint is the call's stack and the vtable's word.
-/

namespace ProverAsm.Commit.X64.OnceInit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle
open ProverX64V3Clmul.Commit.MerkleProgressClosure0 ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr
open ProverAsm.Commit.X64.Once (closureFrame ClosurePre ClosurePost)

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {Sc n : Nat} {σ : RtState} {fp : Option (BitVec 64 × Nat)}
  {m0 m : MachineData}

/-- `Once::call`'s stack is in `initialize`'s. -/
theorem once_stack (h : OnceInitPre rt (initStack Sc) σ n fp m0) (a : AtCall m0 m) :
    (∀ q, scratchRet m (Sc + closureFrame + onceFrame) q → scratchRet m0 (initStack Sc) q) ∧
      ∀ q, scratch m (Sc + closureFrame + onceFrame) q → scratch m0 (initStack Sc) q := by
  have hT := (nums h).1
  have htop := (nums h).2.1
  have hB := base_toNat h
  have hr : (rspOf m).toNat = (rspOf m0).toNat - 48 := by rw [a.rsp, hB]
  have hso : Sc + closureFrame + onceFrame = Sc + 144 := rfl
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · rw [scratchRet_iff (by rw [hr, hso]; omega) (by rw [hr]; omega), hr, hso] at hq
    exact (sr_iff h q).2 (by omega)
  · have := once_scratch h a hq
    exact (s0_iff h q).2 (by omega)

/-- `once_begin` with at least `b` bytes for the call. With `b = rt.budget` the premise follows from
`rt.budget ≤ Sc`, which the closure's `calloc` needs too. -/
theorem once_begin_from (h : OnceInitPre rt (initStack Sc) σ n none m0) {st : MachineState} (a : AtCall m0 st.data)
    (hpc : st.pc = Kraken.label! onceCallLabel) (hσ : rt.pre σ) {Rd Wr : BitVec 64 → Prop} {b : Nat}
    (hb : b ≤ Sc + closureFrame)
    (hRd : ∀ q, InRange claimOnceSlot.1 8 q ∨ scratchRet m0 (initStack Sc) q → Rd q)
    (hWr : ∀ q, scratch m0 (initStack Sc) q → Wr q) :
    BeginFrom b rt Rd Wr st fun o s ↦ o.S = Sc + closureFrame ∧ o.m = st.data ∧
      s = ⟨o.m1, Kraken.label! claimOnceClosureLabel⟩ ∧ reg o.m .rdi = off (reg m0 .rdi) 16 ∧
      OnceRunning o.m1.dmem (reg o.m .rdi) ∧ OnceCallback rt (Sc + closureFrame) σ o.m o.m1 ∧
      ClosurePre rt Sc σ (off (stackBelow m0 48) 24) (reg m0 .rsi) (reg m0 .rdi) n o.m1 := by
  obtain ⟨hpreO, hdf, h16, hw3, hnwW, hwOff, hgotW, hvt, hvnw⟩ := once_pre h a
  obtain ⟨hsr, hs⟩ := once_stack h a
  refine ⟨Sc + closureFrame, σ, Kraken.label! claimOnceClosureLabel, hpc,
    ⟨⟨hb, hσ⟩, hpreO, hdf, h16, .inl hw3, hnwW, hwOff, hgotW, hvt, hvnw⟩, hw3, fun q hq ↦ ?_,
    fun q hq ↦ hWr q (hs q hq),
    fun m1 hcb hrun ↦ ⟨rfl, rfl, rfl, a.rdi, hrun, hcb, closure_pre h a hcb⟩⟩
  rcases hq with hq | hq
  · rw [a.rdx] at hq
    exact hRd q (.inl hq)
  · exact hRd q (.inr (hsr q hq))

/-- **The call begins**: at `Once::call`'s entry in `initialize`, entered at `m0` on no flags, one move of the machine
(`OnceBeginIn`) sets the word RUNNING and enters the closure, whose precondition holds there. `Rd` has the vtable's word
and `initialize`'s stack, `Wr` that stack; no premise asks for the word in them. -/
theorem once_begin (h : OnceInitPre rt (initStack Sc) σ n none m0) {st : MachineState} (a : AtCall m0 st.data)
    (hpc : st.pc = Kraken.label! onceCallLabel) (hσ : rt.pre σ) {Rd Wr : BitVec 64 → Prop}
    (hRd : ∀ q, InRange claimOnceSlot.1 8 q ∨ scratchRet m0 (initStack Sc) q → Rd q)
    (hWr : ∀ q, scratch m0 (initStack Sc) q → Wr q) :
    OnceBeginIn rt Rd Wr st fun o s ↦ o.S = Sc + closureFrame ∧ o.m = st.data ∧
      s = ⟨o.m1, Kraken.label! claimOnceClosureLabel⟩ ∧ reg o.m .rdi = off (reg m0 .rdi) 16 ∧
      OnceRunning o.m1.dmem (reg o.m .rdi) ∧ OnceCallback rt (Sc + closureFrame) σ o.m o.m1 ∧
      ClosurePre rt Sc σ (off (stackBelow m0 48) 24) (reg m0 .rsi) (reg m0 .rdi) n o.m1 :=
  (once_begin_from h a hpc hσ (Nat.zero_le _) hRd hWr).begin

end

end

#guard_axioms once_begin_from
#guard_axioms once_begin

end ProverAsm.Commit.X64.OnceInit
