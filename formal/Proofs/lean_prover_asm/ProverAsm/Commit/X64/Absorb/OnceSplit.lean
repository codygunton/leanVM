module

public import ProverAsm.Commit.X64.Absorb.OnceInit
public import ProverAsm.Runtime.OnceOwner

/-!
# `initialize`'s call of `Once::call` as a begin and an end

`once_call_in` takes the call as one step (`OnceCallIn`), which has the `Once` word in its write set. On the pool's
machine the call is two moves, with the closure's own segments between them:

- `once_begin`: at the entry of `Once::call` with the word INCOMPLETE, the move `OnceBeginIn` to the closure's entry,
  where the word is RUNNING and the closure's precondition holds;
- `once_end`: at the closure's return, the move `OnceEndIn` to the state right after `Once::call` (`OnceBack`).

Their footprints are the call's stack and, for the begin, the vtable's word. `split_off`: no byte of the `OnceLock` is
in them, so none of its `Once` word.

`once_end` takes the closure's run as one relation from its entry to its return (`ClosurePost`). Other claims make no
move in it. A run in segments, with other claims' moves between them, needs the closure's part after `calloc` from the
memory at that cut; that is not here.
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

/-- **The `OnceLock` is off the footprints of the begin and of the end**, its `Once` word included. -/
theorem split_off (h : OnceInitPre rt (initStack Sc) σ n fp m0) {q : BitVec 64} (hq : InRange (reg m0 .rdi) 24 q) :
    ¬ (InRange claimOnceSlot.1 8 q ∨ scratchRet m0 (initStack Sc) q) := by
  rintro (hs | hs)
  · obtain ⟨-, -, hreg, -⟩ := nums h
    have hL := (hreg _ List.mem_cons_self).1
    have hV := (hreg claimOnceSlot (by simp)).1
    have hLV := (List.pairwise_cons.mp h.2.2.2.2.2.2.1.2).1 claimOnceSlot (by simp)
    unfold Apart at hLV
    simp only [claimOnceSlot] at hL hV hLV hs
    rw [inRange_num rfl hL] at hq
    rw [inRange_num rfl hV] at hs
    omega
  · exact (lock_off h hq).2.2 hs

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
      ClosurePre rt Sc σ (off (stackBelow m0 48) 24) (reg m0 .rsi) (reg m0 .rdi) n o.m1 := by
  obtain ⟨hpreO, hdf, h16, hw3, hnwW, hwOff, hgotW, hvt, hvnw⟩ := once_pre h a
  obtain ⟨hsr, hs⟩ := once_stack h a
  refine ⟨Sc + closureFrame, σ, Kraken.label! claimOnceClosureLabel, hpc,
    ⟨hσ, hpreO, hdf, h16, .inl hw3, hnwW, hwOff, hgotW, hvt, hvnw⟩, hw3, fun q hq ↦ ?_, fun q hq ↦ hWr q (hs q hq),
    fun m1 hcb hrun ↦ ⟨rfl, rfl, rfl, a.rdi, hrun, hcb, closure_pre h a hcb⟩⟩
  rcases hq with hq | hq
  · rw [a.rdx] at hq
    exact hRd q (.inl hq)
  · exact hRd q (.inr (hsr q hq))

end

section
variable [Host] {k : Nat} {rt : Runtime} {Sc n : Nat} {σ : RtState} {m0 m m1 : MachineData}

/-- **The call ends**: at the closure's return, in the call that `once_begin` opened from `m`, the closure entered at
`m1`, one move of the machine (`OnceEndIn`) sets the word COMPLETE and returns to `initialize`, right after
`Once::call`. The closure left the word RUNNING, as it was at its entry (`hrun`). -/
theorem once_end (h : OnceInitPre rt (initStack Sc) σ n none m0) (a : AtCall m0 m)
    (hret : retOf m = Host.addrOf (k + b3Offset)) (hcb : OnceCallback rt (Sc + closureFrame) σ m m1)
    (hrun : OnceRunning m1.dmem (reg m .rdi)) {st : MachineState}
    (hr : RetOf (ClosurePost rt Sc σ (off (stackBelow m0 48) 24) (reg m0 .rdi) n) m1 st)
    {Rd Wr : BitVec 64 → Prop} (hRd : ∀ q, scratchRet m0 (initStack Sc) q → Rd q)
    (hWr : ∀ q, scratch m0 (initStack Sc) q → Wr q) :
    OnceEndIn Rd Wr ⟨Sc + closureFrame, m, m1⟩ st (OnceBack k rt Sc n σ m0) := by
  obtain ⟨hpc, hrsp, hpost⟩ := hr
  obtain ⟨hsv, hdf, hsame, -⟩ := closure_ret h a hcb hpost
  obtain ⟨hsr, hs⟩ := once_stack h a
  refine ⟨hpc, hrsp, hsv.1, hdf, fun p hp ↦ hsame p (.inl hp), hrun.kept fun q hq ↦ hsame q (.inr hq),
    fun q hq ↦ hRd q (hsr q hq), fun q hq ↦ hWr q (hs q hq), fun st' h1 h2 h3 h4 h5 _ h7 h8 ↦ ?_⟩
  have hk : Kept m.dmem m1.dmem := hcb.2.2.2.2.1
  exact ⟨h1.trans hret, by rw [h2]; exact congrArg (· + 8#64) a.rsp,
    back_post h a ⟨h3, fun p hp hm ↦ h5 p (hsv.2 p hp (hk p hm))⟩ h4 hcb hpost h5 h7 h8⟩

end

end

#guard_axioms split_off
#guard_axioms once_begin
#guard_axioms once_end

end ProverAsm.Commit.X64.OnceInit
