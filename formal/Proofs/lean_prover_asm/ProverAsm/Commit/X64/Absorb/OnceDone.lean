module

public import ProverAsm.Runtime.X64.OnceRoom
public import ProverAsm.Commit.X64.Absorb.ClosureSplit
public import ProverAsm.Runtime.AtomicLoad

/-!
# `initialize`'s call of `Once::call`, for each value of the word there

`initialize` calls `Once::call` when its load of the `Once` word gave a value that is not `0`. Other claims can move
between that load and the call, so the word at the call can be any of the four values:

- `3`: the call begins (`once_begin`);
- `0`: another claim published since the load, and the call returns at once (`once_done`). `initialize` goes on as after
  its own publication (`Published`);
- `1` or `5`: another claim has the call open, and this claim waits (`once_wait`). It has no move from this state.

No case has the `Once` word in the claim's footprint.
-/

namespace ProverAsm.Commit.X64.OnceInit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle
open ProverX64V3Clmul.Commit.MerkleProgressClosure0 ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr
open ProverAsm.Commit.X64.Once (closureFrame ClosurePre)

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {Sc n : Nat} {σ : RtState} {m0 : MachineData}

/-- `once_done` with at least `b` bytes for the call, as `once_begin_from`. -/
theorem once_done_from {fp : BitVec 64 × Nat} (h : OnceInitPre rt (initStack Sc) σ n (some fp) m0) {st : MachineState}
    (a : AtCall m0 st.data) (hpc : st.pc = Kraken.label! onceCallLabel)
    (hret : retOf st.data = Host.addrOf (k + b3Offset)) (hσ : rt.pre σ) {Rd Wr : BitVec 64 → Prop} {b : Nat}
    (hb : b ≤ Sc + closureFrame)
    (hRd : ∀ q, InRange claimOnceSlot.1 8 q ∨ scratchRet m0 (initStack Sc) q → Rd q)
    (hWr : ∀ q, scratch m0 (initStack Sc) q → Wr q) : DoneFrom b rt Rd Wr st (Published k Sc m0 st.data) := by
  obtain ⟨f, nf⟩ := fp
  obtain ⟨hpreO, hdf, h16, hw, hnwW, hwOff, hgotW, hvt, hvnw⟩ := once_pre_at h a h.2.2.2.2.1.1
  obtain ⟨hsr, hs⟩ := once_stack h a
  refine ⟨Sc + closureFrame, σ, Kraken.label! claimOnceClosureLabel, hpc,
    ⟨⟨hb, hσ⟩, hpreO, hdf, h16, .inr hw, hnwW, hwOff, hgotW, hvt, hvnw⟩, hw, fun q hq ↦ ?_, fun q hq ↦ hWr q (hs q hq),
    fun s' ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ?_⟩
  · rcases hq with hq | hq
    · rw [a.rdx] at hq
      exact hRd q (.inl hq)
    · exact hRd q (.inr (hsr q hq))
  · refine ⟨h1.trans hret, by rw [h2]; exact congrArg (· + 8#64) a.rsp, fun r hr ↦ (h3 r hr).trans (a.saved.1 r hr),
      h4, h5, h7, ?_, fun q hq ↦ h6 q fun hx ↦ hq (.inr (hs q hx))⟩
    rw [← a.rdi]
    refine hw.of_agree fun i hi ↦ h6 _ fun hx ↦ (hwOff _ (inRange_add hi (by omega))).2 ?_
    unfold scratch InRange at hx
    unfold scratchRet InRange
    omega

/-- **The call on a COMPLETE word**: at `Once::call`'s entry in `initialize`, entered at `m0` with the flags there, one
move of the machine (`OnceDoneIn`) returns to `initialize`, right after `Once::call` (`Published`). `Rd` has the
vtable's word and `initialize`'s stack, `Wr` that stack. No premise asks for the word in them. -/
theorem once_done {fp : BitVec 64 × Nat} (h : OnceInitPre rt (initStack Sc) σ n (some fp) m0) {st : MachineState}
    (a : AtCall m0 st.data) (hpc : st.pc = Kraken.label! onceCallLabel)
    (hret : retOf st.data = Host.addrOf (k + b3Offset)) (hσ : rt.pre σ) {Rd Wr : BitVec 64 → Prop}
    (hRd : ∀ q, InRange claimOnceSlot.1 8 q ∨ scratchRet m0 (initStack Sc) q → Rd q)
    (hWr : ∀ q, scratch m0 (initStack Sc) q → Wr q) : OnceDoneIn rt Rd Wr st (Published k Sc m0 st.data) :=
  (once_done_from h a hpc hret hσ (Nat.zero_le _) hRd hWr).done

/-- **The call on a RUNNING word**: `Once::call`'s entry has the word as it was after the load's segment began
(`hrun`), RUNNING. The word is off `initialize`'s locals. -/
theorem running_at {st : MachineState} (a : AtCall m0 st.data)
    (hrun : OnceRunning m0.dmem (off (reg m0 .rdi) 16))
    (hoff : ∀ q, InRange (off (reg m0 .rdi) 16) 4 q → ¬InRange (stackBelow m0 48) 48 q) :
    OnceRunning st.data.dmem (reg st.data .rdi) := by
  rw [a.rdi]
  exact hrun.kept fun q hq ↦ a.same q (hoff q hq)

variable {tb : BitVec 64} {Rd Wr oR oW held Sh : BitVec 64 → Prop}
  {G : (BitVec 64 → Prop) → Option OnceRun → MachineState → Prop} {st : MachineState}

/-- **A caller waits**: at `Once::call` with the word RUNNING, another claim having the call open (`hh`), the segment
ends with no move (`SegEnd`'s last case). -/
theorem once_wait {stop : MachineState → Prop} (a : AtCall m0 st.data) (hpc : st.pc = Kraken.label! onceCallLabel)
    (hrun : OnceRunning m0.dmem (off (reg m0 .rdi) 16))
    (hoff : ∀ q, InRange (off (reg m0 .rdi) 16) 4 q → ¬InRange (stackBelow m0 48) 48 q)
    (hh : held (off (reg m0 .rdi) 16)) (hw : ∀ q, InRange (off (reg m0 .rdi) 16) 4 q → Sh q ∧ ¬oW q) :
    SegEnd Host.exe rt tb none Rd Wr oR oW held Sh stop st G :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, by rw [a.rdi]; exact hh,
    fun q hq ↦ hw q (by rw [← a.rdi]; exact hq), hpc, running_at a hrun hoff⟩)))))))

end

end

#guard_axioms once_done_from
#guard_axioms once_done
#guard_axioms once_wait

end ProverAsm.Commit.X64.OnceInit
