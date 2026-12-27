module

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

`call_segEnd` has the three cases as one end of a segment. Its premises name what the machine must give in each case.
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

/-- **The call on a COMPLETE word**: at `Once::call`'s entry in `initialize`, entered at `m0` with the flags there, one
move of the machine (`OnceDoneIn`) returns to `initialize`, right after `Once::call` (`Published`). `Rd` has the
vtable's word and `initialize`'s stack, `Wr` that stack. No premise asks for the word in them. -/
theorem once_done {fp : BitVec 64 × Nat} (h : OnceInitPre rt (initStack Sc) σ n (some fp) m0) {st : MachineState}
    (a : AtCall m0 st.data) (hpc : st.pc = Kraken.label! onceCallLabel)
    (hret : retOf st.data = Host.addrOf (k + b3Offset)) (hσ : rt.pre σ) {Rd Wr : BitVec 64 → Prop}
    (hRd : ∀ q, InRange claimOnceSlot.1 8 q ∨ scratchRet m0 (initStack Sc) q → Rd q)
    (hWr : ∀ q, scratch m0 (initStack Sc) q → Wr q) : OnceDoneIn rt Rd Wr st (Published k Sc m0 st.data) := by
  obtain ⟨f, nf⟩ := fp
  obtain ⟨hpreO, hdf, h16, hw, hnwW, hwOff, hgotW, hvt, hvnw⟩ := once_pre_at h a h.2.2.2.2.1.1
  obtain ⟨hsr, hs⟩ := once_stack h a
  refine ⟨Sc + closureFrame, σ, Kraken.label! claimOnceClosureLabel, hpc,
    ⟨hσ, hpreO, hdf, h16, .inr hw, hnwW, hwOff, hgotW, hvt, hvnw⟩, hw, fun q hq ↦ ?_, fun q hq ↦ hWr q (hs q hq),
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
theorem once_wait (a : AtCall m0 st.data) (hpc : st.pc = Kraken.label! onceCallLabel)
    (hrun : OnceRunning m0.dmem (off (reg m0 .rdi) 16))
    (hoff : ∀ q, InRange (off (reg m0 .rdi) 16) 4 q → ¬InRange (stackBelow m0 48) 48 q)
    (hh : held (off (reg m0 .rdi) 16)) (hw : ∀ q, InRange (off (reg m0 .rdi) 16) 4 q → Sh q ∧ ¬oW q) :
    SegEnd Host.exe rt tb none Rd Wr oR oW held Sh st G :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, by rw [a.rdi]; exact hh,
    fun q hq ↦ hw q (by rw [← a.rdi]; exact hq), hpc, running_at a hrun hoff⟩)))))))

/-- **`initialize`'s call of `Once::call` ends a segment, whatever the word is there.** `m0` is `initialize`'s state in
the memory of this segment. `hnow` gives one of three cases:

- the word is INCOMPLETE and no other claim reads it: the closure is entered, the call open (`hbeg`);
- the word is COMPLETE: the call returns (`hdone`);
- the word is RUNNING and another claim has the call open: the claim waits.

The claim may share the word, and no other claim has it in its write set (`hw`). -/
theorem call_segEnd (a : AtCall m0 st.data) (hpc : st.pc = Kraken.label! onceCallLabel)
    (hret : retOf st.data = Host.addrOf (k + b3Offset)) (hσ : rt.pre σ)
    (hRd : ∀ q, InRange claimOnceSlot.1 8 q ∨ scratchRet m0 (initStack Sc) q → Rd q)
    (hWr : ∀ q, scratch m0 (initStack Sc) q → Wr q)
    (hw : ∀ q, InRange (off (reg m0 .rdi) 16) 4 q → Sh q ∧ ¬oW q)
    (hnow : (OnceInitPre rt (initStack Sc) σ n none m0 ∧ ∀ q, InRange (off (reg m0 .rdi) 16) 4 q → ¬oR q) ∨
      (∃ fp, OnceInitPre rt (initStack Sc) σ n (some fp) m0) ∨
      (held (off (reg m0 .rdi) 16) ∧ OnceRunning m0.dmem (off (reg m0 .rdi) 16) ∧
        ∀ q, InRange (off (reg m0 .rdi) 16) 4 q → ¬InRange (stackBelow m0 48) 48 q))
    (hbeg : ∀ (o : OnceRun) (s : MachineState), o.S = Sc + closureFrame → o.m = st.data →
      s = ⟨o.m1, Kraken.label! claimOnceClosureLabel⟩ → OnceRunning o.m1.dmem (off (reg m0 .rdi) 16) →
      OnceCallback rt (Sc + closureFrame) σ o.m o.m1 →
      ClosurePre rt Sc σ (off (stackBelow m0 48) 24) (reg m0 .rsi) (reg m0 .rdi) n o.m1 →
      G (fun _ ↦ False) (some o) s)
    (hdone : ∀ s, Published k Sc m0 st.data s → G (fun _ ↦ False) none s) :
    SegEnd Host.exe rt tb none Rd Wr oR oW held Sh st G := by
  have hw' : ∀ q, InRange (reg st.data .rdi) 4 q → Sh q ∧ ¬oW q := fun q hq ↦ hw q (by rw [← a.rdi]; exact hq)
  rcases hnow with ⟨h, hq⟩ | ⟨fp, h⟩ | ⟨hh, hrun, hoff⟩
  · obtain ⟨S, σ', f, h1, h2, h3, h4, h5, h6⟩ := once_begin h a hpc hσ hRd hWr
    refine .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, hw', fun q hq' ↦ hq q (by rw [← a.rdi]; exact hq'),
      S, σ', f, h1, h2, h3, h4, h5, fun m1 h7 h8 ↦ ?_⟩)))))
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := h6 m1 h7 h8
    exact hbeg _ _ e1 e2 e3 (by rw [← e4]; exact e5) e6 e7
  · obtain ⟨S, σ', f, h1, h2, h3, h4, h5, h6⟩ := once_done (k := k) h a hpc hret hσ hRd hWr
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hw', S, σ', f, h1, h2, h3, h4, h5,
      fun s' h7 ↦ hdone s' (h6 s' h7)⟩)))))))
  · exact once_wait a hpc hrun hoff hh hw

end

end

#guard_axioms once_done
#guard_axioms once_wait
#guard_axioms call_segEnd

end ProverAsm.Commit.X64.OnceInit
