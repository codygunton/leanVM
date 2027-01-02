module

public import ProverAsm.Runtime.RunData
public import ProverAsm.Runtime.SegQuiet
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# A segment whose calls of the memory functions have their return address among the bytes that it writes

`MemCallIn` has a call's return address among the bytes that the segment reads, not among those that it writes. A caller whose precondition
gives the C library's fixed bytes off what it writes (`DataRule`) cannot give the rule of a call from that alone: the data rule of a copy counts the
return address too. `RunStepW` is `RunStepIn` with the return address among the written bytes, as it is: the `call` wrote it.

- `RunStepW`; `runW_in`: such a run is one of `RunStepIn`. `toRunW`: so is a run of the program's own steps.
- `memcpy_runW`: a call of `memcpy` is one step.
- `quiet_runW`: from a memory with the fixed bytes off what the run writes, it is a run of the program.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- **One step inside a segment**, with a call's return address among the bytes that the segment writes. -/
def RunStepW [Host] (exe : Executable) (rt : Runtime) (Rd Wr : BitVec 64 → Prop) (st : MachineState) (post : MachineState → Prop) : Prop :=
  step1In exe Rd Wr st post ∨ (MemCallIn rt Rd Wr st post ∧ ∀ q, InRange (rspOf st.data) 8 q → Wr q)

section
variable {m : MachineData} {S : Nat} {q : BitVec 64}

/-- A byte of a callee's stack or of its return address is in one of the two. -/
theorem scratchRet_or (h : scratchRet m S q) : scratch m S q ∨ InRange (rspOf m) 8 q := by
  unfold scratchRet scratch InRange at *
  have := (rspOf m).isLt
  have := q.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at *
  omega

/-- The return address is on a callee's stack with it. -/
theorem slot_ret (hS : StackOk m S) (h : InRange (rspOf m) 8 q) : scratchRet m S q := by
  have h1 := hS.1
  unfold scratchRet InRange at *
  have := (rspOf m).isLt
  have := q.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at *
  omega

end

section
variable [Host] {rt : Runtime} {Rd Wr : BitVec 64 → Prop} {st : MachineState} {P : MachineState → Prop}

/-- A run with the return addresses among the written bytes is a run. -/
theorem runW_in (h : Eventually (RunStepW Host.exe rt Rd Wr) P st) : Eventually (RunStepIn Host.exe rt Rd Wr) P st :=
  Eventually.of_imp (fun _ _ h ↦ h.imp_right And.left) h

/-- The program's own steps are steps of the segment. -/
theorem toRunW (h : Eventually (step1Acc Rd Wr Host.exe) P st) : Eventually (RunStepW Host.exe rt Rd Wr) P st :=
  Eventually.of_imp (fun _ _ h ↦ .inl (step1Acc_iff.mp h)) h

/-- **A call of `memcpy` is one step of a claim's segment**, from a state whose arguments and stack are the segment's bytes. -/
theorem memcpy_runW : SpecR (RunStepW Host.exe rt.loose Rd Wr) (Kraken.label! "memcpy")
    (fun m ↦ MemcpyPre m ∧ StackOk m rt.budget ∧ CallRule m ∧
      (∀ q, InRange (reg m .rsi) (reg m .rdx).toNat q ∨ scratchRet m rt.budget q → Rd q) ∧
      ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratchRet m rt.budget q → Wr q)
    (fun m m' ↦ UpToScratch rt.budget MemcpyPost m m' ∧ m'.df = false) := fun m ⟨h1, h2, h3, h4, h5⟩ ↦
  .step _ (fun st ↦ RetOf (fun m m' ↦ UpToScratch rt.budget MemcpyPost m m' ∧ m'.df = false) m st)
    (.inr ⟨.inl ⟨rt.budget, Nat.le_refl _, rfl, h1, h2, .loose h3, h4, fun q hq ↦ h5 q (hq.imp_right ret_of_scratch), fun _ hs ↦ hs⟩,
      fun q hq ↦ h5 q (.inr (slot_ret h2 hq))⟩)
    fun _ hs ↦ .done _ hs

/-- A claim's call of a memory function is one of the machine, where the fixed bytes are in place and off what the segment writes. -/
theorem memCall_data (h : MemCallIn rt.loose Rd Wr st P) (hs : ∀ q, InRange (rspOf st.data) 8 q → Wr q) (hd : rt.DataOk Wr st.data.dmem) :
    MemCallIn rt Rd Wr st P := by
  have ok : ∀ {S : Nat}, (∀ q, InRange (reg st.data .rdi) (reg st.data .rdx).toNat q ∨ scratch st.data S q → Wr q) →
      CallRule st.data → DataRule rt (CopyMem S st.data) st.data := fun hw hc ↦
    .of_data hc fun p b hp ↦ ⟨(hd p b hp).1, fun h ↦ (hd p b hp).2 (h.elim (fun h ↦ hw p (.inl h)) fun h ↦
      (scratchRet_or h).elim (fun h ↦ hw p (.inr h)) (hs p))⟩
  rcases h with ⟨S, hb, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨S, hb, h1, h2, h3, h4, h5, h6⟩ |
    ⟨S, hb, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨S, hb, h1, h2, h3, h4, h5, h6⟩
  · exact .inl ⟨S, hb, h1, h2, h3, ok h6 h4.call, h5, h6, h7⟩
  · exact .inr (.inl ⟨S, hb, h1, h2, ok h5 h3.call, h4, h5, h6⟩)
  · exact .inr (.inr (.inl ⟨S, hb, h1, h2, h3, ok h6 h4.call, h5, h6, h7⟩))
  · exact .inr (.inr (.inr ⟨S, hb, h1, h2, h3, h4, h5, h6⟩))

/-- **A segment is a run of the program**, from the contracts of the memory functions, where the fixed bytes are in place at its start and off
what it writes. -/
theorem quiet_runW (hM : MemSpecs rt rt.budget) (h : Eventually (RunStepW Host.exe rt.loose Rd Wr) P st) (hd : rt.DataOk Wr st.data.dmem) :
    Eventually (step1 Host.exe) P st := by
  induction h with
  | done s h => exact .done _ h
  | step s mid h _ ih =>
    have next : ∀ {d : DataMem}, SameOutside s.data.dmem d Wr → rt.DataOk Wr d := fun hs p b hp ↦
      ⟨(hs p (hd p b hp).2).trans (hd p b hp).1, (hd p b hp).2⟩
    rcases h with h | ⟨h, hs⟩
    · exact NativeRustcX64.Eventually.bind (Kraken.Effects.AllAcc.step1 (step1Acc_iff.mpr (step1In_writes h))) fun s1 hm ↦ ih s1 hm.1 (next hm.2)
    · exact (memCall_step1 hM (memCall_data h hs hd)).bindR fun s1 hm ↦ ih s1 hm.1 (next hm.2)

end

end

#guard_axioms quiet_runW

end ProverAsm.Runtime
