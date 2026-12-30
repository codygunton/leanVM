module

public import ProverX64V3Clmul.Execute.ExecOnce.EarlyPost
public import ProverX64V3Clmul.Execute.ExecOnce.OnceCallees
import ProverX64V3Clmul.Execute.WalkMem.TextCallsOf
import ProverAsm.Heavy

/-!
# `execute_once` with a main frame that is too large, for any stop of its error (x86-64)

Such a call makes an error before the walk and returns it. The text of the error may name a function of the program. It is short if no name in the program's sites is long (`NoLong (sitesFoot d p)`), and then the call stops only where an allocation fails. A program without
functions and lines, as `start` makes it, is one such case (`bare_noLong`).

- `ErrNewShort rt S Stp`: `ExecError::new` for a program without a long name, with the stops `Stp`: from its contract that may stop at each allocation failure's entry (`ErrNewShort.of_alloc`), or from the placed code, where a failed allocation is the only stop (`once_errNew_short`);
- **`early_call_of`**: `early_call` with the stops `Stp`, for any layout of the program.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.End
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.SegWalk (NoLong sitesFoot)

public section

variable [Host] {rt : Runtime} {tb : BitVec 64} {S : Nat}

/-- **`ExecError::new` for a program without a long name**, with the stops `Stp`. -/
@[expose] def ErrNewShort (rt : Runtime) (S : Nat) (Stp : MachineState → Prop) : Prop :=
  ∀ σ m, SegWalk.ErrNewPre rt S σ m → NoLong (sitesFoot m.dmem (reg m .rsi)) →
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
        SegWalk.ErrNewPost rt S σ (fun i ↦ m.dmem.get? (reg m .rcx + BitVec.ofNat 64 i)) m st.data) ∨ Stp st) ⟨m, Kraken.label! SegWalk.execErrorNewLabel⟩

theorem ErrNewShort.of_alloc {Stp : MachineState → Prop} (h : SegWalk.ExecErrorNewAllocSpec rt S) (hs : ∀ st, ProverAsm.Statement.AtAllocFailure st → Stp st) : ErrNewShort rt S Stp := fun σ m hm _ ↦
  (h σ m hm).mono fun _ h ↦ h.imp_right (hs _)

/-- **From the placed code**, for every shared memory. -/
theorem once_errNew_short {Stp : MachineState → Prop} (C : OnceCode) (L : LoneLib rt tb) (hS : rt.budget + onceCallRoom ≤ S) (Sh : Shared) (hs : ∀ st, AllocAbort st → Stp st) : ErrNewShort (plainRt rt Sh) S Stp := fun σ m hm hsh ↦ by
  obtain ⟨_, h⟩ := C.errNew
  exact (WalkMem.errNew_narrow h C.fmt (lib_shared L Sh) (by unfold onceCallRoom at hS; omega) σ m
    ⟨hm, fun _ _ ↦ trivial, fun _ _ _ ↦ ⟨trivial, trivial⟩, fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ _ _ _ h ↦ h, .inr hsh⟩).mono fun _ h ↦ h.imp_right (hs _)

/-- **At a call whose program has no long name.** -/
theorem ErrNewShort.at {c : Call} {Stp : MachineState → Prop} (h : ErrNewShort c.rt c.S Stp) (hb : NoLong (sitesFoot c.m0.dmem c.prog)) : ErrNewAt c Stp := fun σ m hm hsi hs ↦
  h σ m hm (hsi ▸ hb.mono fun _ hq ↦ SegWalk.sitesFoot_of_agree hs hq)

variable {V : ExecVocab} {Z : BitVec 64 → Prop} {σz σ : RtState} {mz m : MachineData} {PR : ProgramRepr} {So k : Nat} {H : BitVec 64 → Prop} {x : Input}
  {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {seg : Bool} {Block : Type} {Stp : MachineState → Prop}

/-- **A call of `execute_once` with a main frame that is too large** (`hl`): from its entry it returns with the fault `outOfMemory` at `pc` 0, or stops in the making of the error. -/
theorem early_call_of {Rel : OnceRel RunTrace Block} (hV : VStable V) (hpl : Placed code k) (h : ExecuteOncePre V Z σz mz PR rt (So + frameSize) σ H x program bl seg m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hO : OnceConsts Z σz mz) (hP : ProgramLaws PR) (hN : NameLaw PR) (hsh : NoLong (sitesFoot m.dmem (reg m .rsi))) (hl : ProverAsm.Model.Execute.maxCells ≤ program.decoded.mainFrame)
    (hbc : BcmpSpec So) (hdk : DfKept) (hfmt : ∀ Sh, TwiceFormatSpec (plainRt rt Sh) So) (hnew : ∀ Sh, ErrNewShort (plainRt rt Sh) So Stp)
    (hR : ∀ ks, Rel program seg (.error ⟨0, .outOfMemory⟩) ks) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ExecuteOncePost V Rel (runRepr Block) rt (So + frameSize) σ H program seg m st.data) ∨ Stp st)
      ⟨m, Host.addrOf k⟩ := by
  have he := (entry_of_shared (h.hist hV) hsp hv hO hP hN).1
  have hnm : (program.decoded.witness.map (·.1)).Nodup := by
    obtain ⟨-, -, hwit, -⟩ := hsp.context hv
    rw [hwit]
    exact hv.2.2.2.2
  refine (early_run_of hpl he hbc hdk (hfmt _) ((hnew _).at hsh) (.inr hl)).mono fun st h1 ↦ ?_
  rcases h1 with h1 | h1 | h1
  · exact .inl ⟨h1.pc, h1.rsp, post_early hV h he hl hR h1⟩
  · exact .inr h1
  · obtain ⟨i, hi, j, hj, hE⟩ := h1.1
    have hi' : i < (program.decoded.witness.map (·.1)).length := hi
    have := (hnm.getElem?_inj (Nat.lt_trans hj hi')).mp hE
    omega

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.once_errNew_short
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.early_call_of
