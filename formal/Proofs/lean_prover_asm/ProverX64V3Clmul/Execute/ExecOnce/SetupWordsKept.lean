module

public import ProverX64V3Clmul.Execute.ExecOnce.AnyCall
public import ProverAsm.Contract.Prove.SetupWords
import ProverAsm.Contract.Prove.ImageAll
import ProverAsm.Heavy

/-!
# A pool from an earlier call of Prove: the workers' thread-locals are off what a set-up writes (x86-64)

- **`readyCall_of_frozen`**: at a legal call the ready state needs no clause on the statics that a set-up writes: the other clauses of `LegalCall` give it (`safe`, `keys`);
- `LegalCall.setupWords`, `KeptState.setupWords`: `SetupWordsOff` at a legal call, and at each return that leaves a later call legal;
- **`ErrorBack.setupWords`**, `LateBack.setupWords`, `EarlyBack.setupWords`: so at Prove's return with an error, also where that call set the pool up.

**Not said**: Prove's return with a proof. No theorem gives the process's state there.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt TableMem)

public section

section
variable [Kraken.Labels] {σ : RtState} {tb cell : BitVec 64} {off : Nat} {M : BitVec 64 → Prop} {t : Option GPowHdr} {d : DataMem}

/-- **The ready state at a legal call, from the state without `words`** and the clauses `safe` and `keys` of `LegalCall`. -/
theorem readyCall_of_frozen (h : ReadyStateFrozen σ tb cell off M d) (hs : MemSafe proveImageAll σ M) (hk : ∀ p, M p → ¬ InRange (ProverX64V3Clmul.Shim.StartK.keysCell tb) 24 p)
    (ht : DlogTableAt σ d t) (ha : ∀ p, M p → ¬ TableMem t p) : ReadyCall σ tb cell off M t d :=
  { h.ready hs setup_sub_proveAll hk with table := ht, tableApart := ha }

end

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R M : BitVec 64 → Prop} {tb cell : BitVec 64} {off : Nat} {t : Option GPowHdr} {σ : RtState} {m : MachineData} {st : MachineState}

theorem _root_.ProverAsm.Contract.Prove.EntryImage.LegalCall.setupWords (I : LegalCall b x R tb cell off M t) : SetupWordsOff b.σ₀ tb cell off b.m0.dmem := (readyState_iff.1 I.ready.toReadyState).2

theorem KeptState.setupWords (h : KeptState σ tb off M t m) : SetupWordsOff σ tb (tb + addrOf workerIdDtpoffLabel) off m.dmem := (readyState_iff.1 h.ready).2

/-- **At Prove's return with an error that `cpu::prove` gave**, the pool that is there has it, and a later call is legal on the conditions of `LaterCalls`. -/
theorem ErrorBack.setupWords (h : ErrorBack b tb off M t x st) :
    ∃ σ M' t', LateKept b tb off M t σ M' t' st.data ∧ LaterCalls b tb off σ M' t' st.data ∧ SetupWordsOff σ tb (tb + addrOf workerIdDtpoffLabel) off st.data.dmem :=
  let ⟨σ, M', t', h1, h2⟩ := h.state
  ⟨σ, M', t', h1, h2, h1.kept.setupWords⟩

section
variable {Block : Type} {program : ProverAsm.Model.Shim.Program} {y : ProverAsm.Model.Execute.WalkState ProverAsm.Model.Hints.GPow} {es : List ProverAsm.Model.Trace.Emit}
  {C₀ : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)}

/-- **The same at the return with status 18.** -/
theorem LateBack.setupWords (h : LateBack Block b tb off M t x program y es st) :
    ∃ σ M' t', LateKept b tb off M t σ M' t' st.data ∧ LaterCalls b tb off σ M' t' st.data ∧ SetupWordsOff σ tb (tb + addrOf workerIdDtpoffLabel) off st.data.dmem :=
  let ⟨σ, M', t', h1, h2⟩ := h.state
  ⟨σ, M', t', h1, h2, h1.kept.setupWords⟩

/-- **The same at a return before `cpu::prove`'s call**: the pool is the one that was there at the call. -/
theorem EarlyBack.setupWords (h : EarlyBack C₀ b tb off M x st) :
    ∃ σ t', KeptState σ tb off (withTables M st.data.dmem) t' st.data ∧ LaterCalls b tb off σ (withTables M st.data.dmem) t' st.data ∧ SetupWordsOff σ tb (tb + addrOf workerIdDtpoffLabel) off st.data.dmem :=
  let ⟨σ, t', _, _, h1, _, h2⟩ := h.state
  ⟨σ, t', h1, h2, h1.setupWords⟩

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.readyCall_of_frozen
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.ErrorBack.setupWords
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.LateBack.setupWords
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.EarlyBack.setupWords
