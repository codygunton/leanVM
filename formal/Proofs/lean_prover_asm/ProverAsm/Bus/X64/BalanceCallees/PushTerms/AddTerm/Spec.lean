module

public import ProverAsm.Contract.Bus.BalanceCallees

/-!
# `leaf::add_term`'s contract

`add_term(terms, t)` (`lean_vm_core::leaf`, called by `push_terms` and `LeafBlock::delta`): the term
`t`'s coefficient summed into the term of the same source, which a zero sum removes by `swap_remove`, or
`t` pushed, growing the `Vec` through `RawVec<(Source, F192)>::grow_one` when it is full: the model's
`addTerm`. The contract is `push_terms`' callee's, which the proof of `PushTermsSpec` takes; it is
stated as `PushTermsPost` states the terms (`TermsAt`, the buffer the old one or one handed out during
the call).
-/

namespace ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus.Callees ProverAsm.Model.Bus.Leaves

@[expose] public section

/-- `leaf::add_term`. -/
def addTermLabel : Label := "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf8add_term"

/-- `add_term`'s entry state, with `S` bytes of stack: the direction flag clear; the runtime at `σ`; the
terms `ts` at RDI, their buffer of `cap` entries at `tp`, a live heap block; the term `t` at RSI, its 48
bytes data memory; the
`Vec`, the term and the buffer apart, off the stack, none of the runtime's. -/
def AddTermPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (ts : Array Term) (t : Term)
    (tp : BitVec 64) (cap : Nat) (m : MachineData) : Prop :=
  m.df = false ∧ RtPre rt S σ m ∧ TermsAt m.dmem (reg m .rdi) tp ts ∧ UsizeAt m.dmem (reg m .rdi) cap ∧
    (cap = 0 ∨ (tp, 48 * cap) ∈ σ.live) ∧ TermAt m.dmem (reg m .rsi) t ∧ Mapped m.dmem (reg m .rsi) 48 ∧
    Regions σ m S [(reg m .rdi, 24), (reg m .rsi, 48), (tp, 48 * cap)]

/-- `add_term`'s return: the terms are the model's `addTerm`, their buffer of `cap'` entries the old one or
one handed out during the call (of positive capacity), live; every other live block kept; the direction flag clear; memory
changed only in the `Vec`, the old buffer, the runtime's memory and the stack. -/
def AddTermPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (ts : Array Term) (t : Term)
    (tp : BitVec 64) (cap : Nat) (m m' : MachineData) : Prop :=
  ∃ σ' tp' cap', RtPost rt S σ σ' (fun p ↦ InRange (reg m .rdi) 24 p ∨ InRange tp (48 * cap) p) m m' ∧
    m'.df = false ∧ (∀ b ∈ σ.live, b ≠ (tp, 48 * cap) → b ∈ σ'.live) ∧
    Statement.TranscriptTier.NotOwned σ' [(reg m .rdi, 24)] ∧
    TermsAt m'.dmem (reg m .rdi) tp' (addTerm ts t) ∧
    UsizeAt m'.dmem (reg m .rdi) cap' ∧ (cap' = 0 ∨ (tp', 48 * cap') ∈ σ'.live) ∧
    ((tp', cap') = (tp, cap) ∨ 0 < cap' ∧ Owned S σ σ' (InRange tp (48 * cap)) m m' tp' (48 * cap'))

/-- **`add_term`'s contract.** -/
def AddTermSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ ts t tp cap, SpecOrStop (Kraken.label! addTermLabel) (AddTermPre rt S σ ts t tp cap)
    (AddTermPost rt S σ ts t tp cap)

end

end ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm
