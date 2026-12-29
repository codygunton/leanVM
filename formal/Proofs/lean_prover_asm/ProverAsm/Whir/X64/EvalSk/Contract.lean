module

public import Bridge.ProverAsm.Statement.Commit.X64
public import ProverAsm.Model.Whir.Induce.Subspace
public import ProverAsm.Runtime.X64.AllocStop

/-!
# `whir_induce::eval_sk_at_vks`' contract

`eval_sk_at_vks(out, log_n)` (`crates/prover/pcs/src/whir_induce.rs`): RDI the result, the 24 bytes of a `Vec<F64>`,
RSI `log_n < 64`. The result holds the model's `evalSkAtVks log_n`, the values `s_k(v_k)` of the subspace polynomials
for `k ≤ log_n` (`evalSkAtVks_spec`), in a new block of `log_n + 1` words. The code allocates the layer of the
computation too, and frees it as its tail call. It stops only at a failed allocation (`AllocStop`): its bounds checks
hold.

`evalSkTables` are the constants the code reads, all in the statement's `recCalleeTables`.
-/

namespace ProverAsm.Whir.X64.EvalSk

open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Whir

@[expose] public section

/-- `eval_sk_at_vks`' symbol. -/
def evalSkLabel : Label := "_RNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul11whir_induce14eval_sk_at_vks"

/-- The constants `eval_sk_at_vks` reads. -/
def evalSkTables : List (Label × List UInt8) :=
  [(".LCPI685_0", [1, 2, 3, 4].flatMap wordBytes),
    (".LCPI685_7", [0, 1, 2, 3].flatMap wordBytes),
    (".LCPI685_1", wordBytes 4),
    (".LCPI685_2", wordBytes 8),
    (".LCPI685_3", wordBytes 12),
    (".LCPI685_4", wordBytes 63),
    (".LCPI685_5", wordBytes 1),
    (".LCPI685_6", wordBytes 16),
    (".LCPI685_8", shuffleB)]

/-- **The precondition**, with `S` bytes of stack and `log_n = N < 64`: the runtime at `σ`, the direction flag clear,
the result's 24 bytes mapped, the constants at their labels, off the stack, none of the runtime's and apart
from the result. -/
def EvalSkPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (N : Nat) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ m.df = false ∧ Mapped m.dmem (reg m .rdi) 24 ∧ (reg m .rsi).toNat = N ∧ N < 64 ∧
    TablesAt m S evalSkTables ∧ RegionsRo σ m S [(reg m .rdi, 24)] (tableRegions evalSkTables)

/-- **The postcondition**: `evalSkAtVks N` at the result, in a new live block of `N + 1` words from the runtime or
unmapped memory, the only new live block; the runtime is given nothing, the direction flag clear, the hole left
alone. -/
def EvalSkPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (N : Nat) (m m' : MachineData) : Prop :=
  ∃ (σ' : RtState) (ptr : BitVec 64), RtPost rt S σ σ' (InRange (reg m .rdi) 24) m m' ∧ NoGift σ σ' m ∧
    m'.df = false ∧ VecKAt m'.dmem (reg m .rdi) ptr (Model.Whir.Induce.evalSkAtVks N).toList ∧
    UsizeAt m'.dmem (reg m .rdi) (N + 1) ∧ σ'.live = (ptr, 8 * (N + 1)) :: σ.live ∧
    (∀ q, InRange ptr (8 * (N + 1)) q → σ.own q ∨ (m.dmem.get? q).isNone) ∧ HoleKept m m'

/-- **`eval_sk_at_vks`' contract**, with `S` bytes of stack: it returns as `EvalSkPost`, or stops at a failed
allocation. -/
def EvalSkSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ N m, EvalSkPre rt S σ N m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ EvalSkPost rt S σ N m st.data) ∨ AllocStop st)
    ⟨m, Kraken.label! evalSkLabel⟩

end

end ProverAsm.Whir.X64.EvalSk
