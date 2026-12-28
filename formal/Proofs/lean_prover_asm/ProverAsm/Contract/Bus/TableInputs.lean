module

public import Bridge.ProverAsm.Statement.Bus.Layout
public import Bridge.ProverAsm.Statement.Commit.X64
public import ProverAsm.Runtime.X64.AllocStop

/-!
# The contract of `field::powers`, as `table_inputs` calls it

`cpu::prove_execution` forms the table sumcheck's inputs (`table_inputs`, inlined) with the powers of a challenge.
`PowersSpec` is the contract of `primitives::field::powers(x, n)`: RDI has the result's 24 bytes, RSI the address of
`x`, RDX `n`. The result is the specification's `powers`. The function allocates its result and stops only at a failed
allocation (`AllocStop`). What it reads may overlap in any way: the contract takes it apart from the result only
(`RegionsRo`).

The other callees of this part of `prove_execution` have their contracts elsewhere: `eq_table`
(`ProverX64V3Clmul.Mle.EqTab.EqTableSpec`), and the call through a table's vtable at `24(%rax)`, which is
`Table::n_committed_columns` (`Contract.Layout.NCommittedSpec`).
-/

@[expose] public section

namespace ProverAsm.Contract.Bus.TableInputs

open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus

/-- The heap block of a `Vec`'s buffer at `p` of `n` bytes: none for an empty one. -/
def bufBlock (p : BitVec 64) (n : Nat) : List (BitVec 64 × Nat) := if n = 0 then [] else [(p, n)]

/-! ## `field::powers` -/

/-- `primitives::field::powers`. -/
def powersLabel : Label := "_RNvNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6powers"

/-- The read-only data `powers` reads: the word `1` and the reduction's nibble table. -/
def powersTables : List (Label × List UInt8) := [(".LCPI764_2", [1, 0, 0, 0]), (".LCPI764_1", reduceNibbles)]

/-- `powers(x, n)`'s entry state, with `S` bytes of stack: the runtime at `σ`, the direction flag clear, RSP `8` modulo
`16`; the result's 24 bytes at RDI; `x` at RSI; `n` in RDX, below `2 ^ 58`, so its capacity check passes; its read-only
data. -/
def PowersPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (x : E) (n : Nat) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ Mapped m.dmem (reg m .rdi) 24 ∧
    (reg m .rdx).toNat = n ∧ n < 2 ^ 58 ∧ EsAt m.dmem (reg m .rsi) [x] ∧ Statement.TablesAt m S powersTables ∧
    RegionsRo σ m S [(reg m .rdi, 24)] ((reg m .rsi, 24) :: Statement.tableRegions powersTables)

/-- `powers`' return: at RDI a `Vec<F192>` of capacity `n` with the specification's `powers x n`, its buffer the one new
live block (none for `n = 0`), handed out during the call; memory changed only in the result and the runtime's; the
runtime owns none of the result; the hole kept; the direction flag clear. -/
def PowersPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (x : E) (n : Nat) (m m' : MachineData) : Prop :=
  let a := reg m .rdi
  ∃ (σ' : RtState) (p : BitVec 64), RtPost rt S σ σ' (InRange a 24) m m' ∧ NoGift σ σ' m ∧ HoleKept m m' ∧
    m'.df = false ∧ VecEAt m'.dmem a p (LeanVM.Protocol.Verifier.powers x n) ∧ UsizeAt m'.dmem a n ∧
    σ'.live = bufBlock p (24 * n) ++ σ.live ∧ (n = 0 ∨ Fresh S σ σ' m m' p (24 * n))

/-- **`powers`' contract**: it returns as `PowersPost`, or stops at a failed allocation. -/
def PowersSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ x n, SpecOrStopIn AllocStop (Kraken.label! powersLabel) (PowersPre rt S σ x n) (PowersPost rt S σ x n)

end ProverAsm.Contract.Bus.TableInputs

end
