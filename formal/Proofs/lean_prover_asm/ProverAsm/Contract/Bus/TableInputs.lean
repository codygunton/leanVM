module

public import ProverAsm.Contract.Bus.Balance
public import ProverAsm.Model.Table.Form
public import ProverAsm.Runtime.X64.AllocStop

/-!
# The contracts of `table_inputs`' callees

`cpu::prove_execution` forms the table sumcheck's inputs (`table_inputs`, inlined) with two functions of its own crate
tree. Both allocate their result and stop only at a failed allocation (`AllocStop`). What they read may overlap in any
way: the contracts take it apart from the result only (`RegionsRo`).

- `PowersSpec`, of `primitives::field::powers(x, n)`: RDI has the result's 24 bytes, RSI the address of `x`, RDX `n`.
  The result is the specification's `powers`.
- `ScaledSpec`, of `leaf::BusForm::scaled(&self, w)`: RDI has the result's 72 bytes, RSI the form, RDX the address of
  `w`. The result is the model's `BusForm.scaled`.

The other callees of this part of `prove_execution` have their contracts elsewhere: `eq_table`
(`ProverX64V3Clmul.Mle.EqTab.EqTableSpec`), and the call through a table's vtable at `24(%rax)`, which is
`Table::n_committed_columns` (`Contract.Layout.NCommittedSpec`).
-/

@[expose] public section

namespace ProverAsm.Contract.Bus.TableInputs

open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Bus.Balance (BusForm)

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

/-! ## `BusForm::scaled` -/

/-- `<leaf::BusForm>::scaled`. -/
def scaledLabel : Label := "_RNvMs1_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leafNtB5_7BusForm6scaled"

/-- The read-only data `scaled` reads: the reduction's nibble table. -/
def scaledTables : List (Label × List UInt8) := [(".LCPI334_0", reduceNibbles)]

/-- `BusForm::scaled`: every coefficient times `w`. -/
def scaledForm (f : BusForm) (w : E) : BusForm :=
  ⟨f.coeffs.map (· * w), f.prods.map fun t ↦ (t.1, t.2.1, t.2.2 * w), f.constant * w⟩

/-- **The `BusForm` at `a`** is `f`, its coefficients in the buffer at `cp`, its products in the one at `pp`. -/
def FormAt (d : DataMem) (a cp pp : BitVec 64) (f : BusForm) : Prop :=
  VecEAt d a cp f.coeffs.toList ∧ (VecAt d (off a 24) pp f.prods.length ∧ ProdsAt d pp f.prods) ∧
    BytesAt d (off a 48) f.constant.toBytes

/-- What `scaled` reads of its arguments: the form's 72 bytes, `w`, and the two buffers, where they are not empty: the address of an empty `Vec`'s buffer is none of memory. -/
def scaledReads (m : MachineData) (cp pp : BitVec 64) (f : BusForm) : List (BitVec 64 × Nat) :=
  (reg m .rsi, 72) :: (reg m .rdx, 24) :: (bufBlock cp (24 * f.coeffs.size) ++ bufBlock pp (40 * f.prods.length))

/-- `scaled(&f, w)`'s entry state, with `S` bytes of stack: the runtime at `σ`, the calling rule; the result's
72 bytes at RDI; the form at RSI, its buffers at `cp` and `pp`; `w` at RDX; its read-only data, which it loads with
`vmovdqa`, so 16-byte aligned. -/
def ScaledPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (f : BusForm) (w : E) (cp pp : BitVec 64)
    (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ CallRule m ∧ Mapped m.dmem (reg m .rdi) 72 ∧ FormAt m.dmem (reg m .rsi) cp pp f ∧
    EsAt m.dmem (reg m .rdx) [w] ∧ Statement.TablesAt m S scaledTables ∧ (addrOf ".LCPI334_0").toNat % 16 = 0 ∧
    RegionsRo σ m S [(reg m .rdi, 72)] (scaledReads m cp pp f ++ Statement.tableRegions scaledTables)

/-- `scaled`'s return: at RDI the form `f` scaled by `w`, its two `Vec`s of capacities their lengths, their buffers the
only new live blocks (none for an empty one; without a product its address is `8`), handed out during the call; memory changed only in the result and the
runtime's; the runtime owns none of the result; the hole kept; the direction flag clear. -/
def ScaledPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (f : BusForm) (w : E) (m m' : MachineData) :
    Prop :=
  let a := reg m .rdi; let n := f.coeffs.size; let k := f.prods.length
  ∃ (σ' : RtState) (cp pp : BitVec 64), RtPost rt S σ σ' (InRange a 72) m m' ∧ NoGift σ σ' m ∧ HoleKept m m' ∧
    m'.df = false ∧ FormAt m'.dmem a cp pp (scaledForm f w) ∧ UsizeAt m'.dmem a n ∧ UsizeAt m'.dmem (off a 24) k ∧
    σ'.live = bufBlock pp (40 * k) ++ bufBlock cp (24 * n) ++ σ.live ∧ (n = 0 ∨ Fresh S σ σ' m m' cp (24 * n)) ∧
    (k = 0 ∨ Fresh S σ σ' m m' pp (40 * k)) ∧ (k = 0 → pp = 8#64)

/-- **`scaled`'s contract**: it returns as `ScaledPost`, or stops at a failed allocation. -/
def ScaledSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ f w cp pp, SpecOrStopIn AllocStop (Kraken.label! scaledLabel) (ScaledPre rt S σ f w cp pp)
    (ScaledPost rt S σ f w)

/-! ## The models -/

/-- The table sumcheck's model of a form (`Contract.Bus.toForm`'s target). -/
def tableForm (f : BusForm) : ProverAsm.Model.Table.BusForm := ⟨f.coeffs.toList, f.prods, f.constant⟩

/-- **`scaledForm` is the table sumcheck's model of `BusForm::scaled`.** -/
theorem tableForm_scaled (f : BusForm) (w : E) : tableForm (scaledForm f w) = (tableForm f).scaled w := by
  simp only [tableForm, scaledForm, ProverAsm.Model.Table.BusForm.scaled, Array.toList_map]

/-- A form in memory with its buffers named is a form in memory. -/
theorem FormAt.busFormAt {d : DataMem} {a cp pp : BitVec 64} {f : BusForm} (h : FormAt d a cp pp f) :
    Balance.BusFormAt d a f := ⟨⟨cp, h.1⟩, ⟨pp, h.2.1⟩, h.2.2⟩

/-- **`prove_balance`'s forms are `scaled`'s arguments.** -/
theorem formAt_of_busFormAt {d : DataMem} {a : BitVec 64} {f : BusForm} (h : Balance.BusFormAt d a f) :
    ∃ cp pp, FormAt d a cp pp f :=
  let ⟨⟨cp, h1⟩, ⟨pp, h2⟩, h3⟩ := h
  ⟨cp, pp, h1, h2, h3⟩

end ProverAsm.Contract.Bus.TableInputs

end
