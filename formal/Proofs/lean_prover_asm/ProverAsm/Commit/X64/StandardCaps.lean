module

public import Bridge.ProverAsm.Statement.Commit.X64

/-!
# The capacities of `AdditiveNttF64::standard`'s table

`StandardPost` gives the table's two `Vec`s by `VecAt`, which hides the capacity. The two buffers are allocated for
exactly their elements. The opening takes them by their capacities (`OpenArgs.taken`), and the code that drops the
`ProverData` frees them. `StandardCaps` says the two capacities, and `StandardSpecC` is `StandardSpec` with them.
`Standard.standard_specC` proves it. `NttFull` is the table with its two capacities.
-/

namespace ProverAsm.Commit.X64

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit

@[expose] public section

/-- **The capacities of `standard(dim)`'s result**: each `Vec` is full. -/
def StandardCaps (dim : Nat) (m m' : MachineData) : Prop :=
  UsizeAt m'.dmem (reg m .rdi) (nttEvals dim).length ∧ UsizeAt m'.dmem (off (reg m .rdi) 24) dim

/-- **`standard`'s contract, with the capacities.** -/
def StandardSpecC [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ dim, SpecOrStop (Kraken.label! Statement.Commit.X64.standardLabel) (Statement.Commit.X64.StandardPre rt S σ dim)
    fun m m' ↦ Statement.Commit.X64.StandardPost rt S σ dim m m' ∧ StandardCaps dim m m'

theorem StandardSpecC.spec [Host] {rt : Runtime} {S : Nat} (h : StandardSpecC rt S) :
    Statement.Commit.X64.StandardSpec rt S := fun σ dim m hm ↦
  (h σ dim m hm).mono fun _ ↦ Or.imp_left fun ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩

/-- **The table of `standard(dim)` at `p`, each of its `Vec`s full.** -/
def NttFull (d : DataMem) (p ev tb : BitVec 64) (dim : Nat) : Prop :=
  NttAt d p ev tb dim ∧ UsizeAt d p (nttEvals dim).length ∧ UsizeAt d (off p 24) dim

end

end ProverAsm.Commit.X64
