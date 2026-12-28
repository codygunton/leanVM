module

public import Bridge.ProverAsm.Statement.Commit.X64
public import ProverAsm.Contract.Commit.Room

/-!
# The capacities of `AdditiveNttF64::standard`'s table

`StandardPost` gives the table's two `Vec`s by `VecAt`, which hides the capacity. The two buffers are allocated for
exactly their elements. The opening takes them by their capacities (`OpenArgs.taken`), and the code that drops the
`ProverData` frees them. `StandardCaps` says the two capacities, and `StandardSpecC` is `StandardSpec` with them.
`Standard.standard_specC` proves it. `StandardSpecAt` is the contract with the exact stops. `NttFull` is the table with
its two capacities.
-/

namespace ProverAsm.Commit.X64

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Contract.Commit.Room

@[expose] public section

/-- **The capacities of `standard(dim)`'s result**: each `Vec` is full. -/
def StandardCaps (dim : Nat) (m m' : MachineData) : Prop :=
  UsizeAt m'.dmem (reg m .rdi) (nttEvals dim).length ∧ UsizeAt m'.dmem (off (reg m .rdi) 24) dim

/-- **`standard`'s contract, with the capacities.** -/
def StandardSpecC [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ dim, SpecOrStop (Kraken.label! Statement.Commit.X64.standardLabel) (Statement.Commit.X64.StandardPre rt S σ dim)
    fun m m' ↦ Statement.Commit.X64.StandardPost rt S σ dim m m' ∧ StandardCaps dim m m'

/-- **`standard(dim)`'s contract from the runtime `rt` to `rt'`**, with the capacities. It stops only at a failed
allocation, and only if `Full` holds. -/
def StandardSpecAt [Host] (rt rt' : Runtime) (Full : Prop) (S dim : Nat) : Prop :=
  ∀ σ, SpecOrStopIn (fun st ↦ Full ∧ AllocStop st) (Kraken.label! Statement.Commit.X64.standardLabel)
    (Statement.Commit.X64.StandardPre rt S σ dim)
    fun m m' ↦ Statement.Commit.X64.StandardPost rt' S σ dim m m' ∧ StandardCaps dim m m'

theorem StandardSpecAt.spec [Host] {rt : Runtime} {S : Nat} (h : ∀ dim, StandardSpecAt rt rt True S dim) :
    StandardSpecC rt S := fun σ dim m hm ↦ (h dim σ m hm).mono fun _ ↦ Or.imp_right fun h ↦ h.1

theorem StandardSpecC.spec [Host] {rt : Runtime} {S : Nat} (h : StandardSpecC rt S) :
    Statement.Commit.X64.StandardSpec rt S := fun σ dim m hm ↦
  (h σ dim m hm).mono fun _ ↦ Or.imp_left fun ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩

/-- **The table of `standard(dim)` at `p`, each of its `Vec`s full.** -/
def NttFull (d : DataMem) (p ev tb : BitVec 64) (dim : Nat) : Prop :=
  NttAt d p ev tb dim ∧ UsizeAt d p (nttEvals dim).length ∧ UsizeAt d (off p 24) dim

end

end ProverAsm.Commit.X64
