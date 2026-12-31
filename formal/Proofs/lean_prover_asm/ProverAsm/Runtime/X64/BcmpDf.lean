module

public import Elf.X64.Frame
public import ProverAsm.Runtime.Mono
public import ProverAsm.Runtime.X64.CallRule
public import Bridge.ProverAsm.Statement.Runtime
import ProverAsm.Heavy

/-!
# `bcmp`'s contract with the direction flag

The trusted `BcmpSpec` does not speak of the direction flag. `BcmpSpecDf` asks for the flag clear at the entry and says
that it is clear at the return, as the contracts of `memcpy`, `memmove` and `memset` do. The result and the frame are
those of `BcmpSpec`.

- `BcmpSpecDf.up`: the contract with a larger stack.
- `BcmpSpecDf.of_kept`: from `BcmpSpec`, on a host where every step keeps the flag. The two contracts do not follow from
  one another in general: `BcmpSpecDf` asks more at the entry and gives more at the return.
- `MemSpecs`: the contracts of `memcpy`, `memmove`, `memset` and, with the flag, `bcmp`, at one stack budget. `MemSpecs.of_contracts`: from `Contracts` and
  `BcmpSpecDf`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- **`bcmp`'s contract, with the direction flag clear at the entry and at the return.** -/
def BcmpSpecDf [Host] (S : Nat) : Prop :=
  Spec (Kraken.label! "bcmp") (fun m ↦ BcmpPre S m ∧ m.df = false) (fun m m' ↦ BcmpPost S m m' ∧ m'.df = false)

/-- **The contracts of the C library's memory functions**, with `B` bytes of stack. The contract of `bcmp` has the
direction flag too, at its entry and at its return. -/
structure MemSpecs [Host] (rt : Runtime) (B : Nat) : Prop where
  copy : MemcpySpec rt B
  move : MemmoveSpec rt B
  fill : MemsetSpec rt B
  cmp : Spec (Kraken.label! "bcmp") (fun m ↦ BcmpPre B m ∧ m.df = false) fun m m' ↦ BcmpPost B m m' ∧ m'.df = false

end

public section

variable [Host] {S S' : Nat}

/-- **The contract with a larger stack.** -/
theorem BcmpSpecDf.up (h : BcmpSpecDf S) (hle : S ≤ S') : BcmpSpecDf S' :=
  Spec.weaken h (fun _ ⟨⟨a, r⟩, d⟩ ↦ ⟨⟨StackOk.down a hle, r⟩, d⟩)
    fun _ _ hm ⟨⟨e, so, sv⟩, d⟩ ↦ ⟨⟨e, SameOutside.mono so fun _ ↦ scratch_mono' hm.1.1 hle, sv⟩, d⟩

/-- **`bcmp`'s contract, the flag kept**: from the one with the flag clear at both ends. -/
theorem BcmpSpecDf.keeps (h : BcmpSpecDf S) :
    Spec (Kraken.label! "bcmp") (fun m ↦ BcmpPre S m ∧ m.df = false) (fun m m' ↦ BcmpPost S m m' ∧ m'.df = m.df) := fun m hm ↦
  (h m hm).mono fun _ ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4.trans hm.2.symm⟩

/-- **A call of `bcmp` keeps the flag**, for a caller with the flag clear. -/
theorem BcmpSpecDf.call_keeps (h : BcmpSpecDf S) {st : MachineState} (hpc : st.pc = Kraken.label! "bcmp") (hp : BcmpPre S st.data) (hd : st.data.df = false) :
    Eventually (step1 Host.exe) (fun st' ↦ RetOf (BcmpPost S) st.data st' ∧ st'.data.df = st.data.df) st :=
  (Spec.apply h.keeps hpc ⟨hp, hd⟩).mono fun _ ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2, h3⟩, h4⟩

/-- **From `BcmpSpec`, on a host where every step keeps the flag.** -/
theorem BcmpSpecDf.of_kept (hk : DfKept) (h : BcmpSpec S) : BcmpSpecDf S := fun m ⟨hp, hd⟩ ↦
  ((h m hp).dfKept hk).mono fun _ ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h4.trans hd⟩

/-- **The contracts of the four memory functions**, from the runtime's contracts and `bcmp`'s with the flag. -/
theorem MemSpecs.of_contracts {rt : Runtime} {tb cell : BitVec 64} {off : Nat} (h : Contracts rt S tb cell off)
    (hb : BcmpSpecDf S) : MemSpecs rt S :=
  ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hb⟩

/-- **The contracts of the memory functions for a runtime that has the fixed bytes of `rt`** (`Runtime.Fixes.of_inv`). -/
theorem MemSpecs.of_inv {rt rt' : Runtime} (hi : ∀ σ d, rt'.Inv σ d → ∃ r d1, rt.Inv r d1 ∧ ∀ q, r.own q → σ.own q ∧ d.get? q = d1.get? q)
    (h : MemSpecs rt S) : MemSpecs rt' S :=
  ⟨Spec.weaken h.copy (fun _ ⟨a, b, c⟩ ↦ ⟨a, b, c.weaken fun _ _ ↦ .of_inv hi⟩) fun _ _ _ h ↦ h,
    Spec.weaken h.move (fun _ ⟨a, c⟩ ↦ ⟨a, c.weaken fun _ _ ↦ .of_inv hi⟩) fun _ _ _ h ↦ h,
    Spec.weaken h.fill (fun _ ⟨a, b, c⟩ ↦ ⟨a, b, c.weaken fun _ _ ↦ .of_inv hi⟩) fun _ _ _ h ↦ h, h.cmp⟩

/-- **A call of `bcmp` in a segment of a claim, as the run of its code**: `MemCallIn` has the flag clear at the entry
and tells the caller that it is clear at the return. Both are in `BcmpSpecDf`. -/
theorem BcmpSpecDf.call (h : BcmpSpecDf S) {post : MachineState → Prop} {st : MachineState}
    (hpc : st.pc = Kraken.label! "bcmp") (hp : BcmpPre S st.data) (hd : st.data.df = false)
    (hpost : ∀ st', RetOf (fun m m' ↦ BcmpPost S m m' ∧ m'.df = false) st.data st' → post st') :
    Eventually (step1 Host.exe) post st := by
  obtain ⟨m, pc⟩ := st
  change pc = _ at hpc
  subst hpc
  exact (h m ⟨hp, hd⟩).mono hpost

end

#guard_axioms BcmpSpecDf.up
#guard_axioms BcmpSpecDf.of_kept
#guard_axioms MemSpecs.of_contracts
#guard_axioms BcmpSpecDf.call

end ProverAsm.Runtime
