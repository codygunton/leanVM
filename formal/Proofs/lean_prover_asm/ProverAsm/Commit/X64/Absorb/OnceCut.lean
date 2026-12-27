module

public import ProverAsm.Commit.X64.Absorb.A8
public import ProverAsm.Commit.X64.Absorb.OnceInit
public import ProverAsm.Commit.X64.Absorb.AX

/-!
# `absorb`'s claim cut after `Once::call`

`InitBack`: the cut, the machine in `OnceLock::initialize` right after the call returned. `initialize`'s contract holds
of the state (`OnceBack`), with the runtime's new state in it, and from each return of `initialize` in its contract
`absorb` is at `cO`. That the cut survives other calls' steps is not stated.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle ProverAsm.Commit.X64.Finish

@[expose] public section

/-- **The cut after `Once::call`** in a call of `absorb` entered at `m0`, `initialize`'s code at `ki`: `initialize`,
entered at `mi` (`InitCall`) on no flags, is right after `Once::call`'s return (`OnceBack`), and `absorb` is at `cO`
after each return of `initialize` in its contract. -/
def InitBack [Host] (rt : Runtime) (S Sc : Nat) (σ0 : RtState) (m0 : MachineData) (X Y : BitVec 64 → Prop)
    (st : Builder) (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool) (first : Nat) (xs : List K) (k ki : Nat)
    (s : MachineState) : Prop :=
  ∃ n mi, InitCall σ0 m0 mi ∧ OnceInitPre rt (OnceInit.initStack Sc) σ0 n none mi ∧
    OnceInit.OnceBack ki rt Sc n σ0 mi s ∧
    ∀ s', RetOf (OnceInitPost rt (OnceInit.initStack Sc) σ0 n none) mi s' →
      ∃ g, AtF k m0 fsz σ0 S X cO (PO rt S σ0 m0 X Y st fp done first xs) g s' (rtRel σ0.own)

section
variable [Host] {k : Nat} {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
  {first : Nat} {xs : List K} {m0 : MachineData} {Rd Wr : BitVec 64 → Prop}

/-- **The runtime at the cut after `Once::call`**, in the memory there: a state `σ'` that the call returned, which
keeps the blocks and the threads of `σ0`, owns only what `σ0` owned or what was not data memory at `absorb`'s entry,
and has one more live block, the builder's flags: `n` clear bytes at `f`, which the builder's `OnceLock` holds. A byte
that is not data memory now was not at `absorb`'s entry, or was the runtime's. -/
theorem InitBack.runtime {Sc ki : Nat} {X Y : BitVec 64 → Prop} {s : MachineState}
    (hs : InitBack rt S Sc σ0 m0 X Y st fp done first xs k ki s) :
    ∃ σ' f n, RtAt rt σ' s.data.dmem ∧ KeepsLive σ0 σ' ∧ SameThreads σ0 σ' ∧
      (∀ q, σ'.own q → σ0.own q ∨ Unm m0 q) ∧ (∀ q, (s.data.dmem.get? q).isNone → σ0.own q ∨ Unm m0 q) ∧
      OnceLockAt s.data.dmem (off (reg m0 .rdi) 288) (some (f, n)) ∧ (f, n) ∈ σ'.live ∧ (f, n) ∉ σ0.live ∧
      ∀ i < n, s.data.dmem.get? (f + BitVec.ofNat 64 i) = some 0 ∧ ¬ σ'.own (f + BitVec.ofNat 64 i) := by
  obtain ⟨n, mi, hc, -, ⟨-, -, σ', ⟨f, n'⟩, hpost, hno, hkl, -, hol, hfresh, -⟩, -⟩ := hs
  obtain ⟨rfl, hclear, hfr⟩ := hfresh rfl
  rw [hc.rdi] at hol
  refine ⟨σ', f, n', hpost.rtAt, hkl, hpost.threads, fun q hq ↦ ?_, fun q hq ↦ ?_, hol, hfr.2.1, hfr.2.2,
    fun i hi ↦ ⟨hclear i hi, (hfr.1.2.2 i hi).2.1⟩⟩
  · rcases hpost.2.2.2.2.1 q hq with h | h | h
    · exact .inl h
    · exact own_or_unm hc.kept h
    · exact absurd hq (hno q h)
  · exact own_or_unm (hc.kept.step hpost.keepOff fun _ h ↦ .inl h) hq

end

end

#guard_axioms InitBack.runtime

end ProverAsm.Commit.X64.Absorb
