module

public import ProverAsm.Commit.X64.Absorb.A8
public import ProverAsm.Commit.X64.Absorb.OnceInit

/-!
# `absorb`'s step to the flags, its accesses confined

`c8_stepR` in a segment's step relation (`SegStepIn`): from `c8` through the `Once` word `0`, or the word `3` and
`OnceLock::initialize`, to `c13` or `cO`. `initialize` is run by its confined contract (`OnceInit.once_init_specIn`),
its closure by its own (`Once.closure_specIn`), both from their code, and `Once::call` is one step (`OnceCallIn`),
`calloc` one step inside it.

- `firstWr`: what this part writes: the call's stack, the builder's `OnceLock`, and, as the two confined contracts
  state it, the runtime's memory and bytes that were not data memory at the entry (`calloc`'s).
- `firstRd`: what it reads: also what `absorb`'s own code reads (`leadRd`), the closure's `call_mut` slot and
  `calloc`'s GOT slot.
- `onceR_seg`: `OnceLock::initialize` meets `OnceR` within these sets.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle ProverAsm.Commit.X64.Finish

@[expose] public section

/-- **What `absorb`, entered at `m0`, writes up to the claim**: its stack, the builder's `OnceLock`, the runtime's
memory at `σ0` and what was not data memory. -/
def firstWr (σ0 : RtState) (S : Nat) (m0 : MachineData) (q : BitVec 64) : Prop :=
  scratchRet m0 S q ∨ InRange (off (reg m0 .rdi) 288) 24 q ∨ σ0.own q ∨ Unm m0 q

/-- **What `absorb`, entered at `m0`, reads up to the claim**: what it writes, the builder's header and `memcpy`'s GOT
slot (`leadRd`), the closure's `call_mut` slot and `calloc`'s GOT slot. -/
def firstRd [Kraken.Labels] (σ0 : RtState) (S : Nat) (m0 : MachineData) (q : BitVec 64) : Prop :=
  firstWr σ0 S m0 q ∨ leadRd S m0 q ∨ InRange claimOnceSlot.1 8 q ∨ InRange (gotAddr "calloc") 8 q

section
variable [Host] {k : Nat} {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
  {first : Nat} {xs : List K} {m0 : MachineData} {Rd Wr : BitVec 64 → Prop}

/-- **`OnceLock::initialize`'s accesses are within `absorb`'s**, called at `m`. -/
theorem once_init_in (hrt : RtPre rt S σ0 m0) {Sc : Nat} (hSc : OnceInit.initStack Sc + fsz ≤ S) {m : MachineData}
    (hc : InitCall σ0 m0 m) :
    (∀ q, OnceInit.onceInitWr σ0 Sc m q → firstWr σ0 S m0 q) ∧
      ∀ q, OnceInit.onceInitRd σ0 Sc m q → firstRd σ0 S m0 q := by
  have hW : ∀ q, OnceInit.onceInitWr σ0 Sc m q → firstWr σ0 S m0 q := fun q hq ↦ by
    rcases hq with hq | hq | hq | hq
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (own_or_unm hc.kept hq))
    · exact .inl (callee_stack hrt hSc hc.rsp hq).1
    · rw [hc.rdi] at hq; exact .inr (.inl hq)
  refine ⟨hW, fun q hq ↦ ?_⟩
  rcases hq with hq | hq | hq | hq
  · exact .inl (hW q hq)
  · obtain ⟨i, hi, rfl⟩ := OnceInit.off_of_inRange hq
    refine .inl (.inl ?_)
    rw [hc.rsi]
    show scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 24 + BitVec.ofNat 64 i)
    rw [addr_add]
    exact lead_frame hrt (Nat.le_trans (Nat.le_add_left _ _) hSc) (show 24 + i < 16528 + 8 by omega)
  · exact .inr (.inr (.inl hq))
  · exact .inr (.inr (.inr hq))

/-- **`OnceLock::initialize` meets its contract in a segment**, `Once::call` one step: within `Rd` and `Wr`, which hold
`firstRd` and `firstWr`, from the code of `initialize` and of its closure. The runtime's calls start from `σ0`, a state
that `rt` allows (`hσ`). -/
theorem onceR_seg (hrt : RtPre rt S σ0 m0) {ki kc Sc : Nat}
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kc) (hb : rt.budget ≤ Sc)
    (hσ : rt.pre σ0) (hSc : OnceInit.initStack Sc + fsz ≤ S) (hRd : ∀ q, firstRd σ0 S m0 q → Rd q)
    (hWr : ∀ q, firstWr σ0 S m0 q → Wr q) :
    OnceR rt σ0 m0 (SegStepIn Host.exe rt Rd Wr) (OnceInit.initStack Sc) := fun n m hm hc ↦ by
  obtain ⟨hW, hR⟩ := once_init_in hrt hSc hc
  exact (OnceInit.once_init_specIn hpi (Once.closure_specIn hpc hb) σ0 n none m hσ hm).of_imp fun _ _ h ↦
    segStepIn_mono (fun q hq ↦ hRd q (hR q hq)) (fun q hq ↦ hWr q (hW q hq)) h

/-- **From `c8` to the claim, confined**: each step within `Rd` and `Wr`, which hold `firstRd` and `firstWr`. -/
theorem c8_stepIn (hp : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code k)
    (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) (hS : fsz ≤ S) {ki kc Sc : Nat}
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kc) (hb : rt.budget ≤ Sc)
    (hσ : rt.pre σ0) (hSc : OnceInit.initStack Sc + fsz ≤ S) (hRd : ∀ q, firstRd σ0 S m0 q → Rd q)
    (hWr : ∀ q, firstWr σ0 S m0 q → Wr q) {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) c8 (P8 rt σ0 m0 (Xa m0 st np up ups fp) st xs) g s0
      (rtRel σ0.own)) :
    Eventually (SegStepIn Host.exe rt Rd Wr) (fun s => AtStop s ∨
      ∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cO (PO rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st
        fp done first xs) g' s (rtRel σ0.own) ∨
        AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) c13 (PO rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp
          done first xs) g' s (rtRel σ0.own)) s0 :=
  c8_stepR (liftL_seg (fun q hq ↦ hRd q (.inr (.inl hq))) fun q hq ↦ hWr q (.inl hq)) hp h hS
    (onceR_seg (apre_rt h) hpi hpc hb hσ hSc hRd hWr) hSc hA

end

end

#guard_axioms once_init_in
#guard_axioms onceR_seg
#guard_axioms c8_stepIn

end ProverAsm.Commit.X64.Absorb
