module

public import ProverAsm.Commit.X64.Absorb.A4
public import ProverAsm.Commit.X64.Keep.ClaimRead
public import Elf.X64.Sym.WalkIn

/-!
# A sink call's run up to `absorb`'s cut `c8`, its accesses confined

The first part of the claim segment, before any call and any atomic access: the closure's tail jump
(`Sink.closure_tailR`), `absorb`'s entry (`Absorb.aentry_stepR`) and its checks of the rows' count (`Absorb.c4_stepR`),
to the input cut of `Absorb.c8_callR`, or a stop. Every step is one of `SegStepIn`.

- `prefixRd`: what it reads: the call's stack and return address, the closure's environment word, the builder's
  header and `memcpy`'s GOT slot. It writes the call's stack only (`scratchRet`).
- `claim_prefixR`: the run, from `absorb`'s precondition at the tail jump, under any step relation that takes the
  program's steps within `Rd` and `Wr`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa P8)
open ProverAsm.Commit.X64.Finish (AtF)

@[expose] public section

/-- **What a sink call, entered at `m` with `S` bytes of stack, reads up to `absorb`'s cut `c8`**: its stack and return
address, the closure's environment word at RDI, the header of the builder there, and `memcpy`'s GOT slot. -/
def prefixRd [Host] (S : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  scratchRet m S q ∨ InRange (reg m .rdi) 8 q ∨ InRange (word m.dmem (reg m .rdi)) 328 q ∨
    InRange (gotAddr "memcpy") 8 q

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}

/-- **The run to `c8`**, or a panic for a block that is not `Whole`, under any step relation that takes the program's
steps within `Rd` and `Wr`. -/
theorem claim_prefixR {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}
    (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → Eventually tr P s) {kc ka lanes : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hkc : Kraken.label! Sink.closureLabel = Host.addrOf kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka) {m : MachineData}
    (hst : StackOk m S) (hdm : Mapped m.dmem (reg m .rdi) 8) (hdnw : NoWrap (reg m .rdi) 8)
    (hpre : ∀ m1, Sink.Tail m m1 → AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m1) (hS : Absorb.fsz ≤ S)
    (hRd : ∀ q, prefixRd S m q → Rd q) (hWr : ∀ q, scratchRet m S q → Wr q) :
    Eventually tr (fun s ↦ (AtStop s ∧ ¬ Absorb.Whole st first xs fp) ∨ ∃ m1, Sink.Tail m m1 ∧ ∃ g,
      AtF ka m1 Absorb.fsz σ0 S (Xa m1 st np up ups fp) Absorb.c8 (P8 rt σ0 m1 (Xa m1 st np up ups fp) st xs) g s
        (rtRel σ0.own))
      ⟨m, Kraken.label! Sink.closureLabel⟩ := by
  have hlab : Kraken.label! absorbLabel = Host.addrOf (ka + 0) := hpa.label (j := 0) rfl
  have hret : ∀ i < 8, rspOf m + BitVec.ofNat 64 i =
      rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S + i) := fun i _ ↦ by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have hrs : ∀ i < 8, scratchRet m S (rspOf m + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [hret i hi]; exact Runtime.inRange_add (by omega)
  refine (Sink.closure_tailR hlift hpc hkc (fun i hi ↦ by rw [hret i hi]; exact hst.2.2 _ (by omega)) hst.2.1 hdm hdnw
    fun i hi ↦ ⟨hRd _ (.inl (hrs i hi)), hRd _ (.inr (.inl (Runtime.inRange_add hi)))⟩).bindR
    fun ⟨m1, pc⟩ ⟨hpc1, ht⟩ ↦ ?_
  simp only at hpc1
  rw [hpc1, hlab, Nat.add_zero]
  have hsr : ∀ q, scratchRet m1 S q → scratchRet m S q := fun q hq ↦ by
    unfold scratchRet at hq ⊢; rwa [Sink.rspOf_tail ht] at hq
  have hL : Absorb.LiftL S m1 tr := fun s P h ↦
    hlift s P (Kraken.Effects.AllAcc.mono (fun q hq ↦ hRd q (by
      rcases hq with hq | hq | hq
      · exact .inl (hsr q hq)
      · rw [ht.2.2.1] at hq; exact .inr (.inr (.inl hq))
      · exact .inr (.inr (.inr hq)))) (fun q hq ↦ hWr q (hsr q hq)) h)
  refine (Absorb.aentry_stepR hL hpa (hpre m1 ht) hS).bindR fun s ⟨g, hA⟩ ↦ ?_
  exact (Absorb.c4_stepR hL hpa (hpre m1 ht) hS hA).monoR fun _ h ↦ h.imp_right fun h ↦ ⟨m1, ht, h⟩

end

end

end ProverAsm.Commit.X64.Keep
