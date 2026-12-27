module

public import ProverAsm.Commit.X64.Keep.SegPrefix
public import ProverAsm.Commit.X64.Absorb.ClaimLoad

/-!
# A sink call, up to its first load of the `Once` word

`claim_prefixR` runs a call to `absorb`'s cut `c8` and may read the builder's whole header. `claim_toLoad` runs it on,
to the load of the `Once` word, and no step reads a byte of the header's `OnceLock` (`prefixRdO`). So a claim that did
not come to its first load does not stop another claim's call of `Once::call`: `OnceBeginIn` asks that no other claim
reads the word, and the initializer writes the flags' vector beside it. `load_at`: that load is an atomic access to the
word, and one step that reads the word alone.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreL AbsorbPreW Xa PLd)
open ProverAsm.Commit.X64.Finish (AtF)

@[expose] public section

/-- **What a sink call reads up to its first load of the `Once` word**: `prefixRd` without the header's `OnceLock`. -/
def prefixRdO [Kraken.Labels] (S : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  scratchRet m S q ∨ InRange (reg m .rdi) 8 q ∨
    (InRange (word m.dmem (reg m .rdi)) 328 q ∧ ¬InRange (off (word m.dmem (reg m .rdi)) 288) 24 q) ∨
    InRange (gotAddr "memcpy") 8 q

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}

/-- **The run to the load of the `Once` word**, or a panic, under any step relation that takes the program's steps
within `Rd` and `Wr`. `Rd` need not hold a byte of the `OnceLock`, and the word can have any value (`AbsorbPreL`). -/
theorem claim_toLoadG {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}
    (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P) {kc ka : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hkc : Kraken.label! Sink.closureLabel = Host.addrOf kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka) {m : MachineData}
    (hst : StackOk m S) (hdm : Mapped m.dmem (reg m .rdi) 8) (hdnw : NoWrap (reg m .rdi) 8)
    (hpre : ∀ m1, Sink.Tail m m1 → AbsorbPreL rt S σ0 st np up ups fp first xs m1) (hS : Absorb.fsz ≤ S)
    (hRd : ∀ q, prefixRdO S m q → Rd q) (hWr : ∀ q, scratchRet m S q → Wr q) :
    Eventually tr (fun s ↦ AtStop s ∨ ∃ m1, Sink.Tail m m1 ∧ ∃ g,
      AtF ka m1 Absorb.fsz σ0 S (Xa m1 st np up ups fp) Absorb.cLd (PLd rt σ0 m1 (Xa m1 st np up ups fp) st first xs)
        g s (rtRel σ0.own))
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
  have hL : Absorb.LiftO S m1 tr := fun s P h ↦
    hlift s P (Kraken.Effects.AllAcc.mono (fun q hq ↦ hRd q (by
      rcases hq with hq | hq | hq
      · exact .inl (hsr q hq)
      · rw [ht.2.2.1] at hq; exact .inr (.inr (.inl hq))
      · exact .inr (.inr (.inr hq)))) (fun q hq ↦ hWr q (hsr q hq)) h)
  refine (Absorb.aentry_stepG hL hpa (hpre m1 ht) hS).bindR fun s hs ↦ ?_
  rcases hs with hs | ⟨g, hA⟩
  · exact .done _ (.inl hs)
  refine (Absorb.c4_stepG hL hpa (hpre m1 ht) hS hA).bindR fun s hs ↦ ?_
  rcases hs with hs | ⟨g, hA⟩
  · exact .done _ (.inl hs)
  exact (Absorb.c8_loadG hL hpa (hpre m1 ht) hS hA).monoR fun _ h ↦ h.imp_right fun h ↦ ⟨m1, ht, h⟩

/-- **The run to the load of the `Once` word** (`claim_toLoadG`), or a panic, under any step relation that takes the
program's steps within `Rd` and `Wr`. `Rd` need not hold a byte of the `OnceLock`. -/
theorem claim_toLoad {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}
    (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P) {kc ka lanes : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hkc : Kraken.label! Sink.closureLabel = Host.addrOf kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka) {m : MachineData}
    (hst : StackOk m S) (hdm : Mapped m.dmem (reg m .rdi) 8) (hdnw : NoWrap (reg m .rdi) 8)
    (hpre : ∀ m1, Sink.Tail m m1 → AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m1) (hS : Absorb.fsz ≤ S)
    (hRd : ∀ q, prefixRdO S m q → Rd q) (hWr : ∀ q, scratchRet m S q → Wr q) :
    Eventually tr (fun s ↦ AtStop s ∨ ∃ m1, Sink.Tail m m1 ∧ ∃ g,
      AtF ka m1 Absorb.fsz σ0 S (Xa m1 st np up ups fp) Absorb.cLd (PLd rt σ0 m1 (Xa m1 st np up ups fp) st first xs)
        g s (rtRel σ0.own))
      ⟨m, Kraken.label! Sink.closureLabel⟩ :=
  claim_toLoadG hlift hpc hkc hpa hst hdm hdnw (fun m1 ht ↦ (hpre m1 ht).lead) hS hRd hWr

/-- **At `cLd` the machine is at an atomic access to the `Once` word** of the builder `absorb` was handed, and the step
reads the word alone, writes nothing and leaves its value `v` in RAX (`claim_load`). `v` is the word's value in the
memory at the load. -/
theorem load_at {ka : Nat} (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    {m1 : MachineData} {X : BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtF ka m1 Absorb.fsz σ0 S X Absorb.cLd P g s (rtRel σ0.own)) {v : Nat}
    (hw : WordAt s.data.dmem (off (reg m1 .rdi) 304) 4 v) (hnw : NoWrap (off (reg m1 .rdi) 304) 4) :
    AtomicAt Host.exe [(off (reg m1 .rdi) 304, 4)] s ∧
      step1In Host.exe (InRange (off (reg m1 .rdi) 304) 4) (fun _ ↦ False) s
        fun s' ↦ s'.pc = Host.addrOf (ka + 81) ∧ OnceInit.Loaded v s.data s'.data := by
  have hb1 : (Absorb.cLd.envAt ka g s.data).regions[1]? = some (reg m1 .rdi, 328) := by
    rw [Absorb.rs3_regions (k := ka) hA rfl rfl (d := s.data)]
    rfl
  have hrdi : reg s.data .rdi = reg m1 .rdi :=
    ((hA.m.regs .rdi (.ptr 1 0) (by decide +kernel)).trans (eval_ptr hb1 0)).trans (BitVec.add_zero _)
  have hpc := hA.pc
  obtain ⟨d, pc⟩ := s
  change pc = Host.addrOf (ka + 80) at hpc
  subst hpc
  rw [← hrdi] at hw hnw ⊢
  exact Absorb.claim_load hpa hw hnw

end

end

#guard_axioms claim_toLoadG
#guard_axioms claim_toLoad
#guard_axioms load_at

end ProverAsm.Commit.X64.Keep
