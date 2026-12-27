module

public import ProverAsm.Commit.X64.Absorb.LeadIn
public import ProverAsm.Commit.X64.Absorb.HeadGap

/-!
# What `MerkleBuilder::absorb` reads before its load of the `Once` word

`leadRd` holds the builder's whole header, its `OnceLock` too. `leadRdO` is `leadRd` without the `OnceLock`, and
`absorb`'s own code reads no more than that up to its load of the word. So a claim that did not come to that load has no
byte of the `OnceLock` in its footprint, and another claim's initializer may run. `LiftO` is `LiftL` for these steps. It
asks less of the step relation (`liftO_of`). `headGap_in`: a cut whose regions are the frame, the builder and `memcpy`'s
slot is within these sets, for a walk that does not read the gap (`runGap`).
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle ProverAsm.Commit.X64.Finish

@[expose] public section

/-- **What `absorb` reads up to its load of the `Once` word**: `leadRd` without the header's `OnceLock`. -/
def leadRdO [Kraken.Labels] (S : Nat) (m0 : MachineData) (q : BitVec 64) : Prop :=
  scratchRet m0 S q ∨ (InRange (reg m0 .rdi) 328 q ∧ ¬InRange (off (reg m0 .rdi) 288) 24 q) ∨
    InRange (gotAddr "memcpy") 8 q

theorem leadRd_of_leadRdO [Kraken.Labels] {S : Nat} {m0 : MachineData} {q : BitVec 64} (h : leadRdO S m0 q) :
    leadRd S m0 q :=
  h.imp_right fun h ↦ h.imp_left And.left

section
variable [Host] {S : Nat} {m0 : MachineData}

/-- A step relation that takes every step reading only `leadRdO` and writing only the stack. -/
abbrev LiftO (S : Nat) (m0 : MachineData) (tr : MachineState → (MachineState → Prop) → Prop) : Prop :=
  ∀ s P, step1Acc (leadRdO S m0) (scratchRet m0 S) Host.exe s P → tr s P

/-- A step relation that takes the steps reading `leadRd` takes those that do not read the `OnceLock`. -/
theorem liftO_of {tr : MachineState → (MachineState → Prop) → Prop} (h : LiftL S m0 tr) : LiftO S m0 tr :=
  fun s P hs ↦ h s P (Kraken.Effects.AllAcc.mono (fun _ hq ↦ leadRd_of_leadRdO hq) (fun _ hq ↦ hq) hs)

/-- The gap cuts the header's region of a cut whose regions are the frame, the builder and `memcpy`'s slot. -/
theorem headGap_fits {k : Nat} {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} (hreg : A.regions g =
      [(rspOf m0 - BitVec.ofNat 64 fsz, fsz + 8), (reg m0 .rdi, 328), (gotAddr "memcpy", 8)]) (hro : A.ro = [2]) :
    headGap.Fits (A.envAt k g d) (reg m0 .rdi) := by
  refine ⟨?_, ?_, by decide, by decide, ?_, ?_, by decide, by decide⟩
  · show (A.regions g)[1]? = _
    rw [hreg]
    rfl
  · show (A.regions g).length = _
    rw [hreg]
    rfl
  · show 1 ∉ A.ro
    rw [hro]
    decide
  · show ∀ r ∈ A.ro, r ∈ [1, 2, 3]
    rw [hro]
    decide

/-- **Coverage without the `OnceLock`** (`lead_in`): the frame, the builder but for the gap, and `memcpy`'s slot are
within `leadRdO`, the frame within the stack. -/
theorem headGap_in {rt : Runtime} {σ0 : RtState} (hrt : RtPre rt S σ0 m0) (hS : fsz ≤ S) {k : Nat} {A : Cut2}
    {g : Nat → BitVec 64} {d : MachineData} (hreg : A.regions g =
      [(rspOf m0 - BitVec.ofNat 64 fsz, fsz + 8), (reg m0 .rdi, 328), (gotAddr "memcpy", 8)]) :
    headGap.In (leadRdO S m0) (scratchRet m0 S) (A.envAt k g d) := by
  intro r b n hb i hi
  change (A.regions g)[r]? = some (b, n) at hb
  rw [hreg] at hb
  match r, hb with
  | 0, hb =>
    cases hb
    have hs := lead_frame hrt hS hi
    exact ⟨fun _ ↦ .inl hs, fun _ ↦ hs⟩
  | 1, hb =>
    cases hb
    refine ⟨fun h ↦ .inr (.inl ⟨ProverAsm.Runtime.inRange_add hi, ?_⟩), fun h ↦ (h (by decide)).elim⟩
    have h' : i < 288 ∨ 312 ≤ i := h rfl
    unfold InRange off
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  | 2, hb =>
    cases hb
    exact ⟨fun _ ↦ .inr (.inr (ProverAsm.Runtime.inRange_add hi)), fun h ↦ (h (by decide)).elim⟩
  | _ + 3, hb => simp at hb

end

end

end ProverAsm.Commit.X64.Absorb
