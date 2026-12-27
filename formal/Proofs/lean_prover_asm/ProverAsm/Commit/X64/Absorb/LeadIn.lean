module

public import ProverAsm.Commit.X64.Absorb.AFacts
public import ProverAsm.Runtime.Ranges
public import ProverAsm.Keccak.X64.HashManyIn
public import Elf.X64.Sym.Cfg.AccRo
public import Elf.X64.Sym.WalkIn

/-!
# What `MerkleBuilder::absorb` accesses before its first call

Up to `c8`, `absorb` runs only its own code. It writes only its frame, and reads the frame, the builder's header and
`memcpy`'s GOT slot (`leadRd`). `LiftL`: a step relation that takes every such step, so one proof of a run gives the
plain one (`liftL_step1`) and the one with its accesses confined. `lead_in`: a cut whose regions are the frame, the
builder and the slot is within these sets when the walk stores to the frame alone (the regions `[1, 2]` read-only,
`runRo`).
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle ProverAsm.Commit.X64.Finish

@[expose] public section

/-- **What `absorb` reads up to `c8`**: its stack, the builder's header and `memcpy`'s GOT slot. -/
def leadRd [Kraken.Labels] (S : Nat) (m0 : MachineData) (q : BitVec 64) : Prop :=
  scratchRet m0 S q ∨ InRange (reg m0 .rdi) 328 q ∨ InRange (gotAddr "memcpy") 8 q

section
variable [Host] {S : Nat} {m0 : MachineData}

/-- A step relation that takes every step reading only `leadRd` and writing only the stack. -/
abbrev LiftL (S : Nat) (m0 : MachineData) (tr : MachineState → (MachineState → Prop) → Prop) : Prop :=
  ∀ s P, step1Acc (leadRd S m0) (scratchRet m0 S) Host.exe s P → tr s P

/-- `step1` takes every step. -/
theorem liftL_step1 : LiftL S m0 (step1 Host.exe) := fun _ _ h ↦ Kraken.Effects.AllAcc.all h

/-- `SegStepIn` within sets that hold `leadRd` and the stack takes every step. -/
theorem liftL_seg {rt : Runtime} {Rd Wr : BitVec 64 → Prop} (hRd : ∀ q, leadRd S m0 q → Rd q)
    (hWr : ∀ q, scratchRet m0 S q → Wr q) : LiftL S m0 (SegStepIn Host.exe rt Rd Wr) :=
  fun _ _ h ↦ .inl (.inl (step1Acc_iff.mp (Kraken.Effects.AllAcc.mono hRd hWr h)))

/-- A call of `Once::call` within `Rd` and `Wr` is one within any larger sets, to any weaker end. -/
theorem onceCallIn_mono {rt : Runtime} {Rd Wr Rd' Wr' : BitVec 64 → Prop} (hRd : ∀ q, Rd q → Rd' q)
    (hWr : ∀ q, Wr q → Wr' q) {exe : Executable} {s : MachineState} {post post' : MachineState → Prop}
    (hp : ∀ s, post s → post' s) (h : OnceCallIn exe rt Rd Wr s post) : OnceCallIn exe rt Rd' Wr' s post' := by
  obtain ⟨S, σ, f, Rc, Wc, Q, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨S, σ, f, Rc, Wc, Q, h1, h2, fun q hq ↦ hRd q (h3 q hq), fun q hq ↦ hWr q (h4 q hq), h5,
    fun s' hs ↦ hp s' (h6 s' hs)⟩

/-- A step of `SegStepIn` within `Rd` and `Wr` is one within any larger sets. -/
theorem segStepIn_mono {rt : Runtime} {Rd Wr Rd' Wr' : BitVec 64 → Prop} (hRd : ∀ q, Rd q → Rd' q)
    (hWr : ∀ q, Wr q → Wr' q) {exe : Executable} {s : MachineState} {post : MachineState → Prop}
    (h : SegStepIn exe rt Rd Wr s post) : SegStepIn exe rt Rd' Wr' s post :=
  h.imp (ProverAsm.Keccak.X64.step0In_mono hRd hWr) (onceCallIn_mono hRd hWr fun _ h ↦ h)

/-- A byte of the frame, return address included, is of the call's stack. -/
theorem lead_frame {rt : Runtime} {σ0 : RtState} (hrt : RtPre rt S σ0 m0) (hS : fsz ≤ S) {i : Nat}
    (hi : i < fsz + 8) : scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i) := by
  have hfr := frame_byte hrt hS hi
  have := stack_facts hrt
  exact frame_stack hrt hS (by rw [hfr]; omega) (by rw [hfr]; omega)

/-- **Coverage**: a cut `A` whose regions are the frame, the builder and `memcpy`'s slot is within `leadRd` and the
stack, the builder and the slot read-only. -/
theorem lead_in {rt : Runtime} {σ0 : RtState} (hrt : RtPre rt S σ0 m0) (hS : fsz ≤ S) {A : Cut2}
    {g : Nat → BitVec 64} (hreg : A.regions g =
      [(rspOf m0 - BitVec.ofNat 64 fsz, fsz + 8), (reg m0 .rdi, 328), (gotAddr "memcpy", 8)]) :
    Cut.In (leadRd S m0) (scratchRet m0 S) { A.toCut with ro := [1, 2] } g := by
  intro r b n hb i hi
  change (A.regions g)[r]? = some (b, n) at hb
  rw [hreg] at hb
  match r, hb with
  | 0, hb =>
    cases hb
    have hs := lead_frame hrt hS hi
    exact ⟨.inl hs, fun _ ↦ hs⟩
  | 1, hb =>
    cases hb
    exact ⟨.inr (.inl (ProverAsm.Runtime.inRange_add hi)), fun h ↦ (h (by simp)).elim⟩
  | 2, hb =>
    cases hb
    exact ⟨.inr (.inr (ProverAsm.Runtime.inRange_add hi)), fun h ↦ (h (by simp)).elim⟩
  | _ + 3, hb => simp at hb

end

end

end ProverAsm.Commit.X64.Absorb
