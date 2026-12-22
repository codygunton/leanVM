module

public import ProverAsm.Witness.X64.Glue.Announce.Absorb

/-!
# The announce chain from its start to its stop

`chain`: from the chain's start (`c0`, `.LBB325_466`), the machine reaches the stop's cut (`cE`, directive 3267)
or a stop entry: the seed's `duplex`, then each scalar's push, `do_reserve_and_handle` when the proof is full, the
fifth scalar's `duplex`.
-/

namespace ProverAsm.Witness.X64.Glue.Announce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

section
variable [Host] {k : Nat} {x : Ctx}

/-- The chain's end: at the stop's cut, or at a stop entry. -/
def Fin (k : Nat) (x : Ctx) (st : MachineState) : Prop :=
  (∃ g, At2 k x.m0 8 x.Out no cE (PE x) g st) ∨ AtStop st

/-- The steps' callees' contracts. -/
structure Callees (x : Ctx) : Prop where
  dup : DuplexSpec
  raw : DuplexRawSpec
  res : ReserveSpec x.rt x.Sr


variable (hp : Placed code k) (hx : Ok x) (hc : Callees x)
include hp hx hc

omit hc in
theorem fromM8 {st : MachineState} (h : ∃ g, At2 k x.m0 8 x.Out no (cM 8) (PM x 8) g st) :
    Eventually (step1 Host.exe) (Fin k x) st := by
  obtain ⟨g, h⟩ := h
  exact (cM8_step hp hx h).mono fun _ h ↦ .inl h

omit hc in
theorem fromR8 {st : MachineState} (h : ∃ g, At2 k x.m0 8 x.Out no (cR 8) (PR x 8) g st) :
    Eventually (step1 Host.exe) (Fin k x) st := by
  obtain ⟨g, h⟩ := h
  exact (cR8_step hp hx h).bind fun _ hs ↦ fromM8 hp hx hs

theorem fromM7 {st : MachineState} (h : ∃ g, At2 k x.m0 8 x.Out no (cM 7) (PM x 7) g st) :
    Eventually (step1 Host.exe) (Fin k x) st := by
  obtain ⟨g, h⟩ := h
  exact (cM7_step hp hx hc.res h).bind fun _ hs ↦
    hs.elim (fromR8 hp hx) fun hs ↦ hs.elim (fromM8 hp hx) fun hs ↦ .done _ (.inr hs)

theorem fromR7 {st : MachineState} (h : ∃ g, At2 k x.m0 8 x.Out no (cR 7) (PR x 7) g st) :
    Eventually (step1 Host.exe) (Fin k x) st := by
  obtain ⟨g, h⟩ := h
  exact (cR7_step hp hx h).bind fun _ hs ↦ fromM7 hp hx hc hs

theorem fromM6 {st : MachineState} (h : ∃ g, At2 k x.m0 8 x.Out no (cM 6) (PM x 6) g st) :
    Eventually (step1 Host.exe) (Fin k x) st := by
  obtain ⟨g, h⟩ := h
  exact (cM6_step hp hx hc.res h).bind fun _ hs ↦
    hs.elim (fromR7 hp hx hc) fun hs ↦ hs.elim (fromM7 hp hx hc) fun hs ↦ .done _ (.inr hs)

theorem fromR6 {st : MachineState} (h : ∃ g, At2 k x.m0 8 x.Out no (cR 6) (PR x 6) g st) :
    Eventually (step1 Host.exe) (Fin k x) st := by
  obtain ⟨g, h⟩ := h
  exact (cR6_step hp hx h).bind fun _ hs ↦ fromM6 hp hx hc hs

theorem fromM5 {st : MachineState} (h : ∃ g, At2 k x.m0 8 x.Out no (cM 5) (PM x 5) g st) :
    Eventually (step1 Host.exe) (Fin k x) st := by
  obtain ⟨g, h⟩ := h
  exact (cM5_step hp hx hc.res h).bind fun _ hs ↦
    hs.elim (fromR6 hp hx hc) fun hs ↦ hs.elim (fromM6 hp hx hc) fun hs ↦ .done _ (.inr hs)

theorem fromR5 {st : MachineState} (h : ∃ g, At2 k x.m0 8 x.Out no (cR 5) (PR x 5) g st) :
    Eventually (step1 Host.exe) (Fin k x) st := by
  obtain ⟨g, h⟩ := h
  exact (cR5_step hp hx h).bind fun _ hs ↦ fromM5 hp hx hc hs

theorem fromM4 {st : MachineState} (h : ∃ g, At2 k x.m0 8 x.Out no (cM 4) (PM x 4) g st) :
    Eventually (step1 Host.exe) (Fin k x) st := by
  obtain ⟨g, h⟩ := h
  exact (cM4_step hp hx hc.dup h).bind fun _ ⟨_, hs⟩ ↦ (cD2_step hp hx hc.res (cD2r_cD2 hs)).bind fun _ hs ↦
    hs.elim (fromR5 hp hx hc) fun hs ↦ hs.elim (fromM5 hp hx hc) fun hs ↦ .done _ (.inr hs)

theorem fromR4 {st : MachineState} (h : ∃ g, At2 k x.m0 8 x.Out no (cR 4) (PR x 4) g st) :
    Eventually (step1 Host.exe) (Fin k x) st := by
  obtain ⟨g, h⟩ := h
  exact (cR4_step hp hx h).bind fun _ hs ↦ fromM4 hp hx hc hs

theorem fromM3 {st : MachineState} (h : ∃ g, At2 k x.m0 8 x.Out no (cM 3) (PM x 3) g st) :
    Eventually (step1 Host.exe) (Fin k x) st := by
  obtain ⟨g, h⟩ := h
  exact (cM3_step hp hx hc.res h).bind fun _ hs ↦
    hs.elim (fromR4 hp hx hc) fun hs ↦ hs.elim (fromM4 hp hx hc) fun hs ↦ .done _ (.inr hs)

theorem fromR3 {st : MachineState} (h : ∃ g, At2 k x.m0 8 x.Out no (cR 3) (PR x 3) g st) :
    Eventually (step1 Host.exe) (Fin k x) st := by
  obtain ⟨g, h⟩ := h
  exact (cR3_step hp hx h).bind fun _ hs ↦ fromM3 hp hx hc hs

theorem fromM2 {st : MachineState} (h : ∃ g, At2 k x.m0 8 x.Out no (cM 2) (PM x 2) g st) :
    Eventually (step1 Host.exe) (Fin k x) st := by
  obtain ⟨g, h⟩ := h
  exact (cM2_step hp hx hc.res h).bind fun _ hs ↦
    hs.elim (fromR3 hp hx hc) fun hs ↦ hs.elim (fromM3 hp hx hc) fun hs ↦ .done _ (.inr hs)

theorem fromR2 {st : MachineState} (h : ∃ g, At2 k x.m0 8 x.Out no (cR 2) (PR x 2) g st) :
    Eventually (step1 Host.exe) (Fin k x) st := by
  obtain ⟨g, h⟩ := h
  exact (cR2_step hp hx h).bind fun _ hs ↦ fromM2 hp hx hc hs

theorem fromM1 {st : MachineState} (h : ∃ g, At2 k x.m0 8 x.Out no (cM 1) (PM x 1) g st) :
    Eventually (step1 Host.exe) (Fin k x) st := by
  obtain ⟨g, h⟩ := h
  exact (cM1_step hp hx hc.res h).bind fun _ hs ↦
    hs.elim (fromR2 hp hx hc) fun hs ↦ hs.elim (fromM2 hp hx hc) fun hs ↦ .done _ (.inr hs)

theorem fromR1 {st : MachineState} (h : ∃ g, At2 k x.m0 8 x.Out no (cR 1) (PR x 1) g st) :
    Eventually (step1 Host.exe) (Fin k x) st := by
  obtain ⟨g, h⟩ := h
  exact (cR1_step hp hx h).bind fun _ hs ↦ fromM1 hp hx hc hs

/-- **The chain**: from its start to the stop's cut, or a stop entry. -/
theorem chain {g : Nat → BitVec 64} {st : MachineState} (h : At2 k x.m0 8 x.Out no c0 (P0 x) g st) :
    Eventually (step1 Host.exe) (Fin k x) st :=
  (c0_step hp hx hc.raw h).bind fun _ ⟨_, hs⟩ ↦ (cD1_step hp hx hc.res (cD1r_cD1 hs)).bind fun _ hs ↦
    hs.elim (fromR1 hp hx hc) fun hs ↦ .done _ (.inr hs)

end

end

end ProverAsm.Witness.X64.Glue.Announce
