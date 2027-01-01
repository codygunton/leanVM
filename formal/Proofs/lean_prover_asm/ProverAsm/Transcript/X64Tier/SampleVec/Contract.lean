module

public import ProverAsm.Runtime.X64.AllocStop
public import Bridge.ProverAsm.Statement.TranscriptTier.SampleVec
public import ProverAsm.Contract.Commit.Room

/-!
# `sample_vec`'s contract at its call sites

`CallSpec`: `sample_vec` as its callers call it. The statement's `SampleVecPre` leaves open what the code needs and
every call site has: RSP `8` modulo `16` (the loop moves each challenge through the frame with `vmovaps`), `out`'s 24
bytes data memory, `out` and the transcript off the runtime's GOT slots (the call writes both, and `RtPost` keeps the
slots), and `n` below `2^58` (for `n ≥ 384307168202282326` the code reaches `capacity_overflow`). `CallPre` adds them.
`CallPost` is `SampleVecPost` with the hole left alone (`HoleKept`). `sampleVec_spec` (`SampleVec/Run.lean`) proves
`CallSpec`. `ood_sample`'s call supplies `CallPre` from `OodPre` (`Ood.sv_pre`).
-/

namespace ProverAsm.Transcript.X64Tier.SampleVec

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Protocol.Compile

@[expose] public section

section
variable [Kraken.Labels]

/-- `SampleVecPre` with what a call site also has: RSP `8` modulo `16`, `n < 2^58`, `out` data memory, and `out` and
the transcript apart from the runtime's GOT slots. -/
def CallPre (rt : Runtime) (N : Nat) (σ : RtState) (sp : Sponge) (pf : List UInt8) (os : List (List UInt8))
    (h : PsHeap) (m : MachineData) : Prop :=
  SampleVecPre rt N σ sp pf os h m ∧ (rspOf m).toNat % 16 = 8 ∧ (reg m .rdx).toNat < 2 ^ 58 ∧
    GotApart (reg m .rdi) 24 ∧ Mapped m.dmem (reg m .rdi) 24 ∧ GotApart (reg m .rsi) psSize

/-- `SampleVecPost`, and the hole left alone. -/
def CallPost (rt : Runtime) (N : Nat) (σ : RtState) (sp : Sponge) (pf : List UInt8) (os : List (List UInt8))
    (h : PsHeap) (m m' : MachineData) : Prop :=
  SampleVecPost rt N σ sp pf os h m m' ∧ HoleKept m m'

end

/-- **`sample_vec`'s contract at a call site**, with `N` bytes of stack: it returns as `CallPost`, or
stops at a failed allocation. -/
def CallSpec [Host] (rt : Runtime) (N : Nat) : Prop :=
  ∀ σ sp pf os h m, CallPre rt N σ sp pf os h m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ CallPost rt N σ sp pf os h m st.data) ∨ AllocStop st)
    ⟨m, Kraken.label! sampleVecSym⟩

/-- **`sample_vec`'s contract at a call site from the runtime `rt` to `rt'`**, for a `Vec` of `n` challenges: it returns
as `CallPost`, or stops as `Stp` says. -/
def CallSpecIn [Host] (Stp : MachineState → Prop) (rt rt' : Runtime) (N n : Nat) : Prop :=
  ∀ σ sp pf os h m, (reg m .rdx).toNat = n → CallPre rt N σ sp pf os h m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ CallPost rt' N σ sp pf os h m st.data) ∨ Stp st)
    ⟨m, Kraken.label! sampleVecSym⟩

theorem CallSpec.toIn [Host] {rt : Runtime} {N : Nat} (h : CallSpec rt N) (n : Nat) : CallSpecIn AllocStop rt rt N n :=
  fun σ sp pf os h' m _ hm ↦ h σ sp pf os h' m hm

theorem CallSpecIn.mono [Host] {Stp Stp' : MachineState → Prop} {rt rt' : Runtime} {N n : Nat}
    (h : CallSpecIn Stp rt rt' N n) (hS : ∀ st, Stp st → Stp' st) : CallSpecIn Stp' rt rt' N n :=
  fun σ sp pf os h' m hn hm ↦ (h σ sp pf os h' m hn hm).mono fun _ hs ↦ hs.imp_right (hS _)

theorem CallPre.weak [Kraken.Labels] {rt rt' : Runtime} (hw : ProverAsm.Contract.Commit.Room.Weaker rt rt') {N : Nat}
    {σ : RtState} {sp : Sponge} {pf : List UInt8} {os : List (List UInt8)} {h : PsHeap} {m : MachineData}
    (hp : CallPre rt N σ sp pf os h m) : CallPre rt' N σ sp pf os h m :=
  ⟨⟨ProverAsm.Runtime.RtPre.weak hw hp.1.1, hp.1.2⟩, hp.2⟩

end

end ProverAsm.Transcript.X64Tier.SampleVec
