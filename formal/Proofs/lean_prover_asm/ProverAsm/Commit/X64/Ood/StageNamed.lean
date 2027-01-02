module

public import ProverAsm.Runtime.X64.ReserveFsNamed
public import ProverAsm.Transcript.X64Tier.SampleVec.Named
public import ProverAsm.Transcript.X64Tier.AddRoot.Placed
public import ProverAsm.Commit.X64.HoleHeld
public import ProverAsm.Commit.X64.Keep.CommitNamed
public import ProverAsm.Contract.Commit.MleEvalPar
import ProverAsm.Contract.Prove.HoldAlloc
import ProverAsm.Heavy

/-!
# The stages of the transcript and of `ood_sample`, and the contracts of their callees with named stops

- `transcriptStage` is the stage of `prove_execution` from 2656 to 3267: the drop of the trace, which has no stop, and the start of the transcript. Its one
  callee that may stop is the growth of the proof (`growStage`).
- `oodCallStage` is the stage from 3673 to 3748: `add_root`, `sample_vec`, `mle_eval_par` and the growth of the proof. The ends of `mle_eval_par` are a parameter `M`.

Each contract below has the stops "a named stop of the stage for the run from `s0`, or a state that no run from `s0` reaches" (`Tied`).
-/

namespace ProverAsm.Commit.X64.Ood

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Commit.X64 LeanVM.Protocol.Compile LeanVM.Parameters
open ProverAsm.Runtime.X64.ReserveFs (ReserveFull ReserveIn growStage reserve_named)
open ProverAsm.Transcript.X64Tier.SampleVec (CallSpecIn CallPost sampleStage sampleVec_named frameSize)
open ProverAsm.Commit.X64.Keep (Tied tied_call untied)
open ProverAsm.Contract.Commit.MleEvalPar

public section

/-- **From 2656 to 3267**: the growth of the proof, `finish_grow` at `kh`. -/
@[expose] def transcriptStage [Host] (kh : Nat) : Stage := ⟨[], [SubSite.stage reserveSym (growStage kh)], [], []⟩

/-- **From 3673 to 3748**: `add_root` (3676), whose stop is one of the growth of the proof; `sample_vec` (3680) at `kv`; `mle_eval_par` (3689) with the ends `M`;
and the growth of the proof for the claimed value. `finish_grow` is at `kh`. -/
@[expose] def oodCallStage [Host] (kh kv : Nat) (M : SubSite) : Stage :=
  ⟨[], [SubSite.stage addRootSym (transcriptStage kh), SubSite.stage sampleVecSym (sampleStage kv), M, SubSite.stage reserveSym (growStage kh)], [], []⟩

/-- **`mle_eval_par` with its ends `M`**: from each call with its precondition it returns with its postcondition, or the run from the call has an end of `M`. -/
@[expose] def MleEnds [Host] (M : SubSite) (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (off T len n : Nat) : Prop :=
  M.entry = mleEvalParLabel ∧ ∀ σ pool wp (sc : Scratches) table point, sc.tbs 0 = tb → sc.off = off → table.length = len → point.length = n →
    ∀ m, MleEvalParPre rt S σ T pool wp cell sc table point m → Eventually (step1 Host.exe)
      (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ MleEvalParPost rt S σ T pool wp cell sc table point m st.data) ∨
        M.Ends ⟨m, Kraken.label! mleEvalParLabel⟩ st) ⟨m, Kraken.label! mleEvalParLabel⟩

section
variable [Host] {G : Stage} {s0 : MachineState} {rt : Runtime} {S Sr Sx : Nat} {kr kh : Nat}

theorem reserveFull_tied (hm : SubSite.stage reserveSym (growStage kh) ∈ G.subs) (hpr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kh) (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 80 ≤ S) :
    ReserveFull (Tied G s0) rt S := fun σ h m hp h1 h2 =>
  tied_call hm (P := (· = m)) (Q := ProverAsm.Statement.RawVec.ReservePostFor 1 1 rt S σ h)
    (fun _ e => by subst e; exact reserve_named hpr hpf hmal hre hS _ hp h1 h2) m rfl


theorem reserveIn_full {Stp : MachineState → Prop} (hF : ReserveFull Stp rt S) (σ : RtState) (h : VecHdr) {len add : Nat}
    (h1 : h.cap.toNat < len + add) (h2 : len + add < 2 ^ 62) : ReserveIn Stp (fun _ => True) rt rt S σ h len add := fun m hm e1 e2 =>
  (hF σ h m hm (by rw [e1, e2]; exact h1) (by rw [e1, e2]; exact h2)).mono fun _ hs => hs.imp_left fun ⟨a, b, σ', h', c1, c2, c3, c⟩ =>
    ⟨a, b, σ', h', c1, c2, ⟨c3, trivial⟩, c⟩

/-- **`add_root`**, for a proof of fewer than `2^62 - 32` bytes. -/
theorem addRoot_tied {ka kx : Nat} (hm : SubSite.stage addRootSym (transcriptStage kh) ∈ G.subs)
    (hpa : Placed ProverX64V3Clmul.Transcript.ProverStateAddRoot.code ka) (hpx : Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kx)
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr) (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kh)
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 80 ≤ Sx) {proof : List UInt8} (hlen : proof.length + 32 < 2 ^ 62) {h : PsHeap} :
    AddRootSpecHIn (Tied G s0) (fun _ => True) rt rt Sx proof h := fun σ sponge openings root m hpre =>
  tied_call hm (P := (· = m)) (Q := fun m d => (AddRootPost rt Sx σ sponge proof openings h root m d ∧ HoleKept m d) ∧
      ∃ n, WordAt d.dmem (reg m .rdi + BitVec.ofNat 64 proofOff) 8 n ∧ True) (fun _ e => by
    subst e
    exact untied (.refl _) (addRootSpecHIn_of (Stp := Tied (transcriptStage kh) ⟨_, Kraken.label! addRootSym⟩) (fun H σ sponge openings root m' hp' =>
      ProverAsm.Transcript.X64Tier.AddRoot.add_root_in hpa .rfl (ProverAsm.Transcript.X64Tier.Duplex.duplex_spec hpx) trivial (fun hlt =>
        reserveIn_full (reserveFull_tied List.mem_cons_self hpr hpf hmal.hold hre.hold hS) _ _ hlt hlen) sponge openings root m' hp') σ sponge openings root _ hpre)) m rfl

/-- **`sample_vec`**. -/
theorem sampleVec_tied {kv kx n : Nat} (hm : SubSite.stage sampleVecSym (sampleStage kv) ∈ G.subs)
    (hpv : Placed ProverX64V3Clmul.Transcript.ProverStateSampleVec.code kv) (hpx : Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kx)
    (hmal : MallocSpec rt Sr) (hS : Sr + frameSize ≤ S) (hD : duplexStack + frameSize ≤ S) : CallSpecIn (Tied G s0) rt rt S n := fun σ sp pf os h m _ hpre =>
  tied_call hm (P := (· = m)) (Q := CallPost rt S σ sp pf os h) (fun _ e => by
    subst e
    exact sampleVec_named hpv hmal (ProverAsm.Transcript.X64Tier.Duplex.duplex_spec hpx) hS hD _ hpre) m rfl

/-- **`mle_eval_par`** with its ends. -/
theorem mleEvalPar_tied {M : SubSite} {cell tb : BitVec 64} {off T len n : Nat} (hm : M ∈ G.subs) (h : MleEnds M rt S cell tb off T len n) :
    MleEvalParSpecIn (Tied G s0) rt rt S cell tb off T len n := by
  obtain ⟨l, Ends⟩ := M
  obtain ⟨rfl, h⟩ := h
  exact fun σ pool wp sc table point h1 h2 h3 h4 m hpre =>
    tied_call hm (P := (· = m)) (Q := MleEvalParPost rt S σ T pool wp cell sc table point) (fun _ e => by
      subst e
      exact h σ pool wp sc table point h1 h2 h3 h4 _ hpre) m rfl

end

#guard_axioms reserveFull_tied
#guard_axioms addRoot_tied
#guard_axioms sampleVec_tied
#guard_axioms mleEvalPar_tied

end

end ProverAsm.Commit.X64.Ood
