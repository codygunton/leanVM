module

public import ProverAsm.Whir.Open.Ring.Post
public import ProverAsm.Whir.Open.Stage
public import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# The opening up to the batching challenge (x86-64)

`to_batch`: from the entry of `open_batch_mixed_whir_stacked` with `OpenPre` the run comes to directive 1627 with `AtBatch`, or an allocation of the ring switch was refused. It is the checks
(`Checks.checks`), and then the ring switch's contract (`X64.Ring.ring_run`) between `ring_pre` and `ring_post`.
-/

namespace ProverAsm.Whir.Open.Ring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit
open ProverAsm.Whir.X64.Ring (Packed RingEnd ring_run)
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)
open Statement.TranscriptTier (duplexStack DuplexSpec)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m : MachineData} {k : Nat}

/-- **The packed witness fits the claim's point**, by the cut at directive 86. -/
theorem ring_packed (hE : OpenPre rt S σ T pool wp tb cell sc a m0) {own : List (BitVec 64 × Nat)} {σ' : RtState} (h : AtRing rt S σ T pool wp tb cell sc a m0 σ' own m) : Packed m a.point.length := by
  obtain ⟨h3, h4⟩ := Checks.ring_width hE
  have h5 := h.lo
  have h6 := h.hi
  refine ⟨by omega, ?_⟩
  rw [h3]
  generalize 2 ^ (a.layout.placement Verifier.qkeccak).variableCount = P at h6 ⊢
  rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [h5, h6]; omega), h5, h6]
  omega

/-- A run that reaches the ring switch, and ends there. -/
theorem end_from {s0 s st : MachineState} (h0 : Reaches s0 s) (h : RingEnd k s st) : RingEnd k s0 st :=
  let ⟨e, he, r, h1, h2, h3⟩ := h
  ⟨e, he, r, h1, h2.pre h0, h3⟩

/-- **The opening up to directive 1627.** Its conditions are not shown together: no state that has them all, `OpenImage` among them, is given. -/
theorem to_batch (hp : Placed code k) (hE : OpenPre rt S σ T pool wp tb cell sc a m0) (hI : OpenImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hn : a.rest.length + 1 ≤ maxStackedClaims)
    {off : Nat} (hc : Contracts rt Sr tb cell off) (hSr : Sr + 8 + openFrame ≤ S) (hDS : duplexStack + 8 + openFrame ≤ S) (hDup : DuplexSpec) (calls : List LibSite) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 1627) ∧ ∃ σ' sb pt cb ct, AtBatch rt S σ T pool wp tb cell sc a m0 σ' st.data sb pt cb ct) ∨
      StageStop (openStage k calls) ⟨m0, Host.addrOf k⟩ st) ⟨m0, Host.addrOf k⟩ := by
  have hS : openFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  refine (eventually_reaches (Checks.checks hp hE hI htb hS hn)).bind fun s ⟨⟨hpc, h⟩, hr⟩ ↦ ?_
  obtain ⟨m, pc⟩ := s
  obtain rfl : pc = Host.addrOf (k + 86) := hpc
  have hS' : S - openFrame + openFrame ≤ S := by omega
  refine (ring_run (tlsIndex := addrOf inTaskTlsIndexLabel) hp hc (S := S - openFrame) (by omega) (by omega) hDup rfl (ring_pre H hE hI h hS hS')).mono fun st hst ↦ ?_
  rcases hst with ⟨hpc, σ', hg, ho, hpost⟩ | he | ⟨hn, -⟩
  · exact .inl ⟨hpc, σ', ring_post H (args_of hE hI) hS hS' h hg ho hpost⟩
  · exact .inr ((end_from hr he).stage ring_mallocs)
  · exact absurd (ring_packed hE h) hn

end

end ProverAsm.Whir.Open.Ring

#guard_axioms ProverAsm.Whir.Open.Ring.to_batch
