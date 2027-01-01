module

public import ProverAsm.Whir.X64.Ring.Post
public import ProverAsm.Whir.X64.Ring.LoopSetup
public import ProverAsm.Whir.X64.Ring.LoopRun
public import ProverAsm.Heavy

/-!
# The ring switch's contract

`ring_run`, `ring_spec`: `RingSpec` for `openRingLoc`, from directive 86 to directive 1627 of
`open_batch_mixed_whir_stacked`. From `RingPre` the run reaches the challenges' copy (`to_cA`), the tables' loads
(`cA_step`), the first weight's head (`cL_step`), the stop with the 192 weights stored (`weights_run`, `cZ_post`),
or an end: `ring_run` names it, `ring_spec` says only that it is a stop entry.
-/

namespace ProverAsm.Whir.X64.Ring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Protocol LeanVM.Prover
open ProverAsm.Runtime ProverAsm.Runtime.Fragment ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Contract.Whir LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked
open Statement.TranscriptTier (duplexStack DuplexSpec)

public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {cell tlsIndex : BitVec 64}

/-- **The ring switch**, from directive 86 to directive 1627, under the runtime's contracts with `Sr + 8 ≤ S` bytes
of stack, `duplex`'s, and the `tls_index` of `IN_TASK` at `tlsIndex`. It ends at 1627 with `RingPost`'s facts at a state of the runtime that only took blocks (`Grown`), or at a refused
allocation (`RingEnd`), or, where the packed witness does not fit the claim's point, at a panic. -/
theorem ring_run (hp : Placed code k) {Sr : Nat} {tb : BitVec 64} {off : Nat} (hc : Contracts rt Sr tb cell off)
    (hSr : Sr + 8 ≤ S) (hDS : duplexStack + 8 ≤ S) (hDup : DuplexSpec)
    (hidx : (Kraken.Labels.label! inTaskLd).toBitVec = tlsIndex) {σ0 : RtState} {T : Nat} {pool wp : BitVec 64}
    {sc : Scratches} {sponge : Sponge} {b : RingBufs} {offset : Nat} {point sHat : List E} {m0 : MachineData}
    (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0) :
    Eventually (step1 Host.exe) (fun st => (st.pc = Host.addrOf (k + 1627) ∧
      ∃ σ', Grown σ0 m0 σ' ∧ (∀ a, σ'.own a → σ0.own a ∨ Unm m0 a) ∧ RingPostAt rt S σ0 σ' openRingLoc sponge point sHat m0 st.data) ∨ RingEnd k ⟨m0, Host.addrOf (k + 86)⟩ st ∨
      (¬ Packed m0 point.length ∧ AtStop st)) ⟨m0, Host.addrOf (k + 86)⟩ := by
  obtain ⟨-, -, hmc, -, -, -, hmal, -, -, -, -, -, htls, hplt, -⟩ := hc
  have hS : 8 ≤ S := by omega
  have h0 := (start_at (k := k) h hS (Out := OutR S σ0 b point.length m0) (H := fun _ _ => False)
    (P := P0 m0) (fun _ hO hin => hO.2 (inRegions_out hin)) rfl).toRel (rel := rtRel σ0.own)
  have hoff := ringOut_off h hS h0
  refine (to_cA hp h hSr hDS hmal hmc htls hplt hidx hDup).bind fun _ hst =>
    hst.elim (fun ⟨_, hA⟩ => ?_) fun hs => .done _ (.inr hs)
  exact (cA_step hp h hS hoff hA).bind fun _ ⟨_, hL⟩ =>
    (cL_step hp h hS hoff hL).bind fun _ ⟨_, hO⟩ =>
    (weights_run hp h hS hoff 192 0 rfl hO).mono fun _ ⟨_, hZ⟩ => .inl ⟨hZ.pc, cZ_post h hS hZ⟩

/-- **The ring switch's contract** (`RingSpec`), its ends any stop entry. -/
theorem ring_spec (hp : Placed code k) {Sr : Nat} {tb : BitVec 64} {off : Nat} (hc : Contracts rt Sr tb cell off)
    (hSr : Sr + 8 ≤ S) (hDS : duplexStack + 8 ≤ S) (hDup : DuplexSpec)
    (hidx : (Kraken.Labels.label! inTaskLd).toBitVec = tlsIndex) :
    RingSpec rt S cell tlsIndex (Host.addrOf (k + 86)) (Host.addrOf (k + 1627)) openRingLoc :=
  fun _ _ _ _ _ _ _ _ _ _ _ h => (ring_run hp hc hSr hDS hDup hidx h).mono fun _ h =>
    h.imp (fun ⟨h1, σ', _, _, sp, pp, cap, pcap, _, h2⟩ => ⟨h1, σ', sp, pp, cap, pcap, h2⟩) fun h => h.elim RingEnd.atStop And.right

end

end ProverAsm.Whir.X64.Ring

#guard_axioms ProverAsm.Whir.X64.Ring.ring_run
#guard_axioms ProverAsm.Whir.X64.Ring.ring_spec
