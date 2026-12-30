module

public import ProverAsm.Whir.X64.Ring.Post
public import ProverAsm.Whir.X64.Ring.LoopSetup
public import ProverAsm.Whir.X64.Ring.LoopRun
public import ProverAsm.Heavy

/-!
# The ring switch's contract

`ring_spec`: `RingSpec` for `openRingLoc`, from directive 86 to directive 1627 of
`open_batch_mixed_whir_stacked`. From `RingPre` the run reaches the challenges' copy (`to_cA`), the tables' loads
(`cA_step`), the first weight's head (`cL_step`), the stop with the 192 weights stored (`weights_run`, `cZ_post`),
or a stop entry.
-/

namespace ProverAsm.Whir.X64.Ring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Protocol LeanVM.Prover
open ProverAsm.Runtime ProverAsm.Runtime.Fragment ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Contract.Whir
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked
open Statement.TranscriptTier (duplexStack DuplexSpec)

public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {cell tlsIndex : BitVec 64}

/-- **The ring switch's contract** (`RingSpec`), from directive 86 to directive 1627, under the runtime's contracts
with `Sr + 8 ≤ S` bytes of stack, `duplex`'s, and the `tls_index` of `IN_TASK` at `tlsIndex`. -/
theorem ring_spec (hp : Placed code k) {Sr : Nat} {tb : BitVec 64} {off : Nat} (hc : Contracts rt Sr tb cell off)
    (hSr : Sr + 8 ≤ S) (hDS : duplexStack + 8 ≤ S) (hDup : DuplexSpec)
    (hidx : (Kraken.Labels.label! inTaskLd).toBitVec = tlsIndex) :
    RingSpec rt S cell tlsIndex (Host.addrOf (k + 86)) (Host.addrOf (k + 1627)) openRingLoc := by
  obtain ⟨-, -, hmc, -, -, -, hmal, -, -, -, -, -, htls, hplt, -⟩ := hc
  intro σ0 T pool wp sc sponge b offset point sHat m0 h
  have hS : 8 ≤ S := by omega
  have h0 := (start_at (k := k) h hS (Out := OutR S σ0 b point.length m0) (H := fun _ _ => False)
    (P := P0 m0) (fun _ hO hin => hO.2 (inRegions_out hin)) rfl).toRel (rel := rtRel σ0.own)
  have hoff := ringOut_off h hS h0
  refine (to_cA hp h hSr hDS hmal hmc htls hplt hidx hDup).bind fun _ hst =>
    hst.elim (fun ⟨_, hA⟩ => ?_) fun hs => .done _ (.inr hs)
  exact (cA_step hp h hS hoff hA).bind fun _ ⟨_, hL⟩ =>
    (cL_step hp h hS hoff hL).bind fun _ ⟨_, hO⟩ =>
    (weights_run hp h hS hoff 192 0 rfl hO).mono fun _ ⟨_, hZ⟩ => .inl ⟨hZ.pc, cZ_post h hS hZ⟩

end

end ProverAsm.Whir.X64.Ring

#guard_axioms ProverAsm.Whir.X64.Ring.ring_spec
