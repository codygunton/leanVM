module

public import ProverAsm.Witness.X64.FromCommitted.Spec
public import ProverAsm.Witness.X64.BlockLanes.Spec
public import ProverAsm.Witness.X64.Tramp.Fc.Job
public import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# `from_committed` with its callees placed

`fromCommitted_spec_placed`: `fromCommitted_spec` with the trampoline's claims (`fc_claim`) and `block_lanes_into` (`blockLanes_spec_placed`) from
their placements, and the allocator's contracts from the C library's (`LoneLib`). What is left: the C library, the placements and the pool's
dispatch inlined in the function (`DispatchSite`).
-/

namespace ProverAsm.Witness.X64.FromCommitted

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Contract.KeccakGkr

public section

variable [Host]

/-- **The trampoline's claims**, from its placement and its callees'. -/
theorem fcClaims {kT kL kLin : Nat} (hpT : Placed ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0.code kT)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure0Closure12.code kL) (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin)
    {rt : Runtime} {S1 B : Nat} (hB : rt.budget ≤ B) : FcClaims rt S1 B := fun _ _ _ _ _ _ he hg hs ↦
  Tramp.Fc.fc_claim hpT hpL hpLin he hB hg hs

/-- **`from_committed` meets its contract**, with `B` bytes of stack for a leaf callee and `Sd` for the pool's dispatch. -/
theorem fromCommitted_spec_placed {k kT kL kB kBL kLin : Nat} (hp : Placed ProverX64V3Clmul.KeccakGkr.WitnessFromCommitted.code k)
    (hl : Kraken.label! fromCommittedLabel = Host.addrOf k) (hpT : Placed ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0.code kT)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure0Closure12.code kL) (hpB : Placed ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.code kB)
    (hpBL : Placed ProverX64V3Clmul.KeccakGkr.Closure0Closure1.code kBL) (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin)
    {rt : Runtime} {S B Sd : Nat} {cell tb : BitVec 64} {off : Nat} (L : LoneLib rt tb) (hB : rt.budget ≤ B) (hBl : Keccak.linearStack ≤ B)
    (hS : B + 2484 ≤ S) (hSd : Sd + 224 ≤ S) (hd : DispatchSite k Sd) : FromCommittedSpec rt S cell tb off := by
  have h744 : 744 ≤ B := Nat.le_trans (by decide) hBl
  have hB' : rt.budget ≤ B + 1400 := by omega
  exact fromCommitted_spec (S' := B + 1400) (S1 := B + 1500) (S2 := B) hp hl (by omega) hSd (by omega) (Nat.le_refl _) hBl (by omega)
    (L.malloc.up hB') (L.free.up hB') (L.tls.up hB') L.plt
    (BlockLanes.Into.blockLanes_spec_placed hpB hpBL hpLin (L.malloc.up hB) (L.calloc.up hB) (L.free.up hB) (L.mem.copy.up hB) (Nat.le_refl _) hBl h744)
    L (fcClaims hpT hpL hpLin hB) hd

#guard_axioms fromCommitted_spec_placed

end

end ProverAsm.Witness.X64.FromCommitted
