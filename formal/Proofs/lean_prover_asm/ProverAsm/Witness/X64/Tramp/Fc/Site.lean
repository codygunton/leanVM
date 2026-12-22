module

public import ProverAsm.Witness.X64.Tramp.Fc.Job
public import ProverAsm.Witness.X64.Tramp.Fc.LinearPiece
public import ProverAsm.Witness.X64.Tramp.Fc.ChiSpec
public import ProverAsm.Witness.X64.Tramp.Fc.SliceSpec
public import ProverAsm.Witness.X64.Linear.Spec

/-!
# `from_committed`'s dispatch, its pieces placed

`fromCommitted_site_pieces`: `fromCommitted_site_placed` with `FcSliceSpec` from `fcSlice_spec`,
`FcLinearSpec` from `fcLinear_spec` and `linear`'s placement (`linear_spec`), and `FcChiSpec` from
`fcChi_spec`: its hypotheses are the runtime's contracts, the code's placements and the job's
facts.
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0

@[expose] public section

section
variable [Host] {k : Nat} {e : FcEnv} {S S' : Nat}

/-- **`from_committed`'s dispatch, the `lanes` closure and `linear` placed**: `drain` on the job
leaves every byte of the extent the model's, outside the scratch stack, the counter and the heap's
scratch `H`. -/
theorem fromCommitted_site_pieces (hp : Placed code k) {kL kLin : Nat}
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure0Closure12.code kL)
    (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin) (he : e.Ok S S')
    {rt : Runtime} {off : Nat} {cell : BitVec 64} (hd : DrainSpecRaceFree rt S cell off)
    (hcs : CallocSpec rt S') (hfs : FreeSpec rt S') (hmc : MemcpySpec S')
    {σ : RtState} {T : Nat}
    {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat} {vt : BitVec 64} {w0 : Nat}
    (hcell : ∀ i < 8, ¬ InRange e.ext e.extSize (cell + BitVec.ofNat 64 i))
    (hcellR : ∀ i < 8, ¬ InRange e.cm (8 * (25 * e.n)) (cell + BitVec.ofNat 64 i))
    {H : BitVec 64 → Prop} (hH : ∀ p, InRange e.cm (8 * (25 * e.n)) p → ¬ H p)
    (hHw : ∀ w ∈ e.ws, ∀ i < 8, ¬ H (w.1 + BitVec.ofNat 64 i))
    (hHr : ∀ r ∈ e.rs, ∀ i < r.2, ¬ H (r.1 + BitVec.ofNat 64 i))
    (hHb : ∀ i < e.extSize, ¬ H (e.ext + BitVec.ofNat 64 i)) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T (forEachJob fromCommittedTrampoline e.data vt e.written) cell 0 w0 m ∧
        e.Inv m.dmem ∧ RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, e.J p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ e.J p)
      (BufsPost e.bufs (decodeCommitted e.cm (25 * e.n)) (fromCommittedVal e.n e.written e.ext) S H
        σ T lines) :=
  fromCommitted_site_placed (vt := vt) (w0 := w0) hp hpL he hd hcs hfs hmc (fcSlice_spec hp)
    (fcLinear_spec hp (ProverAsm.Witness.X64.Linear.linear_spec hpLin)) (fcChi_spec hp) hcell
    hcellR hH hHw hHr hHb

end

end

end ProverAsm.Witness.X64.Tramp.Fc
