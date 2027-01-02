import ProverX64V3Clmul.KeccakGkr.Rows.Open
import ProverX64V3Clmul.Shim.ProveJoin.Rows.ToOpening
import ProverAsm.Heavy

/-!
# C9.17, the hand-over: the opening's result becomes the ring claim of `pcs::open`

`ToPcsOpen` (C9.17:pcsEntry) has the state at the call of `pcs::open` after the whole Keccak stage. The row here is the part of it that the opening's row C9.17 names, and it follows from it (`slicePcsHandoff_of`): there is no second text
to prove.
-/

namespace ProverX64V3Clmul.KeccakGkr.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Whir (RingOpenAt RingBufs ringBlock)
open ProverAsm.Contract.Bus.Rows ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverX64V3Clmul.KeccakGkr

/-- **One list of the allocating jobs of the Keccak stage**: the witness's rebuild, the folds' tables of the two claims at the instance point, a layer's, the opening's. -/
theorem keccakJobCodes_eq : keccakJobCodes = [WitnessWitnessClosure0.code, OpenStepSumsClosure02.code] ++ layerJobCodes ++ openJobCodes := rfl

/-- **C9.17, the hand-over** (`SlicePcsHandoff`): from the entry of `prove_execution` to its call of `pcs::open`. The transcript is the specification's after the whole Keccak stage (`KeccakRun`), so nothing is sent or drawn between the
opening's last slice and this call; the call's ring claim is the opening's result `op`, its point and its 64 slices, at the offset of `q_keccak`. -/
def SlicePcsHandoff [Host] : Prop :=
  FromExecution execJobAllocsKeccak pcsOpenCall fun cd x _ _ _ _ _ _ _ _ _ _ _ _ _ mx st ↦
    st.pc = Kraken.label! pcsLabel ∧ retOf st.data = Host.addrOf (cd + (pcsOpenCall + 1)) ∧
      ∃ v r o op σ' own sp bytes b, KeccakRun x v r o op sp bytes ∧ (∃ h, TranscriptNow own σ' st.data.dmem (xf mx 960) ⟨v.sp0, v.ps.proof, [], h⟩ sp bytes) ∧ reg st.data .rdi = xf mx 960 ∧ reg st.data .r9 = xf mx 848 ∧
        RingOpenAt st.data.dmem (xf mx 848) b (ringBlock v.W.layout.stackLog v.W.layout) op.point op.slices ∧ op.slices.length = 64

/-- **It is a part of `ToPcsOpen`.** -/
theorem slicePcsHandoff_of [Host] (h : ToPcsOpen) : SlicePcsHandoff := by
  intro Block C Rel b x tb cell off Hm szs secs sp sq sv Sw So cd h1 h2 h3 h4 h5 h6 h7 hh h8 σ0 program bl m σ e ks ebl kbl mx cold T pool wp sc h9 r i h10 h11 h12
  obtain ⟨j, hj, h⟩ := h C Rel b x tb cell off Hm szs secs sp sq sv Sw So cd h1 h2 h3 h4 h5 h6 h7 hh h8 σ0 program bl m σ e ks ebl kbl mx cold T pool wp sc h9 r i h10 h11 h12
  refine ⟨j, hj, h.imp_left ?_⟩
  rintro ⟨v, r, o, op, σ', T', pool', wp', sc', own, q, stack, bufs, zb, sp, bytes, a, hpc, hret, hrun, hheld, hentry, ⟨hps, -⟩, ⟨hμ, -⟩, -, ⟨hring, hlay, hpt, hsl⟩, -⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hrdi, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hr9, hopen, -, -, h64, -⟩ := hentry.pre
  rw [hring, hμ, hlay, hpt, hsl] at hopen
  exact ⟨hpc, hret, v, r, o, op, σ', own, sp, bytes, _, hrun, hheld.transcript, hps ▸ hrdi, hring ▸ hr9, hopen, hsl ▸ h64⟩

/-- **Another point or other slices do not fit** a `RingSwitchOpen`. -/
theorem ring_unique {d : DataMem} {p : BitVec 64} {b b' : RingBufs} {n n' : Nat} {xs xs' ys ys' : List LeanVM.Parameters.E} (h : RingOpenAt d p b n xs ys) (h' : RingOpenAt d p b' n' xs' ys') : n = n' ∧ xs = xs' ∧ ys = ys' := by
  obtain ⟨h1, hn, h2, h3⟩ := h
  obtain ⟨h1', hn', h2', h3'⟩ := h'
  obtain ⟨hb, -⟩ := ProverAsm.Contract.Layout.vec_unique h1 h1'
  rw [← hb] at h2' h3'
  obtain ⟨e1, l1⟩ := ProverAsm.Contract.Layout.vec_unique h2.1 h2'.1
  obtain ⟨e2, l2⟩ := ProverAsm.Contract.Layout.vec_unique h3.1 h3'.1
  exact ⟨ProverAsm.Contract.Layout.usize_unique hn hn', esAt_unique h2.2 (e1 ▸ h2'.2) l1, esAt_unique h3.2 (e2 ▸ h3'.2) l2⟩

#guard_axioms keccakJobCodes_eq
#guard_axioms slicePcsHandoff_of
#guard_axioms ring_unique

end ProverX64V3Clmul.KeccakGkr.Rows
