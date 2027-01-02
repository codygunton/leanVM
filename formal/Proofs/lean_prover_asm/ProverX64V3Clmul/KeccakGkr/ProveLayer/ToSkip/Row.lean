module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Libs
import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Elems
import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.ZeroAdd
import ProverAsm.Heavy

/-!
# The row C9.13 from the cuts of the proof (x86-64)

`layer_skip_row`: both parts of the row, *the product is sent* and *the skip rounds are done*, in the words of its text (`JoinedLayerSkip`, `LayerSkipTarget.lean`) and with its premises.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Model.KeccakGkr.Stage
open ProverX64V3Clmul.KeccakGkr.Prove (drive proveLayerSym)
open ProverX64V3Clmul.KeccakGkr.Rows
open ProverAsm.Contract.Bus.Rows (BusCalls)

public section

variable {rt : Runtime} {S S0 Sw off d k : Nat} {tb cell : BitVec 64} {a : LayerArgs} {m0 m : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs2} {x : LayerState} {sp : LeanVM.Protocol.Compile.Sponge} {pf : List UInt8}
  {pv : ProverAsm.Statement.TranscriptTier.VecHdr} {σc : RtState}

/-- **The next claim's point so far**, in the block that the run holds for it. -/
theorem point_held [Kraken.Labels] {bl : List ProverAsm.Statement.TranscriptTier.Region} {own : List (BitVec 64 × Nat)} (hr : LRun (a.call rt S m0) lines bl sp pf pv σc m) (W : Words3 a m0 P x m) (hlen : x.rs.length ≤ a.claim.point.length)
    (hb : (P.point, 24 * a.claim.point.length) ∈ bl) (ho : (P.point, 24 * a.claim.point.length) ∈ own) (hal : P.point.toNat % 8 = 0) : ProverAsm.Contract.Prove.Cut.VecHeld own m.dmem (lf m0 1432) x.rs := by
  obtain ⟨-, n1, n2, n3, -⟩ := hr.frame.2.2.1.2.2 _ (hr.blocks _ hb).1
  have n1 : P.point.toNat + 24 * a.claim.point.length ≤ 2 ^ 64 := n1
  refine ⟨P.point, ⟨⟨a.claim.point.length, Round.usize_word W.pointCap, ?_, ?_, hlen, by omega, n2, hal⟩, ?_, elemsAt_bytes.mp W.rs⟩, .inr ⟨_, ho, rfl, Nat.mul_le_mul_left 24 hlen⟩⟩
  · have h := Round.usize_word W.point
    rwa [← lf_add m0 1432 8] at h
  · have h := Round.usize_word W.nRs
    rwa [← lf_add m0 1432 16] at h
  · show P.point.toNat + 24 * x.rs.length ≤ 2 ^ 64
    omega

/-- **The claim's value** in the frame. -/
theorem value_held [Kraken.Labels] (he : LEntry (a.call rt S m0)) {v : LeanVM.Parameters.E} (h : ElemAt m.dmem (lf m0 1888) v) : ProverAsm.Statement.Bus.EsAt m.dmem (lf m0 1888) [v] := by
  refine ⟨?_, ?_⟩
  · have e' : (lf m0 1888).toNat = (a.call rt S m0).l.toNat + 1904 := by
      rw [show lf m0 1888 = _ from lf_eq (a.call rt S m0) 1888]
      exact he.frameOk.1.base_add (o := 1904) (by decide)
    have e : (lf m0 1888 + 23#64).toNat = (a.call rt S m0).l.toNat + 1927 := by
      rw [lf_add m0 1888 23, show lf m0 (1888 + 23) = _ from lf_eq (a.call rt S m0) 1911]
      exact he.frameOk.1.base_add (o := 1927) (by decide)
    have := (lf m0 1888 + 23#64).isLt
    show (lf m0 1888).toNat + 24 * 1 ≤ 2 ^ 64
    omega
  · rw [List.flatMap_singleton]
    exact elemAt_bytes.mp h

/-- **The next claim's point and the claim's value** at the end of the skip rounds, as the row states them. -/
theorem skip_held [Kraken.Labels] (he : LEntry (a.call rt S m0)) (hlen : 4 ≤ a.claim.point.length) (H : SkipCut rt S a d m0 lines P x sp pf pv σc m) (hal : P.point.toNat % 8 = 0) :
    RoundHeld (pv.block 1 ++ P.blocks a.claim.point.length) a m0 x m := by
  have hrs : x.rs.length = 4 := layerAt_length hlen H.drive
  have hb : (P.point, 24 * a.claim.point.length) ∈ P.blocks a.claim.point.length := List.mem_append_right _ (by simp)
  exact ⟨point_held H.body.run H.words3 (hrs ▸ hlen) hb (List.mem_append_right _ hb) hal, value_held he H.value⟩

/-- **The two cuts of C9.13**, each from the entry of `prove_layer`, or an allocation was refused. -/
theorem layer_skip_row [Host] (hB : BusCalls rt S0 Sw tb cell off) (hO : HoleOff rt) (hp : Placed layerCode k) (hS : layerStack S0 ≤ S) (hb : rt.budget = S0) (h : LayerEntry rt S tb cell off a d m0) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + productSent) ∧ ∃ σ' lines own sp pf, LayerKept rt S tb a m0 σ' lines own st.data ∧
      drive (layerSent a.word (packLog a.steps) d a.claim) a.sponge a.proof = some ((), sp, pf) ∧ LayerTranscript own σ' a m0 sp pf st.data) ∨ LayerRefused k ⟨m0, Kraken.label! proveLayerSym⟩ st) ⟨m0, Kraken.label! proveLayerSym⟩ ∧
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Kraken.label! ".LProverProveLayer_375" ∧ ∃ σ' lines own x sp pf, LayerKept rt S tb a m0 σ' lines own st.data ∧
      drive (a.at_ d 4) a.sponge a.proof = some (x, sp, pf) ∧ LayerTranscript own σ' a m0 sp pf st.data ∧ RoundHeld own a m0 x st.data) ∨ LayerRefused k ⟨m0, Kraken.label! proveLayerSym⟩ st) ⟨m0, Kraken.label! proveLayerSym⟩ := by
  have he := h.entry hS
  have hlen : 4 ≤ a.claim.point.length := by
    have := h.point
    have := h.nums.low
    omega
  have h375 : Kraken.label! ".LProverProveLayer_375" = Host.addrOf (k + 3418) := hp.label (j := 3418) (by decide +kernel)
  obtain ⟨h1, h2⟩ := layer_cuts hB hO hp hS hb h (s0 := ⟨m0, Kraken.label! proveLayerSym⟩) rfl (hp.label (j := 0) rfl)
  obtain ⟨_, hj⟩ := jobs_placed hB.list
  refine ⟨(eventually_reaches h1).mono fun st ⟨hst, hr⟩ ↦ hst.imp (fun ⟨p1, lines, P, sp, pf, pv, σ', H⟩ ↦ ⟨by rw [p1, productSent_isCall.1], ?_⟩) (·.row hj rfl hr),
    (eventually_reaches h2).mono fun st ⟨hst, hr⟩ ↦ hst.imp (fun ⟨p1, lines, P, x, sp, pf, pv, σ', H, hal⟩ ↦ ⟨p1.trans h375.symm, ?_⟩) (·.row hj rfl hr)⟩
  · exact ⟨σ', lines, _, sp, pf, H.body.kept h hS, H.drive, H.body.transcript⟩
  · exact ⟨σ', lines, _, x, sp, pf, H.body.kept h hS, H.drive, H.body.transcript, skip_held he hlen H hal⟩

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.layer_skip_row
