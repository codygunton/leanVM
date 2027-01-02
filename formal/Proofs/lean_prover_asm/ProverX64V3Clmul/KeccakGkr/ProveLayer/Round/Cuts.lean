module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Held
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Model
public import ProverX64V3Clmul.Field.Powers.Exec
import ProverAsm.Heavy

/-!
# The states inside a round over the table (x86-64)

A turn of the loop goes `HeadCut i` (`.L570`, `6363`), `CoefCut i` (`.L596`, `6702`), `bind`, `RoundCut i` (`6709`), `TurnCut i` (`6723`), and from there by the quad or by a fold to `HeadCut (i + 1)`.

- `HeadCut`: before round `i`, the round's values at `0` and infinity in the frame;
- `CoefCut`: the round's coefficients at `1312`;
- `TurnCut`: after `bind` the challenge is pushed on the list of those that the table does not have yet;
- `RoundCut.turn`: what `RoundCut` gives for it.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Model.KeccakGkr.Stage (LayerState packLog)
open ProverAsm.Model.KeccakGkr.Callees (toF WRow TailStateW TailRep RepArr)
open ProverAsm.Model.KeccakGkr.Layer (TailState)
open ProverX64V3Clmul.Field.Powers (gSpillLo gSpillHi)
open ProverX64V3Clmul.KeccakGkr.Prove (drive)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (lf LayerArgs)

@[expose] public section

/-- The registers that the loop keeps: the challenge's address, the quad's `q02`'s high limb, the claim's point. -/
structure LoopRegs (a : LayerArgs) (m0 : MachineData) (tw : TailStateW) (r14 : Nat) (m : MachineData) : Prop where
  r12 : reg m .r12 = lf m0 1680
  r13 : ∀ q, tw.quad = some q → reg m .r13 = (toF q.q02).c2
  r14 : reg m .r14 = BitVec.ofNat 64 r14
  r15 : reg m .r15 = a.pb.1

/-- **Before round `i`** (`6363`). Conditions not shown together. -/
structure HeadCut [Kraken.Labels] (rt : Runtime) (S : Nat) (a : LayerArgs) (d i : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs3) (h : Bool) (x : LayerState) (base : PackState)
    (tw : TailStateW) (ts : TailState) (padsW : Array WRow) (pads : Array ProverAsm.Model.KeccakGkr.Layer.Row) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σ : RtState) (m : MachineData) : Prop where
  pt : Base (a.call rt S m0) lines (P.blocks a.claim.point.length) sp pf pv σ 16 m
  range : 4 ≤ i ∧ i < a.claim.point.length
  held : RdHeld a m0 P h x tw.bound tw padsW m
  quad : QuadOk m0 tw.quad m
  v0 : SplitAt m.dmem (lf m0 192) (lf m0 512) tw.values.1
  v1 : SplitAt m.dmem (lf m0 256) (lf m0 352) tw.values.2
  regs : LoopRegs a m0 tw i m
  /-- The reduction's table is in XMM11. -/
  red : lane64 (m.zmms.get512 .mm11) 0 = BitVec.ofNat 64 gSpillLo ∧ lane64 (m.zmms.get512 .mm11) 1 = BitVec.ofNat 64 gSpillHi
  model : RdModel a d i x base tw ts padsW pads sp pf

/-- **The round's coefficients are ready** (`6702`). Conditions not shown together. -/
structure CoefCut [Kraken.Labels] (rt : Runtime) (S : Nat) (a : LayerArgs) (d i : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs3) (h : Bool) (x : LayerState) (base : PackState)
    (tw : TailStateW) (ts : TailState) (padsW : Array WRow) (pads : Array ProverAsm.Model.KeccakGkr.Layer.Row) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σ : RtState) (m : MachineData) : Prop where
  pt : Base (a.call rt S m0) lines (P.blocks a.claim.point.length) sp pf pv σ 16 m
  range : 4 ≤ i ∧ i < a.claim.point.length
  held : RdHeld a m0 P h x tw.bound tw padsW m
  quad : QuadOk m0 tw.quad m
  regs : LoopRegs a m0 tw (i + 1) m
  round : FW m0 m 384 i ∧ FW m0 m 96 (3 * (i + 1))
  coefs : ElemsAt m.dmem (lf m0 1312) 3 fun j ↦ (coefsW a i x.s tw padsW (x.value a.claim)).getD j 0
  model : RdModel a d i x base tw ts padsW pads sp pf

/-- **The challenge is pushed** (`6723`): the specification's state is the one after round `i`, the table's still the one before. RBX has the number of challenges that the table did not have, RDX one more, RSI their list. Conditions not shown together. -/
structure TurnCut [Kraken.Labels] (rt : Runtime) (S : Nat) (a : LayerArgs) (d i : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs3) (h : Bool) (x : LayerState) (ch : E) (base : PackState)
    (tw : TailStateW) (ts : TailState) (padsW : Array WRow) (pads : Array ProverAsm.Model.KeccakGkr.Layer.Row) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σ : RtState) (m : MachineData) : Prop where
  pt : Base (a.call rt S m0) lines (P.blocks a.claim.point.length) sp pf pv σ 16 m
  range : 4 ≤ i ∧ i < a.claim.point.length
  held : RdHeld a m0 P h (nextSt x ch) (tw.bound ++ [ch]) tw padsW m
  quad : QuadOk m0 tw.quad m
  regs : LoopRegs a m0 tw (i + 1) m
  rbx : reg m .rbx = BitVec.ofNat 64 tw.bound.length
  rdx : reg m .rdx = BitVec.ofNat 64 (tw.bound.length + 1)
  rsi : reg m .rsi = P.bound
  round : FW m0 m 384 i ∧ FW m0 m 96 (3 * (i + 1))
  challenge : ElemAt m.dmem (lf m0 1680) ch
  core : RdCore a i x base tw ts padsW pads
  drive : drive (a.at_ d (i + 1)) a.sponge a.proof = some (nextSt x ch, sp, pf)

end

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {a : LayerArgs} {d i : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {h : Bool} {x : LayerState} {ch : E} {base : PackState}
  {tw : TailStateW} {ts : TailState} {padsW : Array WRow} {pads : Array ProverAsm.Model.KeccakGkr.Layer.Row} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {m : MachineData}

omit [Kraken.Labels] in
/-- At most one challenge waits for the next fold. -/
theorem RdCore.bound_le (h : RdCore a i x base tw ts padsW pads) : tw.bound.length ≤ 1 := by
  rw [h.rep.1.bound]; exact h.inv.bound

/-- **`RoundCut`'s facts that the next round keeps**, and the model's. The scratch's sizes come from the entry. -/
theorem RoundCut.held (H : RoundCut rt S a d i m0 lines P h x ch base tw ts padsW pads sp pf pv σ m) (hz : a.table.2 = 7200 * nRows a ∧ a.pads.2 = 9600) :
    RdHeld a m0 P h (nextSt x ch) tw.bound tw padsW m ∧ RdCore a i x base tw ts padsW pads := by
  have hc : RdCore a i x base tw ts padsW pads := ⟨H.range.2.le, H.before.1, H.before.2, H.rep, H.inv, H.quadLt⟩
  refine ⟨⟨⟨H.words0, H.words1, H.words3, H.words4, H.span, H.field, H.roundOk, H.kappa, H.value, H.bound, ?_, le_trans hc.bound_le (by decide), hz⟩, H.table⟩, hc⟩
  show (x.rs ++ [ch]).length ≤ _
  rw [List.length_append, H.before.1, List.length_singleton]
  exact H.range.2

end

#guard_axioms RoundCut.held

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
