module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.FoldNum
import ProverAsm.Heavy

/-!
# A fold of the table, up to its dispatch (x86-64)

`TurnCut.foldHead`: from `.L603` (`6735`) over the layouts, the weights of the challenges and of the tasks, and the closure's environment, to `FoldD` (`7004`), where the topology is read for the slots, or to a refused allocation.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Model.KeccakGkr.Stage (LayerState)
open ProverAsm.Model.KeccakGkr.Callees (WRow TailStateW)
open ProverAsm.Model.KeccakGkr.Layer (TailState)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs)

public section

variable [Host] {k S Sl Si Sc Sb : Nat} {rt : Runtime} {a : LayerArgs} {d i : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {h : Bool} {x : LayerState} {ch : E} {base : PackState} {tw : TailStateW} {ts : TailState}
  {padsW : Array WRow} {pads : Array ProverAsm.Model.KeccakGkr.Layer.Row} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {st : MachineState}

/-- **A fold up to its dispatch.** -/
theorem TurnCut.foldHead (C : CoefCtx rt S a m0 Sl Si Sc Sb) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (H : TurnCut rt S a d i m0 lines P h x ch base tw ts padsW pads sp pf pv σ st.data)
    (hpc : st.pc = Host.addrOf (k + 6735)) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 7004) ∧ ∃ lines' σ' pw eb, FoldD rt S a i m0 lines' P h x ch tw padsW sp pf pv σ' pw eb st'.data) st :=
  bindR (H.weights C.eq C.eqStack C.eqFits hp he hpc) fun _ ⟨h1, _, _, _, A⟩ _ ↦ bindR (A.poly C.lib hp he H.core.bound_le h1) fun _ ⟨h2, _, _, B⟩ _ ↦
    bindR (B.point C.eq C.eqStack C.eqFits hp he H.range.2 C.short H.core H.range.1 h2) fun _ ⟨h3, ⟨_, _, _, F⟩, r1, r2, r3⟩ _ ↦
      (F.tasks hp he H.range.2 H.core r1 r2 r3 h3).mono fun _ ⟨h4, D⟩ ↦ .inl ⟨h4, _, _, _, _, D⟩

end

#guard_axioms TurnCut.foldHead

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
