module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Rounds
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.FirstRun
public import ProverAsm.Whir.Open.Target.Span
import ProverAsm.Heavy

/-!
# What the entry of `prove_layer` gives the rounds over the table (x86-64)

- `spanSpec`: the span's drop, from its code;
- `RoundCtx.of`: the premises of the rounds, from `LayerEntry`, the library's contracts and the placed code;
- `LayerEntry.witM`: the witness in memory; `LayerEntry.dispatch`: the first table's dispatch from the entry's facts;
- `TabledCut.model`: the state before round `4` in the model, from the dispatch's end.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Model.KeccakGkr.Stage (LayerState packLog)
open ProverAsm.Model.KeccakGkr.Callees
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd (addFrame)
open ProverX64V3Clmul.KeccakGkr.Layer.FoldPass (foldFrame)
open ProverX64V3Clmul.KeccakGkr.Layer.TablePass (tableFrame)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover.KeccakGkr
open Row (lf LayerArgs LayerRefused LayerEntry layerStack)

public section

variable [Host] {rt : Runtime} {S S0 Sl Si Sc Sb S' Sj : Nat} {tb cell : BitVec 64} {off : Nat} {a : LayerArgs} {d : Nat} {m0 : MachineData}

/-- **The drop of a span of no subscriber**, from its code. -/
theorem spanSpec {ks : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.EnteredSpanDrop.code ks) : SpanSpec := ProverAsm.Whir.Open.Target.span_spec hp

/-- **The premises of the rounds**, from the entry, the callees' contracts and the placed code. -/
theorem RoundCtx.of {k k1 k2 k3 kF kA ks : Nat} (h : LayerEntry rt S tb cell off a d m0) (hS : layerStack S0 ≤ S) (C : CoefCtx rt S a m0 Sl Si Sc Sb) (hp : NativeRustcX64.Placed ProverProveLayer.code k)
    (h1 : NativeRustcX64.Placed ProverPartClosure1.code k1) (h2 : NativeRustcX64.Placed SkipClmulSkipBlockClosure1.code k2) (h3 : NativeRustcX64.Placed ProverSumsClosure1.code k3) (h4 : NativeRustcX64.Placed ProverSumsClosure12.code kF)
    (hA : NativeRustcX64.Placed ProverX64V3Clmul.KeccakGkr.RoundAdd.code kA) (hs : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.EnteredSpanDrop.code ks) (F : PassFile (a.call rt S m0)) (L : SiteLib (a.call rt S m0) Sj)
    (hroom : foldFrame + addFrame + S' ≤ Sj) (hb : rt.budget ≤ S') (hT : 640 * a.X.T < 2 ^ 63) : RoundCtx rt S a m0 k Sl Si Sc Sb S' Sj where
  coef := C
  placed := hp
  entry := h.entry hS
  part := ⟨k1, h1⟩
  skip := ⟨k2, h2⟩
  first := ⟨k3, h3⟩
  fold := ⟨kF, h4⟩
  addCode := ⟨kA, hA⟩
  file := F
  site := L
  room := hroom
  budget := hb
  align := h.scratch.2.2
  sizes := ⟨h.scratch.1, h.scratch.2.1⟩
  threads := hT
  span := spanSpec hs

/-- **The witness in memory at the entry**, with the blocks that the jobs ask for. -/
theorem LayerEntry.witM (h : LayerEntry rt S tb cell off a d m0) : ∃ V, WitM (a.call rt S m0) (packLog a.steps) V := by
  obtain ⟨-, V, h1, h2, h3⟩ := h.blocks
  have hn : a.witness.shape.nBlocks = 2 ^ (packLog a.steps - 5) := view_nBlocks h.nums
  rw [hn] at h3
  exact ⟨V, h1, h2, h3⟩

/-- **The first table's dispatch**, from the entry's facts. -/
theorem LayerEntry.dispatch {k k1 k2 k3 kF kA : Nat} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {x : LayerState} {padsW : Array WRow} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {cw eb sl : BitVec 64} {st s0 : MachineState}
    (h : LayerEntry rt S tb cell off a d m0) (hS : layerStack S0 ≤ S) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (h1 : NativeRustcX64.Placed ProverPartClosure1.code k1) (h2 : NativeRustcX64.Placed SkipClmulSkipBlockClosure1.code k2)
    (h3 : NativeRustcX64.Placed ProverSumsClosure1.code k3) (h4 : NativeRustcX64.Placed ProverSumsClosure12.code kF) (hA : NativeRustcX64.Placed ProverX64V3Clmul.KeccakGkr.RoundAdd.code kA) (F : PassFile (a.call rt S m0))
    (L : SiteLib (a.call rt S m0) Sj) (hroom : tableFrame + addFrame + S' ≤ Sj) (hb : rt.budget ≤ S') (H : FirstCut rt S a d m0 lines P x padsW sp pf pv σ cw eb sl st.data) (hpc : st.pc = Host.addrOf (k + 5188)) :
    Eventually (step1 Host.exe) (fun s ↦ LayerRefused k s0 s ∨ s.pc = Host.addrOf (k + 5327) ∧ ∃ lines' σ' v bf, TabledCut rt S a d m0 lines' P x padsW sp pf pv σ' cw eb sl v bf s.data) st := by
  obtain ⟨V, W⟩ := LayerEntry.witM h
  exact H.dispatch hp h1 h2 h3 h4 hA (h.entry hS) F h.nums W L hroom hb h.scratch.2.2 hpc

/-- **The state before round `4` in the model**, whose table is the one that the dispatch wrote. -/
theorem TabledCut.model {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {x : LayerState} {padsW : Array WRow} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {cw eb sl : BitVec 64} {v : Nat → Option SumsW} {bf : Nat → BitVec 64}
    {m : MachineData} (h : LayerEntry rt S tb cell off a d m0) (H : TabledCut rt S a d m0 lines P x padsW sp pf pv σ cw eb sl v bf m) :
    (firstTW a d x padsW).src = firstRows a d x ∧ ∃ ts pads, RdModel a d 4 x x.st (firstTW a d x padsW) ts padsW pads sp pf := by
  obtain ⟨padsIn, hw, rfl⟩ := H.padsOf
  obtain ⟨ts, pads, hc⟩ := first_core h.blocksHold h.nums.low h.point hw H.drive
  exact ⟨firstPass_rows .., ts, pads, hc, H.drive⟩

end

#guard_axioms spanSpec
#guard_axioms RoundCtx.of
#guard_axioms LayerEntry.dispatch
#guard_axioms TabledCut.model

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
