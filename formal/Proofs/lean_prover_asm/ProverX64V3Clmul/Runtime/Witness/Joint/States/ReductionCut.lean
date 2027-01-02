import ProverX64V3Clmul.Runtime.Witness.Joint.States.ReductionBytes
import ProverX64V3Clmul.Runtime.Witness.Joint.States.ReductionValues
import ProverX64V3Clmul.Runtime.Witness.Joint.States.DispatchFacts
import ProverX64V3Clmul.Runtime.Witness.Joint.States.KeccakTwo.Call
import ProverX64V3Clmul.Shim.ProveJoin.Rows.Stages
import ProverX64V3Clmul.Shim.ProveJoin.Rows.ColumnWritten
import ProverAsm.Heavy

/-!
# `prove_execution` at its call of `Witness::prove`, with two threads

**`reduction_at_two`**: all clauses of `ReductionAt` (`Shim/ProveJoin/Rows/Reduction.lean`) hold together at one state, with a ready pool of two threads whose second worker is there. The process is that of `BodyState.lean` with the bytes
of `ReductionBytes.lean`, on the input of `SmallInput.lean`.

The input has no Keccak step. So the committed column is the one of the padding (`column_written` with no input), and the rebuilt witness is one block of padding.

**What it does not show**: that a run of the prover comes to this state. The state is built, and it still holds the blocks that the code frees before this call.
-/

namespace ProverAsm.Witness.ReductionCut

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverAsm.Runtime hiding Disp
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows
open ProverAsm.Model.Bus.Stages
open ProverAsm.Statement.Bus (TableInputData tableClaim)
open ProverAsm.Statement.Bus.X64 (PsPre)
open ProverAsm.Model.Transcript (ProverState)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Witness.BodyState ProverAsm.Witness.CommitTwo ProverAsm.Witness.SmallInput ProverAsm.Witness.EntryProve ProverAsm.Witness.BusCut
open ProverAsm.Witness.BusTwo hiding At
open ProverAsm.Witness.Commit (Ent w usizeAt_of)
open ProverAsm.Witness.LaterCall (σL)
open ProverAsm.Witness.Grown hiding At
open ProverAsm.Witness.WarmProve (ThreadFacts scW cellW)
open ProverX64V3Clmul.Shim.ProveJoin.Rows ProverX64V3Clmul.Shim.ProveJoin.Examples
open ProverAsm.Witness.StepState ProverAsm.Witness.TablesCut ProverAsm.Witness.RebuildCut
open ProverAsm.Witness.KeccakValues (Covers)
open ProverAsm.Witness.KeccakTwo (constsK tableB tables_const slots_const consts_place readLabels)
open ProverAsm.Witness.TwoState (Win win_low win_of0)
open ProverAsm.Statement.Whir (StackPoint StackClaimsAt pointOf)
open ProverX64V3Clmul.Shim.ProveJoin.BusTables hiding fw
open ProverX64V3Clmul.KeccakGkr.Prove (ConstAt ProveVt proveSym proveFrame foldsVt sumsVt vVt)
open ProverAsm.Model.KeccakGkr.Stage (stageWitness toGkrOutputClaim)
open XmssAsm.Witness (HoldsAt)

set_option maxRecDepth 100000

/-! ## What the callee reads -/

/-- The objects that the callee only reads: the witness, the output claim and their blocks, and the column. -/
def argK (W : Witness) : List (BitVec 64 × Nat) := [(fA 480, 88), (fA 1712, 96), (aX, 40), (aG, 2560000), (aI, 0x400), (aW, 38400), (aB, 98304), (colF W, 0x40000)]

/-- **The bytes that the callee only reads**: these objects, and the image's constants and vtables of `constsK`. -/
def RdK [Kraken.Labels] (W : Witness) (q : BitVec 64) : Prop := InRegions (argK W) q ∨ ∃ l ∈ constsK, Win l q ∧ ∃ r ∈ proveImageAll.fixed, InRange r.1 r.2 q

/-- The blocks of the cut. -/
abbrev sizesK : List Nat := (sizesT ++ sizesO) ++ sizesX
abbrev ownK : List (BitVec 64 × Nat) := (ownT ++ newO) ++ newX

theorem places_k : (∀ r ∈ [(aX, 40), (aG, 2560000), (aI, 0x400), (aW, 38400), (aB, 98304)], r ∈ newO ++ newX) ∧
    ∀ r ∈ [(fA 480, 88), (fA 1712, 96), (aX, 40), (aG, 2560000), (aI, 0x400), (aW, 38400), (aB, 98304)],
      (0x3FE490 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x3FEEE0 ∧ (r.1.toNat + r.2 ≤ 0x3FE850 ∨ 0x3FE970 ≤ r.1.toNat)) ∨ (0x11684ed0 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x1c000000) := by decide +kernel

theorem vts_read : ∀ l ∈ [foldsVt, sumsVt, vVt], (l, 48) ∈ proveImageAll.reads := by decide +kernel

/-- The registers of the call: the result's place, the witness, the transcript, the column at `c`, whose index is `i`, the output claim; RBP has the capacity of the output claim's first buffer. -/
def regsK (c i : BitVec 64) : Reg64s := { rsp := 0x3FE488, rdi := 0x3FEEE0, rsi := 0x3FE670, rdx := 0x3FE850, rcx := ⟨c⟩, r8 := 0x8000, r9 := 0x3FEB40, rbx := ⟨i⟩, rbp := 42, r15 := 0x3FE850 }

/-! ## The state -/

section
variable [Host] [End] {G C : Label → Nat} {σ : RtState} {d : DataMem} {W : Witness} {z : List E × E} {ps : ProverState} {sp : Sponge} {q : List K} {s : BusState} {xi : E} {chi : List E} {r : E} {o : ProverAsm.Model.Orch.OutputClaim}
  {sp4 : Sponge} {bytes : List UInt8} {ret : Nat} {f g : Nat → UInt64}

/-- The bytes. -/
abbrev restK (W : Witness) (z : List E × E) (ps : ProverState) (sp : Sponge) (q : List K) (s : BusState) (xi : E) (chi : List E) (r : E) (o : ProverAsm.Model.Orch.OutputClaim) (sp4 : Sponge) (bytes : List UInt8) (ret : Nat) (g : Nat → UInt64) : List Ent :=
  restU W z ps q (argsE W ps sp) s xi ret sp4 (ps.proof ++ bytes) (openP W z ps sp s xi chi r) o ++ witE g

/-- The rebuilt witness. -/
abbrev witK (f g : Nat → UInt64) : ProverAsm.Model.KeccakGkr.Witness.WitnessM := ⟨⟨9, 12⟩, [⟨0, 0, f⟩], 0, some ⟨0, 1, g⟩⟩

/-- **The state**, on the values `V`. -/
structure Now (G C : Label → Nat) (σ : RtState) (d : DataMem) (W : Witness) (z : List E × E) (ps : ProverState) (sp : Sponge) (q : List K) (s : BusState) (xi : E) (chi : List E) (r : E) (o : ProverAsm.Model.Orch.OutputClaim) (sp4 : Sponge)
    (bytes : List UInt8) (ret : Nat) (f g : Nat → UInt64) : Prop where
  vals : RVals W z ps sp q s xi chi r o sp4 bytes
  wit : stageWitness 0 (keccakColumn W) (fun _ ↦ 0) = witK f g
  proc : Proc G C σ d W sizesK ownK (restK W z ps sp q s xi chi r o sp4 bytes ret g)

/-- The memory. -/
abbrev dmK (d : DataMem) (W : Witness) (z : List E × E) (ps : ProverState) (sp : Sponge) (q : List K) (s : BusState) (xi : E) (chi : List E) (r : E) (o : ProverAsm.Model.Orch.OutputClaim) (sp4 : Sponge) (bytes : List UInt8) (ret : Nat) (g : Nat → UInt64) :
    DataMem := dmB d W (restK W z ps sp q s xi chi r o sp4 bytes ret g)

variable (P : Now G C σ d W z ps sp q s xi chi r o sp4 bytes ret f g)
include P

local notation "dK" => dmK d W z ps sp q s xi chi r o sp4 bytes ret g
local notation "mK" => mB (regsK (colF W) (idxF W)) (dmK d W z ps sp q s xi chi r o sp4 bytes ret g)

theorem Now.holdsU {e : Ent} (he : e ∈ fixE W z ps q ++ (liveF W ++ (callE ret sp4 (ps.proof ++ bytes) ++ inputE (argsE W ps sp) s xi))) : HoldsAt dK e.1 e.2.2 := P.proc.holds (List.mem_append_left _ (List.mem_append_left _ he))

theorem Now.inMem : InMem dK W z ps q := fun _ he ↦ P.proc.now.holds ((List.mem_append.1 he).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))))

theorem Now.inCall {e : Ent} (he : e ∈ callE ret sp4 (ps.proof ++ bytes)) : HoldsAt dK e.1 e.2.2 := P.holdsU (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ he)))

theorem Now.inNew : ∀ e ∈ newE (openP W z ps sp s xi chi r) o, HoldsAt dK e.1 e.2.2 := fun _ he ↦ P.proc.holds (List.mem_append_left _ (List.mem_append_right _ he))

theorem Now.inWit : ∀ e ∈ witE g, HoldsAt dK e.1 e.2.2 := fun _ he ↦ P.proc.holds (List.mem_append_right _ he)

omit [Host] [End] P in
theorem ownT_K {b : BitVec 64 × Nat} (h : b ∈ ownT) : b ∈ ownK := List.mem_append_left _ (List.mem_append_left _ h)

omit [Host] [End] P in
theorem aPf_K : (aPf, 0x100000) ∈ ownK := ownT_K ((ownT_iff _).2 (.inr (by decide +kernel)))

theorem Now.psPre : PsPre (held σ) (fA 960) (psT sp4 (ps.proof ++ bytes)) dK :=
  ps_in P.inMem (cap := 0x100000#64) (p := aPf) (fun _ he ↦ P.inCall (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))) (pad_at (P.inCall (e := (aPf, 0x100000, _)) (List.mem_cons_of_mem _ List.mem_cons_self))) P.vals.good.2 P.vals.good.1
    ⟨P.vals.len, by decide, by decide, by decide⟩ (P.proc.live.2 (.inl aPf_K)) (P.proc.mapped (by decide)) (P.proc.now.file.table _ ProverAsm.Witness.TwoState.rc_table).1

theorem Now.late : LateHeld sInput ProverAsm.Witness.States.holeLib sC (held σL) none 2 pE wE tbP cellW (C scratchDtpoffLabel) (scW C) [] [] (mxC (dxC G C W)) (lateV W z ps sp s xi chi) (held σ) 2 pE wE (scW C) ownK aQ q ⟨aEv, aTb, aNodes⟩ aZ sp4 bytes 8 mK where
  kept := P.proc.kept (by show (0x3FE488#64 : BitVec 64) = _; decide)
  transcript := by
    refine ⟨(psT sp4 (ps.proof ++ bytes)).heap, P.vals.good.1, ⟨0x100000#64, aPf⟩, by rw [xf_eq]; exact P.psPre.1, fun b hb ↦ ?_⟩
    obtain rfl := List.mem_singleton.1 (show b ∈ [(aPf, 0x100000)] from hb)
    exact aPf_K
  commitment := commitment_at P.inMem P.vals.base (P.proc.mapped (by decide +kernel)) rfl fun b hb ↦ ownT_K ((ownT_iff _).2 (.inl (List.mem_append_left _ (List.mem_append_right _ (cols_ok.2.2.2 b hb).1))))

omit [Host] [End] P in
/-- The witness's blocks are new, and the opening's are others. -/
theorem newX_off : (∀ c ∈ newX, 0x116df650 ≤ c.1.toNat) ∧ (∀ c ∈ newO, c ∉ newX) ∧ (∀ c ∈ takT, c ∉ newX) ∧ newX.Nodup := by decide +kernel

/-- **What the code drops from the return on**, the witness first. -/
theorem Now.drops : LateOwn ownK (takenLater ownK (psT sp4 (ps.proof ++ bytes)).heap ⟨aEv, aTb, aNodes⟩ aQ aZ (mxC (dxC G C W)) mK) (ProverX64V3Clmul.DropGlue.witnessFree (mK).dmem (xf (mxC (dxC G C W)) 480)) [(480, 40)] (mxC (dxC G C W)) 42#64
    (newX ++ dropB (openP W z ps sp s xi chi r).length) (ProverAsm.Contract.Bus.LayoutDrop.layoutBlocks L1 dK (fA 1896)) L1 mK := by
  have e : takenLater ownK (psT sp4 (ps.proof ++ bytes)).heap ⟨aEv, aTb, aNodes⟩ aQ aZ (mxC (dxC G C W)) mK = takT := by
    unfold takenLater
    rw [xf_eq, show (mK).dmem = dK from rfl, data_blocks P.inMem, List.filter_append, filterO]
    rfl
  have hw := P.inWit (fA 480, 88, witW.flatMap w) List.mem_cons_self
  have hx := P.inWit (aX, 40, extW.flatMap w) (List.mem_cons_of_mem _ List.mem_cons_self)
  have V : ∀ k (hk : k < 11), ProverAsm.Model.End.fieldOf dK (fA 480) k = witW[k]'hk := fun k hk ↦ ProverAsm.Contract.Bus.Callees.fieldOf_of_usizeAt (usizeAt_of (KeccakTwo.at_flat (f := w) (fun _ ↦ NativeRustc.length_wordBytes _) hw k hk) (by revert k; decide))
  have X : ProverAsm.Model.End.fieldOf dK aX 0 = 0 := ProverAsm.Contract.Bus.Callees.fieldOf_of_usizeAt (usizeAt_of (KeccakTwo.at_flat (f := w) (fun _ ↦ NativeRustc.length_wordBytes _) hx 0 (by decide)) (by decide))
  have v0 : ProverAsm.Model.End.fieldOf dK (fA 480) 0 = 1 := V 0 (by decide)
  have v2 : ProverAsm.Model.End.fieldOf dK (fA 480) 2 = 1 := V 2 (by decide)
  have p1 : ProverX64V3Clmul.DropGlue.ptrOf dK (fA 480) 1 = aX := by unfold ProverX64V3Clmul.DropGlue.ptrOf; rw [V 1 (by decide)]; decide
  have q0 : ProverAsm.Model.End.fieldOf dK (fA 480 + 24#64) 0 = 320000 := by
    unfold ProverAsm.Model.End.fieldOf
    rw [BitVec.add_assoc]
    exact V 3 (by decide)
  have q1 : ProverX64V3Clmul.DropGlue.ptrOf dK (fA 480 + 24#64) 1 = aG := by
    unfold ProverX64V3Clmul.DropGlue.ptrOf
    rw [show ProverAsm.Model.End.fieldOf dK (fA 480 + 24#64) 1 = aG.toNat by unfold ProverAsm.Model.End.fieldOf; rw [BitVec.add_assoc]; exact V 4 (by decide)]
    decide
  rw [e]
  refine drops_at P.vals.base P.inMem (fun _ he ↦ P.holdsU (List.mem_append_right _ (List.mem_append_left _ he))) P.inNew rfl open_few (open_ok P.vals) (fun c hc ↦ hc.elim (fun h ↦ ownT_K ((ownT_iff c).2 (.inl h))) fun h ↦ List.mem_append_left _ (List.mem_append_right _ h)) ?_ (fun r hr ↦ ?_)
    (fun c hc ↦ ⟨List.mem_append_right _ hc, fun h ↦ ?_, fun h ↦ newX_off.2.1 c h hc⟩) newX_off.2.2.2 ⟨takT_ok.1, fun c hc ↦ ⟨ownT_K (takT_own c hc), newX_off.2.2.1 c hc, takT_off P.inMem open_few c hc⟩⟩
  · rw [xf_eq]
    show [aX, aG] = ProverX64V3Clmul.DropGlue.witnessFree dK (fA 480)
    unfold ProverX64V3Clmul.DropGlue.witnessFree ProverX64V3Clmul.DropGlue.arrayFree ProverX64V3Clmul.DropGlue.optVecFree ProverX64V3Clmul.DropGlue.vecFree
    rw [v2, p1, v0, q0, q1]
    show _ = (if ProverAsm.Model.End.fieldOf dK (aX + BitVec.ofNat 64 (40 * 0)) 0 = 0 then _ else _) ++ [] ++ _ ++ _
    rw [show aX + BitVec.ofNat 64 (40 * 0) = aX from BitVec.add_zero _, X]
    rfl
  · obtain rfl := List.mem_singleton.1 hr
    refine ⟨by unfold ProverX64V3Clmul.DropGlue.VecOk; rw [v0, v2], fun _ ↦ ⟨(aX, 40), List.mem_cons_self, ?_⟩⟩
    rw [p1, v2]
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · have := newX_off.1 c hc
    have := ownD_le c h
    omega

/-- The opening's claims, as the cut names them. -/
theorem Now.slots : SlotsHeld ownK dK (fA 296) aS ((List.range (openP W z ps sp s xi chi r).length).map sP) W.layout.stackLog (openingClaims sInput (lateV W z ps sp s xi chi) r) := by
  obtain ⟨h1, h2, h3, h4⟩ := slots_in P.inNew open_few (open_ok P.vals) (own := ownK) fun _ h ↦ List.mem_append_left _ (List.mem_append_right _ h)
  have hl : (openP W z ps sp s xi chi r).length = (openingClaims sInput (lateV W z ps sp s xi chi) r).length := List.length_map _
  refine ⟨by rw [← hl]; exact h1, by rw [← hl]; exact h2, h3, fun i hi ↦ ?_⟩
  have := h4 i (by rw [hl]; exact hi)
  rwa [show (openP W z ps sp s xi chi r).getD i ⟨0, [], 0⟩ = pointOf W.layout.stackLog ((openingClaims sInput (lateV W z ps sp s xi chi) r).getD i default) by
    unfold openP
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl] at this

/-! ### The callee's entry -/

theorem Now.low : LowStack.At G C (sC - 2944) σ d sizesK (progE W ++ restK W z ps sp q s xi chi r o sp4 bytes ret g) (mgC dK) mK := ⟨P.proc.now, rfl, rfl, by decide⟩

/-- A held block, or a part of one. -/
theorem Now.outOwn {b x : BitVec 64 × Nat} (hb : b ∈ ownK) (h0 : 0 < x.2) (h1 : b.1.toNat ≤ x.1.toNat) (h2 : x.1.toNat + x.2 ≤ b.1.toNat + b.2) : LowStack.Out sizesK x :=
  ⟨⟨b, ⟨P.proc.parts.pos _ hb, .inr ((P.proc.parts.blocks _).2 hb)⟩, h1, h2⟩, h0, .inr (by have := P.proc.parts.at' _ hb; omega)⟩

omit [Host] [End] P in
/-- A part of the body's frame. -/
theorem outFrame {x : BitVec 64 × Nat} (h0 : 0 < x.2) (h1 : 0x3FE490 ≤ x.1.toNat) (h2 : x.1.toNat + x.2 ≤ 0x400000) : LowStack.Out sizesK x := ⟨⟨x, ⟨h0, .inl (by omega)⟩, Nat.le_refl _, Nat.le_refl _⟩, h0, .inr h1⟩

theorem Now.column : (keccakColumn W).size = 0x8000 ∧ KsAt dK (colF W) (keccakColumn W).toList ∧ 0x1010e2e0 ≤ (colF W).toNat ∧ (colF W).toNat + 0x40000 ≤ 0x101722e0 ∧ (colF W).toNat % 8 = 0 := by
  obtain ⟨c1, c2, c3, c4⟩ := col_f P.vals.base P.inMem
  exact ⟨c1, c2, by omega, by omega, by omega⟩

/-- Where the objects are. -/
theorem Now.argAt {x : BitVec 64 × Nat} (hx : x ∈ argK W) : LowStack.Out sizesK x ∧ ((0x3FE490 ≤ x.1.toNat ∧ x.1.toNat + x.2 ≤ 0x3FEEE0 ∧ (x.1.toNat + x.2 ≤ 0x3FE850 ∨ 0x3FE970 ≤ x.1.toNat)) ∨
    (0x1010e2e0 ≤ x.1.toNat ∧ x.1.toNat + x.2 ≤ 0x101722e0) ∨ (0x11684ed0 ≤ x.1.toNat ∧ x.1.toNat + x.2 ≤ 0x1c000000)) := by
  have hx : x ∈ [(fA 480, 88), (fA 1712, 96), (aX, 40), (aG, 2560000), (aI, 0x400), (aW, 38400), (aB, 98304)] ∨ x = (colF W, 0x40000) := by
    unfold argK at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    tauto
  rcases hx with hx | rfl
  · refine ⟨?_, (places_k.2 x hx).imp_right .inr⟩
    have h0 : 0 < x.2 := (show ∀ x ∈ [(fA 480, 88), (fA 1712, 96), (aX, 40), (aG, 2560000), (aI, 0x400), (aW, 38400), (aB, 98304)], 0 < x.2 by decide) x hx
    have hx' : x ∈ [(fA 480, 88), (fA 1712, 96)] ∨ x ∈ [(aX, 40), (aG, 2560000), (aI, 0x400), (aW, 38400), (aB, 98304)] := List.mem_append.1 (show x ∈ [(fA 480, 88), (fA 1712, 96)] ++ [(aX, 40), (aG, 2560000), (aI, 0x400), (aW, 38400), (aB, 98304)] from hx)
    rcases hx' with h | h
    · have := (show ∀ x ∈ [(fA 480, 88), (fA 1712, 96)], 0x3FE490 ≤ x.1.toNat ∧ x.1.toNat + x.2 ≤ 0x400000 by decide) x h
      exact outFrame h0 this.1 this.2
    · refine P.outOwn (b := x) ?_ h0 (Nat.le_refl _) (Nat.le_refl _)
      exact (List.mem_append.1 (places_k.1 x h)).elim (fun h ↦ List.mem_append_left _ (List.mem_append_right _ h)) (List.mem_append_right _)
  · obtain ⟨-, -, c1, c2, -⟩ := P.column
    have q1 : aQ.toNat = 0x1010e2e0 := by decide
    refine ⟨P.outOwn (b := (aQ, 409600)) (ownT_K ((ownT_iff _).2 (.inl (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))))) (show 0 < 0x40000 by decide) ?_ ?_, .inr (.inl ⟨c1, c2⟩)⟩
    · dsimp only; omega
    · dsimp only; omega

/-- **What holds of a byte that the callee only reads.** -/
theorem Now.rdOk {p : BitVec 64} (hp : RdK W p) : ((dK).get? p).isSome ∧ ¬ (held σ).own p ∧ ¬ scratchRet mK (sC - 2944) p ∧ ¬ InRange (fA 2640) 48 p ∧ ¬ InRange (fA 960) 288 p ∧ ¬ InRange aPf 0x100000 p ∧
    ¬ (LowStack.dispL C σ).Shared (scW C).lines dK p ∧ GotApart p 1 := by
  have L := P.low
  have n1 : (fA 2640).toNat = 0x3FEEE0 := by decide
  have n2 : (fA 960).toNat = 0x3FE850 := by decide
  have n3 : aPf.toNat = 0x11245be0 := by decide
  have off : ∀ {a : BitVec 64} {n : Nat}, a.toNat + n ≤ 2 ^ 64 → (p.toNat < a.toNat ∨ a.toNat + n ≤ p.toNat) → ¬ InRange a n p := fun h1 h2 hx ↦ by
    have := (NativeRustcX64.Sym.inRange_iff h1).1 hx
    omega
  rcases hp with ⟨x, hx, hp⟩ | ⟨l, hl, hw, x, hx, hp⟩
  · obtain ⟨o1, o2⟩ := P.argAt hx
    have k := L.ok (.inl o1) hp
    have hb := (NativeRustcX64.Sym.inRange_iff (L.outWrap o1)).1 hp
    exact ⟨k.mapped, k.own, fun hs ↦ L.stackAt hs (L.far (.inl o1) hp), off (by omega) (by omega), off (by omega) (by omega), off (by omega) (by omega), L.outShared o1 hp, k.got⟩
  · have k := L.base.fix_ok hx hp
    have hb := win_low P.proc.hF hw
    exact ⟨k.mapped, k.own, fun hs ↦ by have := L.stackAt hs; unfold LowStack.Far at this; omega, off (by omega) (by omega), off (by omega) (by omega), off (by omega) (by omega), L.winShared (consts_place l hl).2.2 hx hp hw, k.got⟩

omit [End] P in
/-- An object is read only. -/
theorem cov {x : BitVec 64 × Nat} (hx : x ∈ argK W) (h : x.1.toNat + x.2 ≤ 2 ^ 63) {n : Nat} (hn : n ≤ x.2) : Covers (RdK W) x.1 n := ⟨by omega, fun _ hp ↦ .inl ⟨x, hx, Nat.lt_of_lt_of_le hp hn⟩⟩

/-- A constant of the image. -/
theorem Now.const {l : Label} (hl : l ∈ constsK) {n v : Nat} (h : tableB l n v = true) (hn : n ≤ 0x4000) : ConstAt (RdK W) dK l n v := by
  have hF := P.proc.hF
  obtain ⟨p1, -, -⟩ := KeccakTwo.label_place hF hl hn
  unfold tableB at h
  obtain ⟨t, hf⟩ : ∃ t, (proveImageAll.tables.find? fun t ↦ t.1 == l) = some t := Option.isSome_iff_exists.mp (by
    cases hf : proveImageAll.tables.find? fun t ↦ t.1 == l
    · rw [hf] at h
      exact absurd h Bool.false_ne_true
    · rfl)
  rw [hf, Option.any_some] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain rfl : t.1 = l := by simpa using List.find?_some hf
  have ht := List.mem_of_find?_eq_some hf
  have hb : HoldsAt dK (addrOf t.1) t.2 := (P.proc.now.file.table t ht).1
  refine ⟨⟨ProverAsm.Witness.Commit.mapped_of hb n h.1, (ProverAsm.Witness.Commit.wordOf_base hb n h.1).trans h.2⟩, p1, fun i hi ↦ .inr ⟨t.1, hl, ?_, _, table_fixed ht, ?_⟩⟩
  · exact win_of0 hF (consts_place _ hl).1 hn (ProverAsm.Runtime.inRange_add hi)
  · exact Nat.lt_of_lt_of_le (ProverAsm.Runtime.inRange_add (a := addrOf t.1) hi) h.1

/-- A vtable of the image. -/
theorem Now.vtab {l tramp : Label} (hl : l ∈ [foldsVt, sumsVt, vVt]) (h : (l, 40, tramp) ∈ proveImageAll.slots) : ProveVt (RdK W) dK l tramp := by
  have hF := P.proc.hF
  have hk : l ∈ constsK := List.mem_append_right _ hl
  have hr := read_fixed (I := proveImageAll) (l := (l, 48)) (vts_read l hl)
  refine ⟨P.proc.now.vtables (vs := [(l, tramp)]) (fun v hv ↦ by obtain rfl := List.mem_singleton.1 hv; exact ⟨h, hr⟩) (l, tramp) (List.mem_singleton_self _), (KeccakTwo.label_place hF hk (n := 48) (by decide)).1, fun i hi ↦ .inr ⟨l, hk, ?_, _, hr, ProverAsm.Runtime.inRange_add hi⟩⟩
  exact win_of0 hF (consts_place _ hk).1 (n := 48) (by decide) (ProverAsm.Runtime.inRange_add hi)

/-- **The call.** -/
def callK [Kraken.Labels] (C : Label → Nat) (σ : RtState) (W : Witness) (o : ProverAsm.Model.Orch.OutputClaim) (sp4 : Sponge) (pf : List UInt8) (f g : Nat → UInt64) (m : MachineData) : ProverX64V3Clmul.KeccakGkr.Prove.Call where
  rt := ProverAsm.Witness.States.holeLib
  S := sC - 4944
  σ := held σ
  X := LowStack.dispL C σ
  Sc := 160
  lines := (scW C).lines
  Rd := RdK W
  w := witK f g
  committed := keccakColumn W
  output := toGkrOutputClaim o
  sp := sp4
  pf := pf
  os := []
  h := (psT sp4 pf).heap
  m0 := m

/-- **The callee's landed precondition.** -/
theorem Now.entry : ProverX64V3Clmul.KeccakGkr.Prove.Entry (callK C σ W o sp4 (ps.proof ++ bytes) f g mK) := by
  have L := P.low
  have hF := P.proc.hF
  have hrt : RtPre ProverAsm.Witness.States.holeLib (sC - 2944) (held σ) mK := L.rt
  obtain ⟨c1, c2, c3, c4, c5⟩ := P.column
  obtain ⟨o1, o2, o3⟩ := out_ok P.vals
  obtain ⟨w1, w2, w3, w4⟩ := output_ptr P.inNew ⟨o1, o2, o3⟩
  have t := tables_const
  have hlog : 64 * 2 ^ LeanVM.log2Ceil (25 * (24 / 12)) = 64 * (50 + 14) := ProverX64V3Clmul.KeccakGkr.Prove.log2Ceil_slots_keccakDepth
  have O1 : LowStack.Out sizesK (fA 2640, 48) := outFrame (by decide) (by decide) (by decide)
  have O2 : LowStack.Out sizesK (fA 960, 288) := outFrame (by decide) (by decide) (by decide)
  have O3 : LowStack.Out sizesK (aPf, 0x100000) := P.outOwn aPf_K (by decide) (Nat.le_refl _) (Nat.le_refl _)
  have rcF : Fix (TranscriptTier.rcAddr, TranscriptTier.rcSize) := ⟨show 0 < TranscriptTier.rcSize by decide, table_fixed ProverAsm.Witness.TwoState.rc_table⟩
  have rcS : ∀ q, InRange TranscriptTier.rcAddr TranscriptTier.rcSize q → ¬ (LowStack.dispL C σ).Shared (scW C).lines dK q := fun q hq ↦
    L.winShared KeccakTwo.rc_apart.2 rcF.2 hq (win_of0 hF (ProverAsm.Witness.TwoState.table_label ProverAsm.Witness.TwoState.rc_table) (by decide) hq)
  have hb : (psT sp4 (ps.proof ++ bytes)).heap.blocks = [(aPf, 0x100000)] := rfl
  have hcol : SliceAt 8 8 (KAt (RdK W)) dK (colF W).toNat (keccakColumn W).toList :=
    ks_rd c2 (cov (x := (colF W, 0x40000)) (by unfold argK; simp) (by dsimp only; omega) (by rw [Array.length_toList, c1])) (fun h ↦ by rw [h] at c3; exact absurd c3 (by decide)) c5
  have gotAp : ∀ {x : BitVec 64 × Nat}, LowStack.Out sizesK x → GotApart x.1 x.2 := fun o ↦ (L.reg (.inl o)).2.2
  refine {
    rt := hrt
    big := by show 8 ≤ sC - 4944; decide
    df := rfl
    rsp16 := by show (0x3FE488#64).toNat % 16 = 8; decide
    got := (ProverAsm.Bus.X64.gotAt_of_regions hrt (rs := []) ⟨fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩ KeccakTwo.got_sub).1
    shape := KeccakTwo.validV
    inst := inst_len P.vals
    bws := by show o.blockWeights.size = 64 * 2 ^ LeanVM.log2Ceil (25 * (24 / 12)); rw [hlog, o3]
    block := by show (keccakColumn W).size = 2 ^ (9 + LeanVM.log2Ceil (25 * (24 / 12))); rw [c1]; decide +kernel
    ps := P.psPre.1
    witness := witness_rd P.inWit (cov (x := (fA 480, 88)) (by unfold argK; simp) (by decide) (Nat.le_refl _)) (cov (x := (aX, 40)) (by unfold argK; simp) (by decide) (Nat.le_refl _)) (cov (x := (aG, 2560000)) (by unfold argK; simp) (by decide) (Nat.le_refl _))
    committed := ⟨by show (0x8000#64).toNat = (keccakColumn W).size; rw [c1]; decide, hcol⟩
    output := ⟨vecE_rd w1 (cov (x := (fA 1712, 96)) (by unfold argK; simp) (by decide) (by decide)) (cov (x := (aI, 0x400)) (by unfold argK; simp) (by decide) (by show 24 * o.inst.length ≤ 0x400; omega)), ?_, ?_, ?_⟩
    objs := ?_
    outMap := P.proc.mapped (a := fA 2640) (by decide)
    psMap := P.proc.mapped (a := fA 960) (by decide)
    gotApart := ⟨gotAp O1, gotAp O2⟩
    rc := P.psPre.2.2
    apart := ?_
    outOwn := fun q h ho ↦ by
      rcases h with h | h | h
      · exact (L.ok (.inl O1) h).own ho
      · exact (L.ok (.inr (.inr rcF)) h).own ho
      · exact (L.ok (.inl O2) h).own ho
    rd := fun q h ↦ by
      obtain ⟨-, k1, k2, k3, k4, k5, -⟩ := P.rdOk h
      refine ⟨k1, k2, k3, k4, fun ⟨b, hx, hq⟩ ↦ ?_⟩
      obtain rfl := List.mem_singleton.1 (show b ∈ [(aPf, 0x100000)] from hx)
      exact k5 hq
    rdMap := fun q h ↦ (P.rdOk h).1
    pool := fun h ↦ ⟨_, _, (L.dispAt.pool h).pool⟩
    disp := L.dispAt
    stackX := fun q h ↦ L.stackShared h
    there := fun _ ↦ L.there
    objX := fun q h ↦ by
      rcases h with h | h | h | ⟨b, hx, h⟩
      · exact L.outShared O1 h
      · exact rcS q h
      · exact L.outShared O2 h
      · obtain rfl := List.mem_singleton.1 (show b ∈ [(aPf, 0x100000)] from hx)
        exact L.outShared O3 h
    rdX := fun q h ↦ (P.rdOk h).2.2.2.2.2.2
    one := P.const (by decide +kernel) t.1 (by decide)
    s32 := by
      have hl : ProverX64V3Clmul.Mle.FillDbl.spill32 ∈ constsK := by decide +kernel
      obtain ⟨h1, h2, h3⟩ := P.const hl t.2.1 (by decide)
      refine ⟨⟨h1, h2, fun i hi ↦ ?_⟩, (KeccakTwo.label_place hF hl (n := 32) (by decide)).2.1⟩
      obtain ⟨-, k1, k2, k3, k4, k5, k6, k7⟩ := P.rdOk (h3 i hi)
      refine ⟨k1, k2, k3, k4, fun ⟨b, hx, hq⟩ ↦ ?_, fun hw ↦ k6 (.inl hw), k7⟩
      obtain rfl := List.mem_singleton.1 (show b ∈ [(aPf, 0x100000)] from hx)
      exact k5 hq
    s16 := ⟨P.const (by decide +kernel) t.2.2.1 (by decide), by have := (KeccakTwo.label_place hF (l := ProverX64V3Clmul.Mle.FillDbl.spill16) (n := 16) (by decide +kernel) (by decide)).2.1; omega⟩
    table := ⟨P.const (by decide +kernel) t.2.2.2.1 (by decide), by have := (KeccakTwo.label_place hF (l := ProverX64V3Clmul.KeccakGkr.SlotWeights.tableLabel) (n := 16) (by decide +kernel) (by decide)).2.1; omega⟩
    eqStack := by
      show ProverX64V3Clmul.KeccakGkr.SlotWeights.frameBytes + ProverX64V3Clmul.Mle.EqTab.frameSize + ProverX64V3Clmul.Mle.FillTab.stackFor 9 160 ≤ sC - 4944
      decide
    hSc := Nat.le_refl _
    nLog59 := by show 9 < 59; decide
    t220 := ⟨P.const (by decide +kernel) t.2.2.2.2.1 (by decide), by have := (KeccakTwo.label_place hF (l := ProverX64V3Clmul.KeccakGkr.Prove.redLabel) (n := 16) (by decide +kernel) (by decide)).2.1; omega⟩
    perm := P.const (by decide +kernel) t.2.2.2.2.2.1 (by decide)
    masks := fun N hN ↦ P.const (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hN))) (t.2.2.2.2.2.2 N hN) (by decide)
    vt := P.vtab (by decide) slots_const.1
    vtS := P.vtab (by decide) slots_const.2.1
    vtV := P.vtab (by decide) slots_const.2.2 }
  · exact vecE_rd w2 ((cov (x := (fA 1712, 96)) (by unfold argK; simp) (by decide) (Nat.le_refl _)).part (o := 24) (by decide)) (cov (x := (aW, 38400)) (by unfold argK; simp) (by decide) (by show 24 * o.weights.length ≤ 38400; omega))
  · exact vecE_rd w3 ((cov (x := (fA 1712, 96)) (by unfold argK; simp) (by decide) (Nat.le_refl _)).part (o := 48) (by decide)) (cov (x := (aB, 98304)) (by unfold argK; simp) (by decide) (by show 24 * o.blockWeights.toList.length ≤ 98304; rw [Array.length_toList]; omega))
  · exact f192_rd w4 fun i hi ↦ (cov (W := W) (x := (fA 1712, 96)) (by unfold argK; simp) (by decide) (Nat.le_refl _)).sub (o := 72) (k := 24) (by decide) _ (ProverAsm.Runtime.inRange_add hi)
  · intro x hx
    have hm : x ∈ argK W ∧ x.1.toNat + x.2 ≤ 2 ^ 63 := by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨List.mem_cons_self, show (fA 480).toNat + 88 ≤ 2 ^ 63 by decide⟩
      · obtain rfl := List.mem_singleton.1 hx
        exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, show (fA 1712).toNat + 96 ≤ 2 ^ 63 by decide⟩
    refine ⟨L.outWrap (P.argAt hm.1).1, fun i hi ↦ ?_⟩
    have hr : RdK W (x.1 + BitVec.ofNat 64 i) := .inl ⟨x, hm.1, ProverAsm.Runtime.inRange_add hi⟩
    exact ⟨hr, (P.rdOk hr).1⟩
  · obtain ⟨a1, a2⟩ := L.off (.inl O1)
    obtain ⟨b1, b2⟩ := L.off (.inl O2)
    obtain ⟨e1, e2⟩ := L.off (.inl O3)
    obtain ⟨g1, g2⟩ := L.off (.inr (.inr rcF))
    have x1 := L.outApart O1 (.inr rcF)
    have x2 := L.outApart O2 (.inr rcF)
    have x3 := L.outApart O3 (.inr rcF)
    have x4 : Apart (fA 2640) 48 (fA 960) 288 := by unfold Apart; decide
    have x5 : Apart (fA 2640) 48 aPf 0x100000 := by unfold Apart; decide
    have x6 : Apart (fA 960) 288 aPf 0x100000 := by unfold Apart; decide
    have sym : ∀ {a b : BitVec 64} {n k : Nat}, Apart a n b k → Apart b k a n := fun h ↦ h.symm
    have st : NoWrap (rspOf mK - BitVec.ofNat 64 (sC - 2944)) (sC - 2944 + 8) := by
      show NoWrap (0x3FE488#64 - BitVec.ofNat 64 (sC - 2944)) (sC - 2944 + 8)
      unfold NoWrap
      decide
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · have hx : x ∈ [(rspOf mK - BitVec.ofNat 64 (sC - 2944), sC - 2944 + 8), (fA 2640, 48), (TranscriptTier.rcAddr, TranscriptTier.rcSize), (fA 960, 288), (aPf, 0x100000)] := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact st
      · exact a1
      · exact g1
      · exact b1
      · exact e1
    · show List.Pairwise _ [(rspOf mK - BitVec.ofNat 64 (sC - 2944), sC - 2944 + 8), (fA 2640, 48), (TranscriptTier.rcAddr, TranscriptTier.rcSize), (fA 960, 288), (aPf, 0x100000)]
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
      exact ⟨⟨sym a2, sym g2, sym b2, sym e2⟩, ⟨x1, x4, x5⟩, ⟨sym x2, sym x3⟩, x6⟩

/-- **The whole entry of the Keccak reduction.** -/
theorem Now.call : KeccakCall ProverAsm.Witness.States.holeLib (sC - 2944) tbP cellW (C scratchDtpoffLabel) (keccakSteps W) (keccakColumn W) (callK C σ W o sp4 (ps.proof ++ bytes) f g mK) := by
  have L := P.low
  have hF := P.proc.hF
  have hk := steps_zero P.vals.base.honest
  have hl := (loaded hF).loader
  exact {
    pre := P.entry
    sizes := ⟨rfl, rfl⟩
    witness := ⟨by rw [hk]; exact P.wit.symm, rfl⟩
    column := column_written (x := sInput) P.vals.base.honest.witness
    weights := (out_ok P.vals).2.1
    image := by
      refine ⟨P.proc.now.file, fun p ⟨x, hx, hp⟩ ↦ ?_⟩
      have k := L.base.fix_ok hx hp
      have h0 := ProverAsm.Witness.WriterStart.image_where hF (List.mem_append_left _ hx) hp
      have n1 : (fA 2640).toNat = 0x3FEEE0 := by decide
      have n2 : (fA 960).toNat = 0x3FE850 := by decide
      have n3 : aPf.toNat = 0x11245be0 := by decide
      have off : ∀ {a : BitVec 64} {n : Nat}, a.toNat + n ≤ 2 ^ 64 → (p.toNat < a.toNat ∨ a.toNat + n ≤ p.toNat) → ¬ InRange a n p := fun h1 h2 hx ↦ by
        have := (NativeRustcX64.Sym.inRange_iff h1).1 hx
        omega
      refine ⟨k.mapped, k.own, fun hs ↦ by have := L.stackAt hs; unfold LowStack.Far at this; omega, fun ⟨b, hb, hq⟩ ↦ ?_, off (a := fA 960) (n := 288) (by omega) (by omega), fun ⟨b, hb, hq⟩ ↦ ?_, L.fixWrite hx hp⟩
      · obtain rfl := List.mem_singleton.1 hb
        exact off (a := fA 2640) (n := 48) (by omega) (by omega) hq
      · obtain rfl := List.mem_singleton.1 (show b ∈ [(aPf, 0x100000)] from hb)
        exact off (a := aPf) (n := 0x100000) (by omega) (by omega) hq
    ready := P.proc.now.ready
    inTask := by
      rw [WarmProve.tb_eq]
      exact ⟨ProverX64V3Clmul.Mle.FillTab.mleDisp_it .., P.proc.now.inTask⟩
    thread := ⟨WarmProve.tb_eq.symm, rfl, rfl⟩
    hole := P.proc.now.hole
    dtpoff := hl.scratch
    atexit := hl.cxa
    ground := P.vals.good.1
    few := by show FewThreads 2; unfold FewThreads; decide
    proof := Nat.lt_of_le_of_lt P.vals.len (by decide) }

end

section
variable [Host] [End] {G C : Label → Nat} {σ : RtState} {d : DataMem} {W : Witness} {z : List E × E} {ps : ProverState} {sp : Sponge} {q : List K} {s : BusState} {xi : E} {chi : List E} {r : E} {o : ProverAsm.Model.Orch.OutputClaim}
  {sp4 : Sponge} {bytes : List UInt8} {f g : Nat → UInt64}

/-- The return address, as a word. -/
abbrev retW (cd : Nat) : Nat := (Host.addrOf (cd + (keccakProveCall + 1))).toBitVec.toNat

/-- **All clauses of `ReductionAt` hold at the state.** -/
theorem Now.reductionAt (cd : Nat) (P : Now G C σ d W z ps sp q s xi chi r o sp4 bytes (retW cd) f g) :
    ReductionAt cd sInput ProverAsm.Witness.States.holeLib sC (held σL) none 2 pE wE tbP cellW (C scratchDtpoffLabel) (scW C) [] [] (mxC (dxC G C W)) (lateV W z ps sp s xi chi) r o (held σ) 2 pE wE (scW C) ownK aQ q ⟨aEv, aTb, aNodes⟩ aZ sp4 bytes aS
      ((List.range (openP W z ps sp s xi chi r).length).map sP) (callK C σ W o sp4 (ps.proof ++ bytes) f g (mB (regsK (colF W) (idxF W)) (dmK d W z ps sp q s xi chi r o sp4 bytes (retW cd) g)))
      ⟨mB (regsK (colF W) (idxF W)) (dmK d W z ps sp q s xi chi r o sp4 bytes (retW cd) g), Kraken.label! proveSym⟩ := by
  refine ⟨rfl, ?_, P.vals.run, P.late, by rw [xf_eq]; exact P.slots, P.call, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl, fun b hb ↦ ?_⟩, by rw [xf_eq]; rfl, by rw [xf_eq]; rfl, by rw [xf_eq]; rfl, by rw [xf_eq]; rfl, idx_nat P.vals.base P.inMem, by rw [xf_eq]; rfl, _, _, _, P.drops⟩
  · have h1 := usizeAt_of (P.inCall (e := (0x3FE488#64, 8, w (retW cd))) List.mem_cons_self) (BitVec.isLt _)
    exact ProverAsm.Runtime.LibcWitness.retOf_word (m := mB (regsK (colF W) (idxF W)) (dmK d W z ps sp q s xi chi r o sp4 bytes (retW cd) g)) (ProverAsm.Bus.X64.wordAt_of_usizeAt h1)
  · obtain rfl := List.mem_singleton.1 (show b ∈ [(aPf, 0x100000)] from hb)
    exact aPf_K

end

/-! ## On the host -/

open ProverAsm.Witness.ColdLib ProverAsm.Witness.CallHost ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place.All

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **There is such a state**, for each return address. -/
theorem now_exists [End] (ret : Nat) : ∃ σ d W z ps sp q s xi chi r o sp4 bytes f g, Now slotOf (startOf cellsAt) σ d W z ps sp q s xi chi r o sp4 bytes ret f g := by
  obtain ⟨W, z, ps, sp, q, s, xi, chi, r, o, sp4, bytes, V⟩ := rvals_exist
  obtain ⟨f, g, hw⟩ := witness_none (keccakColumn W) fun _ ↦ 0
  have T := partsK (g := g) (partsO (a := argsE W ps sp) (xi := xi) (ret := ret) V.base rfl V.point V.good V.len open_few (open_ok V) (out_ok V))
  obtain ⟨σ, d, h⟩ := heap_exists hostFacts2 T.args
  exact ⟨σ, d, W, z, ps, sp, q, s, xi, chi, r, o, sp4, bytes, f, g, V, hw, hostFacts2, ProverAsm.Witness.ColdFill.threads2, T, h⟩

/-- **`ReductionAt` can hold**: with the library `holeLib`, whose contracts hold, on a host with the prover's code, and with a ready pool of two threads whose second worker is there. -/
theorem reduction_at_two : ∃ cd S σ pool wp tb cell off sc mx v r o σ' pool' wp' sc' own q stack bufs zb sp bytes b ptrs c st, Placed execCode cd ∧
    ReductionAt cd sInput ProverAsm.Witness.States.holeLib S σ none 2 pool wp tb cell off sc [] [] mx v r o σ' 2 pool' wp' sc' own q stack bufs zb sp bytes b ptrs c st ∧ PoolReady σ' 2 pool' wp' cell sc' st.data.dmem ∧ σ'.tls 1 ≠ 0 := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨cd, hc⟩ : ∃ cd, Placed execCode cd := execution2
  obtain ⟨σ, d, W, z, ps, sp, q, s, xi, chi, r, o, sp4, bytes, f, g, P⟩ := now_exists (retW cd)
  exact ⟨cd, _, _, _, _, _, _, _, _, _, _, r, o, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc, P.reductionAt cd, P.proc.now.ready, P.proc.now.second⟩

#guard_axioms reduction_at_two

end ProverAsm.Witness.ReductionCut
