import ProverX64V3Clmul.Runtime.Witness.Joint.States.DropsTwo
import ProverX64V3Clmul.Shim.ProveJoin.Rows.Stages
import ProverAsm.Heavy

/-!
# `prove_execution` at its call of `Witness::from_committed`, with two threads

**`rebuild_at_two`**: all clauses of `RebuildAt` (`Shim/ProveJoin/Rows/ToOpening.lean`) hold together at one state, with a ready pool of two threads whose second worker is there. The process is that of `BodyState.lean` with the bytes of
`RebuildBytes.lean`, on the input of `SmallInput.lean`, whose Keccak table has no step: the committed column has the padding only, and `from_committed` is called with `0` instances.

The values are those of the specification's run from the commitment's transcript (`RVals`).

**What it does not show**: that a run of the prover comes to this state. The state is built, and it still holds the blocks that the code frees before this call.
-/

namespace ProverAsm.Witness.RebuildCut

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows
open ProverAsm.Model.Bus.Balance (BusForm)
open ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Model.Transcript (ProverState)
open ProverAsm.Model.OrchA.BusFollows (widthOf)
open ProverAsm.Contract.Bus.Callees (fieldOf_of_usizeAt)
open ProverAsm.Model.End (fieldOf)
open ProverX64V3Clmul.DropGlue (vecFree ptrOf arrayFree)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Witness.BodyState ProverAsm.Witness.CommitTwo ProverAsm.Witness.SmallInput ProverAsm.Witness.EntryProve ProverAsm.Witness.BusCut
open ProverAsm.Witness.BusTwo hiding At
open ProverAsm.Witness.BusEntry (hdr HdrOk length_hdr length_w vecAt_of holdsAt_append es)
open ProverAsm.Witness.Commit (Ent w LayOk usizeAt_of noWrap_of)
open ProverAsm.Witness.LaterCall (σL)
open ProverAsm.Witness.Grown hiding At
open ProverAsm.Witness.WarmProve (ThreadFacts scW cellW)
open ProverX64V3Clmul.Shim.ProveJoin.Rows ProverX64V3Clmul.Shim.ProveJoin.Examples
open ProverAsm.Witness.StepState ProverAsm.Witness.TablesCut
open ProverX64V3Clmul.Runtime.Witness.Joint (blocksAt nexts)
open ProverAsm.Statement.Whir (StackPoint StackClaimsAt pointOf)
open ProverX64V3Clmul.Shim.ProveJoin.BusTables hiding fw
open XmssAsm.Witness (HoldsAt)

set_option maxRecDepth 100000

open ProverAsm.Contract.KeccakGkr
open ProverAsm.Model.KeccakGkr.Stage (toGkrShape)

/-! ## What the callee reads -/

theorem fc_tables : ∀ t ∈ fromCommittedTables, t ∈ proveImageAll.tables ∧ 0 < t.2.length := by decide +kernel
theorem fc_slots : ∀ v ∈ fromCommittedVtables, (v.1, vtableCall, v.2) ∈ proveImageAll.slots ∧ (v.1, vtableCall + 8) ∈ proveImageAll.reads := by decide +kernel
theorem fc_aligns : ∀ a ∈ fcAligns, a ∈ proveImageAll.aligns := by decide +kernel

/-- The read-only data of the call. -/
abbrev roF [Kraken.Labels] : List (BitVec 64 × Nat) := tableRegions fromCommittedTables ++ vtableRegions (dispatchVtables fromCommittedVtables) ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel]

theorem fix_f [Kraken.Labels] : ∀ r ∈ roF, Fix r := fun r hr ↦ by
  rcases List.mem_append.1 hr with hr | hr
  · rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
      exact ⟨(fc_tables t ht).2, table_fixed (fc_tables t ht).1⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp
      exact ⟨Nat.succ_pos _, read_fixed (l := (v.1, vtableCall + 8)) (fc_slots v hv).2⟩
  · obtain rfl := List.mem_singleton.1 hr
    exact ⟨Nat.succ_pos _, tls_fixed oodIndex_mem.1⟩

theorem shape0 : (toGkrShape (ProverAsm.Model.Orch.shape 0)).nLog = 9 ∧ (toGkrShape (ProverAsm.Model.Orch.shape 0)).depth = 12 := by decide +kernel

/-! ## The state -/

/-- The registers of the call: the result's place, the shape, no instance, and the column at `c`, whose index is `i`; RBP has the capacity of the output claim's first buffer. -/
def regsF (c i : BitVec 64) : Reg64s := { rsp := 0x3FE488, rdi := 0x3FE670, rsi := 9, rdx := 12, rcx := 0, r8 := ⟨c⟩, r9 := 0x8000, rbx := ⟨i⟩, rbp := 42, r12 := ⟨c⟩, r14 := 0x8000 }

section
variable [Host] [End] {G C : Label → Nat} {σ : RtState} {d : DataMem} {W : Witness} {z : List E × E} {ps : ProverState} {sp : Sponge} {q : List K} {s : BusState} {xi : E} {chi : List E} {r : E} {o : ProverAsm.Model.Orch.OutputClaim}
  {sp4 : Sponge} {bytes : List UInt8} {ret : Nat}

/-- The bytes. -/
abbrev restF (W : Witness) (z : List E × E) (ps : ProverState) (sp : Sponge) (q : List K) (s : BusState) (xi : E) (chi : List E) (r : E) (o : ProverAsm.Model.Orch.OutputClaim) (sp4 : Sponge) (bytes : List UInt8) (ret : Nat) : List Ent :=
  restT W z ps q (argsE W ps sp) s xi ret sp4 (ps.proof ++ bytes) ++ newE (openP W z ps sp s xi chi r) o

/-- **The state**, on the values `V`. -/
structure Now (G C : Label → Nat) (σ : RtState) (d : DataMem) (W : Witness) (z : List E × E) (ps : ProverState) (sp : Sponge) (q : List K) (s : BusState) (xi : E) (chi : List E) (r : E) (o : ProverAsm.Model.Orch.OutputClaim) (sp4 : Sponge)
    (bytes : List UInt8) (ret : Nat) : Prop where
  vals : RVals W z ps sp q s xi chi r o sp4 bytes
  proc : Proc G C σ d W (sizesT ++ sizesO) (ownT ++ newO) (restF W z ps sp q s xi chi r o sp4 bytes ret)

/-- The column's index. -/
abbrev idxF (W : Witness) : BitVec 64 := BitVec.ofNat 64 (W.layout.placement qkeccak).index
/-- The column's place. -/
abbrev colF (W : Witness) : BitVec 64 := off aQ (8 * (W.layout.placement qkeccak).index)

variable (P : Now G C σ d W z ps sp q s xi chi r o sp4 bytes ret)
include P

local notation "dF" => dmB d W (restF W z ps sp q s xi chi r o sp4 bytes ret)
local notation "mF" => mB (regsF (colF W) (idxF W)) (dmB d W (restF W z ps sp q s xi chi r o sp4 bytes ret))

theorem Now.holds {e : Ent} (he : e ∈ restT W z ps q (argsE W ps sp) s xi ret sp4 (ps.proof ++ bytes)) : HoldsAt dF e.1 e.2.2 := P.proc.holds (List.mem_append_left _ he)

theorem Now.inMem : InMem dF W z ps q := fun _ he ↦ P.proc.now.holds ((List.mem_append.1 he).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ h)))

theorem Now.inCall {e : Ent} (he : e ∈ callE ret sp4 (ps.proof ++ bytes)) : HoldsAt dF e.1 e.2.2 := P.holds (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ he)))

theorem Now.inNew : ∀ e ∈ newE (openP W z ps sp s xi chi r) o, HoldsAt dF e.1 e.2.2 := fun _ he ↦ P.proc.holds (List.mem_append_right _ he)

theorem Now.psPre : PsPre (held σ) (fA 960) (psT sp4 (ps.proof ++ bytes)) dF :=
  ps_in P.inMem (cap := 0x100000#64) (p := aPf) (fun _ he ↦ P.inCall (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))) (pad_at (P.inCall (e := (aPf, 0x100000, _)) (List.mem_cons_of_mem _ List.mem_cons_self))) P.vals.good.2 P.vals.good.1
    ⟨P.vals.len, by decide, by decide, by decide⟩ (P.proc.live.2 (.inl (List.mem_append_left _ ((ownT_iff _).2 (.inr (by decide +kernel)))))) (P.proc.mapped (by decide)) (P.proc.now.file.table _ ProverAsm.Witness.TwoState.rc_table).1

theorem Now.late : LateHeld sInput ProverAsm.Witness.States.holeLib sC (held σL) none 2 pE wE tbP cellW (C scratchDtpoffLabel) (scW C) [] [] (mxC (dxC G C W)) (lateV W z ps sp s xi chi) (held σ) 2 pE wE (scW C) (ownT ++ newO) aQ q ⟨aEv, aTb, aNodes⟩ aZ sp4 bytes 8 mF where
  kept := P.proc.kept (by show (0x3FE488#64 : BitVec 64) = _; decide)
  transcript := by
    refine ⟨(psT sp4 (ps.proof ++ bytes)).heap, P.vals.good.1, ⟨0x100000#64, aPf⟩, by rw [xf_eq]; exact P.psPre.1, fun b hb ↦ ?_⟩
    obtain rfl := List.mem_singleton.1 (show b ∈ [(aPf, 0x100000)] from hb)
    exact List.mem_append_left _ ((ownT_iff _).2 (.inr (by decide +kernel)))
  commitment := commitment_at P.inMem P.vals.base (P.proc.mapped (by decide +kernel)) rfl fun b hb ↦ List.mem_append_left _ ((ownT_iff _).2 (.inl (List.mem_append_left _ (List.mem_append_right _ (cols_ok.2.2.2 b hb).1))))

omit [Host] [End] P in
/-- **The committed column**: `2 ^ 15` words in the stack, at its placement. -/
theorem col_f (V : Vals W z ps sp q) {d : DataMem} (H : InMem d W z ps q) : (keccakColumn W).size = 0x8000 ∧ KsAt d (colF W) (keccakColumn W).toList ∧ (colF W).toNat = 0x1010e2e0 + 8 * (W.layout.placement qkeccak).index ∧ (W.layout.placement qkeccak).index + 0x8000 ≤ 51200 := by
  have h := V.honest
  have hq : qkeccak < 210 := Nat.lt_trans kaps_mem.2.2.1 (by decide)
  have hsz : (keccakColumn W).size = 0x8000 := by
    unfold keccakColumn
    rw [col_len h hq, kaps_mem.2.1]
    rfl
  have ht : (colsP W).getD qkeccak [] = (keccakColumn W).toList := by
    unfold keccakColumn colsP
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList, Array.getD_eq_getD_getElem?]
    rcases W.cols[qkeccak]? with _ | c <;> rfl
  rcases buf_at V hq with ⟨p, hp, e1, e2, e3⟩ | ⟨-, h1, -⟩
  · have e : W.layout.placement qkeccak = p := by unfold Layout.placement; rw [hp]; rfl
    have hm := (col_mem V H hq).1
    rw [ht] at hm e3
    rw [Array.length_toList, hsz] at e3
    unfold colF
    rw [e]
    rw [e1] at hm e2
    exact ⟨hsz, hm, e2, e3⟩
  · exact absurd h1 (Nat.not_le.2 kaps_mem.2.2.1)

omit [Host] [End] P in
theorem idx_nat (V : Vals W z ps sp q) {d : DataMem} (H : InMem d W z ps q) : (idxF W).toNat = (W.layout.placement qkeccak).index := by
  have := (col_f V H).2.2.2
  rw [idxF, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **What the code drops from the call on.** -/
theorem Now.drops : LateOwn (ownT ++ newO) (takenLater (ownT ++ newO) (psT sp4 (ps.proof ++ bytes)).heap ⟨aEv, aTb, aNodes⟩ aQ aZ (mxC (dxC G C W)) mF) [] [] (mxC (dxC G C W)) 42#64 ([] ++ dropB (openP W z ps sp s xi chi r).length) (layC dF) L1 mF := by
  have e : takenLater (ownT ++ newO) (psT sp4 (ps.proof ++ bytes)).heap ⟨aEv, aTb, aNodes⟩ aQ aZ (mxC (dxC G C W)) mF = takT := by
    unfold takenLater
    rw [xf_eq, show (mF).dmem = dF from rfl, data_blocks P.inMem, filterO]
    rfl
  rw [e]
  exact drops_at P.vals.base P.inMem (fun _ he ↦ P.holds (List.mem_append_right _ (List.mem_append_left _ he))) P.inNew rfl open_few (open_ok P.vals) (fun c hc ↦ hc.elim (fun h ↦ List.mem_append_left _ ((ownT_iff c).2 (.inl h))) (List.mem_append_right _)) rfl
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil ⟨takT_ok.1, fun c hc ↦ ⟨List.mem_append_left _ (takT_own c hc), List.not_mem_nil, takT_off P.inMem open_few c hc⟩⟩

/-- **The callee's whole precondition.** -/
theorem Now.pre : FromCommittedPre ProverAsm.Witness.States.holeLib (sC - 2944) (held σ) 2 pE wE cellW (scW C) (toGkrShape (ProverAsm.Model.Orch.shape (keccakSteps W))) (keccakSteps W) (keccakColumn W) mF := by
  have h := P.vals.base.honest
  have B := P.proc.now
  have L : LowStack.At G C (sC - 2944) σ d (sizesT ++ sizesO) (progE W ++ restF W z ps sp q s xi chi r o sp4 bytes ret) (mgC dF) mF := ⟨B, rfl, rfl, by decide⟩
  have hk : keccakSteps W = 0 := by unfold keccakSteps; rw [rows_of h]; rfl
  obtain ⟨c1, c2, c3, c4⟩ := col_f P.vals.base P.inMem
  have rs : fromCommittedRegions mF (keccakColumn W) = [(fA 480, 88), (colF W, 8 * 0x8000)] := by
    show [(reg mF .rdi, 88), (colF W, 8 * (keccakColumn W).size)] = _
    rw [c1]
    rfl
  have f1 : (fA 480).toNat = 0x3FE670 := by decide
  have out : ∀ x ∈ [(fA 480, 88), (colF W, 8 * 0x8000)], LowStack.Out (sizesT ++ sizesO) x := fun x hx ↦ by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨⟨_, ⟨Nat.succ_pos _, .inl (by dsimp only; omega)⟩, Nat.le_refl _, Nat.le_refl _⟩, Nat.succ_pos _, .inr (by dsimp only; omega)⟩
    · obtain rfl := List.mem_singleton.1 hx
      have q1 : aQ.toNat = 0x1010e2e0 := by decide
      have q2 : (aQ, 409600) ∈ ownT ++ newO := List.mem_append_left _ ((ownT_iff _).2 (.inl (by
        have : (aQ, 409600) ∈ restB.filter fun c ↦ c.1 = aQ ∨ c.1 = aZ := by rw [filterT]; exact List.mem_cons_self
        rcases List.mem_append.1 (List.mem_filter.1 this).1 with h | h
        · exact h
        · exact absurd h (by decide +kernel))))
      refine ⟨⟨(aQ, 409600), ⟨Nat.succ_pos _, .inr ((P.proc.parts.blocks _).2 q2)⟩, ?_, ?_⟩, Nat.succ_pos _, .inr ?_⟩
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
  have hp : [(fA 480, 88), (colF W, 8 * 0x8000)].Pairwise fun x x' ↦ Apart x.1 x.2 x'.1 x'.2 := List.pairwise_cons.2 ⟨fun x hx ↦ by obtain rfl := List.mem_singleton.1 hx; exact .inl (by dsimp only; omega), List.pairwise_singleton _ _⟩
  have itW : ((scW C).tbs 0 + addrOf inTaskDtpoffLabel, 1) = itR := rfl
  have kinds : ∀ x ∈ [(fA 480, 88), (colF W, 8 * 0x8000)] ++ tableRegions fromCommittedTables ++ vtableRegions (dispatchVtables fromCommittedVtables) ++ [itR] ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel],
      LowStack.Out (sizesT ++ sizesO) x ∨ x = itR ∨ (Fix x ∧ x ∈ roF) := fun x hx ↦ by
    have ro : x ∈ roF → LowStack.Out (sizesT ++ sizesO) x ∨ x = itR ∨ (Fix x ∧ x ∈ roF) := fun h ↦ .inr (.inr ⟨fix_f x h, h⟩)
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · rcases List.mem_append.1 hx with hx | hx
        · rcases List.mem_append.1 hx with hx | hx
          · exact .inl (out x hx)
          · exact ro (List.mem_append_left _ (List.mem_append_left _ hx))
        · exact ro (List.mem_append_left _ (List.mem_append_right _ hx))
      · exact .inr (.inl (List.mem_singleton.1 hx))
    · exact ro (List.mem_append_right _ hx)
  have kind := fun x hx ↦ (kinds x hx).imp_right (Or.imp_right (·.1))
  have idx := B.index oodIndex_mem.1
  rw [hk]
  unfold FromCommittedPre
  rw [rs, itW]
  refine ⟨rfl, show (0x3FE488#64).toNat % 16 = 8 by decide, L.rt, B.ready, shape0.1.symm, shape0.2.symm, ⟨by rw [shape0.1], by rw [shape0.2]; decide, by rw [shape0.2]; decide⟩, rfl, Nat.zero_le _, by rw [c1]; rfl, c2, ?_, by decide, P.proc.mapped (a := fA 480) (by decide),
    L.tables fc_tables, fun a ha ↦ (link_ok P.proc.hF).align a (fc_aligns a ha), B.vtables fun v hv ↦ ⟨(fc_slots v hv).1, read_fixed (l := (v.1, vtableCall + 8)) (fc_slots v hv).2⟩, (B.file.table _ ProverAsm.Witness.TwoState.rc_table).1,
    idx.1, idx.2.2, B.inTask, L.regionsRo out hp fix_f, L.scratch kind, L.panic kind, B.rodata fun x hx ↦ ?_, L.shared kinds, L.regsOff, B.hole⟩
  · rw [c1]
    show 25 * 2 ^ (toGkrShape (ProverAsm.Model.Orch.shape 0)).nLog ≤ 0x8000
    rw [shape0.1]
    decide
  · rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact .inl (fix_f x (List.mem_append_left _ hx)).2
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact .inr rfl
        · obtain rfl := List.mem_singleton.1 hx
          exact .inl (table_fixed ProverAsm.Witness.TwoState.rc_table)
    · exact .inl (fix_f x (List.mem_append_right _ hx)).2

/-- The opening's claims, as the cut names them. -/
theorem Now.slots : SlotsHeld (ownT ++ newO) dF (fA 296) aS ((List.range (openP W z ps sp s xi chi r).length).map sP) W.layout.stackLog (openingClaims sInput (lateV W z ps sp s xi chi) r) := by
  obtain ⟨h1, h2, h3, h4⟩ := slots_in P.inNew open_few (open_ok P.vals) (own := ownT ++ newO) fun _ h ↦ List.mem_append_right _ h
  have hl : (openP W z ps sp s xi chi r).length = (openingClaims sInput (lateV W z ps sp s xi chi) r).length := List.length_map _
  refine ⟨by rw [← hl]; exact h1, by rw [← hl]; exact h2, h3, fun i hi ↦ ?_⟩
  have := h4 i (by rw [hl]; exact hi)
  rwa [show (openP W z ps sp s xi chi r).getD i ⟨0, [], 0⟩ = pointOf W.layout.stackLog ((openingClaims sInput (lateV W z ps sp s xi chi) r).getD i default) by
    unfold openP
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl] at this

end

section
variable [Host] [End] {G C : Label → Nat} {σ : RtState} {d : DataMem} {W : Witness} {z : List E × E} {ps : ProverState} {sp : Sponge} {q : List K} {s : BusState} {xi : E} {chi : List E} {r : E} {o : ProverAsm.Model.Orch.OutputClaim}
  {sp4 : Sponge} {bytes : List UInt8}

/-- The return address, as a word. -/
abbrev retW (cd : Nat) : Nat := (Host.addrOf (cd + (fromCommittedCall + 1))).toBitVec.toNat

/-- **All clauses of `RebuildAt` hold at the state.** -/
theorem Now.rebuildAt (cd : Nat) (P : Now G C σ d W z ps sp q s xi chi r o sp4 bytes (retW cd)) :
    RebuildAt cd sInput ProverAsm.Witness.States.holeLib sC (held σL) none 2 pE wE tbP cellW (C scratchDtpoffLabel) (scW C) [] [] (mxC (dxC G C W)) (lateV W z ps sp s xi chi) r o (held σ) 2 pE wE (scW C) (ownT ++ newO) aQ q ⟨aEv, aTb, aNodes⟩ aZ sp4 bytes aS
      ((List.range (openP W z ps sp s xi chi r).length).map sP) ⟨mB (regsF (colF W) (idxF W)) (dmB d W (restF W z ps sp q s xi chi r o sp4 bytes (retW cd))), Kraken.label! ProverX64V3Clmul.Shim.ProveJoin.Rows.fromCommittedLabel⟩ := by
  refine ⟨rfl, ?_, P.vals.run, P.late, by rw [xf_eq]; exact P.slots, by rw [xf_eq]; exact output_in P.inNew (out_ok P.vals) fun _ h ↦ List.mem_append_right _ h, P.pre, by rw [xf_eq]; rfl, rfl, idx_nat P.vals.base P.inMem, rfl, rfl, _, _, _, _, by rw [xf_eq]; exact P.psPre.1, P.drops⟩
  have h1 := usizeAt_of (P.inCall (e := (0x3FE488#64, 8, w (retW cd))) List.mem_cons_self) (BitVec.isLt _)
  exact ProverAsm.Runtime.LibcWitness.retOf_word (m := mB (regsF (colF W) (idxF W)) (dmB d W (restF W z ps sp q s xi chi r o sp4 bytes (retW cd)))) (ProverAsm.Bus.X64.wordAt_of_usizeAt h1)

end

/-! ## On the host -/

open ProverAsm.Witness.ColdLib ProverAsm.Witness.CallHost ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place.All

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **There is such a state**, for each return address. -/
theorem now_exists [End] (ret : Nat) : ∃ σ d W z ps sp q s xi chi r o sp4 bytes, Now slotOf (startOf cellsAt) σ d W z ps sp q s xi chi r o sp4 bytes ret := by
  obtain ⟨W, z, ps, sp, q, s, xi, chi, r, o, sp4, bytes, V⟩ := rvals_exist
  have T := partsO (a := argsE W ps sp) (xi := xi) (ret := ret) V.base rfl V.point V.good V.len open_few (open_ok V) (out_ok V)
  obtain ⟨σ, d, h⟩ := heap_exists hostFacts2 T.args
  exact ⟨σ, d, W, z, ps, sp, q, s, xi, chi, r, o, sp4, bytes, V, hostFacts2, ProverAsm.Witness.ColdFill.threads2, T, h⟩

/-- **`RebuildAt` can hold**: with the library `holeLib`, whose contracts hold, on a host with the prover's code, and with a ready pool of two threads whose second worker is there. -/
theorem rebuild_at_two : ∃ cd S σ pool wp tb cell off sc mx v r o σ' pool' wp' sc' own q stack bufs zb sp bytes b ptrs st, Placed execCode cd ∧
    RebuildAt cd sInput ProverAsm.Witness.States.holeLib S σ none 2 pool wp tb cell off sc [] [] mx v r o σ' 2 pool' wp' sc' own q stack bufs zb sp bytes b ptrs st ∧ PoolReady σ' 2 pool' wp' cell sc' st.data.dmem ∧ σ'.tls 1 ≠ 0 := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨cd, hc⟩ : ∃ cd, Placed execCode cd := execution2
  obtain ⟨σ, d, W, z, ps, sp, q, s, xi, chi, r, o, sp4, bytes, P⟩ := now_exists (retW cd)
  exact ⟨cd, _, _, _, _, _, _, _, _, _, _, r, o, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc, P.rebuildAt cd, P.proc.now.ready, P.proc.now.second⟩

#guard_axioms rebuild_at_two

end ProverAsm.Witness.RebuildCut
