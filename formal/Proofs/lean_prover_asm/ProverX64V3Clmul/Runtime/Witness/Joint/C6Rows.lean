import ProverX64V3Clmul.Execute.RowEmissionTarget
import ProverX64V3Clmul.Runtime.Witness.Joint.SegRunState

/-!
# C6.01: its premises on one host

`c601_joint`: on `ColdLib.host2`, with the runtime of 1312 bytes and a stack of 10448 bytes, the premises of both parts of `RowEmission` hold together:

- the first part's at a state at the entry of `walk::<Mem>`: the program of one `XOR`, no step before the walk, no stop;
- the second part's at a state at the entry of `segments::run`, for a claim that reads the module's constants only.

Each state is one of an execution from a built state at `execute_once`'s directive 1216 (`Joint/SegRunState.lean`). So the example shows that the premises do not exclude each
other. It does not show that a run of the prover reaches the two states.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.SegRun.Top (workerPlaced_of_codes)
open ProverX64V3Clmul.Execute.WalkMem (fixedKit rowsHeld RowsHeld WalkMemPre WalkMemCallees WalkIn)
open ProverX64V3Clmul.Hints

attribute [local instance high] instLabelsOfHost
attribute [local instance] ProverAsm.Model.End.Repr.shimShape

/-- A byte of a region, by its place. -/
private theorem byte_mapped {d : DataMem} {a q : BitVec 64} {n : Nat} (h : Mapped d a n) (hq : InRange a n q) : (d.get? q).isSome := by
  obtain ⟨i, hi, rfl⟩ := range_exists hq
  exact h i hi

/-- **A claim that reads only the module's constants**, from a state in which `segments::run` may be called: its stack is the call's. -/
theorem claimTable_consts [Host] {K : WalkMem.MemWalkKit} {E : DispatchEnv} {rt : Runtime} {S threads : Nat} {σ : RtState} {plan : ProverAsm.Model.Execute.Plan}
    {prog : LeanVM.Semantics.LeanIsaProgram} {x : ProverAsm.Model.Execute.WalkState ProverAsm.Model.Hints.GPow} {es : List ProverAsm.Model.Trace.Emit} {bl : List Region}
    {tb : Option GPowHdr} {m : MachineData} (h : SegRunPre K E rt S σ plan prog threads x es bl tb m) :
    ClaimTable [] (S + segRunFrame) ConstByte (fun _ ↦ False) (fun _ ↦ False) m m.dmem := by
  obtain ⟨⟨hmap, hnw, -, hgot, -⟩, hoff, -⟩ := h.table
  have hcon := h.consts.1
  have hm : ∀ q, ConstByte q → (m.dmem.get? q).isSome := fun _ ↦ WalkMem.Spread.hintsConsts_mapped hcon
  obtain ⟨hlook, ⟨-, ⟨-, herrA⟩, -⟩, hfrobA⟩ := hcon
  obtain ⟨⟨hs1, hs2, hs3⟩, -, -, -, hslots, -⟩ := h.rt
  -- each constant is mapped, does not wrap and is off `TABLE`
  have key : ∀ q, ConstByte q → (m.dmem.get? q).isSome ∧ ¬ InRange (addrOf tableLabel) tableBytes q := fun q hq' ↦ by
    have off : ∀ r ∈ WalkMem.constRegs, NoWrap r.1 r.2 → InRange r.1 r.2 q → ¬ InRange (addrOf tableLabel) tableBytes q := fun r hr hw hq h2 ↦
      not_inRange_both (h.constsTable r hr).1 hw hnw hq h2
    rcases id hq' with ⟨l, hl, hq⟩ | hq | hq
    · exact ⟨hm q hq', off (addrOf l, 16) (List.mem_append_left _ (List.mem_map_of_mem hl)) (hlook l hl).2.2.1 hq⟩
    · exact ⟨hm q hq', off (addrOf Field.Inv.frobLabel, 6144) (List.mem_append_right _ (List.mem_cons_self ..)) hfrobA.1 hq⟩
    · exact ⟨hm q hq', off (errnoSlot, 8) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) herrA.1 hq⟩
  have hstk : NoWrap (rspOf m - BitVec.ofNat 64 (S + segRunFrame)) (S + segRunFrame + 8) := by
    unfold NoWrap
    rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le hs1, ← Nat.add_assoc, Nat.sub_add_cancel hs1]
    exact hs2
  exact {
    off := fun q hq ↦ by
      rcases hq with hq | hq | hq
      · exact (key q hq).2
      · exact hq.elim
      · exact fun h2 ↦ not_inRange_both hoff hnw hstk h2 hq
    got := hgot
    noWrap := hnw
    map := hmap
    mine := fun q hq ↦ by
      rcases hq with hq | hq | hq
      · exact (key q hq).1
      · exact hq.elim
      · exact byte_mapped hs3 hq
    gotMap := fun l hl ↦ (hslots.1 l hl).1.1
    hole := h.hole
    consts := fun _ hq ↦ hq
    shared := fun _ ⟨_, hb, _⟩ ↦ nomatch hb
    other := fun _ hq ↦ hq.elim }

/-- The contracts of the callees of `walk::<Mem>` on the host, at each runtime that also owns bytes of the hole. -/
theorem ExecPremises.walkCallees [Host] {k ks ke km Sw : Nat} {σ : RtState} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program}
    {bl : List ProverAsm.Model.End.HeapBlock} {tb : BitVec 64} {off S0 : Nat} {H0 : BitVec 64 → Prop} {m : MachineData} {m1 : ProverAsm.Model.Execute.Mem ProverAsm.Model.Hints.GPow}
    {y : ProverAsm.Model.Execute.WalkState ProverAsm.Model.Hints.GPow} {es : List ProverAsm.Model.Trace.Emit} (P : ExecPremises 1312 k ks ke km Sw σ x program bl tb off S0 H0 m m1 y es)
    {S : Nat} (hS : 1312 + 3344 ≤ S) : ∀ H, (∀ p, H p → InHole p) → WalkMemCallees (((wrt 1312).withBudget 1312).holed H) S := by
  intro H hH
  have hsub : WalkMem.walkMemCode ⊆ (WalkMem.walkMemCode.map fun b ↦ (("", b) : Kraken.Label × List Directive)).map Prod.snd := by
    rw [List.map_map]
    exact fun b hb ↦ List.mem_map.2 ⟨b, hb, rfl⟩
  have hp : ∀ f ∈ WalkMem.walkMemCode.map fun b ↦ (("", b) : Kraken.Label × List Directive), ∃ k, NativeRustcX64.Placed f.2 k := fun f hf ↦ by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hf
    exact P.segCode.walk b hb
  have hc := (HeapCalls.of_contracts P.runtime.withBudget rfl).holed hH
  obtain ⟨_, hv⟩ := WalkMem.placeValue_of_codes hsub hp
  refine WalkMem.walkMemCallees_of_calls (WalkMem.WalkMemPlaced.of_codes hsub hp) hc (by omega) ?_
  have hle : (((wrt 1312).withBudget 1312).holed H).budget ≤ S - 192 := show 1312 ≤ S - 192 by omega
  have := ProverX64V3Clmul.Execute.PlaceValue.placeValue_of_align (P.loaded.align (by decide +kernel)) hv hc.ok.toOk hle
  rwa [show S - 192 + ProverX64V3Clmul.Execute.PlaceValue.fsz = S from Nat.sub_add_cancel (by omega)] at this

/-- **C6.01 (`RowEmission`): the premises of both parts hold together on one host.** -/
theorem c601_joint : ∃ (_ : Host) (K : WalkMem.MemWalkKit) (rt : Runtime) (S : Nat),
    -- the first part
    ((∃ kw, NativeRustcX64.Placed ExecuteMem.code kw) ∧ (∀ H, (∀ p, H p → InHole p) → WalkMemCallees (rt.holed H) S) ∧ K.Held = RowsHeld ∧
      ∃ σ plan prog x es stop bl tb m, (∀ e ∈ es, e.pc.toNat < plan.prog.size) ∧ WalkIn stop x ∧ WalkMemPre K rt S σ plan prog x es stop bl tb m) ∧
    -- the second part
    ∃ (k kD : Nat) (F : List Region) (S0 T : Nat) (R W Z : BitVec 64 → Prop) (m0 : MachineData),
      ClaimTable F S0 R W Z m0 m0.dmem ∧ NativeRustcX64.Placed SegmentsSegment.code k ∧ NativeRustcX64.Placed TraceRowSetRowSet.code kD ∧
        SegWalk.CalleeCode ∧ DlogPlaced ∧ rt.budget + 6128 ≤ T := by
  obtain ⟨_, k, ks, ke, km, Sw, σ, x, program, bl, tb, off, S0, H, m0, m1, y, es, t0, j0, T, E, ⟨f1, f2, f3, f4⟩, -, -, -, hpre, hheap, hrsp, hT⟩ := once_ready
  obtain ⟨_, t, j, r, tab, -, -, -, h⟩ := seg_call_built E.once E.seg E.walk E.noLib E.thread E.start E.loaded E.made E.valid hpre hheap hrsp hT f1 f2 f3 f4 false
  obtain ⟨_, t', j', r', tab', -, -, -, h'⟩ := seg_call_built E.once E.seg E.walk E.noLib E.thread E.start E.loaded E.made E.valid hpre hheap hrsp hT f1 f2 f3 f4 true
  obtain ⟨-, -, pb, bl1, -, -, -, -, hP⟩ := h
  obtain ⟨-, -, pb', bl1', -, -, -, hP', -⟩ := h'
  obtain ⟨⟨k1, h1⟩, ⟨k2, h2⟩, C, D, -⟩ := workerPlaced_of_codes E.segCode E.extra (E.loaded.align (by decide +kernel))
  exact ⟨_, _, (wrt 1312).withBudget 1312, 8000 + 2448, ⟨⟨ke, E.walk⟩, E.walkCallees (by decide), rfl, r, _, _, _, [], .never, bl1, tab, _, nofun, ⟨nofun, seed_sizes⟩, hP⟩,
    k1, k2, [], _, 1312 + 6128, _, _, _, _, claimTable_consts (hP' (fun _ ↦ False) fun _ h ↦ h.elim), h1, h2, C, D, Nat.le_refl _⟩

#guard_axioms claimTable_consts
#guard_axioms c601_joint

end ProverX64V3Clmul.Runtime.Witness.Joint
