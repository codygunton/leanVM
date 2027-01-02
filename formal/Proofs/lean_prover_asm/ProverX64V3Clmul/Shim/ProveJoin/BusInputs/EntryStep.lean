import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.StepJoin
import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.EntryRun
import ProverAsm.Heavy

/-!
# A step from the entry of `prove_execution` (x86-64)

`EntryHeld` has what the rows' premises (`AtProveExecution`) give at the entry `mx`. **`EntryHeld.step`**: a step from the build's start at 118 is one from the entry, where the code may write the call's whole stack. **`EntryHeld.head_step`** has it from the state `d` at 69, which has the saved registers, where the code may write the body's stack and frame only.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Build.X64 (GPowTablesAt)
open ProverAsm.Model.End.Repr (CallShape callRepr)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.Orch (Execution Blocks)
open ProverAsm.Commit.X64.Keep (live_not_own live_mapped)
open ProverX64V3Clmul.Shim.ProveExec (hF At69 headPre_of headRepr_run LayoutPre)

/-- **What is known at the entry `mx` of `prove_execution`**, for `S` bytes of stack below the body's calls: the precondition with what a warm call holds, the pool and its places, `gpow`'s tables, the blocks off the stack, and where the stack is. -/
structure EntryHeld [CallShape] [Host] {Block : Type} (cold : Option Nat) (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell tb : BitVec 64) (off : Nat) (sc : Scratches) (x : ProverAsm.Statement.Input)
    (program : ProverAsm.Model.Shim.Program) (bl ebl kbl : List HeapBlock) (e : Execution (EntryTypes RunTrace Block)) (ks : Blocks) (ρ : Nat) (mx : MachineData) : Prop where
  pre : ProveExecutionHeldPre (warmHold σ tb T pool wp sc mx.dmem) callRepr (runRepr Block) rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx
  stk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx (S + hF.P + 8) q
  base : WarmBaseAt cold σ mx tb off (S + hF.P + 8) 0 (fun _ ↦ False) 0 0 T pool wp cell sc
  placed : PoolPlaced σ T pool wp cell sc mx.dmem
  places : 2 ≤ T → PoolPlaces σ T pool wp cell sc mx.dmem
  tables : GPowTablesAt σ mx.dmem
  built : TablesBuilt mx.dmem
  layout : LayoutPre (S + hF.P + 8) σ mx
  low : S + hF.P + 8 + 8 ≤ (rspOf mx).toNat

section
variable [CallShape] [Host] {Block : Type} {cold : Option Nat} {rt : Runtime} {S : Nat} {σ σ1 σ' : RtState} {T T' : Nat} {pool wp pool' wp' cell tb q : BitVec 64} {off : Nat} {sc sc' : Scratches} {x : ProverAsm.Statement.Input}
  {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock} {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks} {ρ : Nat} {mx d m1 m' : MachineData} {freed news : List (BitVec 64 × Nat)}

local notation "Hw" => warmHold σ tb T pool wp sc mx.dmem
local notation "P0" => startPool cold T pool wp sc

omit [CallShape] in
theorem return_image {q : BitVec 64} {P : PoolSt} {d : DataMem} (h : ReturnW σ tb P d q) : (∃ r ∈ imageList tb, InRange r.1 r.2 q) ∨ P.mem σ d q := by
  rcases h with ⟨r, hr, hq⟩ | ⟨r, hr, hq⟩ | h
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
    exact .inl ⟨_, static_image ((by decide +kernel : ∀ l ∈ returnStatics, l ∈ proveImageAll.statics) l hl), hq⟩
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
    exact .inl ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨l, (by decide +kernel : ∀ l ∈ returnLocals, l ∈ proveImageAll.locals) l hl, rfl⟩), hq⟩
  · exact .inr h

/-- The pool's storage at the start is of what a warm call holds. -/
theorem EntryHeld.pool_held (H : EntryHeld cold rt S σ T pool wp cell tb off sc x program bl ebl kbl e ks ρ mx) (h : PoolSt.mem σ mx.dmem P0 q) : (Hw).F q := by
  have hh := H.pre.2.1.toHeld
  have fl : ∀ {i}, i < T → TlsByte sc i q → (Hw).F q := fun hi h ↦ .inr (.inl (.inr (.inr (.inr ⟨_, hi, h⟩))))
  cases cold with
  | none =>
    rcases h with h | h | ⟨i, -, hi, h⟩ | ⟨h2, h⟩
    · exact (shared_held H.base hh (late_shared (.inl h))).1
    · exact regions_held H.base h
    · exact fl hi (.inr h)
    · exact (shared_held H.base hh (late_shared (.inr ⟨h2, lateMem_iff.mpr (.inl h)⟩))).1
  | some n =>
    obtain rfl : T = 1 := H.base.poolReady.1
    exact regions_held H.base (line_regions Nat.one_pos h)

/-- **A byte of the call's stack** is data memory, none of the runtime's, in no live block, and none that a call may change of the image and of the pool. -/
theorem EntryHeld.stack (H : EntryHeld cold rt S σ T pool wp cell tb off sc x program bl ebl kbl e ks ρ mx) (hq : scratchRet mx (S + hF.P + 8) q) :
    (mx.dmem.get? q).isSome ∧ ¬ σ.own q ∧ (∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) ∧ ¬ (Hw).F q ∧ (∀ r ∈ imageList tb, ¬ InRange r.1 r.2 q) ∧ ¬ ReturnW σ tb P0 mx.dmem q := by
  obtain ⟨_, _, hh, -, -⟩ := headPre_of (headRepr_run Block) H.pre.1
  have h4 := fun h ↦ H.pre.2.1.stack q h hq
  have h5 := fun r hr hx ↦ ((image_stack H.base rfl r hr).2 q hx).2.2 hq
  exact ⟨(hh.stack hq).2, (hh.stack hq).1, fun b hb hx ↦ H.stk b hb q hx hq, h4, h5, fun h ↦ (return_image h).elim (fun ⟨r, hr, hx⟩ ↦ h5 r hr hx) fun h ↦ h4 (H.pool_held h)⟩

/-- The pool's memory is the same where the bytes are that a warm call holds. -/
private theorem EntryHeld.poolMem (H : EntryHeld cold rt S σ T pool wp cell tb off sc x program bl ebl kbl e ks ρ mx) {d' : DataMem} (hd : ∀ q, (Hw).F q → d'.get? q = mx.dmem.get? q) :
    PoolMem pool wp T d' q ↔ PoolMem pool wp T mx.dmem q :=
  ProverX64V3Clmul.Runtime.poolMem_congr_of (fun h2 p hp ↦ hd p (shared_held H.base H.pre.2.1.toHeld (late_shared (.inl ⟨h2, .inr (.inl hp)⟩))).1) q

theorem EntryHeld.returnW (H : EntryHeld cold rt S σ T pool wp cell tb off sc x program bl ebl kbl e ks ρ mx) {d' : DataMem} {σ1 : RtState} (ht : SameThreads σ σ1) (hd : ∀ q, (Hw).F q → d'.get? q = mx.dmem.get? q) :
    ReturnW σ1 tb P0 d' q ↔ ReturnW σ tb P0 mx.dmem q := by
  have hpl := H.poolMem (q := q) hd
  have hl : LateOwn σ1 T sc.tbs q ↔ LateOwn σ T sc.tbs q := by
    unfold LateOwn
    rw [ht.2]
  unfold ReturnW startPool
  cases cold <;> simp only [Option.isSome, ↓reduceIte, Bool.false_eq_true, PoolSt.mem, hpl, hl]

/-- The live blocks of a step that it may free or that are lines. -/
private theorem EntryHeld.old_live (H : EntryHeld cold rt S σ T pool wp cell tb off sc x program bl ebl kbl e ks ρ mx) (hq : InRegions (sc.blocks T) q) : ∃ b ∈ σ.live, InRange b.1 b.2 q := by
  obtain ⟨b, hb, hq⟩ := hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
  exact ⟨_, line_live H.base.poolReady (List.mem_range.mp hi) hq, hq⟩

theorem EntryHeld.freed_live (H : EntryHeld cold rt S σ T pool wp cell tb off sc x program bl ebl kbl e ks ρ mx) {b : BitVec 64 × Nat} (hb : b ∈ ebl ++ kbl) : b ∈ σ.live :=
  H.pre.1.1.2.2.2.2.2.1 b (by rw [List.append_assoc]; exact List.mem_append_right _ hb)

/-- **A byte of the call's stack was not loose.** -/
theorem EntryHeld.stack_loose (H : EntryHeld cold rt S σ T pool wp cell tb off sc x program bl ebl kbl e ks ρ mx) (hf : ∀ b ∈ freed, b ∈ ebl ++ kbl) (hq : scratchRet mx (S + hF.P + 8) q) : ¬ Loose σ (sc.blocks T) freed mx.dmem q := by
  obtain ⟨h1, h2, h3, -⟩ := H.stack hq
  rintro (h | h | h | ⟨b, hb, h⟩)
  · exact h2 h
  · exact isNone_not_some h h1
  · obtain ⟨b, hb, h⟩ := H.old_live h
    exact h3 b hb h
  · exact h3 b (H.freed_live (hf b hb)) h

variable (H : EntryHeld cold rt S σ T pool wp cell tb off sc x program bl ebl kbl e ks ρ mx) (h1 : At118At cold rt (warmHold σ tb T pool wp sc mx.dmem) mx (S + 8) σ T pool wp cell tb sc mx d σ1 m1)
include H h1

omit h1 in
/-- **The same at the state at 69.** -/
theorem EntryHeld.stack_head (hA : At69 mx d) (hf : ∀ b ∈ freed, b ∈ ebl ++ kbl) (hq : scratchRet mx (S + hF.P + 8) q) : ¬ Loose σ (sc.blocks T) freed d.dmem q ∧ ¬ ReturnW σ tb P0 d.dmem q := by
  obtain ⟨_, _, hh, -, -⟩ := headPre_of (headRepr_run Block) H.pre.1
  refine ⟨fun h ↦ H.stack_loose hf hq (h.imp_right fun h ↦ h.imp_left fun h ↦ ?_), fun h ↦ (H.stack hq).2.2.2.2.2 ((H.returnW ⟨rfl, rfl⟩ fun q hq ↦ hA.same q fun hx ↦
    (H.stack (ProverX64V3Clmul.Shim.ProveExec.scratch_ret (ProverX64V3Clmul.Shim.ProveExec.frame_in hh.run hx))).2.2.2.1 hq).mp h)⟩
  by_contra hn
  exact isNone_not_some h (hA.kept q (by_contra fun h ↦ hn (by simpa using h)))

omit [CallShape] H in
/-- The body's stack and frame are in the call's stack. -/
theorem entry_body (hq : InRange (frameRegion (S + 8) m1).1 (frameRegion (S + 8) m1).2 q) : scratchRet mx (S + hF.P + 8) q := by
  obtain ⟨_, ⟨e1, -⟩, -⟩ := id h1.layout
  have e2 : rspOf m1 - BitVec.ofNat 64 (S + 8) = rspOf mx - BitVec.ofNat 64 (S + hF.P + 8) := by
    rw [e1, h1.head.rsp, show S + hF.P + 8 = hF.P + (S + 8) by omega, BitVec.ofNat_add hF.P]
    exact BitVec.sub_sub _ _ _
  unfold frameRegion at hq
  unfold scratchRet
  rw [← e2]
  exact inRange_le hq (show S + 8 + 2888 ≤ S + hF.P + 8 + 8 by have : hF.P = 2936 := rfl; omega)

/-- **A step from 118 is one from the state at 69.** -/
theorem EntryHeld.head_step (h : BuildStep (InRange (frameRegion (S + 8) m1).1 (frameRegion (S + 8) m1).2) σ1 P0 (sc.blocks T) tb freed m1 σ' T' pool' wp' sc' news m') :
    BuildStep (InRange (frameRegion (S + 8) m1).1 (frameRegion (S + 8) m1).2) σ P0 (sc.blocks T) tb freed d σ' T' pool' wp' sc' news m' := by
  obtain ⟨_, _, hh, -, -⟩ := headPre_of (headRepr_run Block) H.pre.1
  have hd : ∀ q, (Hw).F q → d.dmem.get? q = mx.dmem.get? q := fun q hq ↦ h1.head.same q fun hx ↦
    (H.stack (ProverX64V3Clmul.Shim.ProveExec.scratch_ret (ProverX64V3Clmul.Shim.ProveExec.frame_in hh.run hx))).2.2.2.1 hq
  obtain ⟨bs, ⟨e1, hrt, hkeep, hkp, -, hsame⟩, hgift, hthr, -, -, -, -, hfresh, hleft, -⟩ := id h1.layout
  have hL : ∀ q, σ.own q ∨ (d.dmem.get? q).isNone → Loose σ (sc.blocks T) freed d.dmem q := fun q h ↦ h.imp_right .inl
  refine h.rebase (fun q hq ↦ ?_) (fun q hq ↦ (H.returnW (⟨rfl, rfl⟩) hd).mpr ((H.returnW hthr h1.held.same).mp hq)) hkeep (fun b hb ↦ (hleft.live b hb).imp_right fun hb q hq ↦ ?_) (fun q hq ↦ hsame q ?_) fun _ hq ↦ hq
  · rcases hq with hq | hq | hq
    · exact hL q (hgift q hq)
    · by_contra hn
      exact isNone_not_some hq (hkp q (fun h ↦ hn (.inl h)) (by_contra fun h ↦ hn (hL q (.inr (by simpa using h)))))
    · exact .inr (.inr hq)
  · obtain ⟨i, hi, rfl⟩ := range_offset hq
    rcases ((hfresh b hb).1.2.2 i hi).1 with h | h | h
    · exact hL _ (.inl h)
    · exact hL _ (.inr h)
    · exact h.elim
  · rintro (h | h | h | ⟨r, hr, h⟩)
    · exact hq (.inl (.inl h))
    · refine hq (.inr (.inr ?_))
      unfold scratch at h
      unfold frameRegion
      rw [e1]
      exact inRange_le h (by show S + 8 ≤ S + 8 + 2888; omega)
    · exact hq (.inl (.inr (.inl h)))
    · refine hq (.inr (.inr ?_))
      have hfr : ∀ r ∈ proveLayoutOfLoc.frame d, ∃ o, r.1 = frameAt d o ∧ o + r.2 ≤ 2888 := by
        intro r hr
        simp only [proveLayoutOfLoc, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact ⟨0, rfl, (by decide : 0 + 144 ≤ 2888)⟩
        · exact ⟨152, rfl, (by decide : 152 + 40 ≤ 2888)⟩
        · exact ⟨200, rfl, (by decide : 200 + 2688 ≤ 2888)⟩
      obtain ⟨o, e2, ho⟩ := hfr r hr
      obtain ⟨i, hi, rfl⟩ := range_offset h
      have e3 : r.1 + BitVec.ofNat 64 i = (frameRegion (S + 8) m1).1 + BitVec.ofNat 64 (S + 8 + (o + i)) := by
        show _ = rspOf m1 - BitVec.ofNat 64 (S + 8) + _
        rw [e2, e1]
        unfold frameAt
        rw [BitVec.ofNat_add (S + 8), BitVec.ofNat_add o]
        ring
      rw [e3]
      exact inRange_offset (by show S + 8 + (o + i) < S + 8 + 2888; omega)

/-- **A step from 118 is one from the entry.** -/
theorem EntryHeld.step (h : BuildStep (InRange (frameRegion (S + 8) m1).1 (frameRegion (S + 8) m1).2) σ1 P0 (sc.blocks T) tb freed m1 σ' T' pool' wp' sc' news m') :
    BuildStep (scratchRet mx (S + hF.P + 8)) σ P0 (sc.blocks T) tb freed mx σ' T' pool' wp' sc' news m' := by
  obtain ⟨_, _, hh, -, -⟩ := headPre_of (headRepr_run Block) H.pre.1
  have hin : ∀ {q}, InRange (rspOf mx - BitVec.ofNat 64 hF.P) hF.P q → scratchRet mx (S + hF.P + 8) q := fun hx ↦ ProverX64V3Clmul.Shim.ProveExec.scratch_ret (ProverX64V3Clmul.Shim.ProveExec.frame_in hh.run hx)
  have hd : ∀ q, (Hw).F q → d.dmem.get? q = mx.dmem.get? q := fun q hq ↦ h1.head.same q fun hx ↦ (H.stack (hin hx)).2.2.2.1 hq
  exact (H.head_step h1 h).rebase (fun q hq ↦ hq.imp_right fun hq ↦ hq.imp_left fun hq ↦ by
      by_contra hn
      exact isNone_not_some hq (h1.head.kept q (by_contra fun h ↦ hn (by simpa using h)))) (fun q hq ↦ (H.returnW (⟨rfl, rfl⟩) hd).mp hq) (fun _ h ↦ h) (fun _ h ↦ .inl h)
    (fun q hq ↦ h1.head.same q fun hx ↦ hq (.inr (.inr (hin hx)))) fun _ hq ↦ entry_body h1 hq

end

#guard_axioms EntryHeld.head_step
#guard_axioms EntryHeld.step

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
