import ProverX64V3Clmul.Runtime.Witness.Joint.States.Execution
import ProverAsm.Witness.ColdCaller
import ProverAsm.Contract.Prove.PublishCaller
import ProverAsm.Witness.ColdHost
import ProverAsm.Heavy

/-!
# `prove_execution` from its entry, before the pool's first use (x86-64)

**`fromExecution_cold`**: all premises of a row from the entry of `prove_execution` (`FromExecution`: C8.01, C9.11:toKeccak, C9.12:proveEntry, C9.17:pcsEntry) hold together in the case `cold := some 2`: no pool is set up, and
`TOPOLOGY` says that its setup makes two threads. **`inExecution_cold`**: so do those of C11.09 on the run.

The call of `cpu::prove` is at the state of `ColdCaller.lean`, whose process has built `TABLES`, and no worker exists. `cpu::prove` has called `execute_with`, which gives `run0`; the library has handed out one more block, the
buffer of the bytecode's counts. The library is `holeLib` (`BusCalls.lean`).
The host is the model `ColdLib.host2`, as in `Execution.lean`.

**What it does not show**: that a run of the prover comes to this state.
-/

namespace ProverAsm.Witness.States

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness hiding pl off
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced RunCode runCode)
open ProverAsm.Model.End ProverAsm.Model.Orch
open ProverAsm.Model.End.Repr (CallShape callRepr)
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Witness.EntryLoaded (wInput nat_ofNat nat_add)
open ProverAsm.Witness.EntryProve (HostFacts tbP)
open ProverAsm.Witness.FirstCall (stackX)
open ProverAsm.Witness.CallerProgram ProverAsm.Witness.ColdFill ProverAsm.Witness.ColdCaller ProverAsm.Witness.ExecutionEntry
open ProverAsm.Witness.CallerCall (Shaped objects slice_nil got_objects block_at call_premises)
open ProverAsm.Witness.ColdLib ProverAsm.Witness.CallHost ProverAsm.Witness.PlaceCells
open ProverX64V3Clmul.Runtime.Witness.Joint (Granted granted blocksAt nexts)
open ProverX64V3Clmul.Shim (StartProgram)
open ProverX64V3Clmul.Shim.ProveJoin.Rows

attribute [-instance] ProverAsm.Model.End.Repr.shimShape

local notation "bcP" => (0x101008D0 : Nat)
local notation "exP" => (0x3FFFFC60 : Nat)
local notation "laP" => (0x3FFFFD88 : Nat)

/-- **The state at the call of `cpu::prove`.** -/
noncomputable def mK [Host] (ws : List Nat) (G C : Label → Nat) : MachineData where
  regs := { rsp := 0x40000008, rdi := 0x28000500, rsi := 0x28000400, rdx := 8, rcx := 0, r8 := 0x28000640, r9 := 1 }
  dmem := dK ws 0x101008C0 G C
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

/-- The entry of Prove that the records name, with the library's budget `B`. -/
noncomputable def bK [Host] (ws : List Nat) (G C : Label → Nat) (B : Nat) : ProverX64V3Clmul.Shim.Ctx := ⟨0, mK ws G C, wrt B, stackX, σK, 0, 0⟩

/-- **The runtime's state after one more block.** -/
abbrev OneCold [Host] (ws : List Nat) (G C : Label → Nat) (σ : RtState) (d : DataMem) : Prop := Granted σK σ (dK ws 0x101008C0 G C) d (nexts 0x101008C0 [4]) (blocksAt 0x101008C0 [4])

attribute [local instance high] instLabelsOfHost

section
variable [Host] {ws : List Nat} {G C : Label → Nat} {B : Nat} {q : BitVec 64} {σ : RtState} {d : DataMem} {L : CallShape} {bl : List HeapBlock}

theorem one_cold (hF : HostFacts G C) : ∃ σ d, OneCold ws G C σ d := by
  obtain ⟨h1, h2, h3⟩ := heapK (ws := ws) hF
  exact granted [4] σK _ _ h1 h2 h3 (by decide) (by decide)

/-! ## At the call of `cpu::prove` -/

theorem stack_atK (h : scratchRet (mK ws G C) stackX q) : 0x3FFE0008 ≤ q.toNat ∧ q.toNat < 0x40000010 := by
  unfold scratchRet at h
  rw [show rspOf (mK ws G C) = 0x40000008#64 from rfl, show 0x40000008#64 - BitVec.ofNat 64 stackX = BitVec.ofNat 64 0x3FFE0008 by decide, show stackX + 8 = 0x20008 by decide] at h
  have := rgN h (by decide)
  omega

theorem stack_zoneK (h : 0x3FFE0008 ≤ q.toNat ∧ q.toNat < 0x40000010) : scratchRet (mK ws G C) stackX q := by
  unfold scratchRet
  rw [show rspOf (mK ws G C) = 0x40000008#64 from rfl, show 0x40000008#64 - BitVec.ofNat 64 stackX = BitVec.ofNat 64 0x3FFE0008 by decide, show stackX + 8 = 0x20008 by decide]
  exact rgN' (by omega) (by decide)

theorem object_atK {o : BitVec 64 × Nat} (ho : o ∈ objects (mK ws G C)) (h : InRange o.1 o.2 q) : 0x28000400 ≤ q.toNat ∧ q.toNat < 0x28000670 := by
  simp only [objects, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl
  · have := rgN (A := 0x28000500) (n := 296) h (by decide)
    omega
  · have := rgN (A := 0x28000400) (n := 216) h (by decide)
    omega
  · have := rgN (A := 0x28000640) (n := 48) h (by decide)
    omega

theorem mine_atK (h : callMine stackX (mK ws G C) q) : (0x28000400 ≤ q.toNat ∧ q.toNat < 0x28000670) ∨ (0x3FFE0008 ≤ q.toNat ∧ q.toNat < 0x40000010) :=
  h.elim (fun h ↦ .inr (stack_atK h)) fun ⟨_, ho, h⟩ ↦ .inl (object_atK ho h)

theorem rtK (hF : HostFacts G C) (B : Nat) : RtPre (wrt B) stackX σK (mK ws G C) := ((after_call hF).rt hF (m := mK ws G C) rfl (R := 0x40000008) rfl (by decide) (by decide) B).1

omit [Host] in
theorem ownK (h : σK.own q) : 0x10000000 ≤ q.toNat ∧ q.toNat < 0x20000000 := ownC_at (h.1.1.1.1.1.1.1)

omit [Host] in
theorem free_ownK (h : q.toNat < 0x10000000 ∨ 0x20000000 ≤ q.toNat) : ¬ σK.own q := fun ho ↦ free_ownC h ho.1.1.1.1.1.1.1

theorem preK (hP : Shaped L ws bl) (hF : HostFacts G C) (B : Nat) :
    ProverX64V3Clmul.Shim.CpuProvePreGot (@callRepr L) (wrt B) stackX σK wInput wProgram bl wInput.rho (mK ws G C) := by
  refine ⟨rtK hF B, ⟨show (0x40000008#64).toNat % 16 = 8 by decide, rfl⟩, hP.prog _ has_program, fun b hb ↦ live_blocksK (hP.sub b hb), fun b hb i hi hs ↦ ?_, slice_nil,
    ⟨[], fun _ _ ↦ slice_nil, fun _ h ↦ absurd h List.not_mem_nil⟩, rfl, fun j hj ↦ ?_, rfl, fun o ho ↦ ?_,
    ⟨got_objects hF (A := 0x28000500) (by decide) (by decide), got_objects hF (A := 0x28000400) (by decide) (by decide)⟩, show (0x40000008#64).toNat % 16 = 8 by decide⟩
  · have h1 := stack_atK hs
    have h2 := block_at (hP.sub b hb) (ProverAsm.Runtime.inRange_add (a := b.1) hi)
    omega
  · have hz : ∀ j < 6, (ProverAsm.Statement.publicInputWords wInput.input).getD j 0 = 0 := by decide +kernel
    rw [hz j hj]
    have h0 : ProverAsm.Runtime.WordAt (dK ws 0x101008C0 G C) (BitVec.ofNat 64 0x28000640 + BitVec.ofNat 64 (8 * j)) 8 0 := EntryProve.zero_word fun i hi ↦ by
      have e : (BitVec.ofNat 64 0x28000640 + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i).toNat = 0x28000640 + (8 * j + i) := by
        rw [ProverAsm.Runtime.add_ofNat_add, nat_add (by omega)]
      rw [dK_get, e, ite_eq_left (by omega)]
      unfold byteK
      rw [e, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by unfold newHeap; omega), ite_eq_left (by unfold progAt; omega), List.getD_eq_default _ _ (by
        rw [prog_length hP.head]
        unfold progAt
        omega)]
    exact h0.2
  · have key : ∃ A, o.1 = BitVec.ofNat 64 A ∧ 0x28000400 ≤ A ∧ A + o.2 ≤ 0x28000670 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl
      · exact ⟨0x28000500, rfl, by decide, (by decide : 0x28000500 + 296 ≤ 0x28000670)⟩
      · exact ⟨0x28000400, rfl, by decide, (by decide : 0x28000400 + 216 ≤ 0x28000670)⟩
      · exact ⟨0x28000640, rfl, by decide, (by decide : 0x28000640 + 48 ≤ 0x28000670)⟩
    obtain ⟨A, e, h1, h2⟩ := key
    rw [e]
    refine ⟨(after_call hF).mapped (by omega), by unfold NoWrap; rw [nat_ofNat (by omega)]; omega, fun i hi ↦ ⟨free_ownK (by rw [nat_add (by omega)]; omega), fun hs ↦ ?_⟩⟩
    have := stack_atK hs
    rw [nat_add (by omega)] at this
    omega

theorem shared_atK (hF : HostFacts G C) (h : sharedK C q) : q.toNat < 0x10100030 ∨ (0x30000000 ≤ q.toNat ∧ q.toNat < 0x300000A0) := ((after_call (ws := []) hF).held hF (.inl h)).2

theorem blocks_offK (hF : HostFacts G C) {b : HeapBlock} (hb : b ∈ callerBlocks) : ¬ Meets (sharedK C) b := fun ⟨p, hp, hin⟩ ↦ by
  have h1 := shared_atK hF hp
  have h2 := block_at hb hin
  omega

theorem image_K (hF : HostFacts G C) : CallImage proveImageAll σK tbP (C scratchDtpoffLabel) stackX 0 (fun _ ↦ False) 0 0 (mK ws G C) :=
  (after_call hF).image hF (m := mK ws G C) rfl rfl fun q hq ↦ by
    have := stack_atK hq
    omega

/-- **No byte that the image fixes is held.** -/
theorem fixed_offK (hF : HostFacts G C) {r : BitVec 64 × Nat} (hr : r ∈ proveImageAll.fixed) (hq : InRange r.1 r.2 q) : ¬ callMine stackX (mK ws G C) q ∧ ¬ HeldMem σK (sharedK C) q := by
  have I := image_K (ws := ws) hF
  have hlt : q.toNat < 0x5000000 := by
    obtain ⟨A, e, h⟩ := EntryProve.region_at hF (List.mem_append_left _ hr)
    rw [e] at hq
    have := rgN hq (by omega)
    omega
  have wr : ¬ InRegions (proveImageAll.writable ++ proveImageAll.cells tbP) q := fun ⟨w, hw, h⟩ ↦ (List.mem_append.1 hw).elim
    (fun hw ↦ I.link.off r hr w hw q hq h) fun hw ↦ I.held.cellsOff r (List.mem_append_left _ hr) w hw q hq h
  refine ⟨fun h ↦ by have := mine_atK h; omega, fun h ↦ ?_⟩
  rcases ((after_call (ws := ws) hF).held hF h).1 with ((h | h) | h) | ⟨b, hb, -, h⟩
  · have := ColdCaller.mem_at hF h
    omega
  · exact wr (stat_image h)
  · rcases table_facts (tb := tbP) (m := mS G C) (dlog hF) h with h | ⟨b, hb, h⟩
    · exact wr h
    · have := ColdFill.live_at hb h
      omega
  · have := ColdFill.live_at hb h
    omega

theorem sharedCallK (hP : Shaped L ws bl) (hF : HostFacts G C) :
    SharedCall (@callRepr L) tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel) σK (mK ws G C) (sharedK C) stackX σK wProgram bl (mK ws G C) where
  shared := ⟨(after_call hF).shared hF rfl, fun p hp ↦ by
    have h := ((after_call (ws := ws) hF).held hF hp).2
    exact ⟨fun hs ↦ by have := stack_atK hs; omega, fun o ho hx ↦ by have := object_atK ho hx; omega⟩⟩
  inputs := ⟨fun b hb ↦ blocks_offK hF (hP.sub b hb), [], fun _ _ ↦ slice_nil, fun _ h ↦ absurd h List.not_mem_nil⟩
  hole := (after_call hF).hole
  image := image_K hF
  off := fun q h ⟨r, hr, hq⟩ ↦ h.elim (fixed_offK (ws := ws) hF hr hq).1 (fixed_offK (ws := ws) hF hr hq).2
  live := fun q h b hb hx ↦ by
    have h1 := mine_atK h
    have h2 := (after_call (ws := ws) hF).live_at hb hx
    omega

/-- The memory that the records' runs share at the call, with `TABLES`' buffers: it is the one of the call's state. -/
theorem callMem_cold (hF : HostFacts G C) : callMem tbP (memC C) none (dK ws 0x101008C0 G C) = sharedK C := by
  have hb : gPowBlocks (dK ws 0x101008C0 G C) = [(BitVec.ofNat 64 0x10000020, 0x80000), (BitVec.ofNat 64 0x10080030, 0x80000)] := (gPowBlocks_same fun i hi ↦ by
    have := static_low hF two_statics.2.1 (q := addrOf gPowTablesLabel + BitVec.ofNat 64 i) (ProverAsm.Runtime.inRange_add hi)
    exact (after_call hF).same _ (free_ownC (by omega)) (by unfold Args; omega)).trans (tables_at hF).2.2
  funext q
  apply propext
  unfold callMem sharedK sharedMem withTables
  rw [hb]
  unfold memC
  tauto

/-! ## At the call of `prove_execution` -/

section
variable (H : OneCold ws G C σ d)
include H

theorem liveY {b : BitVec 64 × Nat} : b ∈ σ.live ↔ b = (BitVec.ofNat 64 bcP, 4) ∨ b ∈ σK.live := by
  rw [H.live b]
  show b ∈ [(BitVec.ofNat 64 (0x101008C0 + 16), 4)] ∨ _ ↔ _
  rw [List.mem_singleton]

theorem bc_ownY (h : InRange (BitVec.ofNat 64 bcP) 4 q) : σK.own q := by
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists h
  exact H.from' (BitVec.ofNat 64 bcP, 4) (List.mem_singleton.2 rfl) i hi

theorem sameY (h1 : ¬ σK.own q) (h2 : q.toNat < exP ∨ 0x3FFFFDA0 ≤ q.toNat) : (dX d).get? q = (dK ws 0x101008C0 G C).get? q := (outX (fun h ↦ h1 (bc_ownY H h)) h2).trans (H.same q h1)

theorem keptY : Kept (dK ws 0x101008C0 G C) (dX d) := fun q hq ↦ keptX q (H.kept q hq)

theorem ownY_same (h : σ.own q) : (dX d).get? q = d.get? q := by
  have h1 := ownK (H.own q h)
  refine outX (fun hq ↦ ?_) (by omega)
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
  exact H.apart.1 _ ((liveY H).2 (.inl rfl)) i hi h

/-- **The state at `prove_execution`'s entry is one of the process.** -/
theorem afterY (hF : HostFacts G C) : After G C σ (dX d) where
  inv := ⟨_, H.inv.frame fun p hp ↦ ownY_same H hp⟩
  apart := ⟨H.apart.1, H.apart.2.1, fun b hb ↦ ⟨fun i hi ↦ keptX _ ((H.apart.2.2 b hb).1 i hi), (H.apart.2.2 b hb).2⟩⟩
  got := ⟨fun l hl ↦ ⟨(H.got.1 l hl).1.of_agree fun i hi ↦ by
      have := slot_low hF hl hi
      exact outX (fun hx ↦ by have := ExecutionEntry.bc_at hx; omega) (.inl (by omega)), (H.got.1 l hl).2⟩, H.got.2⟩
  own q h := (after_call (ws := ws) (G := G) hF).own q (H.own q h)
  live b hb := by
    rcases (liveY H).1 hb with rfl | hb
    · exact .inr fun q hq ↦ (after_call (ws := ws) (G := G) hF).own q (bc_ownY H hq)
    · exact (after_call (ws := ws) (G := G) hF).live b hb
  old b hb := (liveY H).2 (.inr ((after_call (ws := ws) (G := G) hF).old b hb))
  threads := ⟨H.threads.1.trans rfl, H.threads.2.trans rfl⟩
  same q h1 h2 := (sameY H (fun h ↦ h1 ((after_call (ws := ws) (G := G) hF).own q h)) (by unfold Args at h2; omega)).trans ((after_call hF).same q h1 h2)
  below q := by
    refine ⟨fun h ↦ ?_, fun h ↦ keptY H q (((after_call hF).below q).2 h)⟩
    by_contra hc
    rw [sameY H (free_ownK (by omega)) (.inr (by omega)), dK_get, ite_eq_right hc] at h
    cases h

theorem rtY (hF : HostFacts G C) : RtPre (wrt B) (stackX - 1024) σ (mX d) := ((afterY H hF).rt hF (m := mX d) rfl (R := 0x3FFFFC08) rfl (by decide) (by decide) B).1

theorem progY (hP : Shaped L ws bl) (hF : HostFacts G C) : (@callRepr L).programAt (dX d) (BitVec.ofNat 64 progAt) wProgram bl := by
  refine ProgramRepr.programAt_copy (hP.prog _ (has_program (bp := 0x101008C0) (G := G) (C := C))) (fun i hi ↦ ?_) fun b hb i hi ↦ ?_
  · have e : (BitVec.ofNat 64 progAt + BitVec.ofNat 64 i).toNat = 0x28000400 + i := nat_add (A := 0x28000400) (by omega)
    exact sameY H (free_ownK (by omega)) (.inl (by omega))
  · obtain ⟨-, hn, -⟩ := heapK (ws := ws) hF
    have hq := block_at (hP.sub b hb) (ProverAsm.Runtime.inRange_add (a := b.1) hi)
    exact sameY H (hn.1 b (live_blocksK (hP.sub b hb)) i hi) (.inl (by omega))

theorem exPreY {Block : Type} (hP : Shaped L ws bl) (hF : HostFacts G C) :
    ProveExecutionFreedPre (@callRepr L) (runRepr Block) (wrt B) (stackX - 1024) σ wInput wProgram bl (run0 Block) lanes0 [(BitVec.ofNat 64 bcP, 4)] [] wInput.rho (mX d) := by
  have hpre := preK (ws := ws) (G := G) (C := C) hP hF B
  have E := afterY H hF
  have hblk : ∀ b ∈ bl ++ [(BitVec.ofNat 64 bcP, 4)] ++ [], b ∈ σ.live := fun b hb ↦ by
    rw [List.append_nil] at hb
    exact (List.mem_append.1 hb).elim (fun hb ↦ (liveY H).2 (.inr (live_blocksK (hP.sub b hb)))) fun hb ↦ (liveY H).2 (.inl (List.mem_singleton.1 hb))
  refine ⟨⟨rtY H hF, ⟨(by decide : (0x3FFFFC08#64).toNat % 16 = 8), rfl⟩, progY H hP hF, execAtX, lanesAtX, hblk, fun b hb i hi hs ↦ ?_, fun j hj ↦ ?_, rfl, CallInput.rate_ok.1, CallInput.rate_ok.2, fun o ho ↦ ?_⟩, ?_, ?_, fun b hb i hi o ho hx ↦ ?_, ?_⟩
  · have := E.live_at (hblk b hb) (ProverAsm.Runtime.inRange_add (a := b.1) (Nat.lt_of_lt_of_le hi (Nat.le_refl _)))
    have := stackMx hs
    omega
  · have h := hpre.2.2.2.2.2.2.2.2.1 j hj
    refine (wordOf_congr fun i hi ↦ ?_).trans h
    have e : (BitVec.ofNat 64 0x28000640 + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i).toNat = 0x28000640 + (8 * j + i) := by
      rw [ProverAsm.Runtime.add_ofNat_add, nat_add (by omega)]
    exact sameY H (q := BitVec.ofNat 64 0x28000640 + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i) (free_ownK (by omega)) (.inl (by omega))
  · have hb := (by unfold NoWrap; decide : ∀ o ∈ [((BitVec.ofNat 64 0x28000500, 296) : BitVec 64 × Nat), (BitVec.ofNat 64 0x28000400, 216), (BitVec.ofNat 64 exP, 296), (BitVec.ofNat 64 laP, 24),
      (BitVec.ofNat 64 0x28000640, 48)], NoWrap o.1 o.2) o ho
    refine ⟨fun i hi ↦ ?_, hb, fun i hi ↦ ⟨fun hw ↦ ?_, fun hs ↦ ?_⟩⟩
    all_goals have h1 := objMx ho (ProverAsm.Runtime.inRange_add (a := o.1) hi)
    · exact (E.below _).2 (by omega)
    · have := ownK (H.own _ hw)
      omega
    · have := stackMx hs
      omega
  · show [((BitVec.ofNat 64 exP, 296) : BitVec 64 × Nat), (BitVec.ofNat 64 laP, 24), (BitVec.ofNat 64 0x28000500, 296)].Pairwise _
    unfold Apart
    decide
  · intro o ho
    have h : o ∈ [((BitVec.ofNat 64 exP, 296) : BitVec 64 × Nat), (BitVec.ofNat 64 laP, 24), (BitVec.ofNat 64 0x28000500, 296)] := ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> exact got_objects hF (by decide) (by decide)
  · rw [List.append_nil] at hb
    obtain rfl := List.mem_singleton.1 hb
    have h1 := ExecutionEntry.bc_at (ProverAsm.Runtime.inRange_add (a := BitVec.ofNat 64 bcP) hi)
    dsimp only at hx ⊢
    have h2 := objMx (d := d) (o := o) (by
      have h : o ∈ [((BitVec.ofNat 64 exP, 296) : BitVec 64 × Nat), (BitVec.ofNat 64 laP, 24), (BitVec.ofNat 64 0x28000500, 296)] := ho
      show o ∈ [((BitVec.ofNat 64 0x28000500, 296) : BitVec 64 × Nat), (BitVec.ofNat 64 0x28000400, 216), (BitVec.ofNat 64 exP, 296), (BitVec.ofNat 64 laP, 24), (BitVec.ofNat 64 0x28000640, 48)]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      tauto) hx
    omega
  · exact List.nodup_singleton _

theorem held_atY (hF : HostFacts G C) (h : HeldMem σ (sharedK C) q) : HeldMem σK (sharedK C) q := by
  rcases h with h | ⟨b, hb, hm, hq⟩
  · exact .inl h
  · rcases (liveY H).1 hb with rfl | hb
    · obtain ⟨p, hp, hin⟩ := hm
      have := shared_atK hF hp
      have := ExecutionEntry.bc_at hin
      omega
    · exact .inr ⟨b, hb, hm, hq⟩

/-- The bytes that the run from the call of `cpu::prove` may write. -/
abbrev zoneK (ws : List Nat) (G C : Label → Nat) (p : BitVec 64) : Prop := callMine stackX (mK ws G C) p ∨ HeldMem σK (sharedK C) p

theorem segY : RunSeg (zoneK ws G C) σK (mK ws G C) σ (mX d) where
  own q h := .inl (H.own q h)
  live b hb q hq := by
    rcases (liveY H).1 hb with rfl | hb
    · exact .inl (bc_ownY H hq)
    · exact .inr (.inr ⟨b, hb, hq⟩)
  gone q h := by
    refine .inr (.inl ?_)
    by_contra hc
    have hs : ((dK ws 0x101008C0 G C).get? q).isSome := by
      have hc : ¬ ((dK ws 0x101008C0 G C).get? q).isNone := hc
      cases hv : (dK ws 0x101008C0 G C).get? q with
      | none => rw [hv] at hc; exact absurd rfl hc
      | some _ => rfl
    have h1 := keptY H q hs
    have h : ((dX d).get? q).isNone := h
    cases hv : (dX d).get? q with
    | none => rw [hv] at h1; cases h1
    | some _ => rw [hv] at h; cases h
  same q h := by
    have h1 : ¬ σK.own q := fun ho ↦ h (.inl ho)
    refine sameY H h1 ?_
    by_contra hc
    exact h (.inr (.inr (.inr (.inl (.inl (stack_zoneK (by omega)))))))
  hole p hp h := by
    have hp : 2 ^ 62 ≤ p.toNat := hp.1
    show ((dX d).get? p).isNone
    rw [sameY H (free_ownK (by omega)) (.inr (by omega))]
    exact h

omit H in
theorem obj_zoneK {o : BitVec 64 × Nat} (ho : o ∈ [(reg (mX d) .rdi, 296), (reg (mX d) .rsi, 216), (reg (mX d) .rdx, 296), (reg (mX d) .rcx, 24), (reg (mX d) .r8, 48)]) (h : InRange o.1 o.2 q) :
    zoneK ws G C q := by
  have h1 := objMx ho h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl
  · exact .inl (.inr ⟨(0x28000500#64, 296), List.mem_cons_self, h⟩)
  · exact .inl (.inr ⟨(0x28000400#64, 216), List.mem_cons_of_mem _ List.mem_cons_self, h⟩)
  · have := rgN (A := exP) (n := 296) h (by decide)
    exact .inl (.inl (stack_zoneK (by omega)))
  · have := rgN (A := laP) (n := 24) h (by decide)
    exact .inl (.inl (stack_zoneK (by omega)))
  · exact .inl (.inr ⟨(0x28000640#64, 48), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), h⟩)

theorem entryY {Block : Type} (hP : Shaped L ws bl) (hF : HostFacts G C) :
    @SharedEntry _ _ _ L (runRepr Block) (wrt B) tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel) σK (mK ws G C) (zoneK ws G C) σK (mK ws G C) (stackX - 1024) σ (sharedK C) wInput
      wProgram bl (run0 Block) lanes0 [(BitVec.ofNat 64 bcP, 4)] [] wInput.rho (mX d) := by
  have objs : ∀ {o : BitVec 64 × Nat}, o ∈ [(reg (mX d) .rdi, 296), (reg (mX d) .rdx, 296), (reg (mX d) .rcx, 24)] ∨ o ∈ [(reg (mX d) .rsi, 216), (reg (mX d) .r8, 48)] →
      o ∈ [(reg (mX d) .rdi, 296), (reg (mX d) .rsi, 216), (reg (mX d) .rdx, 296), (reg (mX d) .rcx, 24), (reg (mX d) .r8, 48)] := fun {o} h ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    tauto
  refine ⟨exPreY H hP hF, ⟨(after_call hF).shared_step hF (afterY H hF) rfl, fun p hp ↦ ?_⟩, fun b hb ↦ ?_, ⟨segY H, fun q hq ↦ ?_⟩, fun q ⟨o, ho, hq⟩ ↦ .inl (.inr (.inr (.inr (obj_zoneK (objs (.inr ho)) hq)))),
    fun q hq ↦ .inr (.inr (.inr (.inr (held_atY H hF hq))))⟩
  · have h := ((afterY H hF).held hF hp).2
    exact ⟨fun hs ↦ by have := stackMx hs; omega, fun o ho hx ↦ by have := objMx ho hx; omega⟩
  · rw [List.append_nil] at hb
    rcases List.mem_append.1 hb with hb | hb
    · exact blocks_offK hF (hP.sub b hb)
    · obtain rfl := List.mem_singleton.1 hb
      intro ⟨p, hp, hin⟩
      have := shared_atK hF hp
      have := ExecutionEntry.bc_at hin
      omega
  · rcases hq with hq | ⟨o, ho, hq⟩
    · have := stackMx hq
      exact .inr (.inr (.inr (.inl (.inl (stack_zoneK (by omega))))))
    · exact .inr (.inr (.inr (obj_zoneK (objs (.inl ho)) hq)))

/-- **The process has no pool at this state.** -/
theorem given_cold (hP : Shaped L ws bl) (hF : HostFacts G C) : PoolGiven (wrt B) σ tbP (C scratchDtpoffLabel) bl (mX d) (scK C) (some 2) := by
  have E := afterY H hF
  have I := E.image hF (m := mX d) (S := stackX - 1024) rfl rfl fun q hq ↦ by
    have := stackMx hq
    omega
  have hlive : ∀ r ∈ imageList tbP, Mapped (mX d).dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → ¬ σ.own q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := fun r hr ↦
    let ⟨h1, h2⟩ := (List.mem_append.mp hr).elim (I.held.held r) (I.held.cells r)
    ⟨h1, fun q hq ↦ ⟨(h2 q hq).1, (h2 q hq).2.1⟩⟩
  have hin : ∀ r ∈ imageRegions proveImage tbP, r ∈ imageList tbP := fun r hr ↦ (List.mem_append.mp hr).elim (fun h ↦ List.mem_append_left _ (prove_sub_all.all h)) fun h ↦ List.mem_append_right _ (prove_sub_all.cells tbP h)
  have hR := rtY (B := B) H hF
  refine ⟨by decide, scratchEmpty, rfl, (coldC (B := B) hF).later (I.imageLink (ProverAsm.Witness.EntryProve.path_ne hF)).prove ⟨hR.2.1, hR.2.2.1, hR.2.2.2.2.1⟩ E.threads.1 E.hole (E.pool hF rfl I).poolReady.tls (fun q ⟨r, hr, hq⟩ ↦ ?_) (fun q ⟨r, hr, hq⟩ _ _ ↦ ?_),
    (entryY (Block := Unit) (B := B) H hP hF).coldCaller (image_K hF) (fun q hz ⟨r, hr, hq⟩ ↦ hz.elim (fixed_offK (ws := ws) hF hr hq).1 (fixed_offK (ws := ws) hF hr hq).2) fun r hr q hq ↦ ((hlive r hr).2 q hq).2⟩
  · exact ⟨BarFix.mapped (hlive r (hin r hr)).1 hq, (hlive r (hin r hr)).2 q hq⟩
  · have := imageC hF ⟨r, hin r hr, hq⟩
    exact E.same q (free_ownC (by omega)) (by unfold Args; omega)

/-- **`AtProveExecution` holds at this state**, before the pool's first use. -/
theorem entry_cold {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} (hC : ∀ p h i, C₀.executeWith p h i = (.ok (run0 Block), lanes0)) (hP : Shaped L ws bl) (hF : HostFacts G C) :
    @AtProveExecution L _ Block C₀ (bK ws G C B) tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel) (callMem tbP (memC C) none) wInput σK wProgram bl (mK ws G C) σ (run0 Block) lanes0
      [(BitVec.ofNat 64 bcP, 4)] [] (mX d) (some 2) 1 0 0 (scK C) := by
  have hmade : StartProgram wInput wProgram := (ProverX64V3Clmul.Shim.startProgram_iff CallInput.valid_input).2 ⟨spelled, program_of⟩
  have e := exPreY (Block := Block) (B := B) H hP hF
  have E := afterY H hF
  obtain ⟨C₁, hC₁, ho₁⟩ := callees_one (Block := Block) (run0 Block) lanes0
  obtain ⟨prog, κ, img, steps, hk⟩ := (model0 hC₁ ho₁).known wProgram (run0 Block) lanes0 hmade (hC₁ _ _ _)
  refine {
    prove := {
      made := hmade
      pre := preK hP hF B
      shared := by
        show SharedCall _ _ _ _ _ _ (callMem tbP (memC C) none (dK ws 0x101008C0 G C)) _ _ _ _ _
        rw [callMem_cold hF]
        exact sharedCallK hP hF
      places := {
        progRes := .inl (by decide : (0x28000400#64).toNat + 216 ≤ (0x28000500#64).toNat)
        pubRes := .inr (by decide : (0x28000500#64).toNat + 296 ≤ (0x28000640#64).toNat)
        pubProg := .inr (by decide : (0x28000400#64).toNat + 216 ≤ (0x28000640#64).toNat)
        progGot := got_objects hF (A := 0x28000400) (by decide) (by decide)
        pubGot := got_objects hF (A := 0x28000640) (by decide) (by decide)
        live := fun b hb q hq ↦ by
          have h1 := (after_call (ws := ws) hF).live_at hb hq
          refine ⟨fun h ↦ by have := stack_atK h; omega, fun h ↦ ?_, fun h ↦ ?_⟩
          · have := object_atK (ws := ws) (G := G) (C := C) (o := (0x28000400#64, 216)) (List.mem_cons_of_mem _ List.mem_cons_self) h
            omega
          · have := object_atK (ws := ws) (G := G) (C := C) (o := (0x28000640#64, 48)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) h
            omega } }
    ran := hC _ _ _
    entry := ⟨sharedK C, ?_⟩
    call := {
      known := ⟨2, E.topology hF⟩
      fresh := fun b hb hm ↦ ?_
      rsp := (by decide : (0x3FFFFC08#64 : BitVec 64) = 0x40000008#64 - BitVec.ofNat 64 1024)
      res := rfl
      prog := rfl
      pub := rfl
      exec := (by decide : (0x3FFFFC60#64 : BitVec 64) = 0x40000008#64 - BitVec.ofNat 64 1024 + BitVec.ofNat 64 88)
      lanes := (by decide : (0x3FFFFD88#64 : BitVec 64) = 0x40000008#64 - BitVec.ofNat 64 1024 + BitVec.ofNat 64 384) }
    tables := E.tables hF
    sizes := runSizes_of hk (progY H hP hF) (fun b hb ↦ by
      obtain ⟨-, h, -⟩ := heapK (ws := ws) (G := G) (C := C) hF
      exact (h.2.2 b (live_blocksK (hP.sub b hb))).2.1) execAtX
    pool := E.pool hF rfl (E.image hF (m := mX d) rfl rfl fun q hq ↦ by
      have := stackMx hq
      omega)
    given := given_cold H hP hF }
  · show SharedEntry _ _ _ _ _ _ _ (fun p ↦ callMine stackX (mK ws G C) p ∨ HeldMem σK (callMem tbP (memC C) none (dK ws 0x101008C0 G C)) p) _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rw [callMem_cold hF]
    exact entryY H hP hF
  · rw [List.append_nil] at hm
    obtain rfl := List.mem_singleton.1 hm
    have h1 := block_at (hP.sub _ hb) (ProverAsm.Runtime.inRange_self (a := BitVec.ofNat 64 bcP) (by decide))
    have h2 : (BitVec.ofNat 64 bcP).toNat = bcP := by decide
    omega

end

end

/-! ## On the host -/

attribute [local instance high] ProverAsm.Model.End.Repr.shimShape
attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **The premises at the state `mX d`** before the pool's first use, for each answer of the library to the request of the last block. -/
theorem entry_at_cold (Block : Type) {σ : RtState} {d : DataMem} (H : OneCold shimWords slotsH cellsH σ d) :
    ∃ (C : Callees (EntryTypes RunTrace Block)) (Rel : OnceRel RunTrace Block) (cd : Nat) (r : Nat → MachineState),
      EntryPremises C Rel ((bK shimWords slotsH cellsH libBudget).addOwn InHole) wInput tbP (tbP + addrOf workerIdDtpoffLabel) offH (callMem tbP (memC cellsH) none) workerStack 0 cd (σK.addOwn InHole) wProgram shimBlocks
        (mK shimWords slotsH cellsH) (σ.addOwn InHole) (run0 Block) lanes0 [(BitVec.ofNat 64 0x101008D0, 4)] [] (mX d) (some 2) 1 0 0 (scK cellsH) r 0 := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, cd, Sw, P, -⟩ := call_premises CallerCall.shaped_shim
  obtain ⟨C₀, hC, ho⟩ := callees_one (Block := Block) (run0 Block) lanes0
  have A := entry_cold (B := libBudget) H hC CallerCall.shaped_shim hostFacts2
  have hole : ∀ {d : DataMem}, HoleUnmapped d → NoneOf InHole d := fun h q hq ↦ Option.isNone_iff_eq_none.mp (h q hq)
  obtain ⟨t, ht, h0⟩ := ProverX64V3Clmul.DispKit.trace_exists (fun _ h ↦ False.elim h) ⟨mX d, Kraken.label! ProverAsm.Contract.Prove.proveExecutionLabel⟩
  have L := library_hole offH
  exact ⟨C₀, _, cd, t, {
    code := runCode P.list P.more P.execution
    list := P.list
    more := P.more
    link := { P.link with claim := EntryProve.claim_wrap hostFacts2, gPow := LaterCall.vtable_wrap hostFacts2, high := fun _ ↦ EntryProve.fixed_high hostFacts2 }
    secs := P.secs
    library := ⟨L.1, L.2, (by decide : 1312 + 128448 ≤ FirstCall.stackX), (by decide : 2 * 1312 + 9936 ≤ FirstCall.stackX), (by decide : 0 + 1696 ≤ FirstCall.stackX), (by decide : 1312 + 51888 ≤ 1312 + 68848)⟩
    worker := Nat.le_refl _
    hole := holeOff_lib
    model := input0 hC ho
    entry := A.addOwn (hole A.prove.shared.hole) (hole A.pool.hole)
    trace := ht
    base := by rw [h0]; rfl
    start := h0
    valid := CallInput.valid_input
    rate := CallInput.rate_ok }⟩

/-- **All premises of a row from the entry of `prove_execution` hold together before the pool's first use**, for C8.01, C9.11:toKeccak, C9.12:proveEntry and C9.17:pcsEntry: no pool is set up, and the detected number of threads is
two. -/
theorem fromExecution_cold (Block : Type) :
    ∃ (C : Callees (EntryTypes RunTrace Block)) (Rel : OnceRel RunTrace Block) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off : Nat) (Hm : DataMem → BitVec 64 → Prop) (Sw So cd : Nat) (σ0 : RtState)
      (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) (σ : RtState) (e : Execution (EntryTypes RunTrace Block)) (ks : Blocks) (ebl kbl : List HeapBlock) (mx : MachineData) (sc : Scratches)
      (r : Nat → MachineState), b.rt = holeLib ∧ EntryPremises C Rel b wInput tb cell off Hm Sw So cd σ0 program bl m σ e ks ebl kbl mx (some 2) 1 0 0 sc r 0 ∧ PoolAtStart (some 2) σ 1 0 0 cell sc mx.dmem := by
  obtain ⟨σ, d, H⟩ := one_cold (ws := shimWords) (G := slotsH) (C := cellsH) hostFacts2
  obtain ⟨C, Rel, cd, r, h⟩ := entry_at_cold Block H
  exact ⟨C, Rel, _, _, _, _, _, _, _, cd, _, _, _, _, _, _, _, _, _, _, _, r, rfl, h, h.entry.pool.poolReady⟩

/-- **The premises of C11.09 hold together before the pool's first use.** -/
theorem inExecution_cold : ∃ (cd : Nat) (x : ProverAsm.Statement.Input) (rt : Runtime) (S : Nat) (σ : RtState) (tb cell : BitVec 64) (off : Nat) (sc : Scratches) (ebl kbl : List HeapBlock) (mx : MachineData)
    (r : Nat → MachineState), InExecution cd x rt S σ (some 2) 1 0 0 tb cell off sc ebl kbl mx r 0 ∧ ProverAsm.Statement.ValidInput x ∧ x.RateOk := by
  obtain ⟨C, Rel, b, tb, cell, off, Hm, Sw, So, cd, σ0, program, bl, m, σ, e, ks, ebl, kbl, mx, sc, r, -, h, -⟩ := fromExecution_cold Unit
  exact ⟨cd, _, _, _, σ, tb, cell, off, sc, ebl, kbl, mx, r, h.inExecution, h.valid, h.rate⟩

#guard_axioms fromExecution_cold
#guard_axioms inExecution_cold

end ProverAsm.Witness.States
