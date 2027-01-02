import ProverX64V3Clmul.Runtime.Witness.Joint.States.OpeningState
import ProverAsm.Heavy

/-!
# `prove_execution` at its call of `pcs::open`, with two threads

**`opening_at_two`**: all clauses of `OpeningAt` (`Shim/ProveJoin/Rows/ToOpening.lean`) hold together at one state, the whole of `PcsEntry` among them, with a ready pool of two threads whose second worker is there. The process is that of
`BodyState.lean` with the bytes of `OpeningBytes.lean`, on the input of `SmallInput.lean`: the stack has `2 ^ 16` places, and its three levels come from the specification's ladder.

**What it does not show**: that a run of the prover comes to this state. The state is built, and it still holds blocks that the code frees before this call.
-/

namespace ProverAsm.Witness.OpeningCut

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverAsm.Runtime hiding Disp
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows
open ProverAsm.Model.Bus.Stages
open ProverAsm.Statement.Bus (transcriptRun)
open ProverAsm.Statement.Bus.X64 (PsPre)
open ProverAsm.Model.Transcript (ProverState)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Witness.BodyState ProverAsm.Witness.CommitTwo ProverAsm.Witness.SmallInput ProverAsm.Witness.EntryProve ProverAsm.Witness.BusCut
open ProverAsm.Witness.BusTwo hiding At
open ProverAsm.Witness.Commit (Ent w LayOk usizeAt_of)
open ProverAsm.Witness.LaterCall (σL)
open ProverAsm.Witness.Grown hiding At
open ProverAsm.Witness.WarmProve (ThreadFacts scW cellW)
open ProverX64V3Clmul.Shim.ProveJoin.Rows ProverX64V3Clmul.Shim.ProveJoin.Examples
open ProverAsm.Witness.StepState ProverAsm.Witness.TablesCut ProverAsm.Witness.RebuildCut ProverAsm.Witness.ReductionCut
open ProverAsm.Statement.Whir (StackPoint StackClaimsAt pointOf ringBlock)
open ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir
open ProverAsm.Witness.TwoState.OpenTwo (arrayL array_mem array_label array_other apart_array openTables_mem pcsTables_mem jobTables_mem jumps_mem callee_slots open_slots grind_slot once_slot index_mem queries_mem queries_label pcsRo_sub read_open)
open ProverX64V3Clmul.Shim.ProveJoin.BusTables hiding fw
open XmssAsm.Witness (HoldsAt)

set_option maxRecDepth 100000

/-! ## Helpers -/

theorem off_apart {a b p : BitVec 64} {n k : Nat} (h : Apart a n b k) (h1 : NoWrap a n) (h2 : NoWrap b k) (hp : InRange a n p) : ¬ InRange b k p := fun hq ↦ by
  have := (NativeRustcX64.Sym.inRange_iff h1).1 hp
  have := (NativeRustcX64.Sym.inRange_iff h2).1 hq
  unfold Apart at h
  omega

theorem callee_vts [Kraken.Labels] : ∀ v ∈ whirVtables ++ transformVtables ++ rowsVtables ++ fillEqVtables, (v.1, vtableCall, v.2) ∈ proveImageAll.slots ∧ (addrOf v.1, vtableCall + 8) ∈ proveImageAll.fixed := fun v hv ↦
  ⟨callee_slots v hv, read_fixed (l := (v.1, vtableCall + 8)) (open_read v (List.mem_cons_of_mem _ (by simp only [List.append_assoc, List.mem_append] at hv ⊢; exact .inr hv)))⟩

theorem first_vts [Kraken.Labels] : ∀ v ∈ openVtables, (v.1, vtableCall, v.2) ∈ proveImageAll.slots ∧ (addrOf v.1, vtableCall + 8) ∈ proveImageAll.fixed := fun v hv ↦
  ⟨open_slots v hv, read_fixed (l := (v.1, vtableCall + 8)) (open_read v (List.mem_cons_of_mem _ (by simp only [List.append_assoc, List.mem_append]; exact .inl hv)))⟩

theorem grind_vts [Kraken.Labels] : ∀ v ∈ [(TranscriptTier.grindVtableLabel, TranscriptTier.grindClaimSym)], (v.1, vtableCall, v.2) ∈ proveImageAll.slots ∧ (addrOf v.1, vtableCall + 8) ∈ proveImageAll.fixed := fun v hv ↦
  ⟨grind_slot v hv, by rw [List.mem_singleton.1 hv]; exact fix_grind.2⟩

theorem once_file : (claimOnceVtableLabel, vtableCallMut, claimOnceClosureLabel) ∈ proveImageAll.slots := once_slot (claimOnceVtableLabel, claimOnceClosureLabel) List.mem_cons_self

section
variable [Host] [End] {G C : Label → Nat} {σ : RtState} {d : DataMem} {W : Witness} {z : List E × E} {ps : ProverState} {sp : Sponge} {q : List K} {s : BusState} {xi : E} {chi : List E} {r : E} {o : ProverAsm.Model.Orch.OutputClaim}
  {sp4 sp5 : Sponge} {bytes b3 : List UInt8} {ret : Nat} {g : Nat → UInt64} {op : ProverAsm.Model.KeccakGkr.Opening}

variable (P : Now G C σ d W z ps sp q s xi chi r o sp4 bytes ret g op sp5 b3)
include P

local notation "dP" => dmP d W z ps sp q s xi chi r o bytes ret g op sp5 b3
local notation "mP" => mB (regsO' (nP W z ps sp s xi chi r)) (dmP d W z ps sp q s xi chi r o bytes ret g op sp5 b3)
local notation "aP" => argsO W z ps sp q s xi chi r op sp5 (ps.proof ++ (bytes ++ b3))

/-! ### The entry of `pcs::open` -/

omit P in
/-- A byte that `grind` reads besides its state. -/
theorem grind_at {p : BitVec 64} (h : TranscriptTier.GrindShared pE wE 2 (tbE 0) cellW dP p) : DispatchReads pE wE 2 cellW dP p ∨ InRange itR.1 itR.2 p := by
  rcases h with (h | h | h | h) | h | h
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr (.inl h))))
  · exact .inl (.inr (.inr (.inr (.inr h))))
  · exact .inr h

/-- Such a byte is none of an object that is off the stack. -/
theorem Now.grindOff {x : BitVec 64 × Nat} {p : BitVec 64} (hx : LowStack.Out sizesP x ∨ Fix x) (hq : InRange x.1 x.2 p) : ¬ TranscriptTier.GrindShared pE wE 2 (tbE 0) cellW dP p := fun h ↦ by
  have L := P.low
  rcases grind_at h with h | h
  · exact (L.ok (hx.imp_right .inr) hq).work (.inl h)
  · rcases hx with hx | hx
    · have a := L.outApart hx (.inl rfl)
      exact off_apart a (L.outWrap hx) (L.wrapOf (.inr (.inl rfl))).1 hq h
    · have a := L.base.task_apart hx
      exact off_apart a (L.wrapOf (.inr (.inl rfl))).1 (L.wrapOf (.inr (.inr hx))).1 h hq

/-- **The callees' needs.** -/
theorem Now.callees {rs : List (BitVec 64 × Nat)} (hr : ∀ x ∈ rs, LowStack.Out sizesP x) : CalleesPre (sC - 2944) (held σ) 2 pE wE (tbE 0) cellW (openTables ++ pcsOpenTables) (rs ++ (scW C).regions 2) mP := by
  have L := P.low
  have hF := P.proc.hF
  have hT := P.proc.hT
  have hts := open_tables
  have hx := L.base.index (index_mem _ List.mem_cons_self)
  unfold CalleesPre
  refine ⟨L.panic fun r h ↦ .inl (hr r h), (L.base.file.table _ ProverAsm.Witness.TwoState.rc_table).1, L.tables hts, fun r h t ht ↦ ?_, L.base.rodata fun r h ↦ ?_, ?_, ?_, hx.1, hx.2.2, L.base.inTask, fun p hp ↦ ⟨fun ⟨r, h, hin⟩ ↦ ?_, ?_⟩⟩
  · have hm : ((Kraken.label! t.1).toBitVec, t.2.length) ∈ tableRegions ((openTables ++ pcsOpenTables) ++ calleeTables) := List.mem_map_of_mem ht
    rcases List.mem_append.1 h with h | h
    · exact L.outApart (hr r h) (.inr (fix_t _ hm))
    · exact ProverAsm.Witness.TwoState.scratch_read hT h (ProverAsm.Witness.TwoState.read_tables hF (fun t h ↦ (hts t h).1) _ hm)
  · rcases List.mem_append.1 h with h | h
    · exact .inl (fix_t _ h).2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact .inr rfl
      · exact .inl (table_fixed ProverAsm.Witness.TwoState.rc_table)
      · exact .inl fix_grind.2
  · exact L.base.vtables grind_vts (TranscriptTier.grindVtableLabel, TranscriptTier.grindClaimSym) (List.mem_singleton_self _)
  · exact L.base.vtables callee_vts
  · rcases List.mem_cons.1 h with rfl | h
    · rcases grind_at hp with h1 | h1
      · exact L.stackAt hin (L.workAt (.inl h1))
      · exact L.stackAt hin (L.far (.inr (.inl rfl)) h1)
    rcases List.mem_append.1 h with h | h
    · exact P.grindOff (.inr (fix_t r h)) hin hp
    rcases List.mem_append.1 h with h | h
    · exact P.grindOff (.inl (hr r h)) hin hp
    · rcases grind_at hp with h1 | h1
      · exact (L.base.workAt (.inl h1)).2.2.2 ⟨r, h, hin⟩
      · exact (L.base.task_ok h1).regs ⟨r, h, hin⟩
  · rcases grind_at hp with h1 | h1
    · exact (L.base.workAt (.inl h1)).2.1
    · exact (L.base.task_ok h1).own

theorem Now.queries : QueriesAt dP := fun k hk ↦ by
  obtain ⟨h1, h2, h3⟩ := queries_mem k (List.mem_range.mpr hk)
  exact ⟨P.proc.now.file.slot (queriesTableLabel, 16 * k, (querySlot k).1) h1, ProverAsm.Bus.X64.wordAt_of_usizeAt (usizeAt_of (P.proc.now.file.part (queriesTableLabel, 16 * k + 8, w (querySlot k).2.length) h2) h3)⟩

theorem Now.mu : W.layout.stackLog = 16 ∧ W.layout.stackLanes = 50 := mu_of P.vals.base.honest

theorem Now.array_eq : (aP).queryArray = (addrOf arrayL, 24) := by
  have h : querySlot (PcsOpen.slotIdx 16 1) = (arrayL, [223, 56, 30]) := by decide +kernel
  show (addrOf (querySlot (PcsOpen.slotIdx W.layout.stackLog 1)).1, 8 * (querySlot (PcsOpen.slotIdx W.layout.stackLog 1)).2.length) = _
  rw [P.mu.1, h]
  rfl

theorem Now.array : QueryArrayPre (held σ) 2 pE wE (tbE 0) cellW (scW C) aP dP := by
  have L := P.low
  have hF := P.proc.hF
  obtain ⟨n1, -, -, -, -, -, n7, n8⟩ := array_other
  unfold QueryArrayPre
  rw [P.array_eq]
  refine ⟨?_, (L.reg (.inr (.inr fix_array))).2.2, fun t ht ↦ ?_, fun p hp ↦ ⟨P.grindOff (.inr fix_array) hp, fun h ↦ (L.ok (.inr (.inr fix_array)) hp).work (.inr h),
    fun _ h ↦ ProverAsm.Witness.TwoState.free_ro hF (.inr ⟨arrayL, ⟨array_label, n8, n7⟩, ProverAsm.Witness.TwoState.win_of0 hF array_label (show 24 ≤ 0x4000 by decide) hp⟩) h⟩⟩
  · obtain ⟨e, -, -⟩ := ProverAsm.Witness.TwoState.part_at hF array_label (o := 0) (n := 24) (by decide)
    rw [show addrOf arrayL + BitVec.ofNat 64 0 = addrOf arrayL from BitVec.add_zero _] at e
    dsimp only
    rw [e]
    unfold ProverAsm.Witness.ImageWindows.idxAddr
    omega
  · have hm := openTables_mem t ht
    exact (apart_array hF (ProverAsm.Witness.TwoState.table_label hm) (n1 t (List.mem_append_left _ ht)) (ProverAsm.Witness.ImageWindows.prove_fits.tables t hm)).symm

/-- The regions of the call, off its stack. -/
theorem Now.rs_out : ∀ x ∈ (aP).regions ++ (aP).owned ++ [(aP).oodBlock dP] ++ (aP).psBufs.blocks, LowStack.Out sizesP x := by rw [P.regs_eq]; exact P.out_all

theorem Now.rs_apart : ((aP).regions ++ (aP).owned ++ [(aP).oodBlock dP] ++ (aP).psBufs.blocks).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by rw [P.regs_eq]; exact P.apart_all

theorem Now.ood : (aP).oodBlock dP = (aZ, 384) := by
  have h : wordOf dP (fA 1512) 8 = 16 := (ProverAsm.Bus.X64.wordAt_of_usizeAt (wordC P.inCopy (o := 1512) (v := 16) (by decide))).2
  refine Prod.ext rfl ?_
  show 24 * wordOf dP (off (fA 1344) 168) 8 = 384
  rw [fo]
  exact congrArg (24 * ·) h

omit [Host] [End] P in
theorem given_ok : (∀ b ∈ takenP ++ [(aZ, 384)] ++ [(aPf, 0x100000)], b ∈ takT) ∧ (takenP ++ [(aZ, 384)] ++ [(aPf, 0x100000)]).Nodup := by decide +kernel

theorem Now.given : ∀ b ∈ (aP).owned ++ [(aP).oodBlock dP] ++ (aP).psBufs.blocks, b ∈ ownP := by
  rw [P.ood]
  exact fun b hb ↦ ownK_P (ownT_K (takT_own b (given_ok.1 b hb)))

theorem Now.pre : PcsOpenPre ProverAsm.Witness.States.holeLib (sC - 2944) (held σ) 2 pE wE (tbE 0) cellW (scW C) aP mP := by
  have L := P.low
  have hF := P.proc.hF
  have V := P.vals.base
  obtain ⟨hm, hl⟩ := P.mu
  have hg := P.given
  have hb : ∀ b ∈ ownP, b ∈ (held σ).live := fun b h ↦ P.proc.live.2 (.inl h)
  have hn : (openP W z ps sp s xi chi r).length = (claimsP W z ps sp s xi chi r).length := List.length_map _
  have few : (claimsP W z ps sp s xi chi r).length ≤ 212 := hn ▸ open_few
  obtain ⟨s1, s2, s3, s4⟩ := slots_in P.inNew open_few (open_ok P.vals) (own := newO) fun _ h ↦ h
  have lanes : q.length / 2 ^ (W.layout.stackLog - 6) = 50 := by rw [V.len, hm]; rfl
  have hq := label_far hF
  unfold PcsOpenPre
  refine ⟨L.rt, P.proc.now.ready, show (0x3FE488#64).toNat % 16 = 8 by decide, rfl, P.callees P.rs_out, ?_, P.queries, L.offStack hq.1 (show 0 < 16 * queriesSlots.length by decide) hq.2, P.array,
    L.base.rodata fun r h ↦ .inl (fix_open r (pcsRo_sub r h)).2, fun r h ↦ L.off (.inr (.inr (fix_open r (pcsRo_sub r h)))), L.regsOff, rfl, psState_at P.inMem P.inCall P.good P.le, rfl, ?_, ?_, ?_, rfl, stack_to P.inP P.inMem V, ?_, ?_, ?_,
    rfl, ?_, s3, claims_sliced P.vals, rfl, ring_at P.inP P.inOp P.point P.slices (ring_off V), P.point.trans (ring_vars V.honest).symm, ?_, P.slices, rfl, ?_, fun b h ↦ hb b (hg b (List.mem_append_left _ (List.mem_append_left _ h))),
    hb _ (hg _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.2 rfl)))), fun b h ↦ by rw [show (mP).dmem = dP from rfl, P.taken_eq] at h; exact h, fun b h ↦ hb b (hg b (List.mem_append_right _ h)), (L.regionsRo' (ts := []) P.rs_out P.rs_apart fun _ h ↦ absurd h List.not_mem_nil).1,
    L.scratch fun r h ↦ ?_, L.shared fun r h ↦ .inl (P.rs_out r h)⟩
  · exact L.base.vtables first_vts
  · show CommittedAt dP (fA 1344) _ W.layout.stackLog 1 q aZ z.1 z.2
    rw [hm]
    exact committed_to P.inMem P.inCopy V (P.proc.mapped (by decide))
  · show Whir.Admissible W.layout.stackLog 1
    rw [hm]
    decide
  · show z.1.length = W.layout.stackLog
    rw [V.point, hm]
  · show q.length = q.length / 2 ^ (W.layout.stackLog - 6) * 2 ^ (W.layout.stackLog - 6)
    rw [lanes, V.len, hm]
    rfl
  · show 1 ≤ q.length / 2 ^ (W.layout.stackLog - 6)
    rw [lanes]
    decide
  · show q.length / 2 ^ (W.layout.stackLog - 6) ≤ 64
    rw [lanes]
    decide
  · show (BitVec.ofNat 64 (claimsP W z ps sp s xi chi r).length).toNat = _
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  · show (W.layout.placement qkeccak).variableCount ≤ W.layout.stackLog
    rw [ring_vars V.honest, hm]
    decide
  · show W.layout.stackLanes = q.length / 2 ^ (W.layout.stackLog - 6)
    rw [lanes, hl]
  · exact (List.mem_append.1 h).imp (P.rs_out r) fun h ↦ .inr (fix_t r h)

/-- **The whole entry condition of `pcs::open`.** -/
theorem Now.entry : PcsEntry ProverAsm.Witness.States.holeLib (sC - 2944) (held σ) 2 pE wE tbP cellW (scW C) aP mP := by
  have L := P.low
  have hF := P.proc.hF
  rw [show tbP = tbE 0 from WarmProve.tb_eq]
  have hl := (loaded hF).loader
  exact {
    pre := P.pre
    ro := L.regionsRo' P.rs_out P.rs_apart fix_open
    counts := by
      rw [P.array_eq]
      exact fun r h ↦ (read_open hF r h).2
    consts := ⟨L.tables fun t ht ↦ ⟨jobTables_mem t ht, open_sizes.1 t ht⟩, fun j hj i hi ↦ by
      obtain ⟨v, h1, h2⟩ := P.proc.now.file.jump j (jumps_mem j hj) i hi
      refine ⟨v, h1, ?_⟩
      dsimp only
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact h2⟩
    tls := ⟨L.base.index (index_mem _ (by decide)), L.base.index (index_mem _ (by decide))⟩
    safe := ⟨L.base.rodata fun r h ↦ .inl (fix_open r h).2, L.scratch fun r h ↦ .inr (.inr (fix_open r h)), L.regsOff⟩
    once := ⟨⟨P.proc.now.file.slot (claimOnceVtableLabel, vtableCallMut, claimOnceClosureLabel) once_file, (once_wrap hF)⟩, fun i hi ↦ (L.ok (.inr (.inr fix_errno)) (ProverAsm.Runtime.inRange_add hi)).mapped, (L.wrapOf (.inr (.inr fix_errno))).1, fun i hi h ↦ L.stackAt h (L.far (.inr (.inr fix_errno)) (ProverAsm.Runtime.inRange_add hi))⟩
    links := ⟨hl.scratch, hl.cxa⟩
    backing := by
      show Deployment.C4.Target.DataBacking dP (fA 1344) 2 W.layout.stackLog 1 q
      rw [P.mu.1]
      exact backing_to P.inCopy P.vals.base }

/-! ### What the code drops after the call -/

omit [Host] [End] P in
theorem ring_new : [(aOp, 0x400), (aSl, 1536), (aRc, 48)].Nodup ∧ (∀ c ∈ [(aOp, 0x400), (aSl, 1536), (aRc, 48)], 0x119506a0 ≤ c.1.toNat ∧ c ∈ newV ++ newR) ∧ ∀ c ∈ newO ++ takT, c.1.toNat < 0x119506a0 := by decide +kernel

/-- **The drops**, the ring claim first. -/
theorem Now.drops : LateOwn ownP ((aP).owned ++ [(aP).oodBlock dP] ++ (aP).psBufs.blocks) (ringFree (mP).dmem (xf (mxC (dxC G C W)) 848)) [(848, 48)] (mxC (dxC G C W)) 42#64
    ([(aOp, 0x400), (aSl, 1536), (aRc, 48)] ++ dropB (openP W z ps sp s xi chi r).length) (layC dP) L1 mP := by
  have m : ∀ e ∈ [(fA 720, 24, ProverAsm.Witness.BusEntry.hdr 51200 aQ 51200), (fA 848, 32, ProverAsm.Witness.BusEntry.hdr 1 aRc 1 ++ w (ringBlock W.layout.stackLog W.layout)),
      (aRc, 48, ProverAsm.Witness.BusEntry.hdr 42 aOp op.point.length ++ ProverAsm.Witness.BusEntry.hdr 64 aSl op.slices.length)], HoldsAt dP e.1 e.2.2 := fun e he ↦ P.inP e (List.mem_append_right _ he)
  obtain ⟨g1, -⟩ := ProverAsm.Witness.BusEntry.holdsAt_append (m _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨g3, g4⟩ := ProverAsm.Witness.BusEntry.holdsAt_append (m _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  rw [ProverAsm.Witness.BusEntry.length_hdr] at g4
  have e0 := vec_one (ProverAsm.Witness.BusEntry.vecAt_of g1 ⟨by decide, by decide, by decide, by decide⟩) (by decide)
  have e1 := (vec_one (ProverAsm.Witness.BusEntry.vecAt_of g3 ⟨by rw [P.point]; decide, by decide, by decide, by decide⟩) (by decide)).1
  have e2 := vec_one (ProverAsm.Witness.BusEntry.vecAt_of g4 ⟨by rw [P.slices], by decide, by decide, by decide⟩) (by decide)
  rw [P.ood]
  refine drops_at P.vals.base P.inMem (fun _ he ↦ P.holdsU (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ he)))) P.inNew rfl open_few (open_ok P.vals)
    (fun c hc ↦ ownK_P (hc.elim (fun h ↦ ownT_K ((ownT_iff c).2 (.inl h))) fun h ↦ List.mem_append_left _ (List.mem_append_right _ h))) ?_ (fun r hr ↦ ?_) (fun c hc ↦ ⟨?_, fun h ↦ ?_, fun h ↦ ?_⟩) ring_new.1
    ⟨given_ok.2, fun c hc ↦ ⟨ownK_P (ownT_K (takT_own c (given_ok.1 c hc))), fun h ↦ ?_, takT_off P.inMem open_few c (given_ok.1 c hc)⟩⟩
  · rw [xf_eq]
    show [aOp, aSl, aRc] = ringFree dP (fA 848)
    unfold ringFree ProverX64V3Clmul.DropGlue.arrayFree
    rw [e0.1, e0.2.1, e0.2.2.1]
    show _ = ((ProverX64V3Clmul.DropGlue.vecFree dP (aRc + BitVec.ofNat 64 (48 * 0)) ++ ProverX64V3Clmul.DropGlue.optVecFree dP (off (aRc + BitVec.ofNat 64 (48 * 0)) 24)) ++ []) ++ [aRc]
    rw [show aRc + BitVec.ofNat 64 (48 * 0) = aRc from BitVec.add_zero _, e1]
    unfold ProverX64V3Clmul.DropGlue.optVecFree
    rw [e2.2.2.2, e2.2.1]
    rfl
  · obtain rfl := List.mem_singleton.1 hr
    refine ⟨by unfold ProverX64V3Clmul.DropGlue.VecOk; rw [e0.2.2.1, e0.2.2.2], fun _ ↦ ⟨(aRc, 48), by simp, ?_⟩⟩
    rw [e0.2.1, e0.2.2.1]
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · exact (List.mem_append.1 (ring_new.2.1 c hc).2).elim (fun h ↦ List.mem_append_left _ (List.mem_append_right _ h)) (List.mem_append_right _)
  · have := (ring_new.2.1 c hc).1
    have := ownD_le c h
    omega
  · have := (ring_new.2.1 c hc).1
    have := ring_new.2.2 c (List.mem_append_left _ h)
    omega
  · have := (ring_new.2.1 c h).1
    have := ring_new.2.2 c (List.mem_append_right _ (given_ok.1 c hc))
    omega

end

section
variable [Host] [End] {G C : Label → Nat} {σ : RtState} {d : DataMem} {W : Witness} {z : List E × E} {ps : ProverState} {sp : Sponge} {q : List K} {s : BusState} {xi : E} {chi : List E} {r : E} {o : ProverAsm.Model.Orch.OutputClaim}
  {sp4 sp5 : Sponge} {bytes b3 : List UInt8} {g : Nat → UInt64} {op : ProverAsm.Model.KeccakGkr.Opening}

/-- The return address, as a word. -/
abbrev retW (cd : Nat) : Nat := (Host.addrOf (cd + (pcsOpenCall + 1))).toBitVec.toNat

/-- **All clauses of `OpeningAt` hold at the state.** -/
theorem Now.openingAt (cd : Nat) (P : Now G C σ d W z ps sp q s xi chi r o sp4 bytes (retW cd) g op sp5 b3) :
    OpeningAt cd sInput ProverAsm.Witness.States.holeLib sC (held σL) none 2 pE wE tbP cellW (C scratchDtpoffLabel) (scW C) [] [] (mxC (dxC G C W)) (lateV W z ps sp s xi chi) r o op (held σ) 2 pE wE (scW C) ownP aQ q ⟨aEv, aTb, aNodes⟩ aZ sp5 (bytes ++ b3)
      (argsO W z ps sp q s xi chi r op sp5 (ps.proof ++ (bytes ++ b3))) ⟨mB (regsO' (nP W z ps sp s xi chi r)) (dmP d W z ps sp q s xi chi r o bytes (retW cd) g op sp5 b3), Kraken.label! pcsLabel⟩ := by
  have few : (claimsP W z ps sp s xi chi r).length ≤ 212 := by rw [show (claimsP W z ps sp s xi chi r).length = (openP W z ps sp s xi chi r).length from (List.length_map _).symm]; exact open_few
  refine ⟨rfl, ?_, ⟨sp4, bytes, b3, P.vals.run, P.run, rfl⟩, P.late, P.entry, ⟨(xf_eq _ _).symm, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, (xf_eq _ _).symm, (xf_eq _ _).symm⟩, ⟨rfl, Nat.lt_of_le_of_lt few (by decide)⟩, ⟨(xf_eq _ _).symm, rfl, rfl, rfl⟩,
    P.given, rfl, _, _, _, P.drops⟩
  have h1 := usizeAt_of (P.inCall (0x3FE488#64, 8, w (retW cd)) List.mem_cons_self) (BitVec.isLt _)
  exact ProverAsm.Runtime.LibcWitness.retOf_word (m := mB (regsO' (nP W z ps sp s xi chi r)) (dmP d W z ps sp q s xi chi r o bytes (retW cd) g op sp5 b3)) (ProverAsm.Bus.X64.wordAt_of_usizeAt h1)

end

/-! ## On the host -/

open ProverAsm.Witness.ColdLib ProverAsm.Witness.CallHost ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place.All

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **There is such a state**, for each return address. -/
theorem now_exists [End] (ret : Nat) : ∃ σ d W z ps sp q s xi chi r o sp4 bytes g op sp5 b3, Now slotOf (startOf cellsAt) σ d W z ps sp q s xi chi r o sp4 bytes ret g op sp5 b3 := by
  obtain ⟨W, z, ps, sp, q, s, xi, chi, r, o, sp4, bytes, V⟩ := rvals_exist
  obtain ⟨op, sp5, b3, h1, h2, h3, h4, h5⟩ := keccak_run V
  have hl : (ps.proof ++ (bytes ++ b3)).length ≤ 0x100000 := by rw [← List.append_assoc]; exact proof_le3 V h2
  have T := partsP (rb := ringBlock W.layout.stackLog W.layout) (partsV (op := op) (partsK (g := fun _ ↦ 0) (partsO (a := argsE W ps sp) (xi := xi) (ret := ret) V.base rfl V.point h5 hl open_few (open_ok V) (out_ok V))) h3 h4)
  obtain ⟨σ, d, h⟩ := heap_exists hostFacts2 T.args
  exact ⟨σ, d, W, z, ps, sp, q, s, xi, chi, r, o, sp4, bytes, _, op, sp5, b3, V, h1, h2, h3, h4, h5, hostFacts2, ProverAsm.Witness.ColdFill.threads2, T, h⟩

/-- **`OpeningAt` can hold**, with the whole `PcsEntry`: with the library `holeLib`, whose contracts hold, on a host with the prover's code, and with a ready pool of two threads whose second worker is there. -/
theorem opening_at_two : ∃ cd S σ pool wp tb cell off sc mx v r o op σ' pool' wp' sc' own q stack bufs zb sp bytes a st, Placed execCode cd ∧
    OpeningAt cd sInput ProverAsm.Witness.States.holeLib S σ none 2 pool wp tb cell off sc [] [] mx v r o op σ' 2 pool' wp' sc' own q stack bufs zb sp bytes a st ∧ PoolReady σ' 2 pool' wp' cell sc' st.data.dmem ∧ σ'.tls 1 ≠ 0 := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨cd, hc⟩ : ∃ cd, Placed execCode cd := execution2
  obtain ⟨σ, d, W, z, ps, sp, q, s, xi, chi, r, o, sp4, bytes, g, op, sp5, b3, P⟩ := now_exists (retW cd)
  exact ⟨cd, _, _, _, _, _, _, _, _, _, _, r, o, op, _, _, _, _, _, _, _, _, _, _, _, _, _, hc, P.openingAt cd, P.proc.now.ready, P.proc.now.second⟩

#guard_axioms opening_at_two

end ProverAsm.Witness.OpeningCut
