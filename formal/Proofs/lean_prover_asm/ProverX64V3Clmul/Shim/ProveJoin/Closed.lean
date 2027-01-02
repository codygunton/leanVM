import ProverX64V3Clmul.Shim.ProveJoin.FromPieces
import ProverX64V3Clmul.Shim.ExecuteJoin.FirstReturn
import ProverAsm.Contract.Prove.ReadyStart
import ProverAsm.Heavy

/-!
# The end statement of `leanvm_prover_prove`, from its pieces

**`proveCorrect_of_pieces`**: `ProveCorrect` (`ClosedText.lean`, no parameter) from its open pieces. Each is a premise with a name and a text of its own, and none is a field of a structure:

- `h3`: a stretch of `cpu::prove` (the one before it, `ToExecution`, is proved); `c1` to `c10` without `c3`: the rows of C8, C9 and C10 and the stretches between them (the table in `Rows/Stages.lean`; the third, `BusToTables`, is proved); `v1`, `v2`: two facts of the specification (C11.08, C11.10), proved in the package `prover_end` (`openingAccepted`, `runIsProof`);
- `h4` to `h8`: the ends; `h9`: what the process keeps at the return;
- `hR`: proved in the package `prover_end` (`replay_of_execute`).

`ProverEnd.proveCorrect_of_rows` in that package is this theorem without `v1`, `v2` and `hR`.

The proof takes an execution at the host that has data at the return address. There it stands still from its first place at this address on, so a return is the first return.
-/

namespace ProverAsm.Statement.Closed

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.TranscriptTier (InRegions)
open Frozen.P08 (exitHost)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Shim (Ctx)
open ProverX64V3Clmul.Shim.ExecuteJoin (AllPlaced OffCode)
open ProverX64V3Clmul.Shim.ProveJoin
open ProverAsm.Contract.Bus.Rows ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)

/-! ## One execution that stands still at the return address -/

section
variable [Host] {p : Thread} {σ : RtState} {K : BitVec 64 → Prop} {m : MachineData}

private theorem placed_at (h : ListPlaced) (a : Nat) {b : Nat} {dir : List (String × Program)} {l : String} {F : Program} (ha : ProverAsm.Statement.X64.proverDirs[a]? = some dir) (hb : dir[b]? = some (l, F)) : ∃ k, Placed F k :=
  h (l, F) (List.mem_flatten.mpr ⟨dir, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩)

private theorem image_bytes {σ : RtState} {tb : BitVec 64} {M : BitVec 64 → Prop} {t : Option GPowHdr} {q : BitVec 64} (h : InRegions ((proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells tb) q) : Bytes tb σ M t q := .inl (.inr h)

/-- The memory that the calls share, with its blocks, is kept memory. -/
private theorem shared_bytes {tb : BitVec 64} {off : Nat} {M : BitVec 64 → Prop} {t : Option GPowHdr} (hs : KeptState σ tb off M t m) {q : BitVec 64} (hq : HeldMem σ (sharedMem tb M t) q) : Bytes tb σ M t q := by
  have stat : ∀ {q}, StatByte tb q → InRegions ((proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells tb) q := fun hq ↦
    let ⟨r, hm, hx⟩ := stat_image hq
    ⟨r, by simp only [List.mem_append] at hm ⊢; tauto, hx⟩
  rcases hq with (hq | hq) | ⟨c, hc, ⟨q', hq', hin⟩, hx⟩
  · rcases hq with hq | hq
    · exact .inl (.inl (.inl (.inl hq)))
    · exact image_bytes (stat hq)
  · exact .inl (.inl (.inl (.inr hq)))
  · rcases hq' with (hq' | hq') | hq'
    · exact .inl (.inl (.inr ⟨c, hc, ⟨q', .inl hq', hin⟩, hx⟩))
    · obtain ⟨r, hr, hr'⟩ := stat hq'
      exact absurd hin (((hs.image r hr).2 q' hr').2 c hc)
    · exact .inl (.inl (.inr ⟨c, hc, ⟨q', .inr hq', hin⟩, hx⟩))

/-- **A proper call, on an execution that stands still at the return address**, comes to an end, or ends for its threads, or returns properly and leaves the invariant. -/
theorem prove_halted
    (c1 : ∀ [Host], BusCallInputs) (c2 : ∀ [Host], ∀ rt S0 Sw tb cell off, BytecodeShareReturn rt S0 Sw tb cell off) (c4 : ∀ [Host], ∀ rt S0 Sw tb cell off, TableReturn rt S0 Sw tb cell off)
    (c5 : ∀ [Host], TablesToRebuild) (c6 : ∀ [Host], RebuildToReduction) (c7 : ∀ [Host], ∀ rt S0 Sw tb cell off, KeccakReturn rt S0 Sw tb cell off) (c8 : ∀ [Host], ReductionToOpening)
    (c9 : ∀ [Host], ∀ rt S0 Sw tb cell off, PcsReturn rt S0 Sw tb cell off) (c10 : ∀ [Host], OpeningToReturn) (v1 : OpeningAccepted) (v2 : RunIsProof)
    (h3 : FromExecutionReturn) (h4 : CauseOfRefusal) (h5 : CauseOfStatus4) (h6 : SetupStopNamed) (h7 : SetupStopInExecution) (h8 : RandomStopNamed) (h9 : ReturnGrows) (hR : Replays)
    (hl : AllPlaced) (L : ProvePlacement p) (B : Library p) (Hh : NoProcessBytes p) {a : Args} (I : Inv p σ K m) (C : ProperProve p K σ a m) {r : Nat → MachineState} {e : BitVec 64} (hr : Trace r) (h0 : r 0 = ⟨m, Kraken.label! proveLabel⟩)
    (hH : ProverAsm.Runtime.Hrk.HrkCallsOn r p.rt p.rt.budget e anyAnswer) (hh : Halts1 (retOf m) r) :
    Ends e r ∨ (∃ j, NotLeft r j ∧ ManyThreads r j) ∨ ∃ j, NotLeft r j ∧ ∃ K' σ', ReturnedProve p K σ a m K' σ' r j ∧ Inv p σ' K' (r j).data := by
  obtain ⟨k, hk⟩ := placed_at hl.1 9 (b := 10) rfl rfl
  obtain ⟨kp, hkp⟩ := placed_at hl.1 9 (b := 0) rfl rfl
  obtain ⟨ke, hke⟩ := placed_at hl.1 9 (b := 1) rfl rfl
  obtain ⟨r1, r2⟩ := C.room
  have hS : a.n = ProverX64V3Clmul.Shim.frameSize + (a.n - 912) := (show a.n = 912 + (a.n - 912) by omega)
  obtain ⟨M, t, hK, hs, hc, hx⟩ := legalProve (S := a.n - 912) L hS hk I C
  have f1 : ProverX64V3Clmul.Execute.SegRun.workerFrame + drainFrame + 232 + segRunFrame + ProverX64V3Clmul.Execute.ExecOnce.frameSize + 1696 + 6128 ≤ 130160 := by decide +kernel
  have f2 : 6128 + ProverX64V3Clmul.Execute.SegRun.workerFrame ≤ 68848 := by decide +kernel
  have H : HaltedRun r (ctxOf p σ a m k (a.n - 912)) a.x (InMem a.R m.dmem) M t p.tb p.off p.Sw (p.rt.budget + 6128 + ProverX64V3Clmul.Execute.SegRun.workerFrame + drainFrame + 232) (p.rt.budget + 6128) kp ke anyAnswer e := {
    run := {
      hints := C.hints
      listed := hl.1
      more := hl.2
      entry := hk
      execution := hke
      core := hkp
      link := L.prove.toBuildRunLink
      sections := L.sections
      execLink := ⟨L.link.path, L.aligned, Nat.pos_of_ne_zero fun h ↦ L.positive _ (by simp) (BitVec.eq_of_toNat_eq h)⟩
      objects := by
        show ExecOnlyAt σ p.tb (ProverX64V3Clmul.Shim.frameSize + (a.n - 912)) 1 _ a.buf a.cap m
        rw [← hS]
        exact hx
      library := {
        contracts := B.contracts
        df := B.flag
        build := by show p.rt.budget + 128448 ≤ a.n - 912; omega
        layout := by show 2 * p.rt.budget + 9936 ≤ a.n - 912; omega
        once := by show p.rt.budget + 6128 + ProverX64V3Clmul.Execute.SegRun.workerFrame + drainFrame + 232 + segRunFrame + ProverX64V3Clmul.Execute.ExecOnce.frameSize + 1696 ≤ a.n - 912; omega
        worker := by show p.rt.budget + 51888 ≤ p.Sw; omega }
      profile := B.profile
      room := ⟨Nat.le_refl _, by omega, Nat.le_add_right _ _⟩
      legal := hc
      kept := hs.objects.1
      valid := C.valid
      rate := C.rate
      trace := hr
      base := by rw [h0]; exact C.thread
      start := h0.trans (congrArg (fun a ↦ (⟨m, a⟩ : MachineState)) (hk.label (j := 0) (l := ProverX64V3Clmul.Prove.LeanvmProverProve.entryLabel) rfl))
      random := hH
      mask := (hs.file.table (".LCPI1124_0", ProverAsm.Runtime.Hrk.pathMask) (by decide +kernel)).1
      tables := L.positive _ (by simp)
      replay := hR a.x }
    worker := r2
    link := L.prove
    hole := Hh.holeOff
    halts := hh
    apart := C.handlers }
  refine (prove_return c1 c2 c4 c5 c6 c7 c8 c9 c10 v1 v2 h3 h4 h5 h6 h7 h8 H).imp_right fun h ↦ h.imp_right ?_
  rintro ⟨j, hj, w1, w2, w3⟩
  obtain ⟨σ', M', t', k1, k2, k3, k4, k5, k6⟩ := h9 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H j w3
  have hst : ∀ q, (ctxOf p σ a m k (a.n - 912)).Stack q → InRange (rspOf m - BitVec.ofNat 64 a.n) a.n q := fun q hq ↦ by
    unfold ProverX64V3Clmul.Shim.Ctx.Stack at hq
    rw [show ProverX64V3Clmul.Shim.frameSize + (ctxOf p σ a m k (a.n - 912)).S = a.n from hS.symm] at hq
    exact hq
  have free : ∀ {q}, LateByte (ctxOf p σ a m k (a.n - 912)) p.tb M t q → K q ∨ σ.own q ∨ (m.dmem.get? q).isNone := fun hq ↦ by
    rcases hq with hq | hq | hq
    · exact .inr (.inl hq)
    · exact .inr (.inr hq)
    · exact .inl (hK _ (shared_bytes hs hq))
  have free' : ∀ {q}, LateByte (ctxOf p σ a m k (a.n - 912)) p.tb M t q → σ.own q ∨ K q ∨ (m.dmem.get? q).isNone := fun hq ↦ or_left_comm.1 (free hq)
  refine ⟨j, hj, Bytes p.tb σ' M' t', σ', ?_, k1, M', t', k3, fun _ hq ↦ hq⟩
  exact {
    back := w3.back
    outcome := w1
    refused := w2
    saved := w3.saved.1
    flag := w3.flag
    memory := fun q hq ↦ w3.same q fun h ↦ hq (by
      rcases h with (h | h | h) | ⟨z, hz, hq⟩
      · exact .inl h
      · exact .inr (.inl (hst q h))
      · exact .inr (.inr (free' h))
      · exact .inr (.inr (.inr (.inl (hK _ (image_bytes ⟨z, by have := startWrites_image z hz; simp only [List.mem_append] at this ⊢; tauto, hq⟩))))))
    mapped := fun q q1 q2 q3 ↦ w3.saved.2 q (fun h ↦ (free h).elim q3 fun h ↦ h.elim q2 fun h ↦ ProverAsm.Runtime.not_none_of_some q1 h) q1
    kept := fun q hq ↦ by
      rcases hq with hq | hq | hq
      · exact (k5 q hq).elim (fun hq ↦ .inl (hK _ (.inl hq))) free
      · exact .inl (hK _ (.inr (.inl hq)))
      · exact .inl (hK _ (.inr (.inr hq)))
    heap := fun c hc ↦ by
      by_cases hm : ProverAsm.Runtime.Meets (sharedMem p.tb M t) c
      · obtain ⟨q, hq, hin⟩ := hm
        exact .inl ⟨q, hin, hK _ (shared_bytes hs (.inl hq))⟩
      · exact .inr (k4 c hc hm)
    own := fun q hq ↦ free' (k2 q hq)
    blocks := fun c hc ↦ (k6 c hc).imp_right fun h q hq ↦ free' (h q hq)
    library := k1
    hole := k3.hole
    apart := fun q hq hx ↦ by
      have hq : (KeptByte σ' p.tb M' t' q ∨ InRegions execOnly.readOnly q) ∨ ¬ GotApart q 1 := or_assoc.2 hq
      rcases hq with hq | hq
      · exact (k3.kept k1.2.1 hq).2 hx
      · refine hq fun l hl i hi hin ↦ (k1.2.2.1 l hl).2.2 i hi ?_
        rwa [ProverAsm.Runtime.BarFix.one hin] }

end

/-! ## At the host with data at the return address -/

section
variable [H : Host] {N : Nat → Prop} [DecidablePred N] {p : Thread} {σ σ' : RtState} {K K' : BitVec 64 → Prop} {m : MachineData} {a : Args}

private theorem bytes_mask : @Bytes (H.mask N) = @Bytes H := by
  funext tb σ M t q
  unfold Bytes
  rw [mask_inst, ProverX64V3Clmul.Shim.ExecuteJoin.byte_mask]

private theorem inv_mask : @Inv (H.mask N) p σ K m ↔ Inv p σ K m := by
  unfold Inv
  rw [mask_inst, bytes_mask]
  exact and_congr_right fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_left fun _ ↦ ProverX64V3Clmul.Shim.ExecuteJoin.kept_mask

private theorem placement_mask (L : ProvePlacement p) : @ProvePlacement (H.mask N) p := by
  obtain ⟨⟨a1, a2, a3⟩, a4, a5⟩ := L
  refine @ProvePlacement.mk (H.mask N) p (@Placement.mk (H.mask N) p ?_ ?_ ?_) ?_ ?_
  all_goals rwa [mask_inst]

private theorem proper_mask (hl : AllPlaced) (C : ProperProve p K σ a m) : @ProperProve (exitHost [retOf m]) p K σ a m := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩ := C
  exact @ProperProve.mk (exitHost [retOf m]) p K σ a m a1 a2 a3 a4 a5 a6 a7 a8 (ProverX64V3Clmul.Shim.ExecuteJoin.offCode_mask hl a9) (by rwa [mask_inst]) a11 a12 a13 a14 a15 a16 a17

end

/-- **The execution that stands still does so.** -/
private theorem halts_of {a : Int64} {r u : Nat → MachineState} {φ : Nat → Nat} (P : Halted (· = a) r u φ) : Halts1 a u := fun n l hn hnl ↦ by
  rw [P.at_] at hn
  rw [P.at_, P.at_]
  rcases P.place with ⟨z, hz, e⟩ | e
  · have h1 : z ≤ n := Nat.le_of_not_lt fun h ↦ P.off z n (by rw [e, Nat.min_self]; exact h) (by rwa [e, Nat.min_eq_left h.le] at hn)
    rw [e, e, Nat.min_eq_right h1, Nat.min_eq_right (h1.trans hnl)]
  · exact absurd hn (P.off (n + 1) (φ n) (by rw [e, e]; exact Nat.lt_succ_self _))

/-- **The end statement of `leanvm_prover_prove`, from its pieces.** -/
theorem proveCorrect_of_pieces
    (c1 : ∀ [Host], BusCallInputs) (c2 : ∀ [Host], ∀ rt S0 Sw tb cell off, BytecodeShareReturn rt S0 Sw tb cell off) (c4 : ∀ [Host], ∀ rt S0 Sw tb cell off, TableReturn rt S0 Sw tb cell off)
    (c5 : ∀ [Host], TablesToRebuild) (c6 : ∀ [Host], RebuildToReduction) (c7 : ∀ [Host], ∀ rt S0 Sw tb cell off, KeccakReturn rt S0 Sw tb cell off) (c8 : ∀ [Host], ReductionToOpening)
    (c9 : ∀ [Host], ∀ rt S0 Sw tb cell off, PcsReturn rt S0 Sw tb cell off) (c10 : ∀ [Host], OpeningToReturn) (v1 : OpeningAccepted) (v2 : RunIsProof)
    (h3 : FromExecutionReturn) (h4 : CauseOfRefusal) (h5 : CauseOfStatus4) (h6 : SetupStopNamed) (h7 : SetupStopInExecution) (h8 : RandomStopNamed)
    (h9 : ReturnGrows) (hR : Replays) : ProveCorrect := by
  intro H p hl L B Hh
  refine ⟨Inv p, fun σ m ↦ inv_start L.toPlacement, fun σ K m σ' m' ↦ inv_step, fun σ K m a I C r e hr h0 hH ↦ ?_⟩
  have placed : AllPlaced := ⟨fun f hf ↦ hl f (List.mem_append_left _ hf), fun f hf ↦ hl f (List.mem_append_right _ hf)⟩
  have out : OffCode (retOf m) := C.outside
  have placed' : @AllPlaced (exitHost [retOf m]) := ⟨fun f hf ↦ (placed.1 f hf).imp fun _ ↦ ProverX64V3Clmul.Shim.ExecuteJoin.list_mask out (List.mem_append_left _ hf), fun f hf ↦ (placed.2 f hf).imp fun _ ↦ ProverX64V3Clmul.Shim.ExecuteJoin.list_mask out (List.mem_append_right _ hf)⟩
  let u := haltAt (· ∈ [retOf m]) r
  obtain ⟨φ, P⟩ := haltAt_places (· ∈ [retOf m]) r
  have P : Halted (· = retOf m) r u φ := P.congr fun _ ↦ List.mem_singleton
  have hr0 : retOf (r 0).data = retOf m := by rw [h0]
  have hu : @ProverAsm.Runtime.Hrk.HrkCallsOn (exitHost [retOf m]) u p.rt p.rt.budget e anyAnswer := by
    obtain ⟨R0, R1, R2, R3, R4⟩ := hH.random
    exact @ProverAsm.Runtime.Hrk.HrkCallsWith.mk (exitHost [retOf m]) _ _ _ _ _ _ R0 (fun σ m hm ↦ (R1 σ m hm).haltAt) (fun σ m hm ↦ (R2 σ m hm).haltAt) (fun σ m hm ↦ (R3 σ m hm).haltAt) fun σ m hm ↦ (R4 σ m hm).haltAt
  have first : ∀ {j}, NotLeft u j → NotLeft r (φ j) := fun {j} _ l hl ↦ by rw [hr0]; exact P.off j l hl
  have res := @prove_halted (exitHost [retOf m]) p σ K m c1 c2 c4 c5 c6 c7 c8 c9 c10 v1 v2 h3 h4 h5 h6 h7 h8 h9 hR placed' (placement_mask L) hH.library Hh a (inv_mask.2 I) (proper_mask placed C) u e (hr.haltAt fun _ ha ↦ List.mem_singleton.1 ha ▸ C.back)
    (by show haltAt _ r 0 = _; rw [haltAt_zero, h0, mask_inst]) hu (halts_of P)
  rcases res with ⟨j, hj, hE⟩ | ⟨j, hj, hs, i, hi, T, hT, hn⟩ | ⟨j, hj, K', σ', ret, inv⟩
  · exact ⟨φ j, first hj, .inl (ProverX64V3Clmul.Shim.ExecuteJoin.end_back (hr0 ▸ P) out hr0 (ProverX64V3Clmul.Shim.ExecuteJoin.end_unmask hE))⟩
  · rw [P.at_, mask_inst] at hs hT
    have mono : φ i ≤ φ j := by rcases P.place with ⟨z, _, h⟩ | h <;> simp only [h] <;> omega
    exact ⟨φ j, first hj, .inr (.inl ⟨hs, φ i, mono, T, hT, hn⟩)⟩
  refine ⟨φ j, first hj, .inr (.inr ⟨K', σ', ?_, ?_⟩)⟩
  · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩ := ret
    rw [ProverX64V3Clmul.Shim.ExecuteJoin.noMemory_mask] at b3
    rw [mask_inst] at b12
    rw [P.at_] at b1 b2 b3 b4 b5 b6 b7 b12 b13
    exact ⟨b1, b2, fun h ↦ P.noMemory0 (b3 h), b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩
  · rw [P.at_] at inv
    exact inv_mask.1 inv

end ProverAsm.Statement.Closed

#guard_axioms ProverAsm.Statement.Closed.proveCorrect_of_pieces
