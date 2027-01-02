import ProverX64V3Clmul.Shim.ProveJoin.ClosedText
import ProverX64V3Clmul.Shim.ExecuteJoin.Closed
import ProverX64V3Clmul.Execute.ExecOnce.LaterCall
import ProverAsm.Heavy


/-!
# A proper call of Prove is a legal one

`proveRun_of`: from the invariant of the process (`Inv`, the one of `ExecuteJoin/Closed.lean`) a proper call of Prove on one execution is a `ProveRun`. So each call of the end statement, the first and each later one, is one that the join's pieces speak of.
-/

namespace ProverAsm.Statement.Closed

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul.DispKit (Trace)
open ProverX64V3Clmul.Execute.ExecOnce (KeptByte KeptState ExecOnlyAt ExecLink execOnly)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Shim (Ctx frameSize)
open ProverX64V3Clmul.Shim.ProveJoin (ProveRun)
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (ReplayFacts)

/-- **The replay of the specification's execution**, for each input. Proved in the package `prover_end` (`replay_of_execute`). -/
def Replays : Prop := ∀ x : Input, ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps

private theorem prove_pinned : proveImageAll.Sub pinnedImage := Image.sub_add_left _ _

private theorem only_pinned : execOnly.Sub pinnedImage := ProverX64V3Clmul.Execute.ExecOnce.execOnly_sub_entry

private theorem apart_zero {a b : BitVec 64} {n : Nat} (h : ¬ InRange a n b) : Apart a n b 0 := by
  unfold InRange at h
  unfold Apart
  rw [BitVec.toNat_sub] at h
  have := a.isLt
  have := b.isLt
  omega

section
variable [Host] {p : Thread} {σ : RtState} {K : BitVec 64 → Prop} {m : MachineData}

/-- The call of the join for the call of the text, with the stack below Prove's frame. -/
def ctxOf (p : Thread) (σ : RtState) (a : Args) (m : MachineData) (k S : Nat) : ProverX64V3Clmul.Shim.Ctx := ⟨k, m, p.rt, S, σ, a.buf, a.cap⟩

/-- **A proper call is legal**, and its objects are off the executor's constants. -/
theorem legalProve (L : ProvePlacement p) {a : Args} {k S : Nat} (hS : a.n = frameSize + S) (hk : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code k) (h : Inv p σ K m) (C : ProperProve p K σ a m) :
    ∃ M t, (∀ q, Bytes p.tb σ M t q → K q) ∧ KeptState σ p.tb p.off M t m ∧ LegalCall (ctxOf p σ a m k S) a.x (InMem a.R m.dmem) p.tb (p.tb + addrOf workerIdDtpoffLabel) p.off M t ∧
      ExecOnlyAt σ p.tb a.n 1 (InMem a.R m.dmem) a.buf a.cap m := by
  obtain ⟨x, R, buf, cap, n⟩ := a
  obtain rfl : n = frameSize + S := hS
  obtain ⟨hr, M, t, hs, hK⟩ := h
  dsimp only at *
  have cb : ∀ {q}, CallByte (frameSize + S) 1 R buf cap m q → ¬ σ.own q ∧ ¬ Bytes p.tb σ M t q := fun hq ↦ ⟨(C.own _ hq).1, fun hx ↦ (C.own _ hq).2 (hK _ hx)⟩
  have got : ∀ {q}, CallByte (frameSize + S) 1 R buf cap m q → GotApart q 1 := fun hq ↦ by
    by_contra hx
    exact (cb hq).2 (.inr (.inr hx))
  have img : ∀ {q}, InRegions ((proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells p.tb) q → Bytes p.tb σ M t q := fun hq ↦ .inl (.inr hq)
  have key : ∀ r ∈ (proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells p.tb, Mapped m.dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → OffRun σ (frameSize + S) 1 R buf cap m q := fun r hr' ↦
    ⟨(hs.image r hr').1, fun q hq ↦ ⟨((hs.image r hr').2 q hq).1, ((hs.image r hr').2 q hq).2, fun hx ↦ (cb hx).2 (img ⟨r, hr', hq⟩)⟩⟩
  have I0 : CallImage proveImageAll σ p.tb p.off (frameSize + S) 1 R buf cap m := ⟨L.link.link.of_sub prove_pinned, hs.file, hs.loader, {
      held := fun r hr ↦ key r (List.mem_append_left _ hr)
      cells := fun r hr ↦ key r (List.mem_append_right _ hr)
      cellsNoWrap := (L.link.of_sub prove_pinned).cellsNoWrap
      cellsGot := (L.link.of_sub prove_pinned).cellsGot
      cellsOff := (L.link.of_sub prove_pinned).cellsOff
      cellsApart := (L.link.of_sub prove_pinned).cellsApart }⟩
  have self : ∀ q : BitVec 64, InRange q 1 q := fun q ↦ by unfold InRange; simp
  have stk : ∀ {q}, scratchRet m (frameSize + S) q → CallByte (frameSize + S) 1 R buf cap m q := fun hq ↦ .inr (.inr (.inr hq))
  have buf1 : ∀ {q}, InRange buf cap q → CallByte (frameSize + S) 1 R buf cap m q := fun hq ↦ .inr (.inr (.inl (by rwa [Nat.one_mul])))
  have inp : ProveInput (ctxOf p σ ⟨x, R, buf, cap, frameSize + S⟩ m k S) x R := by
    have hb : (ctxOf p σ ⟨x, R, buf, cap, frameSize + S⟩ m k S).base - BitVec.ofNat 64 (ctxOf p σ ⟨x, R, buf, cap, frameSize + S⟩ m k S).S = rspOf m - BitVec.ofNat 64 (frameSize + S) := by
      show rspOf m - BitVec.ofNat 64 frameSize - BitVec.ofNat 64 S = _
      rw [BitVec.sub_sub, ← BitVec.ofNat_add]
    have hsz : (ctxOf p σ ⟨x, R, buf, cap, frameSize + S⟩ m k S).S + frameSize = frameSize + S := Nat.add_comm _ _
    refine {
      input := C.input
      output := C.output
      align := C.align
      df := C.flag
      rt := ?_
      hole := hs.hole
      areas := fun q hq ↦ ⟨(C.apart.1 q hq).1, (C.apart.1 q hq).2.1, (C.apart.1 q hq).2.2, (cb (.inl hq)).1⟩
      out := fun q hq ↦ ⟨(C.apart.2.1 q hq).1, (C.apart.2.1 q hq).2, (cb (.inr (.inl hq))).1⟩
      buf := fun q hq ↦ ⟨C.apart.2.2 q hq, (cb (buf1 hq)).1⟩
      outWrap := C.wrap
      empty := fun h0 ↦ ?_
      got := fun q hq ↦ got (by rcases hq with h | h | h; exacts [.inl h, .inr (.inl h), buf1 h])
      live := by rw [hb, hsz]; exact C.heap }
    · exact ⟨C.stack, hr.1, hr.2.1, fun q hq ↦ (cb (stk hq)).1, hr.2.2, fun l hl i hi hq ↦ got (stk hq) l hl i hi (self _)⟩
    · obtain ⟨e1, e2⟩ := C.empty h0
      have e1 : ¬ CallByte (frameSize + S) 1 R buf cap m (ctxOf p σ ⟨x, R, buf, cap, frameSize + S⟩ m k S).buf := e1
      have off : ∀ r ∈ proveImageAll.fixed, Apart r.1 r.2 buf 0 := fun r hr ↦
        apart_zero fun hq ↦ e2 (hK _ (img ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), hq⟩))
      obtain ⟨-, hin⟩ := input_words C.input
      intro o ho
      simp only [Ctx.objs, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl
      · exact off _ (jump_fixed (I := proveImageAll) (j := (ProverX64V3Clmul.Shim.hintsJtLabel, ProverX64V3Clmul.Shim.hintsJtTargets)) (by decide +kernel))
      · rw [hb, hsz]
        exact apart_zero fun hq ↦ e1 (stk hq)
      · exact apart_zero fun hq ↦ e1 (.inl (by have h : R (reg m .rdi + BitVec.ofNat 64 (buf - reg m .rdi).toNat) := hin _ hq; rwa [show reg m .rdi + BitVec.ofNat 64 (buf - reg m .rdi).toNat = buf by bv_omega] at h))
      · exact apart_zero fun hq ↦ e1 (.inr (.inl hq))
      · exact off _ (jump_fixed (I := proveImageAll) (j := (ProverX64V3Clmul.Shim.jumpTableLabel, [".LLeanvmProverProve_26", ".LLeanvmProverProve_51", ".LLeanvmProverProve_48", ".LLeanvmProverProve_49", ".LLeanvmProverProve_50"])) (by decide +kernel))
      · obtain rfl : cap = 0 := h0
        exact .inr (Nat.le_refl _)
  have hobj : ∀ q, CallByte (frameSize + (ctxOf p σ ⟨x, R, buf, cap, frameSize + S⟩ m k S).S) 1 R buf cap m q → ¬ KeptByte σ p.tb M t q := fun q hq hx ↦ by
    exact (cb hq).2 (.inl hx)
  have stat : ∀ {q}, StatByte p.tb q → InRegions ((proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells p.tb) q := fun hq ↦
    let ⟨r, hm, hx⟩ := stat_image hq
    ⟨r, by simp only [List.mem_append] at hm ⊢; tauto, hx⟩
  refine ⟨M, t, hK, hs, {
    hyp := entryHyp_of_image hk I0 hs.ready.tables (fun r hr ↦ ⟨gPow_live hs.ready.tables hr, fun q hq hc ↦ hobj q hc (.inl (.inl (.inl (hs.ready.tablesMem q ⟨r, hr, hq⟩))))⟩) L.prove.gPow inp
    image := callImage_mapped I0
    hole := hs.hole
    ready := { hs.ready with table := hs.table, tableApart := hs.tableApart }
    safe := hs.safe
    mapped := hs.map
    cellEq := rfl
    inputHole := fun _ hq ↦ hole_isSome hs.hole hq.2
    apart := fun q hq hc ↦ hobj q (hc.imp_left And.left) (by
      rcases hq with ((hq | hq) | hq) | ⟨c, hc, ⟨q', (hp | hp) | hp, hin⟩, hq⟩
      · exact .inl (.inl (.inl hq))
      · exact .inr (stat hq)
      · exact .inl (.inl (.inr hq))
      · exact .inl (.inr ⟨c, hc, ⟨q', .inl hp, hin⟩, hq⟩)
      · obtain ⟨r, hr, hx⟩ := stat hp
        exact absurd hin (((hs.image r hr).2 q' hx).2 c hc)
      · exact .inl (.inr ⟨c, hc, ⟨q', .inr hp, hin⟩, hq⟩))
    keys := hs.keys
    inputMapped := fun _ hq ↦ hq.2
    live := inp.live }, ?_⟩
  exact {
    file := hs.execFile
    align := fun a ha ↦ L.link.link.align a (only_pinned.aligns ha)
    noWrap := fun r hr ↦ L.link.link.noWrap r (only_pinned.all (List.mem_append_left _ (List.mem_append_left _ hr)))
    got := fun r hr ↦ L.link.link.got r (only_pinned.all (List.mem_append_left _ (List.mem_append_left _ hr)))
    held := fun r hr ↦ ⟨fun i hi ↦ by
      by_contra hx
      exact hs.objects.2 _ (.inr (.inl (by simpa using hx))) ⟨r, hr, inRange_offset hi⟩, fun q hq ↦
      have hx : InRegions execOnly.readOnly q := ⟨r, hr, hq⟩
      ⟨fun h ↦ hs.objects.2 q (.inl h) hx, fun b hb h ↦ hs.objects.2 q (.inr (.inr ⟨b, hb, h⟩)) hx, fun h ↦ (cb (h.imp_left And.left)).2 (.inr (.inl hx))⟩⟩
    off := fun r hr w hw q hq hx ↦ (List.mem_append.1 hw).elim
      (fun hw ↦ L.link.link.off r (only_pinned.fixed (List.mem_append_left _ hr)) w ((prove_sub_all.trans prove_pinned).writable hw) q hq hx)
      fun hw ↦ L.link.cellsOff r (List.mem_append_left _ (only_pinned.fixed (List.mem_append_left _ hr))) w ((prove_sub_all.trans prove_pinned).cells p.tb hw) q hq hx
    gotOff := fun r hr l hl ↦ L.link.link.gotOff r (List.mem_append_left _ (only_pinned.readOnly hr)) l (append_sub (prove_sub_all.trans prove_pinned).got (prove_sub_all.trans prove_pinned).weak hl)
    tlsOff := fun l hl r hr ↦ L.link.link.tlsOff l ((prove_sub_all.trans prove_pinned).tls hl) r (only_pinned.readOnly hr) }

end

end ProverAsm.Statement.Closed
