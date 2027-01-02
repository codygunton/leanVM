import ProverX64V3Clmul.Shim.ProveJoin.Pieces
import ProverX64V3Clmul.Shim.ProveJoin.Rows.Return
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Whole
import ProverX64V3Clmul.Shim.Drop.Prog.Spec
import ProverX64V3Clmul.Runtime.AllocAbortOf
import ProverAsm.Heavy

/-!
# The return of Prove from its pieces

`prove_return`: each execution of a legal call that stands still at the return address comes, before it has left the call, to an end of the end statement, or to a right return (`RightProve`).
-/

namespace ProverX64V3Clmul.Shim.ProveJoin

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement LeanVM.Prover
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Model.End (HeapBlock EntryTypes fieldOf proveBytes)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Runtime.Hrk (Seen)
open ProverAsm.Statement.Closed (End NoMemory NotLeft)
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced)
open ProverX64V3Clmul.DispKit (BackFrom)
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Runtime (MemoryAbort)
open ProverAsm.Contract.Prove.Cut
open ProverAsm.Contract.Bus.Rows ProverX64V3Clmul.Shim.ProveJoin.Rows

/-- **A right return of Prove at the place `j`**: the outcome of the end statement, status 4 only after a request for memory that got none, and the caller's state. -/
structure RightProve [Host] (r : Nat → MachineState) (b : Ctx) (x : Input) (tb : BitVec 64) (off : Nat) (M : BitVec 64 → Prop) (t : Option GPowHdr) (j : Nat) : Prop where
  outcome : ProveOutcome x b.outp b.buf b.cap (r j).data.dmem (status (r j).data)
  refused : status (r j).data = 4 → NoMemory r 0 j
  returned : ProveReturned b tb off M t (r j)

section
variable [Host] {r : Nat → MachineState} {b : Ctx} {x : Input} {R M : BitVec 64 → Prop} {t : Option GPowHdr} {tb : BitVec 64} {off Sw S Sc kp ke i c : Nat} {V : Seen} {eno : BitVec 64} {σ : RtState}
  {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} {j n f : Nat}

omit [Host] in
/-- **Each state of a halted execution is one before it has left the call, or at the return**, and so is each state before it. -/
private theorem Halts1.first_all {a : Int64} (h : Halts1 a r) (ha : a = retOf (r 0).data) (n : Nat) : ∃ j, NotLeft r j ∧ r j = r n ∧ ∀ l ≤ n, ∃ l' ≤ j, r l' = r l := by
  classical
  by_cases hx : ∃ l, l < n ∧ (r l).pc = a
  · have hm : ∀ {m}, m < Nat.find hx → ¬ (m < n ∧ (r m).pc = a) := fun h ↦ Nat.find_min hx h
    obtain ⟨h1, h2⟩ := Nat.find_spec hx
    refine ⟨Nat.find hx, fun l hl hp ↦ hm hl ⟨hl.trans h1, hp.trans ha.symm⟩, (h _ n h2 h1.le).symm, fun l _ ↦ ?_⟩
    rcases Nat.le_total l (Nat.find hx) with hl | hl
    · exact ⟨l, hl, rfl⟩
    · exact ⟨_, Nat.le_refl _, (h _ l h2 hl).symm⟩
  · exact ⟨n, fun l hl hp ↦ hx ⟨l, hl, hp.trans ha.symm⟩, rfl, fun l hl ↦ ⟨l, hl, rfl⟩⟩

omit [Host] in
/-- **Each state of a halted execution is one before it has left the call, or at the return.** -/
theorem Halts1.first {a : Int64} (h : Halts1 a r) (ha : a = retOf (r 0).data) (n : Nat) : ∃ j, NotLeft r j ∧ r j = r n :=
  let ⟨j, h1, h2, _⟩ := h.first_all ha n; ⟨j, h1, h2⟩

/-- A halted execution that ended for its threads did so before it left the call. -/
theorem Halts1.many {a : Int64} (h : Halts1 a r) (ha : a = retOf (r 0).data) {n : Nat} (hm : ManyThreads r n) : ∃ j, NotLeft r j ∧ ManyThreads r j := by
  obtain ⟨hs, i, hi, T, hT, hn⟩ := hm
  obtain ⟨j, hj, e, hl⟩ := h.first_all ha n
  obtain ⟨i', hi', e'⟩ := hl i hi
  exact ⟨j, hj, e ▸ hs, i', hi', T, e' ▸ hT, hn⟩

private theorem isa_placed (h : ListPlaced) (i : Nat) {l : String} {F : List Directive} (hi : ProverAsm.Statement.X64.isaFns[i]? = some (l, F)) : ∃ k, Placed F k :=
  h (l, F) (List.mem_flatten.mpr ⟨ProverAsm.Statement.X64.isaFns, by simp [ProverAsm.Statement.X64.proverDirs], List.mem_of_getElem? hi⟩)

/-- **From `cpu::prove`'s return with the specification's result to Prove's.** -/
theorem core_proof_returns (P : ProveRun r b x R M t tb off Sw S Sc kp ke V eno) (B : CallPlace r b tb off R M t x i c σ program bl m) (hρ : x.RateOk) (hx : ∃ ex, x.execution = .ok ex) (h : CoreProof b tb off M t x σ program m (r f)) :
    ∃ n, ProveOutcome x b.outp b.buf b.cap (r n).data.dmem (status (r n).data) ∧ ProveReturned b tb off M t (r n) := by
  obtain ⟨⟨f1, f2⟩, C, hres, hf⟩ := h
  have hl := P.listed
  have L := P.library
  have b1 := L.build
  have hlib' := contracts_up L.contracts.1 (show b.rt.budget ≤ b.S by omega)
  have hlib0 := contracts_up L.contracts.1 (Nat.le_refl _)
  obtain ⟨kd, hkd⟩ := isa_placed hl 31 rfl
  obtain ⟨kh, hkh⟩ := isa_placed hl 19 rfl
  obtain ⟨A, a7, hld, a9, σ', m1', m0', L', d', Z, hM, hup, hnew, -, hfr⟩ := B.known
  obtain ⟨n, hfn, ⟨h1, h2, h3, h4, -, h6⟩, ⟨hrate, hb, r', rfl, hr, hw⟩, ⟨_, _, _, k⟩, -, -⟩ := (return_from_ret_kept (Q := fun _ ↦ True) P.legal P.objects P.link.path P.entry hlib'.2.2.2.2.2.2.2.2.1 hlib0.2.2.2.2.2.2.2.2.1
    (fun rt hf ↦ ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) shimRepr hkd hkh hf (by omega)) hlib'.1
    Z hM hup hnew hfr A ⟨tabled_start (vocab_restart A.shared.shared.1), A.shared.shared.2⟩ hld a9 (fun h ↦ ⟨h, trivial⟩) ⟨f1, f2, hf⟩).along_trace P.trace rfl
  refine ⟨n, ?_, ⟨h1, h2⟩, h3, h4, h6, _, _, _, k.rt, k.own, k.kept, fun c hc hn ↦ (k.blocks c hc hn).1, k.kept.laterCalls P.legal P.objects k.rt.2.1 k.rt.2.2⟩
  rcases hres with ⟨bytes, hres, hp⟩ | ⟨hres, hnone⟩
  · have hW : r'.W C b x = if b.cap < bytes.length then ⟨ProverAsm.Model.Shim.statusBufferTooSmall, bytes.length, 0, none⟩ else ⟨ProverAsm.Model.Shim.statusOk, bytes.length, 0, some bytes⟩ := by
      rw [Run.W_eq hrate, show r'.cpu C x = .ok bytes from hres]
      unfold ProverAsm.Model.Shim.proveWrites
      simp only [hb, ↓reduceIte]
    by_cases h : b.cap < bytes.length
    · rw [ite_eq_left h] at hW
      rw [hW] at hr
      exact .inr (.inl ⟨hr.1, bytes, hp, h, hr.2⟩)
    · rw [ite_eq_right h] at hW
      rw [hW] at hr
      exact .inl ⟨hr.1, bytes, hp, hr.2, hw bytes (by rw [hW])⟩
  · have hW : r'.W C b x = ⟨ProverAsm.Model.Shim.statusGrindFailed, 0, 0, none⟩ := by
      rw [Run.W_eq hrate, show r'.cpu C x = .error .grindFailed from hres]
      unfold ProverAsm.Model.Shim.proveWrites
      simp only [hb, ↓reduceIte]
    rw [hW] at hr
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨.inr hr.1, hρ, hx, hnone, hr.2⟩)))))

/-- **An error return has the outcome of the end statement.** -/
theorem ErrorWay.outcome (h : ErrorWay r b tb x n) : ProveOutcome x b.outp b.buf b.cap (r n).data.dmem (status (r n).data) := by
  cases h with
  | refused _ _ s => exact .inr (.inr (.inl s))
  | rate bad s w => exact .inr (.inr (.inr (.inl ⟨s, bad, w⟩)))
  | unread _ taken reads _ s w => exact .inr (.inr (.inr (.inr (.inl ⟨s, taken, reads, w⟩))))
  | stack _ taken halts none _ s w => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨.inl s, taken, halts, none, w⟩)))))
  | fault _ taken _ allowed _ s w => exact .inr (.inr (.inr (.inr (.inr (.inr ⟨taken, _, s ▸ allowed, w⟩)))))

/-! ## The return -/

/-- **The return of `leanvm_prover_prove`, from its pieces.** Before the execution has left the call it comes to an end of the end statement, or it ends for its threads, or it comes to a right return. -/
theorem prove_return (h1 : ToExecution)
    (c1 : ∀ [Host], BusCallInputs) (c2 : ∀ [Host], ∀ rt S0 Sw tb cell off, BytecodeShareReturn rt S0 Sw tb cell off) (c4 : ∀ [Host], ∀ rt S0 Sw tb cell off, TableReturn rt S0 Sw tb cell off)
    (c5 : ∀ [Host], TablesToRebuild) (c6 : ∀ [Host], RebuildToReduction) (c7 : ∀ [Host], ∀ rt S0 Sw tb cell off, KeccakReturn rt S0 Sw tb cell off) (c8 : ∀ [Host], ReductionToOpening)
    (c9 : ∀ [Host], ∀ rt S0 Sw tb cell off, PcsReturn rt S0 Sw tb cell off) (c10 : ∀ [Host], OpeningToReturn) (v1 : OpeningAccepted) (v2 : RunIsProof)
    (h3 : FromExecutionReturn) (h4 : CauseOfRefusal) (h5 : CauseOfStatus4) (h6 : SetupStopNamed) (h7 : SetupStopInExecution) (h8 : RandomStopNamed)
    (H : HaltedRun r b x R M t tb off Sw S Sc kp ke V eno) : Ends eno r ∨ (∃ j, NotLeft r j ∧ ManyThreads r j) ∨ ∃ j, NotLeft r j ∧ RightProve r b x tb off M t j := by
  have P := H.run
  have first := H.halts.first (by rw [P.start])
  have good : ∀ n, ProveOutcome x b.outp b.buf b.cap (r n).data.dmem (status (r n).data) → ProveReturned b tb off M t (r n) → ∃ j, NotLeft r j ∧ RightProve r b x tb off M t j := fun n ho hr ↦ by
    obtain ⟨j, hj, e⟩ := first n
    rw [← e] at ho hr
    exact ⟨j, hj, ho, h5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H j hj hr.back, hr⟩
  have abort : ∀ n, MemoryAbort (r n) → Ends eno r := fun n ha ↦ by
    obtain ⟨j, hj, e⟩ := first n
    exact h4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H j hj (e ▸ ha)
  rcases prove_errors P with ⟨n, h | h | ⟨i, c, σ, program, bl, m, B⟩⟩
  · exact .inr (.inr (good n h.1.outcome h.2))
  · cases h with
    | memory h => exact .inl (abort n (.inl h))
    | setup h => exact .inl (h6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H n h)
    | random h => exact .inl (h8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H n h)
  obtain ⟨C, Rel, σ1, e, ks, ebl, kbl, mx, cold, T, pool, wp, sc, q, hq, E⟩ := h1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H i c σ program bl m n B
  have done : ∀ j, q ≤ j → DoneAt r b x tb off σ1 ebl kbl mx cold T pool wp sc j → ∃ j, NotLeft r j ∧ RightProve r b x tb off M t j := fun j hj hd ↦ by
    obtain ⟨f, -, hf⟩ := h3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H i c σ program bl m B.call C Rel σ1 e ks ebl kbl mx cold T pool wp sc q hq E j hj hd
    obtain ⟨n', ho, hr⟩ := core_proof_returns P B.call B.taken (let ⟨⟨ex, _, hx, _⟩, _⟩ := hd; ⟨ex, hx⟩) hf
    exact good n' ho hr
  obtain ⟨szs, secs, sp, sq, sv, hsec⟩ := P.sections
  obtain ⟨j, hj, h | h | h | ⟨hc, h⟩ | h⟩ := execution_return c1 c2 BusTables.busToTables c4 c5 c6 c7 c8 c9 c10 v1 v2 (ProverAsm.Contract.Prove.PlacedCode.runCode P.listed P.more P.execution) P.listed P.more H.link hsec P.library H.worker H.hole E.model E.entry P.valid B.taken P.trace E.here
  · exact .inr (.inr (done j hj h))
  · exact absurd h (E.clean j hj)
  · exact .inl (abort j h)
  · exact (h7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H i c σ program bl m B.call C Rel σ1 e ks ebl kbl mx cold T pool wp sc q hq E hc j hj h).imp_right fun ⟨j', h1, h2⟩ ↦ .inr (done j' h1 h2)
  · exact .inr (.inl (H.halts.many (by rw [P.start]) h))

end

end ProverX64V3Clmul.Shim.ProveJoin

#guard_axioms ProverX64V3Clmul.Shim.ProveJoin.prove_return
