module

public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverX64V3Clmul.Execute.ExecOnce.LateProve
public import ProverX64V3Clmul.Execute.ExecOnce.SerialRunOf
import ProverAsm.Contract.Prove.Handoff.LateUnwritten
import ProverAsm.Model.Execute.ErrSim
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Shim.Drop.Prog.Spec
import all ProverAsm.Contract.Prove.HoldStarted
import all ProverAsm.Contract.Prove.LoadedImage
import all ProverAsm.Contract.Prove.FirstCall
import ProverAsm.Heavy

/-!
# Prove on an input whose execution reads a cell that was never written (x86-64)

The statement's executor fails on such a read (`Input.ReadsUnwritten`). The deployed one reads zero, notes the cell and goes on. So the model's run either halts, with the read noted, or it fails later.

- **`serialRun_of_unwritten`**: these two cases, from the statement's executor. `readsUnwritten_of_serial`: a run that halts with a noted read is of such an input;
- **`prove_reads_unwritten`**: a legal call of `leanvm_prover_prove` on such an input comes to one of these ends, and it is not said to which:
  - Prove's return with status 17, no length and no `pc`, as `ProveOutcome` allows (`UnwrittenEnd.returned`). Then a later call is legal, if the caller keeps what the process owns (`CallerKeeps`) and gives
    its own part of the new call (`CallerInput`);
  - an earlier return with another error, a failed allocation, or a stop inside a setup or a segment;
  - **open**: where the model's run fails after the read (`faults`), `cpu::prove`'s entry. Nothing is said past it.

It is the part of the late errors that `prove_late_error` does not have: that theorem asks that the statement's executor halts.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts EntryPost)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Statement.Build.X64 (gPowBlocks)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStopIn eventually_runsBy)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (joinStop_ok)
open ProverX64V3Clmul.Shim (EntryBase RunOk Hyp Ended Reported prove_back afterProve_ended)
open ProverAsm.Statement (OutRegion)
open ProverX64V3Clmul.Shim.StartK (startWrites keysCell)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Hints (GPowHdr TableMem)

@[expose] public section

/-- **The ends of a call of Prove from `b`** on an input whose execution reads an unwritten cell:

- `returned`: Prove's return. `made`, `serial`, `noted`: the program that `start` made, its run by the model's executor, which halts, and the read that the run notes. `ret`: the return, with what the
  model says of it (`LateReturn`). `status`: it is 17. `allowed`: the rest of what `ProveOutcome` asks for that status. `state`, `later`: as in `LateEnd`;
- `early`, `inside`: as in `LateEnd`;
- `faults`: `st` is `cpu::prove`'s entry, for a program whose run by the model of `execute_once` fails, past the read (`fails`). Nothing is proved of the rest of this call; by reading the Rust, the
  status is then the one of that fault, which `Input.FaultsWith` allows. -/
inductive UnwrittenEnd [Host] {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off S : Nat) (M : BitVec 64 → Prop) (t : Option GPowHdr)
    (x : ProverAsm.Statement.Input) (st : MachineState) : Prop
  | returned {program : ProverAsm.Model.Shim.Program} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {σ : RtState} {M' : BitVec 64 → Prop} {t' : Option GPowHdr}
      (made : ProverX64V3Clmul.Shim.StartProgram x program) (serial : SerialRun x program m1 y es) (noted : y.1.unwrittenReads ≠ #[])
      (ret : LateReturn (Block := Block) (lateCallees (serialExec program y es) ⟨y.2.2.toList⟩) b tb M t x st)
      (status : ProverAsm.Statement.status st.data = 17) (allowed : x.RateOk ∧ x.ReadsUnwritten ∧ ProverAsm.Statement.OutputWritten st.data.dmem b.outp 0 0)
      (state : LateKept b tb off M t σ M' t' st.data)
      (later : ∀ (b' : ProverX64V3Clmul.Shim.Ctx) (x' : ProverAsm.Statement.Input) (R' : BitVec 64 → Prop), b'.rt = b.rt → CallerKeeps b.rt σ tb M' t' st.data b'.σ₀ b'.m0 →
        Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b'.k → CallerInput b' x' R' →
        (∀ q, CallByte (ProverX64V3Clmul.Shim.frameSize + b'.S) 1 R' b'.buf b'.cap b'.m0 q → ¬ KeptByte σ tb M' t' q ∧ ¬ InRegions execOnly.readOnly q) →
        ∃ t'', LegalCall b' x' (InMem R' b'.m0.dmem) tb (tb + addrOf workerIdDtpoffLabel) off M' t'' ∧
          ExecOnlyAt b'.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b'.S) 1 (InMem R' b'.m0.dmem) b'.buf b'.cap b'.m0 ∧ ∀ q, M' q → ¬ InRegions execOnly.readOnly q)
  | early (end_ : ReturnK C₀ b tb x st ∨ AllocAbort st)
  | inside {σ : RtState} {m : MachineData} (called : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩)
      (stop : AllocAbort st ∨ SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopOf (StopFrom b tb off) (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st)
  | faults {program : ProverAsm.Model.Shim.Program} {err : ProverAsm.Model.Execute.ExecError}
      (at_ : st.pc = Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel) (called : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) (made : ProverX64V3Clmul.Shim.StartProgram x program)
      (fails : ProverAsm.Model.Execute.executeOnce GPow (onePlan program) program.decoded.witness (x.input.word0, x.input.word1) = .error err)

end

public section

section
variable {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program}

/-- The model of `execute_once` against the statement's executor, for `start`'s program. -/
private theorem once_sim (hv : ProverAsm.Statement.ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) :
    ProverAsm.Model.Execute.givenTwice program.decoded.witness = false ∧ ∃ R : ProverAsm.Model.Execute.Execution → Execution x.prog → Prop, (∀ e t, R e t → e.unconstrainedReads = #[]) ∧
      ProverAsm.Model.Execute.SimW (fun e : ProverAsm.Model.Execute.Execution ↦ e.unconstrainedReads ≠ #[]) R
        (ProverAsm.Model.Execute.executeOnce GPow (onePlan program) program.decoded.witness (x.input.word0, x.input.word1)) x.execution := by
  obtain ⟨hgood, henc, hwit, -, -, hexe⟩ := hsp.context hv
  have hnd : (program.decoded.witness.map (·.1)).Nodup := by
    rw [hwit]
    exact hv.2.2.2.2
  obtain ⟨C, hC⟩ := ProverAsm.Model.Execute.ctxOf_ok ProverAsm.Model.Execute.gInj hgood henc program.decoded.witness
  obtain ⟨hP, hS, hmf⟩ := ProverAsm.Model.Execute.planNew_rel ProverAsm.Model.Execute.gInj hgood henc hnd hC
  have h := ProverAsm.Model.Execute.executeOnce_simE (T := GPow) (pi := x.input) hv.1 hC hP hS hmf hnd
  rw [hexe] at h
  exact ⟨ProverAsm.Model.Execute.givenTwice_eq_false hnd, _, fun _ _ h ↦ h.1, h⟩

/-- **The model's run of an input whose execution reads an unwritten cell**: it halts, and has noted a read, or it fails. -/
theorem serialRun_of_unwritten (hv : ProverAsm.Statement.ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hR : x.ReadsUnwritten) :
    (∃ m y es, SerialRun x program m y es ∧ y.1.unwrittenReads ≠ #[]) ∨
      ∃ err, ProverAsm.Model.Execute.executeOnce GPow (onePlan program) program.decoded.witness (x.input.word0, x.input.word1) = .error err := by
  obtain ⟨hgt, R, -, h⟩ := once_sim hv hsp
  obtain ⟨pc, c, hx⟩ := hR
  rw [hx] at h
  rcases h with ⟨err, he, -⟩ | ⟨-, e, he, hb⟩
  · exact .inr ⟨err, he⟩
  · obtain ⟨m, y, es, hs⟩ := (serialRun_iff hgt).2 ⟨e, he⟩
    cases Except.ok.inj ((hs.executeOnce hgt).symm.trans he)
    exact .inl ⟨m, y, es, hs, hb⟩

/-- **A run that halts with a noted read is of an input whose execution reads an unwritten cell.** -/
theorem readsUnwritten_of_serial (hv : ProverAsm.Statement.ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) {m : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow}
    {es : List Emit} (hs : SerialRun x program m y es) (hy : y.1.unwrittenReads ≠ #[]) : x.ReadsUnwritten := by
  obtain ⟨hgt, R, hR, h⟩ := once_sim hv hsp
  rcases hx : x.execution with ⟨pc, f⟩ | t
  · rw [hx] at h
    rcases h with ⟨err, he, -⟩ | ⟨⟨c, hf⟩, -⟩
    · exact nomatch (hs.executeOnce hgt).symm.trans he
    · exact ⟨pc, c, by rw [hx]; exact congrArg _ (congrArg _ hf)⟩
  · rw [hx] at h
    obtain ⟨e, he, hr⟩ := h
    cases Except.ok.inj ((hs.executeOnce hgt).symm.trans he)
    exact absurd (hR _ _ hr) hy

end

end

public section

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd : Nat}
  {M : BitVec 64 → Prop} {t : Option GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}

/-- **`prove_reads_unwritten`, where `start` may also stop in `E'`**. `hstart` is asked at each state that `AtStart` allows for this call. -/
theorem prove_reads_unwritten_or {E' : MachineState → Prop}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor fails on a cell that was never written.
    (hR : x.ReadsUnwritten) :
    Eventually (step1 Host.exe) (fun st ↦ UnwrittenEnd C₀ b tb off S M t x st ∨ E' st) ⟨b.m0, Host.addrOf b.k⟩ := by
  have K := runCode hl hm hcd
  obtain ⟨_, hcp⟩ := K.cpuProve
  obtain ⟨_, hcw⟩ := K.executeWith
  obtain ⟨c1, c2, c3⟩ := execCode_of_listPlaced hl
  obtain ⟨⟨_, hpl⟩, ⟨_, hps⟩, ⟨_, hkm⟩, hvar, hget⟩ := execFns_of_listPlaced hl hm
  have b1 := B.build
  have b2 := B.once
  have hlib := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S - 1024 by omega)
  have hlib' := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S by omega)
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  obtain ⟨kd, hkd⟩ := isa_placed hl 31 rfl
  obtain ⟨kh, hkh⟩ := isa_placed hl 19 rfl
  have hdrop := ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) shimRepr hkd hkh hlib0.2.2.2.2.2.2.2.2.1 (by omega)
  obtain rfl := I.cellEq
  -- to `cpu::prove`'s entry
  refine (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) (prove_to_cpu_call (S := fun st ↦ AllocAbort st ∨ E' st) (C := C₀)
    (G := fun PR' _ ↦ PR' = shimRepr) (X := InRegions execOnly.readOnly) I.hyp (ObjectsAt.extra hxo) I.image I.hole I.ready I.safe I.mapped rfl I.inputHole I.apart hp
    hstart L.path
    I.keys I.inputMapped (fun _ _ _ _ _ _ ↦ ⟨shimRepr, hdrop, rfl, fun _ _ h ↦ h⟩) I.live hlib'.2.2.2.2.2.2.2.2.1)).bind fun st ⟨h, hr⟩ ↦ ?_
  rcases h with ⟨hpc, PR', σ, program, bl, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, σ', m1', m0', L', d', Z, hM, hup, hnew, -, hfr⟩ | h | h | h
  rotate_left
  · exact .done _ (.inl (.early (.inl h)))
  · exact .done _ (.inl (.early (.inr h)))
  · exact .done _ (.inr h)
  subst a0
  refine Eventually.mono (?_ : Eventually (step1 Host.exe) (UnwrittenEnd C₀ b tb off S M t x) st) fun _ h ↦ .inl h
  have A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off (fun d ↦ sharedMem tb (withTables M d) t) x σ program bl st.data := ⟨a1, a2, a3, callerPlaces_of I.hyp.toEntryBase a6 a5⟩
  have hs := publish_start a2 a3 a7 hρ L.path
  have hld := ExecLoaded.at_call_of hxo I.ready.table hMx a8 a3 hlk c3
  obtain ⟨m, pc⟩ := st
  obtain rfl : pc = _ := hpc
  rcases serialRun_of_unwritten hv A.made hR with ⟨m1, y, es, hser, hne⟩ | ⟨err, hf⟩
  swap
  · exact .done _ (.faults rfl hr A.made hf)
  have hu : (serialExec (Block := Block) program y es).unconstrainedReads ≠ [] := fun h ↦ hne (Array.toList_eq_nil_iff.1 h)
  have once := once_inside_of (W := StopFrom b tb off) (G := fun st ↦ AllocAbort st ∨ SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopOf (StopFrom b tb off) (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st)
    (fun _ h ↦ h.elim (fun h ↦ .inl (.stop (ProverX64V3Clmul.Shim.atStop_of_atAllocFailure h.1))) fun h ↦ h.elim (·.ends) fun h ↦ .inl (.stop (joinStop_ok.1 _ h.1)))
    (once_tied (Block := Block) hpl hps hkm c1 c2 c3 hs hld A.made hv hser B.contracts B.df (envLookup_once hvar hget hge hs B.contracts h1 h3) h1 h2 h3 ⟨b.m0, Host.addrOf b.k⟩)
  have hcpu := publish_unwritten K.head B hcp hcw A hs once hlib.1 (by omega) hu
  have hret := late_from_call I hxo L.path hp hlib'.2.2.2.2.2.2.2.2.1 hlib0.2.2.2.2.2.2.2.2.1
    (fun rt hf ↦ ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) shimRepr hkd hkh hf (by omega)) hlib'.1 hρ Z hM hup hnew hfr A hs hld a9
    hcpu
  refine (untie (G := fun st ↦ (AllocAbort st ∨ SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopOf (StopFrom b tb off) (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st) ∧
      InOnceOf (StopFrom b tb off) (publishVocab tb off σ m m.dmem) (shimRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedRepr Block) b.rt (S + segRunFrame + frameSize) x
        (fun p ↦ callMine b.S m p ∨ HeldMem σ (sharedMem tb (withTables M m.dmem) t) p) σ m ⟨b.m0, Host.addrOf b.k⟩ st) (P := UnwrittenEnd C₀ b tb off S M t x)
    hr (hret.mono fun st h ↦ ?_)).mono fun _ hx ↦ hx.1.elim (fun h ↦ .inside hr h.1) id
  rcases h with ⟨-, k2, ⟨k4, k5⟩, σe, M', t', k3⟩ | h
  · have h17 : ProverAsm.Statement.status st.data = 17 := k4.elim (·.2) fun h ↦ absurd h.1 hu
    refine .inr (.returned A.made hser hne k2 h17 ⟨hρ, hR, k5⟩ k3 fun b' x' R' hrt k hp' C hobj ↦ ?_)
    obtain ⟨t'', hK', hs⟩ := k3.kept.keep k3.rt.2.1 k3.rt.2.2 k
    exact ⟨t'', I.later hK' hp' (C.toProve (hrt ▸ k.rt) k.hole) fun q hq hx ↦ (hobj q hq).1 (hs q hx), hK'.execOnlyAt hxo fun q hq ↦ (hobj q (hq.imp_left And.left)).2, hK'.mem_off⟩
  · exact .inl h

/-- **A legal call of Prove on an input whose execution reads an unwritten cell** comes to an end of `UnwrittenEnd`: the return with status 17, an earlier error return or stop, or, where the model's
run fails after the read, `cpu::prove`'s entry (that case is open). A later call is legal on the conditions of `later`. The premises are those of `prove_late_error` without the ones on the statement's executor, and `hR` in their place. -/
theorem prove_reads_unwritten
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartEnds ProverX64V3Clmul.Runtime.AllocAbort shimRepr b tb x R)
    -- The statement's executor fails on a cell that was never written.
    (hR : x.ReadsUnwritten) :
    Eventually (step1 Host.exe) (UnwrittenEnd C₀ b tb off S M t x) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_reads_unwritten_or (E' := fun _ ↦ False) hl hm hp hcd L hlk hxo B hge h1 h2 h3 I hMx hv hρ (fun m h hm ↦ (hstart m h hm).mono fun _ ↦ Or.imp_right .inl) hR).mono fun _ h ↦ h.resolve_right id

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.serialRun_of_unwritten
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.readsUnwritten_of_serial
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_reads_unwritten
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_reads_unwritten_or
