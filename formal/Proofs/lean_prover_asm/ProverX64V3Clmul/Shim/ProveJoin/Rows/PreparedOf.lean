import ProverX64V3Clmul.Shim.ProveJoin.Rows.Prepared
import ProverX64V3Clmul.Shim.ProveJoin.FromPieces
import ProverX64V3Clmul.Shim.ExecuteJoin.FirstReturn
import ProverX64V3Clmul.Shim.ExecuteJoin.Return
import ProverX64V3Clmul.Shim.ExecuteJoin.StartEnds
import ProverX64V3Clmul.Shim.ExecuteJoin.StartedOk
import ProverX64V3Clmul.Shim.ExecuteJoin.StartedRefused
import ProverX64V3Clmul.Shim.ExecuteJoin.EntryToStart
import ProverX64V3Clmul.Shim.ExecuteJoin.ToExecuteWith
import ProverAsm.Contract.Prove.LateImage
import ProverAsm.Contract.Prove.Handoff.FromEntry
import ProverAsm.Model.Shim.AdviceCtx
import ProverAsm.Heavy

/-!
# C11.02: the run from the entry to the core call (x86-64)

- **`proveProgramPrepared`**: `ProveProgramPrepared` holds, with no premise. `prove_prepared_first`: on an execution that stands still at the return address, the core call or the return comes before the execution has left the call.
- **`executeProgramPrepared_of_pieces`**: `ExecuteProgramPrepared`, from two open pieces of Execute's join, `CauseOfStart` and `AgainOn`. Both speak of `start`'s ends alone.
- `execute_prepared_or_stop`: the same run with no premise, where a stop is a failed allocation or an end in a request for random bytes, and no cause is named.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced)
open ProverAsm.Model.End (HeapBlock fieldOf)
open ProverAsm.Model.End.Repr (callRepr shimRepr)
open ProverAsm.Runtime.Hrk (HrkCallsOn Seen)
open ProverAsm.Statement.Closed (End NoMemory NotLeft)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul.DispKit (BackFrom Trace)
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim.ExecuteJoin (AllPlaced AtExit AgainOn AtStart AtExecute AtExecuteWith CauseOfStart StartEndsFrom SlotRefused)
open ProverX64V3Clmul.Shim.StartK (StartPostK startWrites)
open Frozen.P06 (RandomBytesEnd)
open Frozen.P08 (exitHost)

/-- **A program that `start` made is the one of the input.** -/
theorem programOf {x : Input} {p : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {d : DataMem} {a : BitVec 64} (hv : ValidInput x) (made : StartProgram x p) (h : shimRepr.programAt d a p bl) : ProgramOf x p d a where
  made := made
  bytecode := made.stacked hv
  iv := by
    have h := iv_bytes (show callRepr.programAt d a p bl from h)
    rwa [made.stacked hv, List.toList_toArray] at h
  witness := (made.context hv).2.2.1

/-! ## Prove -/

section
variable [Host] {r : Nat → MachineState} {b : Ctx} {x : Input} {R M : BitVec 64 → Prop} {t : Option GPowHdr} {tb : BitVec 64} {off Sw S Sc kp ke i c : Nat} {V : Seen} {eno : BitVec 64} {σ : RtState}
  {p : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}

/-- RSP at the call of `cpu::prove`. -/
private theorem core_rsp {st : MachineState} (h : CallKnown b tb off x R M t σ p bl st) : rspOf st.data = b.base := by
  obtain ⟨-, -, -, -, _, _, _, _, _, -, -, -, -, hfr⟩ := h
  obtain ⟨_, _, _, -, -, -, hA, -, -, -, -, hm, -, -, -⟩ := hfr
  exact (callProve_regs hA hm).1

/-- **The call of `cpu::prove` has the program.** -/
theorem _root_.ProverX64V3Clmul.Execute.ExecOnce.CallPlace.core (hv : ValidInput x) (h : CallPlace r b tb off R M t x i c σ p bl m) : ProveCoreCall b x (r c) := by
  rw [h.entry]
  have A := h.known.1
  exact ⟨rfl, h.ret, core_rsp h.known, σ, p, bl, programOf hv A.made A.pre.2.2.1, A.pre⟩

theorem proveProgramPrepared : ProveProgramPrepared := by
  intro r b x R M t tb off Sw S Sc kp ke V eno P
  obtain ⟨_, _, _, _, _, E⟩ := P.sections
  have hbuf : ¬ (b.cap ≠ 0 ∧ b.buf.toNat = 0) := fun ⟨h1, h2⟩ ↦ (P.legal.hyp.output.2.2.2.2 h1).1 (BitVec.eq_of_toNat_eq h2)
  rcases publication_ends_run (Block := Unit) P.hints P.listed P.more P.entry P.execution P.core P.link E P.execLink P.objects P.library P.profile P.room.1 P.room.2.1 P.room.2.2 ⟨P.legal.hyp.align, P.legal.hyp.df⟩ P.legal P.kept P.valid P.rate
    P.trace P.start P.random P.mask P.tables P.replay with h | ⟨n, h⟩
  swap
  · exact ⟨n, .inr (.inr (.random h))⟩
  cases h with
  | @early _ n _ _ back status =>
    refine ⟨n, .inr (.inl ⟨⟨back.ret.1, back.ret.2.1⟩, ?_⟩)⟩
    rcases status with h4 | ⟨bad, h16, w⟩
    · exact ⟨.inl h4, refused_written P.rate hbuf back.ret.2.2.2.2.1 h4⟩
    · exact ⟨.inr ⟨bad, h16⟩, w⟩
  | startup stop _ _ => exact ⟨_, .inr (.inr (.memory stop))⟩
  | rate at_ _ _ => exact ⟨_, .inl (at_.core P.valid)⟩
  | rateStop at_ _ _ _ _ _ => exact ⟨_, .inl (at_.core P.valid)⟩
  | called at_ _ _ => exact ⟨_, .inl (at_.core P.valid)⟩

/-- **The core call or the return before it, on an execution that stands still at the return address**: the execution has not left the call before. -/
theorem prove_prepared_first (P : ProveRun r b x R M t tb off Sw S Sc kp ke V eno) (H : Halts1 (retOf b.m0) r) :
    (∃ n, NotLeft r n ∧ (ProveCoreCall b x (r n) ∨ (BackFrom b.m0 (r n) ∧ (status (r n).data = 4 ∨ ¬ x.RateOk ∧ status (r n).data = 16) ∧ OutputWritten (r n).data.dmem b.outp 0 0))) ∨ ∃ n, StopAt r b tb off V eno n := by
  obtain ⟨n, h | h | h⟩ := proveProgramPrepared r b x R M t tb off Sw S Sc kp ke V eno P
  · obtain ⟨j, hj, e⟩ := H.first (by rw [P.start]) n
    exact .inl ⟨j, hj, .inl (e ▸ h)⟩
  · obtain ⟨j, hj, e⟩ := H.first (by rw [P.start]) n
    exact .inl ⟨j, hj, .inr (by rw [e]; exact h)⟩
  · exact .inr ⟨n, h⟩

end

/-! ## Execute -/

section
variable [Host] {c : ExecuteJoin.Call} {r : Nat → MachineState}

private theorem placed_at (h : ListPlaced) (a : Nat) {b : Nat} {dir : List (String × Program)} {l : String} {F : Program} (ha : ProverAsm.Statement.X64.proverDirs[a]? = some dir) (hb : dir[b]? = some (l, F)) :
    ∃ k, Placed F k := h (l, F) (List.mem_flatten.mpr ⟨dir, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩)

/-- **The call of `execute_with` has the program.** -/
private theorem with_core {k ke : Nat} {σ : RtState} {M : BitVec 64 → Prop} {t : Option GPowHdr} {p : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m2 : MachineData} {st : MachineState} (hc : c.Legal)
    (hke : Placed ProverX64V3Clmul.Execute.ExecuteExecute.code ke) (A : AtExecute c k σ M t p bl m2) (h : AtExecuteWith c ke σ M t p bl m2 st) : ExecuteCoreCall c st := by
  obtain ⟨h1, h2, h3, h4⟩ := h.pre.pre
  have h3 := (ProverAsm.Model.End.programAt_only.1 h3).1
  refine ⟨h.pc, ⟨ke, hke, h.ret⟩, ?_, σ, p, bl, programOf hc.valid A.made h3, h1, h2, h3, h4⟩
  rw [h.rsp, A.frame.rsp, BitVec.sub_sub, ← BitVec.ofNat_add]

/-- **From `start`'s return**: the call of `execute_with`, or the entry's return with status 4. -/
private theorem from_start (hl : AllPlaced) (hc : c.Legal) (hr : Trace r) {k i j : Nat} (hk : Placed ProverX64V3Clmul.Prove.LeanvmProverExecute.code k) (A : AtStart c k (r i)) (hb : BackFrom (r i).data (r j))
    (hp : StartPostK shimRepr c.rt c.S (InRegions (startWrites c.tb)) c.tb c.σ c.x (r i).data (r j).data) :
    ∃ n, j ≤ n ∧ (ExecuteCoreCall c (r n) ∨ fieldOf (r j).data.dmem (reg (r i).data .rdi) 0 = 2 ^ 64 - 1 ∧ BackFrom c.m (r n) ∧ status (r n).data = 4 ∧ OutputWritten (r n).data.dmem (reg c.m .rsi) 0 0) := by
  have e : r i = ⟨(r i).data, Kraken.label! startLabel⟩ := by rw [← A.pc]
  have A' : AtStart c k ⟨(r i).data, Kraken.label! startLabel⟩ := e ▸ A
  by_cases hs : fieldOf (r j).data.dmem (reg (r i).data .rdi) 0 = 2 ^ 64 - 1
  · obtain ⟨n, hn, d1, d2, d3, -⟩ := (ExecuteJoin.started_refused c k _ _ hl hk hc A' hb hp hs).2.along_trace hr rfl
    exact ⟨n, hn, .inr ⟨hs, d1, d2, d3⟩⟩
  obtain ⟨ke, hke⟩ := placed_at hl.1 2 (b := 7) rfl rfl
  obtain ⟨n1, h1, c1, σ, M, t, p, bl, a2⟩ := (ExecuteJoin.started_ok c k _ _ hl hk hc A' hb hp hs).along_trace hr rfl
  obtain ⟨n, h2, a3⟩ := (ExecuteJoin.to_execute_with c k ke σ M t p bl _ hl hke hc a2).along_trace hr (show r n1 = ⟨(r n1).data, Kraken.label! ExecuteJoin.executeCoreLabel⟩ by rw [← c1])
  exact ⟨n, h1.trans h2, .inl (with_core hc hke a2 a3)⟩

/-- **The run of Execute from its entry to the core call, with no premise**: a stop is a failed allocation or an end in a request for random bytes, inside the call of `start` at the place `i`. Its cause is not named. -/
theorem execute_prepared_or_stop (hl : AllPlaced) (hc : c.Legal) {V : Seen} {e : BitVec 64} (hr : Trace r) (hH : HrkCallsOn r c.rt c.rt.budget e V) (h0 : r 0 = c.start) :
    ∃ n, ExecuteCoreCall c (r n) ∨ (BackFrom c.m (r n) ∧ status (r n).data = 4 ∧ OutputWritten (r n).data.dmem (reg c.m .rsi) 0 0) ∨ ∃ i ≤ n, (r i).pc = Kraken.label! startLabel ∧ (AllocAbort (r n) ∨ RandomBytesEnd r V e i n) := by
  obtain ⟨k, hk⟩ := placed_at hl.1 9 (b := 5) rfl rfl
  obtain ⟨i, -, A⟩ := (ExecuteJoin.entry_to_start c k hl hk hc).along_trace hr h0
  obtain ⟨j, hj, ⟨hb, hp⟩ | h⟩ := ExecuteJoin.start_comes_back hl hc hr hH A
  · obtain ⟨n, -, h | h⟩ := from_start hl hc hr hk A hb hp
    · exact ⟨n, .inl h⟩
    · exact ⟨n, .inr (.inl h.2)⟩
  · exact ⟨j, .inr (.inr ⟨i, hj, A.pc, h⟩)⟩

/-- The same run with each stop named. -/
private theorem prepared_on (h2 : StartEndsFrom) (hA : AgainOn) (hl : AllPlaced) (hc : c.Legal) {V : Seen} {e : BitVec 64} (hr : Trace r) (hH : HrkCallsOn r c.rt c.rt.budget e V) (h0 : r 0 = c.start) :
    ∃ n, ExecuteCoreCall c (r n) ∨ (BackFrom c.m (r n) ∧ status (r n).data = 4 ∧ OutputWritten (r n).data.dmem (reg c.m .rsi) 0 0 ∧ NoMemory r 0 n) ∨ End e r n := by
  obtain ⟨k, hk⟩ := placed_at hl.1 9 (b := 5) rfl rfl
  obtain ⟨i, -, A⟩ := (ExecuteJoin.entry_to_start c k hl hk hc).along_trace hr h0
  obtain ⟨j, -, hb, hp, hn⟩ | ⟨j, h⟩ := ExecuteJoin.start_ends h2 hA hl hk hc hr hH h0 A
  swap
  · exact ⟨j, .inr (.inr h)⟩
  obtain ⟨n, h1, h | ⟨hs, d1, d2, d3⟩⟩ := from_start hl hc hr hk A hb hp
  · exact ⟨n, .inl h⟩
  · exact ⟨n, .inr (.inl ⟨d1, d2, d3, ExecuteJoin.noMemory_from (hn hs) h1⟩)⟩

end

/-- `cpu::execute::execute` has code only. -/
private theorem execute_noData : noData ProverX64V3Clmul.Execute.ExecuteExecute.code = true := by decide +kernel

/-- The core call at the host with data at the return address is one at the first host. -/
private theorem core_unmask [H : Host] {c : ExecuteJoin.Call} {N : Nat → Prop} [DecidablePred N] {st : MachineState} (h : @ExecuteCoreCall (H.mask N) c st) : ExecuteCoreCall c st := by
  obtain ⟨h1, ⟨ke, h2, h3⟩, h4, h5⟩ := h
  rw [mask_inst] at h1 h5
  rw [mask_addrOf] at h3
  exact ⟨h1, ⟨ke, placed_unmask execute_noData h2, h3⟩, h4, h5⟩

/-- **The text for Execute, from the two open pieces on `start`'s ends.** -/
theorem executeProgramPrepared_of_pieces (cause : ∀ [Host], CauseOfStart) (again : ∀ [Host], AgainOn) [Host] : ExecuteProgramPrepared := by
  intro c hl hc r V e ht A h0
  have hr : retOf (r 0).data = retOf c.m := by rw [h0]; rfl
  obtain ⟨u, φ, P, hu, hH, hu0⟩ := ExecuteJoin.stands_still ht A h0
  obtain ⟨j, h⟩ := @prepared_on (ExecuteJoin.exitOf c) c u (@ExecuteJoin.startEnds_of_cause (ExecuteJoin.exitOf c) (@cause (ExecuteJoin.exitOf c))) (@again (ExecuteJoin.exitOf c)) (ExecuteJoin.placed_exit hl hc) (ExecuteJoin.legal_exit hl hc A) V e hu hH hu0
  refine ⟨φ j, fun l hl' ↦ hr ▸ P.off j l hl', ?_⟩
  rcases h with h | ⟨h1, h2, h3, h4⟩ | h
  · exact .inl (P.at_ j ▸ core_unmask h)
  · rw [ExecuteJoin.noMemory_mask] at h4
    rw [P.at_] at h1 h2 h3
    exact .inr (.inl ⟨h1, h2, h3, P.noMemory0 h4⟩)
  · exact .inr (.inr (ExecuteJoin.end_back (hr ▸ P) hc.outside hr (ExecuteJoin.end_unmask h)))

end ProverX64V3Clmul.Shim.ProveJoin.Rows

#guard_axioms ProverX64V3Clmul.Shim.ProveJoin.Rows.proveProgramPrepared
#guard_axioms ProverX64V3Clmul.Shim.ProveJoin.Rows.prove_prepared_first
#guard_axioms ProverX64V3Clmul.Shim.ProveJoin.Rows.execute_prepared_or_stop
#guard_axioms ProverX64V3Clmul.Shim.ProveJoin.Rows.executeProgramPrepared_of_pieces
