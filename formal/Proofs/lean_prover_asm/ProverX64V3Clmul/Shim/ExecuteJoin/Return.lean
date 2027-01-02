import ProverX64V3Clmul.Shim.ExecuteJoin.ExecuteWith
import ProverAsm.Heavy

/-!
# The return of `leanvm_prover_execute`, from its pieces (x86-64)

**`entry_return`**: `EntryReturn`, from the pieces of `Texts.lean`. They are its only premises: eight on the code, and two on the one execution, `ExecuteWithOn` (`execute_with` with the cause of each stop) and `AgainOn` (requests for random bytes that are asked again for ever).
`EntryReturn.part`: each row that speaks of the return. The end statement is in `Closed.lean`.

The steps that the join adds, all proved here: the executor's result exists for each input (`ran_total`) and is the statement's (`outcome_ran`, `outcome_fault`); what the run of a piece comes to, the execution `r` comes to (`Eventually.along_trace`);
a stop of `start` is an end of the statement (`random_end`).
-/

namespace ProverX64V3Clmul.Shim.ExecuteJoin

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced)
open ProverAsm.Model.Execute (ExecError executeOnce givenTwice)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Shim (ExecuteSpec executionWordsOf executeSpec_of_executeOnce)
open ProverAsm.Runtime.Hrk (HrkCallsOn Seen)
open ProverX64V3Clmul.DispKit (BackFrom Trace)
open ProverX64V3Clmul.Execute.ExecOnce (executeOnce_start serialExec serial_cases)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Runtime.Hrk (EntropyAt EntropyBlocked EntropyEndless)
open ProverAsm.Statement.Closed (End NoMemory anyAnswer)
open ProverX64V3Clmul.Shim.StartK (StartPostK startWrites)

/-! ## The executor's result -/

section
variable {x : Input} {p : ProverAsm.Model.Shim.Program}

/-- **The executor has a result on each input.** -/
theorem ran_total (x : Input) (p : ProverAsm.Model.Shim.Program) : ∃ run, Ran x p run := by
  rcases serial_cases x p with h | ⟨m, e, h1, h2⟩ | ⟨m, y, es, h⟩
  · exact ⟨_, .inr ⟨_, .inr ⟨h, rfl⟩, rfl⟩⟩
  · by_cases hf : (onePlan p).mainFrame < ProverAsm.Model.Execute.maxCells
    · exact ⟨_, .inr ⟨e, .inl ⟨m, hf, h1, h2⟩, rfl⟩⟩
    · exact ⟨_, .inr ⟨_, .inr ⟨Nat.le_of_not_lt hf, rfl⟩, rfl⟩⟩
  · exact ⟨_, .inl ⟨m, y, es, h, rfl⟩⟩

/-- The model of `execute_once` on the program of the input meets `ExecuteSpec`. -/
private theorem once_spec (hv : ValidInput x) (hsp : StartProgram x p) :
    ExecuteSpec x (executeOnce GPow (onePlan p) p.decoded.witness (x.input.word0, x.input.word1)) ∧ givenTwice p.decoded.witness = false := by
  obtain ⟨hgood, henc, hwit, hmf', hctx, -⟩ := hsp.context hv
  have hnd : (p.decoded.witness.map (·.1)).Nodup := by
    rw [hwit]
    exact hv.2.2.2.2
  obtain ⟨C, hC⟩ := ProverAsm.Model.Execute.ctxOf_ok ProverAsm.Model.Execute.gInj hgood henc p.decoded.witness
  obtain ⟨hP, hS, hmf⟩ := ProverAsm.Model.Execute.planNew_rel ProverAsm.Model.Execute.gInj hgood henc hnd hC
  exact ⟨executeSpec_of_executeOnce hv.1 (hctx ▸ hC) hP hS (hmf.trans hmf') hnd, ProverAsm.Model.Execute.givenTwice_eq_false hnd⟩

/-- **The words of the run** are those of an execution that the statement's account allows. -/
theorem ran_ok (hv : ValidInput x) (hsp : StartProgram x p) {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Unit)} (h : Ran x p (.ok e)) :
    ∃ E, ExecuteSpec x (.ok E) ∧ executionWordsOf E = resultWords e := by
  obtain ⟨h1, h2⟩ := once_spec hv hsp
  rcases h with ⟨m, y, es, hs, he⟩ | ⟨_, -, he⟩
  · obtain rfl := Except.ok.inj he
    rw [hs.executeOnce h2] at h1
    exact ⟨_, h1, rfl⟩
  · cases he

/-- **The fault of the run** is one that the statement's account allows. -/
theorem ran_error (hv : ValidInput x) (hsp : StartProgram x p) {e : ExecError} (h : Ran x p (.error e)) : ExecuteSpec x (.error e) := by
  obtain ⟨h1, h2⟩ := once_spec hv hsp
  rcases h with ⟨_, _, _, -, he⟩ | ⟨e', hf, he⟩
  · cases he
  obtain rfl := Except.error.inj he
  have key : executeOnce GPow (onePlan p) p.decoded.witness (x.input.word0, x.input.word1) = .error e := by
    rcases hf with ⟨m, hf⟩ | ⟨hf, rfl⟩
    · rw [executeOnce_start (Nat.not_le.2 hf.frame) h2 hf.start]
      have hW := ProverAsm.Model.Segments.walk_never (onePlan p) #[] m (ProverAsm.Model.Segments.run0 (onePlan p))
      rcases hr : ProverAsm.Model.Execute.walk (onePlan p) .never #[] m (ProverAsm.Model.Segments.run0 (onePlan p)) with e' | z
      · rw [hr] at hW
        cases ProverAsm.Model.Segments.Walk.det hW hf.walk
        rfl
      · rw [hr] at hW
        cases ProverAsm.Model.Segments.Walk.det hW hf.walk
    · unfold executeOnce
      simp only [hf, ↓reduceIte]
      rfl
  rw [key] at h1
  exact h1

end

/-! ## The join -/

/-- The function at the place `b` of the directory at the place `a`. -/
private theorem placed_at [Host] (h : ListPlaced) (a : Nat) {b : Nat} {dir : List (String × Program)} {l : String} {F : Program} (ha : ProverAsm.Statement.X64.proverDirs[a]? = some dir) (hb : dir[b]? = some (l, F)) :
    ∃ k, Placed F k := h (l, F) (List.mem_flatten.mpr ⟨dir, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩)

section
variable {c : Call} {d : MachineData}

/-- The buffer is there and aligned, if it has a word. -/
private theorem buffer_ok [Host] (h : c.Legal) : c.cap ≠ 0 → c.buf.toNat ≠ 0 ∧ c.buf.toNat % 8 = 0 := fun h0 ↦
  have h1 := h.output.2.2.2.2 h0
  ⟨fun h2 ↦ h1.1 (BitVec.eq_of_toNat_eq h2), h1.2.1⟩

/-- **The outcome of the end statement** where the run's words are written. -/
theorem outcome_ran [Host] (h : c.Legal) {p : ProverAsm.Model.Shim.Program} (hsp : StartProgram c.x p) {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Unit)} (hr : Ran c.x p (.ok e))
    (hw : RunWritten c e d) : ExecuteOutcome c.x (reg c.m .rsi) c.buf c.cap d.dmem (status d) := by
  obtain ⟨E, h1, h2⟩ := ran_ok h.valid hsp hr
  have hv := ProverAsm.Model.Shim.executeWrites_vals h1 h.width (buffer_ok h)
  have hb : ¬ (c.cap / 2 ^ 32 ≠ 0 ∨ (c.cap ≠ 0 ∧ (c.buf.toNat = 0 ∨ c.buf.toNat % 8 ≠ 0))) := by
    rintro (h1 | ⟨h1, h2 | h2⟩)
    · exact h1 (Nat.div_eq_of_lt h.width)
    · exact (buffer_ok h h1).1 h2
    · exact h2 (buffer_ok h h1).2
  obtain ⟨hw1, hw2⟩ := hw
  simp only [ProverAsm.Model.Shim.executeWrites, hb, ↓reduceIte, h2] at hv
  split_ifs at hw2 hv with hc
  · exact hw2.1 ▸ ProverAsm.Model.Shim.executeOutcome_of_vals hv hw1 fun _ h ↦ by cases h
  · exact hw2.1 ▸ ProverAsm.Model.Shim.executeOutcome_of_vals hv hw1 fun _ h ↦ by cases h; exact hw2.2

/-- **The outcome of the end statement** where a fault is reported. -/
theorem outcome_fault [Host] (h : c.Legal) {p : ProverAsm.Model.Shim.Program} (hsp : StartProgram c.x p) {e : ExecError} (hr : Ran c.x p (.error e)) (hs : status d = ProverAsm.Model.Shim.faultStatusOf e.fault)
    (hw : OutputWritten d.dmem (reg c.m .rsi) 0 e.pc) : ExecuteOutcome c.x (reg c.m .rsi) c.buf c.cap d.dmem (status d) := by
  have hv := ProverAsm.Model.Shim.executeWrites_vals (ran_error h.valid hsp hr) h.width (buffer_ok h)
  have hb : ¬ (c.cap / 2 ^ 32 ≠ 0 ∨ (c.cap ≠ 0 ∧ (c.buf.toNat = 0 ∨ c.buf.toNat % 8 ≠ 0))) := by
    rintro (h1 | ⟨h1, h2 | h2⟩)
    · exact h1 (Nat.div_eq_of_lt h.width)
    · exact (buffer_ok h h1).1 h2
    · exact h2 (buffer_ok h h1).2
  simp only [ProverAsm.Model.Shim.executeWrites, hb, ↓reduceIte] at hv
  exact hs ▸ ProverAsm.Model.Shim.executeOutcome_of_vals hv hw fun _ h ↦ by cases h

end

/-! ## The return -/

section
variable [Host] {c : Call} {r : Nat → MachineState} {i j k : Nat}

/-- A request that got no memory, seen from the start of the execution. -/
theorem noMemory_from (h : NoMemory r i j) (hj : j ≤ k) : NoMemory r 0 k := let ⟨a, b, _, h2, h3, h4⟩ := h; ⟨a, b, Nat.zero_le _, h2, Nat.le_trans h3 hj, h4⟩

/-- **A stop of `start` in a request for random bytes** is an end of the statement. -/
private theorem random_end {V : Seen} {e : BitVec 64} {m : MachineData} {h : Nat} (hj : h ≤ j) (hs : EntropyAt r h V e m j ∨ EntropyBlocked r h m j) : End e r j := by
  have up : ∀ {A k}, Seen.Le (V.placed r h A k) (anyAnswer.placed r h A k) := ⟨fun _ _ h ↦ ⟨trivial, h.2⟩, fun _ _ h ↦ ⟨trivial, h.2⟩, fun _ _ h ↦ ⟨trivial, h.2⟩, fun _ _ h ↦ ⟨trivial, h.2⟩⟩
  rcases hs with hs | ⟨kh, ko, c1, c2, h1, -, l, c3, hs, ho, e1, hn⟩
  · have hm : m = (r h).data := by cases hs <;> simp_all
    subst hm
    refine .refused hj ?_
    cases hs with
    | fatal h1 h2 h3 h4 h5 h6 => exact .fatal h1 h2 h3 h4 h5 (h6.mono up)
    | device h1 h2 h3 h4 h5 h6 => exact .device h1 h2 h3 h4 h5 (h6.mono up)
  · exact .silent ⟨kh, ko, c1, c2, hj, by rw [h1], by rw [e1], by rw [e1]; exact hs, by rw [h1, e1]; exact ho⟩ (fun b hb _ ↦ by rw [e1]; exact hn b hb)

/-- **`start` at its call `i`, on one execution from the entry**: it returns with its postcondition, or the execution comes to an end of the end statement. -/
theorem start_ends (h2 : StartEndsFrom) (hA : AgainOn) (hl : AllPlaced) {k : Nat} (hk : Placed Prove.LeanvmProverExecute.code k) (hc : c.Legal) {V : Seen} {e : BitVec 64} (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (hH : HrkCallsOn r c.rt c.rt.budget e V) (h0 : r 0 = c.start)
    (A : AtStart c k (r i)) :
    (∃ j, i ≤ j ∧ BackFrom (r i).data (r j) ∧ StartPostK ProverAsm.Model.End.Repr.shimRepr c.rt c.S (TranscriptTier.InRegions (startWrites c.tb)) c.tb c.σ c.x (r i).data (r j).data ∧
      (ProverAsm.Model.End.fieldOf (r j).data.dmem (reg (r i).data .rdi) 0 = 2 ^ 64 - 1 → NoMemory r i j)) ∨ ∃ j, End e r j := by
  obtain ⟨j, l, h | h | h⟩ := h2 c k hl hc r V e hr hbase hH i A
  · exact .inl ⟨j, l, h⟩
  · exact .inr ⟨j, .memory (noMemory_from h.2 (Nat.le_refl _)) ⟨h.1.1, h.1.2.1⟩⟩
  · cases h with
    | refused o s => exact .inr ⟨j, random_end o.2 (.inl s)⟩
    | unanswered o s => exact .inr ⟨j, random_end (V := V) o.2 (.inr s)⟩
    | endless o s =>
      rcases hA c k hl hk hc r hr h0 V e i j _ A o s with ⟨j, l, h | h | ⟨_, _, o, s⟩⟩ | ⟨⟨j, _, q, no⟩, hn⟩
      · exact .inl ⟨j, l, h⟩
      · exact .inr ⟨j, .memory (noMemory_from h.2 (Nat.le_refl _)) ⟨h.1.1, h.1.2.1⟩⟩
      · exact .inr ⟨j, random_end o s⟩
      · exact .inr ⟨j, .again q no hn⟩

end

/-- **The return of `leanvm_prover_execute`**, from its pieces. -/
theorem entry_return [Host] (h1 : EntryToStart) (h2 : StartEndsFrom) (h3 : StartedOk) (h4 : StartedRefused) (h5 : ToExecuteWith) (hw : ExecuteWithOn) (h6 : FromExecuteWith) (h7 : SuccessReturns) (h8 : FaultReturns) (hA : AgainOn) : EntryReturn := by
  intro c hl hc r V e hr hH h0
  obtain ⟨k, hk⟩ := placed_at hl.1 9 (b := 5) rfl rfl
  obtain ⟨ke, hke⟩ := placed_at hl.1 2 (b := 7) rfl rfl
  have hbase : (r 0).data.fsBase = Host.tp := by rw [h0]; exact hc.thread
  have at_ : ∀ {i : Nat} {st : MachineState}, r i = st → ∀ {P}, Eventually (step1 Host.exe) P st → ∃ j, i ≤ j ∧ P (r j) := fun hi _ h ↦ h.along_trace hr hbase hi
  -- `start`
  obtain ⟨i1, -, a1⟩ := at_ h0 (h1 c k hl hk hc)
  have e1 : r i1 = ⟨(r i1).data, Kraken.label! startLabel⟩ := by rw [← a1.pc]
  obtain ⟨j1, l1, b1, p1, q1⟩ | ⟨j, h⟩ := start_ends h2 hA hl hk hc hr hbase hH h0 a1
  swap
  · exact ⟨j, .inl h⟩
  have a1' : AtStart c k ⟨(r i1).data, Kraken.label! startLabel⟩ := e1 ▸ a1
  by_cases hs : ProverAsm.Model.End.fieldOf (r j1).data.dmem (reg (r i1).data .rdi) 0 = 2 ^ 64 - 1
  · obtain ⟨s2, s3⟩ := h4 c k _ _ hl hk hc a1' b1 p1 hs
    obtain ⟨j, l2, d1, d2, d3, d4⟩ := at_ rfl s3
    exact ⟨j, .inr ⟨d1, .inr (.inr (.inl d2)), fun _ ↦ noMemory_from (q1 hs) l2, .refused ⟨l1, l2⟩ a1.pc b1 s2 (q1 hs) d2 d3, d4⟩⟩
  -- `cpu::execute::execute`
  obtain ⟨i2, l2, c1, σ, M, t, p, bl, a2⟩ := at_ rfl (h3 c k _ _ hl hk hc a1' b1 p1 hs)
  have e2 : r i2 = ⟨(r i2).data, Kraken.label! executeCoreLabel⟩ := by rw [← c1]
  obtain ⟨run, hrun⟩ := ran_total c.x p
  obtain ⟨i3, l3, a3⟩ := at_ e2 (h5 c k ke σ M t p bl _ hl hke hc a2)
  have e3 : r i3 = ⟨(r i3).data, Kraken.label! executeWithLabel⟩ := by rw [← a3.pc]
  have a3' : AtExecuteWith c ke σ M t p bl (r i2).data ⟨(r i3).data, Kraken.label! executeWithLabel⟩ := e3 ▸ a3
  obtain ⟨j3, l4, ⟨b3, p3⟩ | b3⟩ := hw c k ke σ M t p bl _ _ run hl hc a2 a3' hrun r e hr h0 i3 e3
  swap
  · exact ⟨j3, .inl b3⟩
  obtain ⟨j2, l5, b2, p2⟩ := at_ rfl (h6 c k ke σ M t p bl _ _ run _ hl hke hc a2 a3' b3 p3)
  obtain ⟨_, _, ebl, -, -, hres⟩ := id p2
  have l6 : i2 ≤ j2 := Nat.le_trans l3 (Nat.le_trans l4 l5)
  -- the return
  cases run with
  | ok e' =>
    obtain ⟨j, l7, d1, d2, d3⟩ := at_ rfl (h7 c k σ M t p bl _ e' _ hl hk hc a2 hrun b2 p2)
    refine ⟨j, .inr ⟨d1, outcome_ran hc a2.made hrun d2, fun h ↦ absurd h ?_, .ran ⟨l6, l7⟩ c1 b2 a2.made hrun hres d2, d3⟩⟩
    have h := d2.2
    split at h <;> omega
  | error e' =>
    obtain ⟨j, l7, d1, d2, d3, d4⟩ := at_ rfl (h8 c k σ M t p bl _ e' _ hl hk hc a2 hrun b2 p2)
    refine ⟨j, .inr ⟨d1, outcome_fault hc a2.made hrun d2 d3, fun h ↦ absurd h ?_, .faulted ⟨l6, l7⟩ c1 b2 a2.made hrun hres d2 d3, d4⟩⟩
    have := ProverAsm.Model.Shim.faultStatusOf_mem e'.fault
    omega

/-! ## The rows that the return gives -/

/-- **An execution from a legal entry comes to an end of the statement, or to a return with `Q`.** -/
def ReturnsWith [Host] (Q : Call → (Nat → MachineState) → Nat → Prop) : Prop := ∀ c : Call, AllPlaced → c.Legal → ∀ (r : Nat → MachineState) (V : Seen) (e : BitVec 64), Trace r →
  HrkCallsOn r c.rt c.rt.budget e V → r 0 = c.start → ∃ j, End e r j ∨ (BackFrom c.m (r j) ∧ Q c r j)

/-- Each part of the return. -/
theorem EntryReturn.part [Host] {Q : Call → (Nat → MachineState) → Nat → Prop} (h : EntryReturn) (hQ : ∀ c r j, RightReturn c r j → Q c r j) : ReturnsWith Q := fun c hl hc r V e hr hH h0 ↦
  have ⟨j, h⟩ := h c hl hc r V e hr hH h0
  ⟨j, h.imp_right fun h ↦ ⟨h.back, hQ c r j h⟩⟩

end ProverX64V3Clmul.Shim.ExecuteJoin

#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.entry_return
#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.EntryReturn.part
