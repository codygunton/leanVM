import ProverX64V3Clmul.Shim.ExecuteJoin.ExecuteWith
import NativeRustcX64.Hasher.Bytes
import ProverAsm.Heavy

/-!
# The return of `leanvm_prover_execute`, from its pieces (x86-64)

**`entry_return`**: `EntryReturn`, from eight pieces of `Texts.lean`. They are its only premises. The ninth, `execute_with` itself, is proved (`executeWith_ends`).
**`executeCorrect_of`**: the end statement of the entry with its ends by name (`ExecuteCorrectNamed`), from `EntryReturn`. `EntryReturn.part`: each row that speaks of the return.

The steps that the join adds, all proved here: the executor's result exists for each input (`ran_total`) and is the statement's (`ran_outcome`, `ran_fault`); what the run of a piece comes to, the execution `r` comes to (`Eventually.along_trace`); a
stop inside a setup of a later call is one of the run from the entry (`setupStop_earlier`); a pool that was set up at the entry is set up at the call (`pool_still`).
-/

namespace ProverX64V3Clmul.Shim.ExecuteJoin

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced)
open ProverAsm.Model.Execute (ExecError executeOnce givenTwice)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Shim (ExecuteSpec executionWordsOf executeSpec_of_executeOnce)
open ProverAsm.Runtime.Hrk (HrkCallsOn Seen)
open ProverX64V3Clmul.DispKit (BackFrom NamedSetupStop Runs Trace)
open ProverX64V3Clmul.Execute.ExecOnce (executeOnce_start serialExec serial_cases)
open ProverX64V3Clmul.Runtime (AllocAbort)
open Frozen.P06 (RandomBytesEnd)

section
variable [Host] {r : Nat → MachineState}

/-- Each later state of an execution is on a run from the earlier one. -/
theorem runs_trace (hr : Trace r) (i : Nat) : ∀ {j}, i ≤ j → Runs Host.exe (r i) (r j) := by
  intro j hj
  induction hj with
  | refl => exact .refl _
  | @step j _ ih =>
    by_cases h' : ∃ P, step1 Host.exe (r j) P
    · obtain ⟨-, h⟩ := (hr j).resolve_right fun h1 ↦ h1.1 h'
      exact ih.trans (.step id h' h (.refl _))
    · obtain ⟨-, h⟩ := (hr j).resolve_left fun h1 ↦ h' h1.1
      rw [h]
      exact ih

/-- An end in a request for random bytes, for a run that starts earlier. -/
theorem randomEnd_earlier {V : Seen} {e : BitVec 64} {p q k : Nat} (h : RandomBytesEnd r V e p k) (hq : q ≤ p) : RandomBytesEnd r V e q k := by
  cases h with
  | refused o s => exact .refused ⟨Nat.le_trans hq o.1, o.2⟩ s
  | endless o s => exact .endless (Nat.le_trans hq o) s
  | unanswered o s => exact .unanswered ⟨Nat.le_trans hq o.1, o.2⟩ s

/-- **A named stop inside a setup of a later call** is one of the run from the earlier state. -/
theorem setupStop_earlier {rt : Runtime} {tb : BitVec 64} {off kl : Nat} {W : MachineState → Prop} {s0 s1 st : MachineState} (h : NamedSetupStop rt tb off kl W s1 st) (hr : Runs Host.exe s0 s1) :
    NamedSetupStop rt tb off kl W s0 st :=
  h.imp (fun ⟨S, h1, h2, σ, h3, m, h4, h5, h6⟩ ↦ ⟨S, h1, h2, σ, h3, m, h4, hr.trans h5, h6⟩)
    fun ⟨S, h1, h2, σ, T, h3, m, h4, h5, h6⟩ ↦ ⟨S, h1, h2, σ, T, h3.earlier hr, m, h4, hr.trans h5, h6⟩

/-- **A pool that the call found set up is set up** at the call of `cpu::execute::execute`. -/
theorem pool_still {c : Call} {k : Nat} {σ : RtState} {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {p : ProverAsm.Model.Shim.Program} {bl : List ProverAsm.Model.End.HeapBlock} {m2 : MachineData}
    (h : AtExecute c k σ M t p bl m2) (hu : PoolUninit m2.dmem) : PoolUninit c.m.dmem := by
  by_contra hn
  obtain ⟨_, _, hv, -⟩ := vocab_iff.1 h.memory.shared.1
  exact (hv.thr.2 hn).2 hu

end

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

/-- **The return of `leanvm_prover_execute`**, from its pieces. -/
theorem entry_return [Host] (h1 : EntryToStart) (h2 : StartEndsFrom) (h3 : StartedOk) (h4 : StartedRefused) (h5 : ToExecuteWith) (h6 : FromExecuteWith)
    (h7 : SuccessReturns) (h8 : FaultReturns) : EntryReturn := by
  intro c hl hc r V e hr hH h0
  obtain ⟨k, hk⟩ := placed_at hl.1 9 (b := 5) rfl rfl
  obtain ⟨ke, hke⟩ := placed_at hl.1 2 (b := 7) rfl rfl
  have at_ : ∀ {i : Nat} {st : MachineState}, r i = st → ∀ {P}, Eventually (step1 Host.exe) P st → ∃ j, i ≤ j ∧ P (r j) := fun hi _ h ↦ h.along_trace hr hi
  -- `start`
  obtain ⟨i1, -, a1⟩ := at_ h0 (h1 c k hl hk hc)
  have e1 : r i1 = ⟨(r i1).data, Kraken.label! startLabel⟩ := by rw [← a1.pc]
  obtain ⟨j1, l1, ⟨b1, p1, q1⟩ | b1 | b1⟩ := h2 c k hl hc r V e hr hH i1 a1
  rotate_left
  · exact ⟨j1, .inl (.inl b1)⟩
  · exact ⟨j1, .inl (.inr (.inr (randomEnd_earlier b1 (Nat.zero_le _))))⟩
  have a1' : AtStart c k ⟨(r i1).data, Kraken.label! startLabel⟩ := e1 ▸ a1
  by_cases hs : ProverAsm.Model.End.fieldOf (r j1).data.dmem (reg (r i1).data .rdi) 0 = 2 ^ 64 - 1
  · obtain ⟨s1, s2⟩ := h4 c k _ _ hl hk hc a1' b1 p1 hs
    obtain ⟨j, l2, d1, d2, d3, d4⟩ := at_ rfl s2
    exact ⟨j, .inr ⟨d1, .inr (.inr (.inl d2)), .refused ⟨l1, l2⟩ a1.pc b1 s1 (q1 hs) d2 d3, d4⟩⟩
  -- `cpu::execute::execute`
  obtain ⟨i2, l2, c1, σ, M, t, p, bl, a2⟩ := at_ rfl (h3 c k _ _ hl hk hc a1' b1 p1 hs)
  have e2 : r i2 = ⟨(r i2).data, Kraken.label! executeCoreLabel⟩ := by rw [← c1]
  obtain ⟨run, hrun⟩ := ran_total c.x p
  obtain ⟨i3, l3, a3⟩ := at_ e2 (h5 c k ke σ M t p bl _ hl hke hc a2)
  have e3 : r i3 = ⟨(r i3).data, Kraken.label! executeWithLabel⟩ := by rw [← a3.pc]
  have a3' : AtExecuteWith c ke σ M t p bl (r i2).data ⟨(r i3).data, Kraken.label! executeWithLabel⟩ := e3 ▸ a3
  have hto : Runs Host.exe c.start ⟨(r i3).data, Kraken.label! executeWithLabel⟩ := by
    rw [← h0, ← e3]
    exact runs_trace hr 0 (Nat.zero_le _)
  obtain ⟨j3, l4, ⟨b3, p3⟩ | b3 | ⟨u3, b3⟩⟩ := at_ e3 (executeWith_ends c k ke σ M t p bl _ _ run hl hc a2 a3' hrun fun hu ↦
    have H := hc.setups (pool_still a2 hu)
    ⟨H.system.later hto, H.parts⟩)
  rotate_left
  · exact ⟨j3, .inl (.inl b3)⟩
  · exact ⟨j3, .inl (.inr (.inl ⟨pool_still a2 u3, setupStop_earlier b3 hto⟩))⟩
  obtain ⟨j2, l5, b2, p2⟩ := at_ rfl (h6 c k ke σ M t p bl _ _ run _ hl hke hc a2 a3' b3 p3)
  obtain ⟨_, _, ebl, -, -, hres⟩ := id p2
  have l6 : i2 ≤ j2 := Nat.le_trans l3 (Nat.le_trans l4 l5)
  -- the return
  cases run with
  | ok e' =>
    obtain ⟨j, l7, d1, d2, d3⟩ := at_ rfl (h7 c k σ M t p bl _ e' _ hl hk hc a2 hrun b2 p2)
    exact ⟨j, .inr ⟨d1, outcome_ran hc a2.made hrun d2, .ran ⟨l6, l7⟩ c1 b2 a2.made hrun hres d2, d3⟩⟩
  | error e' =>
    obtain ⟨j, l7, d1, d2, d3, d4⟩ := at_ rfl (h8 c k σ M t p bl _ e' _ hl hk hc a2 hrun b2 p2)
    exact ⟨j, .inr ⟨d1, outcome_fault hc a2.made hrun d2 d3, .faulted ⟨l6, l7⟩ c1 b2 a2.made hrun hres d2 d3, d4⟩⟩

/-! ## The end statement -/

/-- **Functional correctness of `leanvm_prover_execute`, with the ends by name**: the text of `ProverAsm.Statement.ExecuteCorrect`, but for these points.

- The ends that are no return are those of `NamedEnd`, not each state at an entry for a failed allocation.
- It speaks of each execution, as `start` can ask for random bytes for ever.
- The premises are `Call.Legal`. The old text has no premise on the loaded image and on the state of the process, and without these the code can do anything.
- The prover's statics, the calling thread's thread-locals and the pool may change too (`ReturnW`); the C library may give memory back to the system. -/
def ExecuteCorrectNamed : Prop :=
  ∀ [Host] (c : Call) (retAddr : Int64), AllPlaced → c.Legal → BytesAt c.m.dmem (rspOf c.m) (LeanVM.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec retAddr.toBitVec)) →
    ∀ (r : Nat → MachineState) (V : Seen) (e : BitVec 64), Trace r → HrkCallsOn r c.rt c.rt.budget e V → r 0 = ⟨c.m, Kraken.label! executeLabel⟩ →
    ∃ j, NamedEnd c r V e j ∨
      ((r j).pc = retAddr ∧ rspOf (r j).data = rspOf c.m + 8#64 ∧ ExecuteOutcome c.x (reg c.m .rsi) c.buf c.cap (r j).data.dmem (status (r j).data) ∧
        (∀ g, calleeSaved g = true → reg (r j).data g = reg c.m g) ∧ (r j).data.df = false ∧
        (∀ p, (c.m.dmem.get? p).isSome → ¬ c.σ.own p → ¬ c.pool.mem c.σ c.m.dmem p → ((r j).data.dmem.get? p).isSome) ∧
        SameOutside c.m.dmem (r j).data.dmem (fun p ↦ OutRegion (reg c.m .rsi) c.buf c.cap 8 p ∨ InRange (rspOf c.m - BitVec.ofNat 64 c.n) c.n p ∨ c.σ.own p ∨
          ReturnW c.σ c.tb c.pool c.m.dmem p ∨ (c.m.dmem.get? p).isNone))

/-- The return address is the word at RSP. -/
theorem retOf_of_bytes {m : MachineData} {ra : Int64} (h : BytesAt m.dmem (rspOf m) (LeanVM.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec ra.toBitVec))) : retOf m = ra := by
  have hload : Mem.loadInt m.dmem (rspOf m) 8 = some (ra.toBitVec.toNat : Int) := by
    have h1 := Sym.loadInt_of_get? m.dmem (rspOf m) 8 (fun i ↦ Sym.byteOf ra.toBitVec i) (by
      intro i hi
      have hb := h i (by simp [LeanVM.Protocol.KeccakHash.wordBytes, hi])
      simpa only [Hasher.wordBytes_ofBitVec, List.getElem_map, List.getElem_range] using hb)
    have h2 := Sym.ofBytes_byteOf ra.toBitVec 0 8
    simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt ra.toBitVec.isLt] at h2
    rw [h1, h2]
  rw [retOf_of_loadInt hload, Int64.ofBitVec_toBitVec]

/-- **`ExecuteCorrectNamed` from the return.** -/
theorem executeCorrect_of (h : ∀ [Host], EntryReturn) : ExecuteCorrectNamed := by
  intro _ c ra hl hc hra r V e hr hH h0
  obtain ⟨j, h1 | ⟨⟨h1, h2⟩, h3, -, h4⟩⟩ := h c hl hc r V e hr hH h0
  · exact ⟨j, .inl h1⟩
  · exact ⟨j, .inr ⟨h1.trans (retOf_of_bytes hra), h2, h3, h4.saved, h4.df, h4.mapped, h4.frame⟩⟩

/-! ## The rows that the return gives -/

/-- **A run from a legal entry comes to a named end, or to a return with `Q`.** -/
def ReturnsWith [Host] (Q : Call → (Nat → MachineState) → Nat → Prop) : Prop := ∀ c : Call, AllPlaced → c.Legal → ∀ (r : Nat → MachineState) (V : Seen) (e : BitVec 64), Trace r →
  HrkCallsOn r c.rt c.rt.budget e V → r 0 = c.start → ∃ j, NamedEnd c r V e j ∨ (BackFrom c.m (r j) ∧ Q c r j)

/-- Each part of the return. -/
theorem EntryReturn.part [Host] {Q : Call → (Nat → MachineState) → Nat → Prop} (h : EntryReturn)
    (hQ : ∀ c r j, ExecuteOutcome c.x (reg c.m .rsi) c.buf c.cap (r j).data.dmem (status (r j).data) → Way c r j → Returned c (r j).data → Q c r j) : ReturnsWith Q := fun c hl hc r V e hr hH h0 ↦
  have ⟨j, h⟩ := h c hl hc r V e hr hH h0
  ⟨j, h.imp_right fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, hQ c r j h2 h3 h4⟩⟩

end ProverX64V3Clmul.Shim.ExecuteJoin

#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.entry_return
#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.executeCorrect_of
#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.EntryReturn.part
