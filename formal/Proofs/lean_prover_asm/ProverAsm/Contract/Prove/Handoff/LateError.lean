module

public import ProverAsm.Contract.Prove.Handoff.Window118
public import ProverX64V3Clmul.Runtime.SetupStopIn
public import ProverX64V3Clmul.Shim.ProveExec.RangeExit
import ProverAsm.Heavy

/-!
# `prove_execution`'s return with an input error, in a call of Prove (x86-64)

`FrontErr` is an error that `prove_execution` finds before its build: unconstrained reads, or a stack that is too large. It ends at the return, or inside the function (directive 112), and says
nothing of the memory that the calls share. **`execution_late_error`**: from `prove_execution`'s entry in the published run, each run comes to the build's start (118), or to `prove_execution`'s **return** with
the error in the result (`LateError`), or to a stop inside `layout_of`. At that return no block is new, each block that was live is live, but for the run's and the lanes' that were freed, and the
blocks `Bs`, which no call shares, have the bytes of `cpu::prove`'s entry.

- `errPost_shared`: such an exit keeps the shared memory `H`: its state, and each of its bytes (`SharedStep`, from `H` to `H`), for each names of it;
  **`LateLeft.shared`**: so it is a return as `cpu::prove`'s walk takes it (`cpu_prove_shared_mid_or`).
- `IsLateError.model`, `lateCallees_fits`: the error is the one that the model gives for the run (`proveExecBytes`), whose `layout_of` is the model's layout;
- **the model decides**: `FrontErr` gives `LateResult` (`frontErr_result`), and the build's start gives `¬ LateResult` (`no_result_at118`).
-/

namespace ProverAsm.Contract.Prove.Handoff

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (RunCode)
open ProverAsm.Model.End (HeapBlock fieldOf)
open ProverX64V3Clmul.Shim.ProveExec (hF At69 headRepr_run headPre_of head_spec range_exit ErrPost all_sub)
open ProverX64V3Clmul.DispKit (Runs eventually_runsBy)
open ProverX64V3Clmul.KeccakGkr (InBlocks)
open NativeRustc.ElfWitness (Sizes FlatSec)

@[expose] public section

/-- **The input error that `prove_execution` finds before its build**, for the run `e`, from the entry `mx`: unconstrained reads, or the size of the stack that the code computed for the run (the
layout at directive 69), which is too large. -/
def IsLateError [Kraken.Labels] {Block : Type} (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (mx : MachineData)
    (err : ProverAsm.Model.Orch.ProveError (ProverAsm.Model.End.EntryTypes RunTrace Block)) : Prop :=
  (e.unconstrainedReads ≠ [] ∧ err = .unconstrainedReads e.unconstrainedReads) ∨
  (e.unconstrainedReads = [] ∧ ∃ d, At69 mx d ∧ LeanVM.Parameters.Whir.maxLogStack < (proveLayoutOfLoc.layoutRs d).shape.mu ∧ err = .witnessOutOfRange (proveLayoutOfLoc.layoutRs d).shape.mu)

/-- **The model's `prove_execution` gives an input error** for the run `e`: unconstrained reads, or a stack that is too large, with the stack of the model's layout. -/
def LateResult {Block : Type} (C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program)
    (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) : Prop :=
  ∃ err, proveExecBytes C x.prog x.input program e ks x.rho = .error err ∧
    ((e.unconstrainedReads ≠ [] ∧ err = .unconstrainedReads e.unconstrainedReads) ∨
      (e.unconstrainedReads = [] ∧ LeanVM.Parameters.Whir.maxLogStack < (C.layoutOf (C.logBytecode program) (C.logMemLen e.mem) (C.rowCounts e.trace)).shape.mu ∧
        err = .witnessOutOfRange (C.layoutOf (C.logBytecode program) (C.logMemLen e.mem) (C.rowCounts e.trace)).shape.mu))

/-- **The model's callees `C` compute the stack's size that the code computes** at directive 69, for the run `e`. -/
def FitsLayout [Kraken.Labels] {Block : Type} (C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)) (program : ProverAsm.Model.Shim.Program)
    (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (mx : MachineData) : Prop :=
  ∀ d, At69 mx d → (C.layoutOf (C.logBytecode program) (C.logMemLen e.mem) (C.rowCounts e.trace)).shape.mu = (proveLayoutOfLoc.layoutRs d).shape.mu

/-- **`prove_execution` returned with an input error** at `m'`, from its entry `mx` with the runtime at `σ`: the result is the error `err`, with the blocks `rbl`; the runtime is at `σ'`, and
`ErrPost` says what changed: the freed blocks `F` are among the run's and the lanes', each other block that was live is live, and no block is new. -/
structure LateLeft [Kraken.Labels] {Block : Type} (rt : Runtime) (S : Nat) (σ : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block))
    (ebl kbl : List HeapBlock) (mx : MachineData) (err : ProverAsm.Model.Orch.ProveError (ProverAsm.Model.End.EntryTypes RunTrace Block)) (σ' : RtState) (F rbl : List HeapBlock)
    (m' : MachineData) : Prop where
  late : IsLateError e mx err
  result : ProverAsm.Model.End.ResultAt (fun e : (ProverAsm.Model.End.EntryTypes RunTrace Block).ExecError ↦ e.pc)
      (fun e : (ProverAsm.Model.End.EntryTypes RunTrace Block).ExecError ↦ e.fault) (fieldOf m'.dmem (reg mx .rdi)) m'.dmem (.error err) rbl
  left : ErrPost rt S σ σ' F mx m'
  freed : ∀ b ∈ F, b ∈ ebl ++ kbl
  nodup : rbl.Nodup
  blocks : ∀ b ∈ rbl, 0 < b.2 ∧ b ∈ σ'.live ∧ b ∈ ebl ++ kbl ∧ b ∉ F
  all : e.unconstrainedReads ≠ [] → ∀ b ∈ ebl ++ kbl, b ∈ F ∨ b ∈ rbl

/-- **The return of `prove_execution` with an input error** at `st`, and the blocks `Bs`, which no call shares: they are live, with the bytes of `m0` but in the result. -/
def LateError [Host] {Block : Type} (Bs : HeapBlock → Prop) (m0 : MachineData) (rt : Runtime) (S : Nat) (σ : RtState) (H : BitVec 64 → Prop)
    (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ebl kbl : List HeapBlock) (mx : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf mx ∧ rspOf st.data = rspOf mx + 8#64 ∧ ∃ err σ' F rbl, LateLeft rt S σ e ebl kbl mx err σ' F rbl st.data ∧
    ∀ c, Bs c → c ∈ σ'.live ∧ ¬ Meets H c ∧ ∀ q, InRange c.1 c.2 q → ¬ InRange (reg mx .rdi) 32 q → st.data.dmem.get? q = m0.dmem.get? q

/-- **The model's callees for one run**: `execute_with` gives the run `e` with the lanes `ks`, and `layout_of` gives the stack of the model's layout for the counts of the program and of the run. The
other functions are not of this statement: an input error comes before them. -/
def lateCallees {Block : Type} (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) :
    ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block) where
  logBytecode p := p.decoded.prog.length.log2
  logMemLen m := m.len.log2
  rowCounts := ProverX64V3Clmul.Shim.ProveExec.rowCounts
  executeWith _ _ _ := (.ok e, ks)
  layoutOf a c l := ⟨[], [], [], [], ⟨(ProverAsm.Model.Layout.layoutOf a c (Vector.ofFn fun i : Fin 6 ↦ l.getD i.val 0)).shape.mu, 0⟩, [], []⟩
  build _ _ _ _ := ⟨#[], ([], []), ⟨[], [], [], [], ⟨0, 0⟩, [], []⟩, 0, ⟨⟨0, 0⟩, 0⟩⟩
  committedSize _ := 0
  columns _ := []
  whirCommit _ _ _ _ := []
  oodSample _ _ := pure ⟨0, [], 0⟩
  proveBalance _ _ _ _ _ _ _ := pure ⟨[], [], []⟩
  tableSumcheck _ _ := pure []
  inputWeights _ := #[]
  fromCommitted _ _ _ := ⟨⟨0, 0⟩, [], 0, none⟩
  witnessProve _ _ _ := pure ⟨[], []⟩
  writeCommitted _ _ := #[]
  openBatch _ _ _ _ _ := pure ()
  errorString _ := ""

end

public section

/-- `lateCallees` meets the relation of the one run. -/
theorem lateCallees_runs {Block : Type} (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (x : ProverAsm.Statement.Input)
    (p : ProverAsm.Model.Shim.Program) : OnceRuns (lateCallees e ks) (oneRun e ks) x p where
  ok := by
    rintro e' ks' (⟨-, h⟩ | ⟨h, rfl⟩) <;> cases h
    rfl
  err := by rintro e' ks' (⟨-, h⟩ | ⟨h, -⟩) <;> cases h
  rerunOk := by
    rintro e' ks' ks0 - (⟨h, -⟩ | ⟨h, rfl⟩) <;> cases h
    rfl
  rerunErr := by rintro e' ks' ks0 - (⟨h, -⟩ | ⟨h, -⟩) <;> cases h
  serial := by rintro ks' (⟨h, -⟩ | ⟨h, -⟩) <;> cases h

section
variable [Kraken.Labels] {V : ExecVocab} {rt : Runtime} {S : Nat} {σ σ' : RtState} {H : BitVec 64 → Prop} {F : List HeapBlock} {m m' : MachineData}

/-- **The shared memory is kept by an error exit** (`ErrPost`) that frees blocks `F` with no byte of it, and writes a result with none. -/
theorem errPost_shared (hs : V.Sh.At σ m.dmem H) (hst : ∀ p, HeldMem σ H p → ¬ scratchRet m S p ∧ ¬ InRange (reg m .rdi) 32 p) (hF : ∀ b ∈ F, ¬ Meets H b)
    (h : ErrPost rt S σ σ' F m m') :
    SharedStep V.whole rt S σ σ' H H (fun p ↦ InRange (reg m .rdi) 32 p ∨ InBlocks F p) (fun b ↦ b ∈ F ∨ V.whole.frees σ m.dmem H b) m m' := by
  have hsub : ∀ {p}, HeldMem σ' H p → HeldMem σ H p := fun hp ↦ heldMem_sub (fun b hb ↦ .inl (h.old b hb)) hp
  have hlive : ∀ b ∈ σ.live, Meets H b → b ∈ σ'.live := fun b hb hm ↦ h.keeps b hb fun hf ↦ hF b hf hm
  have hat : V.Sh.At σ' m'.dmem H := shared_of_post hs h.post (fun p hp ↦ (hst p hp).1) (fun p hp hx ↦ hx.elim (hst p (.inl hp)).2 fun ⟨b, hb, hin⟩ ↦ hF b hb ⟨p, hp, hin⟩) hlive
    fun b hb ↦ .inl (h.old b hb)
  have fr : ∀ {p}, InBlocks F p → ∃ b, (b ∈ F ∨ V.whole.frees σ m.dmem H b) ∧ InRange b.1 b.2 p := fun ⟨b, hb, hin⟩ ↦ ⟨b, .inl hb, hin⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h.post
  exact {
    post := ⟨⟨h1.1, fun p hp ↦ h1.2 p fun hx ↦ hp (hx.imp_right fr)⟩, h2, h3, h4.mono fun p hp ↦ hp.imp_right (·.imp_right (·.imp_left .inl)),
      fun p hp ↦ (h5 p hp).imp_right (·.imp_right fun hx ↦ hx.elim (fun hx ↦ .inl (.inl hx)) fun hx ↦ .inl (.inr hx)), h6⟩
    own := fun p hp ↦ (h.own p hp).imp_right (·.imp_right fr)
    live := fun b hb ↦ .inl (h.old b hb)
    keeps := fun b hb hn ↦ h.keeps b hb fun hf ↦ hn (.inl hf)
    df := h.df
    hole := h.hole
    state := hat
    grow := fun p hp ↦ .inl (hsub hp)
    next := fun p hp ↦ .inl (hsub hp)
    nextFrees := fun b ⟨hb, hm⟩ ↦ .inl (.inr ⟨h.old b hb, hm⟩) }

/-- **The return with an input error, as `cpu::prove`'s walk takes it** (`ExecutionSharedRet`): the shared memory `H` is kept. `e'`: the run that the code has, for the model's `e`. -/
theorem LateLeft.shared {Block : Type} {C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program}
    {e e' : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)} {ks : ProverAsm.Model.Orch.Blocks} {ebl kbl rbl : List HeapBlock} {ρ : Nat}
    {err : ProverAsm.Model.Orch.ProveError (ProverAsm.Model.End.EntryTypes RunTrace Block)} (h : LateLeft rt S σ e' ebl kbl m err σ' F rbl m')
    (hs : SharedAt V S σ H [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .rdx, 296), (reg m .rcx, 24), (reg m .r8, 48)] m) (hb : ∀ b ∈ ebl ++ kbl, ¬ Meets H b)
    (hu : e.unconstrainedReads ≠ [] → e'.unconstrainedReads ≠ []) (hC : proveExecBytes C x.prog x.input program e ks ρ = .error err) :
    ExecutionSharedRet V C rt S x program e ks ebl kbl ρ σ H m m' := by
  obtain ⟨-, hres, hE, e1, e7, e8, e9⟩ := h
  have w32 : ∀ {p : BitVec 64}, InRange (reg m .rdi) 32 p → InRange (reg m .rdi) 296 p := fun hx ↦ Nat.lt_trans hx (by decide)
  have hSt := errPost_shared (V := V) hs.1 (fun p hp ↦ ⟨(hs.2 p hp).1, fun hx ↦ (hs.2 p hp).2 (reg m .rdi, 296) (by simp) (w32 hx)⟩) (fun b hF ↦ hb b (e1 b hF)) hE
  have grow : ∀ {p}, InRange (reg m .rdi) 32 p ∨ InBlocks F p →
      InRange (reg m .rdi) 296 p ∨ InRange (reg m .rdx) 296 p ∨ InRange (reg m .rcx) 24 p ∨ ∃ b ∈ ebl ++ kbl, InRange b.1 b.2 p := fun hx ↦
    hx.elim (fun hx ↦ .inl (w32 hx)) fun ⟨b, hb, hin⟩ ↦ .inr (.inr (.inr ⟨b, e1 b hb, hin⟩))
  refine ⟨σ', H, F, { hSt with
    post := ⟨⟨hSt.post.1.1, hSt.post.1.2⟩, hSt.post.2.1, hSt.post.2.2.1, hSt.post.2.2.2.1.mono fun p hp ↦ hp.imp_right (·.imp_right (·.imp_left (·.imp_left grow))),
      fun p hp ↦ (hSt.post.2.2.2.2.1 p hp).imp_right (·.imp_right (·.imp_left grow)), hSt.post.2.2.2.2.2⟩ }, e1, rbl, ?_, e7,
    fun b hF ↦ ⟨(e8 b hF).1, (e8 b hF).2.1, hb b (e8 b hF).2.2.1, .inl (e8 b hF).2.2⟩, fun h ↦ e9 (hu h)⟩
  rw [hC]
  exact hres

end

section
variable [Kraken.Labels] {Block : Type} {C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)} {program : ProverAsm.Model.Shim.Program}
  {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)} {mx : MachineData} {err : ProverAsm.Model.Orch.ProveError (ProverAsm.Model.End.EntryTypes RunTrace Block)}

/-- **It is the model's error**, for callees that compute the layout's stack as the code does. -/
theorem IsLateError.model (h : IsLateError e mx err) (hC : FitsLayout C program e mx) (prog : LeanIsaProgram) (input : PublicInput) (ks : ProverAsm.Model.Orch.Blocks) (ρ : Nat) :
    proveExecBytes C prog input program e ks ρ = .error err := by
  rcases h with ⟨h, rfl⟩ | ⟨h, d, hA, hlt, rfl⟩
  · simp [proveExecBytes, ProverAsm.Model.Orch.proveExecution, h]
  · rw [← hC d hA] at hlt ⊢
    simp [proveExecBytes, ProverAsm.Model.Orch.proveExecution, h, hlt]

/-- The model gives an input error (`LateResult`). -/
theorem IsLateError.result (h : IsLateError e mx err) (hC : FitsLayout C program e mx) (x : ProverAsm.Statement.Input) (ks : ProverAsm.Model.Orch.Blocks) : LateResult C x program e ks :=
  ⟨err, h.model hC x.prog x.input ks x.rho, h.imp_right fun ⟨h, d, hA, hlt, he⟩ ↦ ⟨h, by rwa [hC d hA], by rwa [hC d hA]⟩⟩

end

section
variable [Host] {Block : Type} {program : ProverAsm.Model.Shim.Program} {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)} {mx : MachineData}

/-- **The code computes the model's stack** at directive 69, from the counts that it reads. -/
theorem lateCallees_fits [CallShape] {rt : Runtime} {S ρ : Nat} {σ : RtState} {x : ProverAsm.Statement.Input} {bl ebl kbl : List HeapBlock} {ks ks' : ProverAsm.Model.Orch.Blocks} {P : Nat}
    (h : ProveExecutionFreedPre ProverAsm.Model.End.Repr.callRepr (runRepr Block) rt (S + ProverX64V3Clmul.Shim.ProveExec.hF.P + 8) σ x program bl (withPages e P) ks ebl kbl ρ mx) :
    FitsLayout (lateCallees e ks') program (withPages e P) mx := fun d hA ↦ by
  obtain ⟨_, _, hh, -, -⟩ := headPre_of (headRepr_run Block) h
  obtain ⟨⟨hrt, -, hp, he, -, hlive, -, -, -, -, -, hobj⟩, -⟩ := id h
  have same : ∀ {q : BitVec 64}, ¬ scratchRet mx (S + ProverX64V3Clmul.Shim.ProveExec.hF.P + 8) q → d.dmem.get? q = mx.dmem.get? q := fun hq ↦
    hA.same _ fun hf ↦ hq (ProverX64V3Clmul.Shim.ProveExec.scratch_ret (ProverX64V3Clmul.Shim.ProveExec.frame_in hh.run hf))
  have hex : ProverAsm.Contract.Layout.execAt d = reg mx .rdx := by
    show BitVec.ofNat 64 (wordOf d.dmem (rspOf d + BitVec.ofNat 64 192) 8) = _
    rw [hA.exec, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have word : ∀ {o : BitVec 64 × Nat} {n : Nat}, o ∈ [((reg mx .rdi, 296) : BitVec 64 × Nat), (reg mx .rsi, 216), (reg mx .rdx, 296), (reg mx .rcx, 24), (reg mx .r8, 48)] → n + 8 ≤ o.2 →
      wordOf d.dmem (ProverAsm.Statement.Commit.off o.1 n) 8 = wordOf mx.dmem (ProverAsm.Statement.Commit.off o.1 n) 8 := fun {o n} ho hn ↦
    ProverX64V3Clmul.Shim.Drop.wordOf_eq_of fun i hi ↦ same (by
      rw [ProverAsm.Statement.Commit.off, ProverAsm.Runtime.add_ofNat_add]
      exact ((hobj o ho).2.2 (n + i) (by omega)).2)
  have h1 : proveLayoutOfLoc.progLen d = program.decoded.prog.length := by
    show wordOf d.dmem (ProverAsm.Statement.Commit.off (reg d .rsi) 16) 8 = _
    rw [show reg d .rsi = reg mx .rsi from hA.args .rsi (by simp), word (o := (reg mx .rsi, 216)) (by simp) (show 16 + 8 ≤ 216 by decide),
      (ProverAsm.Bus.X64.wordAt_of_usizeAt (progAt_of_programAt hp fun b hb ↦
        (hrt.2.2.1.2.2 b (hlive b (List.mem_append_left _ (List.mem_append_left _ hb)))).2.1).2).2]
  have h2 : proveLayoutOfLoc.memLen d = e.mem.len := by
    show wordOf d.dmem (ProverAsm.Statement.Commit.off (ProverAsm.Contract.Layout.execAt d) 24) 8 = _
    rw [hex, word (o := (reg mx .rdx, 296)) (by simp) (show 24 + 8 ≤ 296 by decide)]
    exact ProverX64V3Clmul.Shim.ProveExec.memLen_word (e := withPages e P) he
  have h3 : proveLayoutOfLoc.rows d = Vector.ofFn fun i : Fin 6 ↦ (ProverX64V3Clmul.Shim.ProveExec.rowCounts e.trace).getD i.val 0 := by
    refine Vector.ext fun i hi ↦ ?_
    show (Vector.ofFn _)[i] = (Vector.ofFn _)[i]
    rw [Vector.getElem_ofFn, Vector.getElem_ofFn]
    show wordOf d.dmem (ProverAsm.Statement.Commit.off (ProverAsm.Contract.Layout.execAt d) (80 + 32 * i)) 8 = _
    rw [hex, word (o := (reg mx .rdx, 296)) (by simp) (by dsimp only; omega)]
    exact ProverX64V3Clmul.Shim.ProveExec.rows_word (e := withPages e P) he i hi
  show _ = (ProverAsm.Model.Layout.layoutOf (proveLayoutOfLoc.progLen d).log2 (proveLayoutOfLoc.memLen d).log2 (proveLayoutOfLoc.rows d)).shape.mu
  rw [h1, h2, h3]
  rfl

omit [Host] in
/-- **Where the run `e` has no unconstrained read, the model's input error is a stack that is too large**, for the layout of the program's length, the memory's length and the row counts. -/
theorem lateResult_iff {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)} {ks : ProverAsm.Model.Orch.Blocks} {x : ProverAsm.Statement.Input} (hu : e.unconstrainedReads = []) :
    LateResult (lateCallees e ks) x program e ks ↔ LeanVM.Parameters.Whir.maxLogStack < (ProverAsm.Model.Layout.layoutOf program.decoded.prog.length.log2 e.mem.len.log2
      (Vector.ofFn fun i : Fin 6 ↦ (ProverX64V3Clmul.Shim.ProveExec.rowCounts e.trace).getD i.val 0)).shape.mu := by
  refine ⟨fun ⟨_, _, h⟩ ↦ h.elim (fun h ↦ absurd hu h.1) fun h ↦ h.2.1, fun h ↦ ?_⟩
  have hlt : LeanVM.Parameters.Whir.maxLogStack < ((lateCallees e ks).layoutOf ((lateCallees e ks).logBytecode program) ((lateCallees e ks).logMemLen e.mem) ((lateCallees e ks).rowCounts e.trace)).shape.mu := h
  exact ⟨_, by simp only [proveExecBytes, ProverAsm.Model.Orch.proveExecution, hu, hlt]; rfl, .inr ⟨hu, hlt, rfl⟩⟩

/-- **An end with an error before the build (`FrontErr`) is one that the model gives**, for the run `e` whose memory the code has in `P` pages. -/
theorem frontErr_result [CallShape] {H : HoldSet} {C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)} {rt : Runtime} {S S' k ρ P : Nat} {σ σ' : RtState}
    {ks ks' : ProverAsm.Model.Orch.Blocks} {bl ebl kbl ebl' kbl' : List HeapBlock} {st : MachineState} {x : ProverAsm.Statement.Input}
    (h : FrontErr H C rt S' k σ' x program (withPages e P) ks ebl' kbl' ρ mx st)
    (hp : ProveExecutionFreedPre ProverAsm.Model.End.Repr.callRepr (runRepr Block) rt (S + ProverX64V3Clmul.Shim.ProveExec.hF.P + 8) σ x program bl (withPages e P) ks ebl kbl ρ mx) :
    LateResult (lateCallees e ks') x program e ks' := by
  have hC := lateCallees_fits (ks' := ks') hp
  by_cases hu : e.unconstrainedReads = []
  · obtain ⟨h, -⟩ | ⟨-, d, hA, _, ⟨_, hE⟩, -⟩ := h
    · exact absurd hu h
    · exact IsLateError.result (e := withPages e P) (.inr ⟨hu, d, hA, hE.2.2.2.2.2.2.2.2.1, rfl⟩) hC x ks'
  · exact IsLateError.result (e := withPages e P) (.inl ⟨hu, rfl⟩) hC x ks'

/-- **At the build's start (118) the model gives no input error**: the code has tested the number of unconstrained reads and the size of the layout's stack. -/
theorem no_result_at118 [CallShape] {cold : Option Nat} {rt : Runtime} {S S' ρ T P : Nat} {σ σ0 σ1 : RtState} {H : HoldSet} {m d m1 : MachineData} {pool wp cell tb : BitVec 64} {sc : Scratches}
    {x : ProverAsm.Statement.Input} {bl ebl kbl : List HeapBlock} {ks ks' : ProverAsm.Model.Orch.Blocks} (h : At118At cold rt H m S' σ0 T pool wp cell tb sc mx d σ1 m1)
    (hp : ProveExecutionFreedPre ProverAsm.Model.End.Repr.callRepr (runRepr Block) rt (S + ProverX64V3Clmul.Shim.ProveExec.hF.P + 8) σ x program bl (withPages e P) ks ebl kbl ρ mx) :
    ¬ LateResult (lateCallees e ks') x program e ks' := fun ⟨_, _, h'⟩ ↦ by
  obtain ⟨a, _, hh, hlen, -⟩ := headPre_of (headRepr_run Block) hp
  have hu : e.unconstrainedReads = [] := List.length_eq_zero_iff.mp (hlen.symm.trans (hh.at_.urLen.symm.trans h.reads))
  refine h'.elim (fun h ↦ h.1 hu) fun ⟨_, hlt, _⟩ ↦ ?_
  obtain ⟨_, -, -, -, -, -, -, -, -, -, hmu⟩ := id h.layout
  exact absurd hmu (Nat.not_le.2 (Nat.lt_of_lt_of_eq hlt (lateCallees_fits (ks' := ks') hp d h.head)))

end

section
variable [Host] {Block : Type} {b : ProverX64V3Clmul.Shim.Ctx} {C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)} {tb cell : BitVec 64} {off Sw So cd : Nat}
  {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **`execution_late_error` for any causes `Lc` of a stop in `layout_of`** that have a failed allocation. -/
theorem execution_late_error_causes [CallShape] {Bs : HeapBlock → Prop} {Lc : LayoutEnds} (hLc : HasAlloc Lc) (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {mx : MachineData}
    {σ1 : RtState} {H : BitVec 64 → Prop} {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)} {ks : ProverAsm.Model.Orch.Blocks} {ebl kbl : List HeapBlock}
    (hran : C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks))
    (he : SharedEntry (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m (b.S - 1024) σ1 H x program bl e ks ebl kbl x.rho mx)
    (hc : ProverX64V3Clmul.Shim.CpuProve.AtCall (fun d ↦ ∃ T, TopologyAt T d) m bl (ebl ++ kbl) mx) (hkb : BlocksAt Bs m (b.S - 1024) σ1 H (ebl ++ kbl) mx) :
    ∃ (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      Eventually (step1 Host.exe) (fun st' ↦
        (st'.pc = Host.addrOf (cd + 118) ∧ ∃ d σ', At69 mx d ∧ Runs Host.exe ⟨mx, Host.addrOf cd⟩ ⟨d, Host.addrOf (cd + 69)⟩ ∧
          At118At cold b.rt (warmHold σ1 tb T pool wp sc mx.dmem) mx (execStack b + 8) σ1 T pool wp cell tb sc mx d σ' st'.data) ∨
        LateError Bs m b.rt (b.S - 1024) σ1 H e ebl kbl mx st' ∨
        ∃ d, At69 mx d ∧ Runs Host.exe ⟨mx, Host.addrOf cd⟩ ⟨d, Host.addrOf (cd + 69)⟩ ∧ LayoutStopOf Lc b.rt (execStack b) cd d st') ⟨mx, Host.addrOf cd⟩ := by
  have h1 := B.build
  have h2 := B.layout
  have hP : ProverX64V3Clmul.Shim.ProveExec.hF.P = 2936 := rfl
  have hS : b.S - 1024 = execStack b + ProverX64V3Clmul.Shim.ProveExec.hF.P + 8 := by
    show b.S - 1024 = b.S - 3968 + ProverX64V3Clmul.Shim.ProveExec.hF.P + 8
    omega
  have hS8 : execStack b = b.S - 3968 := rfl
  have hpre := he.1
  have hlive : ∀ y ∈ bl, NoWrap y.1 y.2 := fun y hy ↦ (hpre.1.1.2.2.1.2.2 y (hpre.1.2.2.2.2.2.1 y (by simp [hy]))).2.1
  obtain ⟨hrun, hspan⟩ := hX e ks hran
  have hz : RunSizes mx := runSizes_of hrun hpre.1.2.2.1 hlive hpre.1.2.2.2.1
  obtain ⟨hL, hM, hC, hstk⟩ := he.caller A.pre hc (by omega) (by omega) A.places hz
  have ht := he.topology hc.known
  have he' := he
  rw [hS] at he' hL hkb
  have hlib := contracts_up B.contracts.1 (Nat.le_refl _)
  have hcell : cell = tb + addrOf workerIdDtpoffLabel := B.contracts.1.2.1
  subst hcell
  have hlo := LayoutCall.of_run K (LayoutLib.of_contracts B.contracts.1 (Nat.le_add_right _ 176)) E (S := execStack b) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨cold, T, pool, wp, sc, W, hT, hpre, hpl, hG, hPo⟩ := pool_shared he' A.shared.image A.shared.writes A.shared.hole L.path ht
  obtain ⟨_, hp2⟩ := K.dropTrace
  obtain ⟨_, hp3⟩ := K.dropLayout
  obtain ⟨_, hp4⟩ := K.dropCoords
  refine ⟨cold, T, pool, wp, sc, ?_⟩
  obtain ⟨a, Bf, hH, hlen, hin⟩ := headPre_of (headRepr_run Block) hpre.1
  have hF : ∀ c ∈ a.all Bf mx.dmem (reg mx .rdx), c ∈ ebl ++ kbl := fun c hc ↦ (hin c).mp ((all_sub a Bf mx.dmem _).subset hc)
  -- what each error exit leaves
  have left : ∀ {st' : MachineState} {σ' : RtState} {rbl : List HeapBlock} {err : _}, st'.pc = retOf mx → rspOf st'.data = rspOf mx + 8#64 → IsLateError e mx err →
      ProverAsm.Model.End.ResultAt (fun e : (ProverAsm.Model.End.EntryTypes RunTrace Block).ExecError ↦ e.pc)
        (fun e : (ProverAsm.Model.End.EntryTypes RunTrace Block).ExecError ↦ e.fault) (fieldOf st'.data.dmem (reg mx .rdi)) st'.data.dmem (.error err) rbl →
      rbl.Nodup → (∀ c ∈ rbl, 0 < c.2 ∧ c ∈ σ'.live ∧ c ∈ ebl ++ kbl ∧ c ∉ a.all Bf mx.dmem (reg mx .rdx)) →
      (e.unconstrainedReads ≠ [] → ∀ c ∈ ebl ++ kbl, c ∈ a.all Bf mx.dmem (reg mx .rdx) ∨ c ∈ rbl) →
      ErrPost b.rt (execStack b + ProverX64V3Clmul.Shim.ProveExec.hF.P + 8) σ1 σ' (a.all Bf mx.dmem (reg mx .rdx)) mx st'.data →
      LateError Bs m b.rt (b.S - 1024) σ1 H e ebl kbl mx st' := fun {st' σ' rbl err} k1 k2 k3 k4 k5 k6 k7 hE ↦ by
    rw [hS]
    refine ⟨k1, k2, err, σ', _, rbl, ⟨k3, k4, hE, hF, k5, k6, k7⟩, fun c hc ↦ ?_⟩
    obtain ⟨j1, j2, j3, j4⟩ := hkb c hc
    have hnF : c ∉ a.all Bf mx.dmem (reg mx .rdx) := fun hx ↦ j3 (hF c hx)
    refine ⟨hE.keeps c j1 hnF, j2, fun q hq hnr ↦ (hE.post.2.2.2.1 q fun hx ↦ ?_).trans (j4 q hq).2⟩
    have hla := hpre.1.1.1.2.2.1
    rcases hx with hx | hx | (hx | ⟨f, hf, hx⟩) | hx
    · obtain ⟨i, hi, rfl⟩ := range_offset hq
      exact hla.1 c j1 i hi hx
    · exact (j4 _ hq).1 (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))
    · exact hnr hx
    · exact hnF (liveApart_eq hla j1 (hpre.1.1.2.2.2.2.2.1 f (by
        rw [List.append_assoc]
        exact List.mem_append_right _ (hF f hf))) hq hx ▸ hf)
    · obtain ⟨i, hi, rfl⟩ := range_offset hq
      exact isNone_not_some hx ((hla.2.2 c j1).1 i hi)
  refine (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) (head_spec K.main hp2 B.df (by omega) hlib.2.2.2.2.2.2.2.2.1 hH)).bind fun s ⟨hs, hr⟩ ↦ ?_
  rcases hs with ⟨h0, hpc, hA⟩ | ⟨hu, hpc, hrsp, σ', hE, g0, g1, g2, -, hur⟩
  · obtain ⟨d, pc⟩ := s
    obtain rfl : pc = _ := hpc
    have hu : e.unconstrainedReads = [] := List.length_eq_zero_iff.mp (hlen.symm.trans h0)
    refine (front_cut_alloc W hT hpre.1.1.1.2.2.1 K.main (headRepr_run Block) hlo hpre hL hM hu hA (powLens_of hrun hpre.1 hL hA)).bind fun s' hs' ↦ ?_
    rcases hs' with ⟨hpc, σ', h1'⟩ | ⟨hpc, σ', ⟨bs, hE⟩, -⟩ | hs'
    · exact .done _ (.inl ⟨hpc, d, σ', hA, hr, h1'⟩)
    · have hlt := hE.2.2.2.2.2.2.2.2.1
      exact (range_exit K.main hp2 hp3 hp4 B.df (by omega) hlib.2.2.2.2.2.2.2.2.1 hH hA (hA.layoutPre hH hL) h0 ⟨σ', bs, hE⟩ hpc).mono fun s2 ⟨k1, k2, σ2, k3, k4, _⟩ ↦
        .inr (.inl (left (rbl := []) k1 k2 (.inr ⟨hu, d, hA, hlt, rfl⟩) ⟨k4, rfl⟩ List.nodup_nil (fun _ hc ↦ absurd hc List.not_mem_nil) (fun hx ↦ absurd hu hx) k3))
    · exact .done _ (.inr (.inr ⟨d, hA, hr, hs'.to hLc⟩))
  · have hne : e.unconstrainedReads ≠ [] := fun h ↦ hu (by rw [hlen, h]; rfl)
    have hug : ∀ c ∈ a.ur, c ∈ a.given Bf mx.dmem (reg mx .rdx) := fun c hc ↦ List.mem_append_left _ (List.mem_append_right _ hc)
    have hun : a.ur.Nodup := hH.run.nodup.sublist ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _))
    have hup : ∀ c ∈ a.ur, 0 < c.2 := fun c hc ↦ by
      unfold ProverX64V3Clmul.Shim.ProveExec.RunMem.ur at hc
      split at hc
      · cases hc
      · obtain rfl := List.mem_singleton.mp hc
        dsimp only
        omega
    refine .done _ (.inr (.inl (left (rbl := a.ur) hpc hrsp (.inl ⟨hne, rfl⟩) ⟨g0, ?_⟩ hun
      (fun c hc ↦ ⟨hup c hc, (hur c hc).1, (hin c).mp (hug c hc), (hur c hc).2⟩) (fun _ c hc ↦ ?_) hE)))
    · rw [g1, g2]
      unfold ProverX64V3Clmul.Shim.ProveExec.RunMem.ur ProverAsm.Model.End.vecBlock
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rcases List.mem_append.mp ((hin c).mpr hc) with hg | hg
      · rcases List.mem_append.mp hg with hg | hg
        · exact .inl (List.mem_append_left _ (List.mem_append_left _ hg))
        · exact .inr hg
      · exact .inl (List.mem_append_right _ hg)

/-- **From `prove_execution`'s entry `mx` in a call of Prove**, for the runtime `σ1`, the shared memory `H` and the run there, to the build's start with its facts, or to the return with an input error (`LateError`), or to a stop inside `layout_of`, called from a state `d` at directive 69 that a possible run comes to. The premises are
those of `prove_execution_retained_blocks_on`. -/
theorem execution_late_error [CallShape] {Bs : HeapBlock → Prop} (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {mx : MachineData}
    {σ1 : RtState} {H : BitVec 64 → Prop} {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)} {ks : ProverAsm.Model.Orch.Blocks} {ebl kbl : List HeapBlock}
    (hran : C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks))
    (he : SharedEntry (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m (b.S - 1024) σ1 H x program bl e ks ebl kbl x.rho mx)
    (hc : ProverX64V3Clmul.Shim.CpuProve.AtCall (fun d ↦ ∃ T, TopologyAt T d) m bl (ebl ++ kbl) mx) (hkb : BlocksAt Bs m (b.S - 1024) σ1 H (ebl ++ kbl) mx) :
    ∃ (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      Eventually (step1 Host.exe) (fun st' ↦
        (st'.pc = Host.addrOf (cd + 118) ∧ ∃ d σ', At69 mx d ∧
          At118At cold b.rt (warmHold σ1 tb T pool wp sc mx.dmem) mx (execStack b + 8) σ1 T pool wp cell tb sc mx d σ' st'.data) ∨
        LateError Bs m b.rt (b.S - 1024) σ1 H e ebl kbl mx st' ∨
        ∃ d, At69 mx d ∧ Runs Host.exe ⟨mx, Host.addrOf cd⟩ ⟨d, Host.addrOf (cd + 69)⟩ ∧ LayoutStopIn b.rt (execStack b) cd d st') ⟨mx, Host.addrOf cd⟩ :=
  let ⟨cold, T, pool, wp, sc, h⟩ := execution_late_error_causes ProverAsm.Contract.Prove.EntryImage.hasAlloc_cause K L E B hX A hran he hc hkb
  ⟨cold, T, pool, wp, sc, h.mono fun _ ↦ (Or.imp_left fun ⟨hpc, d, σ', hA, _, h⟩ ↦ ⟨hpc, d, σ', hA, h⟩)⟩

end

end

end ProverAsm.Contract.Prove.Handoff

#guard_axioms ProverAsm.Contract.Prove.Handoff.errPost_shared
#guard_axioms ProverAsm.Contract.Prove.Handoff.LateLeft.shared
#guard_axioms ProverAsm.Contract.Prove.Handoff.lateCallees_runs
#guard_axioms ProverAsm.Contract.Prove.Handoff.lateResult_iff
#guard_axioms ProverAsm.Contract.Prove.Handoff.frontErr_result
#guard_axioms ProverAsm.Contract.Prove.Handoff.no_result_at118
#guard_axioms ProverAsm.Contract.Prove.Handoff.lateCallees_fits
#guard_axioms ProverAsm.Contract.Prove.Handoff.IsLateError.model
#guard_axioms ProverAsm.Contract.Prove.Handoff.execution_late_error
#guard_axioms ProverAsm.Contract.Prove.Handoff.execution_late_error_causes
