module

public import ProverX64V3Clmul.Shim.ExecuteWithCuts
public meta import ProverX64V3Clmul.Shim.ExecuteWithCuts
public import ProverX64V3Clmul.Shim.CpuProve
public import ProverAsm.Contract.Prove.ExecuteOnce
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy
import all Init.Data.Nat.Power2.Basic

/-!
# `execute_with` from `execute_once`'s contract

**`execute_with_spec`**: `execute::execute_with` meets `ExecuteWithSpec`
(`Contract/Prove/Execution.lean`), from `execute_once`'s contract (`ExecuteOnceSpec`) with the
callees' stack `Sc`, `Sc + 672 ≤ S`, and the process's environment `NP` the runtime's memory
(`NPFramed`).

`execute_with` (`execute.rs:790`) is `execute_as(…, true)`: it calls `execute_once` with segments;
on `None` (a segment's check failed) it truncates the lanes to their length at the call and calls
`execute_once` again without segments, whose `None` would be `expect`'s panic. The walk, from cut
to cut (`Shim/ExecuteWithCuts.lean`):

1. `entry`: the call of `execute_once` with segments (`entry_step`) to `after1`, the run's facts
   `OnceP` at its slot `320(%rsp)`;
2. `after1`: `None` truncates the `Vec` (its length is `0` at the entry, so the truncation writes
   `0`) and calls `execute_once` without segments (`after1_step`) to `after2`, the facts at the
   slot `24(%rsp)`; an error or an execution is copied to the result and returned (`exit_step`);
3. `after2`: an error or an execution is copied and returned; `None` is dead: the serial run
   (`OnceRel` without segments) is never `None`, so `expect`'s panic is never reached.

The run `execute_with` returns is one `ExecRel` allows: the first `execute_once`'s result when it
is not `None` (`ExecuteAsSeg` with that result), else the second's, the serial run
(`ExecuteAsSeg`'s rerun); its memory's length is a power of two (`nextPowerOfTwo`, either way).
-/

namespace ProverX64V3Clmul.Shim.ExecuteWith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch ProverAsm.Contract.Prove
open LeanVM.Parameters
open ProverX64V3Clmul.Execute.ExecuteExecuteWith (code)
open ProverAsm.Statement.Commit.X64 (Scratches InRegions RegionsApart)
open ProverAsm.Model.ExecOrch (toOrch blocksOf)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub add_ofNat_sub inRange_nat unm_of_kept wfro_of)
open ProverX64V3Clmul.Shim.CpuProve (RtAt rtAt_entry stack_ok stack_not_fr isSome_of_not_unm
  callerObjs_byte mapped_of_inRange scratch_mapped word_toNat wordOf_at wordOf_known owned_up copyOk
  leaf_copy fieldOf_move fieldOf_zero resultAt_exec owned_fr not_mem_owned)

set_option Elab.async false
set_option linter.unusedSectionVars false

@[expose] public section

variable {Trace Block : Type}

/-! ## The walks -/

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

sym_walk wAfter1 := run code (jumpTable code) cuts after1.i after1.S

sym_walk wAfter2 := run code (jumpTable code) cuts after2.i after2.S

/-! ## The model's run -/

section
variable {G : Type} [ProverAsm.Model.Execute.GPowTable G]

/-- `nextPowerOfTwo` is a power of two. -/
theorem np_pow (u : Nat) : u.nextPowerOfTwo = 2 ^ Nat.log2 u.nextPowerOfTwo := by
  obtain ⟨k, hk⟩ := Nat.isPowerOfTwo_nextPowerOfTwo u
  rw [hk, Nat.log2_two_pow]

/-- **The serial run's memory length is a power of two.** -/
theorem executeOnce_pow {plan : ProverAsm.Model.Execute.Plan} {w : List (String × List (List E))}
    {input : E × E} {r : ProverAsm.Model.Execute.Execution}
    (h : ProverAsm.Model.Execute.executeOnce G plan w input = .ok r) :
    r.mem.len = 2 ^ Nat.log2 r.mem.len := by
  unfold ProverAsm.Model.Execute.executeOnce at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
    Except.mapError] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (injection h with h; subst h; exact np_pow _)

/-- **A run with segments' memory length is a power of two.** -/
theorem seg_pow {plan : ProverAsm.Model.Execute.Plan} {G' : Type}
    {M : ProverAsm.Model.Segments.SegMachine (ProverAsm.Model.Execute.WalkState G)
      ProverAsm.Model.Execute.ExecError ProverAsm.Model.Segments.Arg G'}
    {threads : Nat} {w : List (String × List (List E))} {input : E × E}
    {r : ProverAsm.Model.Execute.Execution}
    (h : ProverAsm.Model.Segments.ExecuteOnceSeg G plan M threads w input (.ok (some r))) :
    r.mem.len = 2 ^ Nat.log2 r.mem.len := by
  unfold ProverAsm.Model.Segments.ExecuteOnceSeg at h
  split_ifs at h
  split at h
  · cases h
  · obtain ⟨r', -, hr'⟩ := h
    rcases r' with e | (_ | w') <;> simp [Except.map] at hr'
    subst hr'
    exact np_pow _

end

section
variable {x : Input} {program : ProverAsm.Model.Shim.Program} {T : Nat}

/-- The serial run is never `None`. -/
theorem onceRel_serial_none : ¬ OnceRel T x program false (.ok none) := by
  unfold OnceRel
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases ProverAsm.Model.Execute.executeOnce ProverAsm.Model.Hints.GPow (planOf program)
    program.decoded.witness (x.input.word0, x.input.word1) <;> simp [Except.map]

/-- **A first run's execution is a run `execute_with` returns.** -/
theorem rel_seg_ok {r : ProverAsm.Model.Execute.Execution}
    (h : OnceRel T x program true (.ok (some r))) (tr : Trace) :
    ExecRel T (planOf program) program.decoded.witness (x.input.word0, x.input.word1)
      ((.ok (toOrch (Block := Block) (KeccakWitness := ProverAsm.Model.KeccakGkr.Witness.WitnessM)
        (Program := ProverAsm.Model.Shim.Program) r tr), blocksOf r)) :=
  ⟨.ok r, ⟨_, h, rfl⟩, tr, rfl⟩

/-- **A first run's error is a run `execute_with` returns.** -/
theorem rel_seg_err {e : ProverAsm.Model.Execute.ExecError}
    (h : OnceRel T x program true (.error e)) (ks : Blocks) :
    ExecRel (Program := ProverAsm.Model.Shim.Program) (Trace := Trace) (Block := Block)
      (KeccakWitness := ProverAsm.Model.KeccakGkr.Witness.WitnessM) T (planOf program)
      program.decoded.witness (x.input.word0, x.input.word1) (.error e, ks) :=
  ⟨.error e, ⟨_, h, rfl⟩, rfl⟩

/-- **The rerun's execution is a run `execute_with` returns**, the first run `None`. -/
theorem rel_rerun_ok {r : ProverAsm.Model.Execute.Execution}
    (h : OnceRel T x program false (.ok (some r))) (h1 : OnceRel T x program true (.ok none))
    (tr : Trace) :
    ExecRel T (planOf program) program.decoded.witness (x.input.word0, x.input.word1)
      ((.ok (toOrch (Block := Block) (KeccakWitness := ProverAsm.Model.KeccakGkr.Witness.WitnessM)
        (Program := ProverAsm.Model.Shim.Program) r tr), blocksOf r)) := by
  unfold OnceRel at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  refine ⟨.ok r, ⟨_, h1, ?_⟩, tr, rfl⟩
  show Except.ok r = _
  revert h
  cases ProverAsm.Model.Execute.executeOnce ProverAsm.Model.Hints.GPow (planOf program)
    program.decoded.witness (x.input.word0, x.input.word1) with
  | error e => simp [Except.map]
  | ok r' => simp only [Except.map, Except.ok.injEq, Option.some.injEq]; rintro rfl; rfl

/-- **The rerun's error is a run `execute_with` returns**, the first run `None`. -/
theorem rel_rerun_err {e : ProverAsm.Model.Execute.ExecError}
    (h : OnceRel T x program false (.error e)) (h1 : OnceRel T x program true (.ok none))
    (ks : Blocks) :
    ExecRel (Program := ProverAsm.Model.Shim.Program) (Trace := Trace) (Block := Block)
      (KeccakWitness := ProverAsm.Model.KeccakGkr.Witness.WitnessM) T (planOf program)
      program.decoded.witness (x.input.word0, x.input.word1) (.error e, ks) := by
  unfold OnceRel at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  refine ⟨.error e, ⟨_, h1, ?_⟩, rfl⟩
  show Except.error e = _
  revert h
  cases ProverAsm.Model.Execute.executeOnce ProverAsm.Model.Hints.GPow (planOf program)
    program.decoded.witness (x.input.word0, x.input.word1) with
  | error e' => simp only [Except.map, Except.error.injEq]; rintro rfl; rfl
  | ok r' => simp [Except.map]

/-- The first run's facts. -/
def R1 (T : Nat) (x : Input) (program : ProverAsm.Model.Shim.Program) :
    Except ProverAsm.Model.Execute.ExecError (Option ProverAsm.Model.Execute.Execution) → Prop :=
  OnceRel T x program true

/-- The rerun's facts: the serial run, the first run `None`. -/
def R2 (T : Nat) (x : Input) (program : ProverAsm.Model.Shim.Program) :
    Except ProverAsm.Model.Execute.ExecError (Option ProverAsm.Model.Execute.Execution) → Prop :=
  fun o ↦ OnceRel T x program false o ∧ OnceRel T x program true (.ok none)

/-- **What a result `R` allows gives `execute_with`'s run**: an execution's (with its memory's
length a power of two) or an error's. -/
structure RelOk (T : Nat) (x : Input) (program : ProverAsm.Model.Shim.Program)
    (R : Except ProverAsm.Model.Execute.ExecError (Option ProverAsm.Model.Execute.Execution) → Prop) :
    Prop where
  ok : ∀ r, R (.ok (some r)) → ∀ tr : Trace,
    ExecRel T (planOf program) program.decoded.witness (x.input.word0, x.input.word1)
      ((.ok (toOrch (Block := Block) (KeccakWitness := ProverAsm.Model.KeccakGkr.Witness.WitnessM)
        (Program := ProverAsm.Model.Shim.Program) r tr), blocksOf r)) ∧
      r.mem.len = 2 ^ Nat.log2 r.mem.len
  err : ∀ e, R (.error e) → ∀ ks,
    ExecRel (Program := ProverAsm.Model.Shim.Program) (Trace := Trace) (Block := Block)
      (KeccakWitness := ProverAsm.Model.KeccakGkr.Witness.WitnessM) T (planOf program)
      program.decoded.witness (x.input.word0, x.input.word1) (.error e, ks)

theorem relOk_R1 : RelOk (Trace := Trace) (Block := Block) T x program (R1 T x program) :=
  ⟨fun _ h tr ↦ ⟨rel_seg_ok h tr, seg_pow (G := ProverAsm.Model.Hints.GPow) h⟩,
    fun _ h ks ↦ rel_seg_err h ks⟩

theorem relOk_R2 : RelOk (Trace := Trace) (Block := Block) T x program (R2 T x program) := by
  refine ⟨fun r h tr ↦ ⟨rel_rerun_ok h.1 h.2 tr, ?_⟩, fun _ h ks ↦ rel_rerun_err h.1 h.2 ks⟩
  have h1 := h.1
  unfold OnceRel at h1
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  revert h1
  cases hE : ProverAsm.Model.Execute.executeOnce ProverAsm.Model.Hints.GPow (planOf program)
    program.decoded.witness (x.input.word0, x.input.word1) with
  | error e' => simp [Except.map]
  | ok r' =>
    simp only [Except.map, Except.ok.injEq, Option.some.injEq]
    rintro rfl
    exact executeOnce_pow (G := ProverAsm.Model.Hints.GPow) hE

end

/-! ## The function's memory -/

/-- The frame's base, the callees' RSP at their entry. -/
def base (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 frameSize

/-- The function's outer memory: the runtime's at the entry, the callees' stack below the frame. -/
def Out (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - frameSize) a

/-- No heap memory is dirty. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

/-- The regions of every cut: the frame, the result, the `Vec`. -/
def frameRs (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(base m0, frameSize + 8), (reg m0 .rdi, 296), (reg m0 .r9, 24)]

/-- A byte the function owns at the entry: data memory, not outer memory. -/
def Ent (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬Out σ0 S m0 a

/-- The function's writable bytes: the frame below the return address, the result, the `Vec`. -/
def W0 (m0 : MachineData) (a : BitVec 64) : Prop :=
  InRange (base m0) frameSize a ∨ InRange (reg m0 .rdi) 296 a ∨ InRange (reg m0 .r9) 24 a

/-- What an `execute_once`'s slot at `a` holds, as its contract states it: `None`, an execution
with some trace, or an error. -/
def SlotP [Kraken.Labels] (XR : ExecRepr Trace Block) (program : ProverAsm.Model.Shim.Program)
    (d : DataMem) (a : BitVec 64) (ks : Blocks) (ebl : List HeapBlock) :
    Except ProverAsm.Model.Execute.ExecError (Option ProverAsm.Model.Execute.Execution) → Prop
  | .ok none => fieldOf d a 0 = 2 ^ 64 - 1 ∧ ebl = []
  | .ok (some r) => ks = blocksOf r ∧ fieldOf d a 0 ≠ 2 ^ 64 - 1 ∧
    fieldOf d a 0 ≠ 2 ^ 64 - 2 ∧ ∃ tr : Trace,
      XR.execAt d a (toOrch (Block := Block) (KeccakWitness :=
        ProverAsm.Model.KeccakGkr.Witness.WitnessM) (Program := ProverAsm.Model.Shim.Program) r tr)
        ebl ∧ (XR.traceData tr).2.1.size = program.decoded.prog.length
  | .error e => fieldOf d a 0 = 2 ^ 64 - 2 ∧
    ResultAt (fun e : (EntryTypes Trace Block).ExecError ↦ e.pc)
      (fun e : (EntryTypes Trace Block).ExecError ↦ e.fault)
      (fun k ↦ fieldOf d (a) (k + 1)) d (.error (.execution e)) ebl

/-- **The run's facts after an `execute_once`**, its result at the frame's region offset `off`:
DF clear, the hole left alone since the entry, the read-only data as at the entry, the runtime at
some `σ1` with every block live at the entry live, `NP` kept, the environment reading only what it
read or the runtime's, the pool ready (`ProveState`, the scratches' lines `sc'`), the environment's
reads none of the runtime's, off the call's stack, the result and the `Vec`; a result `o` the model
allows (`R`), the `Vec` its lanes `ks`, the result's and the lanes' blocks handed out since the
entry, none holding a byte the environment reads or one of the scratches' lines; the slot as
`SlotP`. -/
def OnceP [Kraken.Labels] (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat) (σ0 : RtState)
    (m0 : MachineData) (program : ProverAsm.Model.Shim.Program) (T : Nat)
    (pool wp cell tb : BitVec 64) (sc : Scratches) (NP : RtState → DataMem → Prop)
    (R : Except ProverAsm.Model.Execute.ExecError (Option ProverAsm.Model.Execute.Execution) → Prop)
    (off : Nat) (_g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ HoleKept m0 d ∧ (∀ p, InRegions proveRo p → d.dmem.get? p = m0.dmem.get? p) ∧
  ∃ σ1, RtAt rt σ0 m0 σ1 d ∧ KeepsLive σ0 σ1 ∧ NP σ1 d.dmem ∧
    EnvGrown σ0 σ1 T pool wp cell tb sc m0 d.dmem ∧
    ∃ sc' : Scratches, sc'.tbs = sc.tbs ∧ sc'.off = sc.off ∧ ProveState σ1 T pool wp cell tb sc' d ∧
    EnvApart S [(reg m0 .rdi, 296), (reg m0 .r9, 24)] σ1 T pool wp cell tb sc m0 d.dmem ∧
    ∃ o, R o ∧ ∃ ks ebl kbl, XR.vecAt d.dmem (reg m0 .r9) ks kbl ∧ Owned σ0 m0 σ1 (ebl ++ kbl) ∧
      (∀ q, EnvReads T pool wp cell tb sc d.dmem q → ¬ InRegions (ebl ++ kbl) q) ∧
      (∀ b ∈ ebl ++ kbl, b ∉ sc'.blocks T) ∧
      SlotP XR program d.dmem (base m0 + BitVec.ofNat 64 off) ks ebl o

/-- The function's return, its contract's. -/
def Done [Kraken.Labels] (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat) (σ0 : RtState)
    (T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches) (x : Input)
    (program : ProverAsm.Model.Shim.Program) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
    ExecuteWithPostM XR rt S σ0 T pool wp cell tb sc x program m0 st.data

/-! ## Membership in the regions' lists -/

theorem mem_objs_v (m0 : MachineData) : (reg m0 .r9, 24) ∈
    [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48), (reg m0 .r9, 24)] :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))

theorem mem_objs_si (m0 : MachineData) : (reg m0 .rsi, 216) ∈
    [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48), (reg m0 .r9, 24)] :=
  List.mem_cons_of_mem _ (List.mem_cons_self ..)

theorem mem_objs_r8 (m0 : MachineData) : (reg m0 .r8, 48) ∈
    [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48), (reg m0 .r9, 24)] :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))

theorem mem_rs_v (m0 : MachineData) : (reg m0 .r9, 24) ∈ [(reg m0 .rdi, 296), (reg m0 .r9, 24)] :=
  List.mem_cons_of_mem _ (List.mem_singleton_self _)

theorem mem_frameRs_res (m0 : MachineData) : (reg m0 .rdi, 296) ∈ frameRs m0 :=
  List.mem_cons_of_mem _ (List.mem_cons_self ..)

theorem mem_frameRs_v (m0 : MachineData) : (reg m0 .r9, 24) ∈ frameRs m0 :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))

/-- `OnceP` with a weaker fact on the result. -/
theorem OnceP.mono_R [Kraken.Labels] {XR : ExecRepr Trace Block} {rt : Runtime} {S : Nat}
    {σ0 : RtState} {m0 : MachineData} {program : ProverAsm.Model.Shim.Program} {T : Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches} {NP : RtState → DataMem → Prop}
    {R R' : Except ProverAsm.Model.Execute.ExecError (Option ProverAsm.Model.Execute.Execution) → Prop}
    {off : Nat} {g : Nat → BitVec 64} {d : MachineData} (hR : ∀ o, R o → R' o)
    (h : OnceP XR rt S σ0 m0 program T pool wp cell tb sc NP R off g d) :
    OnceP XR rt S σ0 m0 program T pool wp cell tb sc NP R' off g d := by
  obtain ⟨h1, h2, h3, σ1, h4, h5, h6, h7, sc', h8, h9, h10, h11, o, hR0, rest⟩ := h
  exact ⟨h1, h2, h3, σ1, h4, h5, h6, h7, sc', h8, h9, h10, h11, o, hR _ hR0, rest⟩

/-! ## Ranges -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}
  {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}
  {PW : ProverAsm.Model.Execute.Plan → Prop} {NP : RtState → DataMem → Prop}
  {PR : ProgramRepr} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}

/-- The frame's base, in numbers. -/
theorem base_toNat (hS0 : frameSize ≤ (rspOf m0).toNat) :
    (base m0).toNat = (rspOf m0).toNat - frameSize := rsp_sub hS0

/-- A byte of the outer stack is on the call's stack. -/
theorem scratchRet_of_out (hS : frameSize ≤ S) {a : BitVec 64}
    (h : InRange (rspOf m0 - BitVec.ofNat 64 S) (S - frameSize) a) : scratchRet m0 S a := by
  unfold scratchRet
  unfold InRange at h ⊢
  omega

/-- **A caller's object is the function's**: data memory, not the runtime's, off the call's
stack. -/
theorem ent_of_obj (hS : frameSize ≤ S) {b : BitVec 64} {n : Nat} (hmap : Mapped m0.dmem b n)
    (hown : ∀ i < n, ¬σ0.own (b + BitVec.ofNat 64 i))
    (hoff : ∀ i < n, ¬scratchRet m0 S (b + BitVec.ofNat 64 i)) {i : Nat} (hi : i < n) :
    Ent σ0 S m0 (b + BitVec.ofNat 64 i) :=
  ⟨hmap i hi, fun h ↦ h.elim (hown i hi) fun h ↦ hoff i hi (scratchRet_of_out hS h)⟩

/-- A frame byte is the function's. -/
theorem ent_frame (hrt : RtPre rt S σ0 m0) (hS : frameSize ≤ S) {i : Nat}
    (hi : i < frameSize + 8) : Ent σ0 S m0 (base m0 + BitVec.ofNat 64 i) := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hrt
  have hb := base_toNat (m0 := m0) (by omega)
  have ht : (base m0 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - frameSize + i := by
    rw [toNat_add_ofNat _ _ (by omega), hb]
  obtain ⟨hm, ho⟩ := stack_ok hrt (a := base m0 + BitVec.ofNat 64 i) (by omega) (by omega)
  refine ⟨hm, fun h ↦ h.elim ho fun h ↦ ?_⟩
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h
  omega

/-- A frame byte is on the call's stack. -/
theorem scratchRet_frame (hrt : RtPre rt S σ0 m0) (hS : frameSize ≤ S) {i : Nat}
    (hi : i < frameSize + 8) : scratchRet m0 S (base m0 + BitVec.ofNat 64 i) := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hrt
  have hb := base_toNat (m0 := m0) (by omega)
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, toNat_add_ofNat _ _ (by omega), hb]
  omega

/-- A byte of a range of the frame is on the call's stack. -/
theorem scratchRet_of_frame (hrt : RtPre rt S σ0 m0) (hS : frameSize ≤ S) {o n : Nat}
    (hon : o + n ≤ frameSize + 8) {p : BitVec 64} (h : InRange (base m0 + BitVec.ofNat 64 o) n p) :
    scratchRet m0 S p := by
  have hn : 0 < n := by unfold InRange at h; omega
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hrt
  have hfs : frameSize = 672 := rfl
  have hb := base_toNat (m0 := m0) (by omega)
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
    toNat_add_ofNat _ _ (by omega)] at h
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := base m0) (a := p) (n := frameSize + 8) (by omega)
    (by omega)
  exact scratchRet_frame hrt hS hi

/-- A range off the call's stack is apart from the frame. -/
theorem apart_frame (hrt : RtPre rt S σ0 m0) (hS : frameSize ≤ S) {b : BitVec 64} {n : Nat}
    (hn : 0 < n) (hoff : ∀ i < n, ¬scratchRet m0 S (b + BitVec.ofNat 64 i)) :
    Apart (base m0) (frameSize + 8) b n := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hrt
  have hb := base_toNat (m0 := m0) (by omega)
  by_contra h
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart (by decide) hn h
  obtain ⟨j, hj, rfl⟩ := addr_of_range h3 h4
  apply hoff j hj
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- Two ranges with no common byte are apart. -/
theorem apart_of_regionsApart {b b' : BitVec 64} {n n' : Nat} (hn : 0 < n) (hn' : 0 < n')
    (hnw : NoWrap b n) (hnw' : NoWrap b' n')
    (h : ∀ p, InRange b n p → ¬ InRange b' n' p) : Apart b n b' n' := by
  by_contra hc
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hn' hc
  unfold NoWrap at hnw hnw'
  exact h a ((inRange_iff (by omega)).mpr ⟨h1, h2⟩) ((inRange_iff (by omega)).mpr ⟨h3, h4⟩)

/-- The precondition's caller objects. -/
theorem pre_objs (hpre : ExecuteWithPre PR rt S σ0 T pool wp cell tb sc x PW NP program bl m0) :
    CallerObjs σ0 m0 S [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48), (reg m0 .r9, 24)] :=
  hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The precondition's slot and `Vec`, apart from the GOT slots; the `Vec` apart from the slot,
the program, the public input and the program's blocks. -/
theorem pre_gap (hpre : ExecuteWithPre PR rt S σ0 T pool wp cell tb sc x PW NP program bl m0) :
    GotApart (reg m0 .rdi) 296 ∧ GotApart (reg m0 .r9) 24 ∧
      RegionsApart ([(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)] ++ bl)
        [(reg m0 .r9, 24)] :=
  hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- **The regions of every cut**: not wrapping, the function's, pairwise apart. -/
theorem frame_facts (hpre : ExecuteWithPre PR rt S σ0 T pool wp cell tb sc x PW NP program bl m0)
    (hS : frameSize ≤ S) :
    (∀ q ∈ frameRs m0, NoWrap q.1 q.2 ∧ ∀ i < q.2, Ent σ0 S m0 (q.1 + BitVec.ofNat 64 i)) ∧
      (frameRs m0).Pairwise fun q q' ↦ Apart q.1 q.2 q'.1 q'.2 := by
  have hobjs := pre_objs hpre
  obtain ⟨-, -, hap⟩ := pre_gap hpre
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hpre.1
  have hb := base_toNat (m0 := m0) (by omega)
  obtain ⟨hmr, hnwr, hor⟩ := hobjs _ (List.mem_cons_self ..)
  obtain ⟨hmv, hnwv, hov⟩ := hobjs (reg m0 .r9, 24) (mem_objs_v m0)
  replace hnwr : NoWrap (reg m0 .rdi) 296 := hnwr
  replace hnwv : NoWrap (reg m0 .r9) 24 := hnwv
  refine ⟨?_, ?_⟩
  · simp only [frameRs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨by unfold NoWrap; omega, fun i hi ↦ ent_frame hpre.1 hS hi⟩,
      ⟨hnwr, fun i hi ↦ ent_of_obj hS hmr (fun j hj ↦ (hor j hj).1) (fun j hj ↦ (hor j hj).2) hi⟩,
      ⟨hnwv, fun i hi ↦ ent_of_obj hS hmv (fun j hj ↦ (hov j hj).1) (fun j hj ↦ (hov j hj).2) hi⟩⟩
  · simp only [frameRs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    exact ⟨⟨apart_frame hpre.1 hS (by decide) fun j hj ↦ (hor j hj).2,
        apart_frame hpre.1 hS (by decide) fun j hj ↦ (hov j hj).2⟩,
      apart_of_regionsApart (by decide) (by decide) hnwr hnwv fun p h1 h2 ↦
        hap p ⟨(reg m0 .rdi, 296), List.mem_append_left _ (List.mem_cons_self ..), h1⟩
          ⟨_, List.mem_singleton_self _, h2⟩⟩

end

/-! ## The cuts' regions and the function's bytes -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {m0 : MachineData}
  {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}
  {PW : ProverAsm.Model.Execute.Plan → Prop} {NP : RtState → DataMem → Prop}
  {PR : ProgramRepr} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 frameSize []

theorem g0_reg (r : Reg64) : g0 m0 r.idx = reg m0 r := by
  unfold g0
  rw [entryG_low (by cases r <;> decide)]
  exact fixedG_reg m0 frameSize r

theorem entry_regions (m0 : MachineData) : entry.regions (g0 m0) = frameRs m0 := by
  show [(g0 m0 17, frameSize + 8), (g0 m0 5, 296), (g0 m0 9, 24)] = _
  rw [g0, entryG_low (by decide), entryG_low (by decide), entryG_low (by decide)]
  show [(fixedG m0 frameSize 17, frameSize + 8), (fixedG m0 frameSize Reg64.rdi.idx, 296),
    (fixedG m0 frameSize Reg64.r9.idx, 24)] = _
  rw [fixedG_reg, fixedG_reg]
  rfl

/-- **The regions of a cut past the entry** are `frameRs`. -/
theorem mk_regions {i ret : Nat} {words : List Write} {O : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize O H (mk i words ret) P g st) :
    (mk i words ret).regions g = frameRs m0 := by
  have h17 : g 17 = base m0 := by unfold base; rw [← hA.fixed.base]; bv_omega
  show [(g 17, frameSize + 8), (g 5, 296), (g 9, 24)] = _
  rw [h17, show g 5 = reg m0 .rdi from hA.fixed.regs .rdi,
    show g 9 = reg m0 .r9 from hA.fixed.regs .r9]
  rfl

/-- The ranges a walk may write: the frame below the return address, the result, the `Vec`. -/
def okq (q : Nat × Nat × Nat) : Bool :=
  (q.1 == 0 && decide (q.2.2 ≤ frameSize)) || (q.1 == 1 && decide (q.2.2 ≤ 296)) ||
    (q.1 == 2 && decide (q.2.2 ≤ 24))

/-- A byte a walk wrote is the function's writable memory. -/
theorem inLim_w0 {env : Env} (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)}
    (hL : L.all okq = true) {a : BitVec 64} (h : InLim env L a)
    (hnw : NoWrap (base m0) (frameSize + 8)) (hnwr : NoWrap (reg m0 .rdi) 296)
    (hnwv : NoWrap (reg m0 .r9) 24) : W0 m0 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hL q hq
  rw [he] at hb
  unfold NoWrap at hnw hnwr hnwv
  rcases q with ⟨_ | _ | _ | r, lo, hi⟩ <;> simp [okq] at hq' <;> simp [frameRs] at hb
  · obtain ⟨rfl, rfl⟩ := hb
    refine .inl ?_
    rw [inRange_iff (by omega)]
    simp only at h1 h2
    omega
  · obtain ⟨rfl, rfl⟩ := hb
    refine .inr (.inl ?_)
    rw [inRange_iff (by omega)]
    simp only at h1 h2
    omega
  · obtain ⟨rfl, rfl⟩ := hb
    refine .inr (.inr ?_)
    rw [inRange_iff (by omega)]
    simp only at h1 h2
    omega

/-- **The function's writable bytes are its own**: the function's, none of a GOT slot's, on the
scratch stack, the result or the `Vec`. -/
theorem w0_facts (hpre : ExecuteWithPre PR rt S σ0 T pool wp cell tb sc x PW NP program bl m0)
    (hS : frameSize ≤ S) {a : BitVec 64} (h : W0 m0 a) :
    Ent σ0 S m0 a ∧ (∀ l ∈ runtimeSyms, ∀ i < 8, a ≠ gotAddr l + BitVec.ofNat 64 i) ∧
      (scratch m0 S a ∨ InRange (reg m0 .rdi) 296 a ∨ InRange (reg m0 .r9) 24 a) := by
  have hrt := hpre.1
  have hobjs := pre_objs hpre
  obtain ⟨hgr, hgv, -⟩ := pre_gap hpre
  obtain ⟨⟨hS0, hS1, -⟩, -, -, -, -, hgoff⟩ := id hrt
  have hb := base_toNat (m0 := m0) (by omega)
  obtain ⟨hmr, hnwr, hor⟩ := hobjs _ (List.mem_cons_self ..)
  obtain ⟨hmv, hnwv, hov⟩ := hobjs (reg m0 .r9, 24) (mem_objs_v m0)
  replace hnwr : NoWrap (reg m0 .rdi) 296 := hnwr
  replace hnwv : NoWrap (reg m0 .r9) 24 := hnwv
  rcases h with h | h | h
  · rw [inRange_iff (by omega)] at h
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := base m0) (n := frameSize) h.1 h.2
    refine ⟨ent_frame hrt hS (by omega), fun l hl j hj he ↦ hgoff l hl j hj ?_, .inl ?_⟩
    · rw [← he]
      exact scratchRet_frame hrt hS (by omega)
    · unfold scratch
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, toNat_add_ofNat _ _ (by omega),
        hb]
      omega
  · unfold NoWrap at hnwr
    have h' := (inRange_iff hnwr).mp h
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := reg m0 .rdi) (n := 296) h'.1 h'.2
    exact ⟨ent_of_obj hS hmr (fun j hj ↦ (hor j hj).1) (fun j hj ↦ (hor j hj).2) hi,
      fun l hl j hj he ↦ hgr l hl j hj (he ▸ h), .inr (.inl h)⟩
  · unfold NoWrap at hnwv
    have h' := (inRange_iff hnwv).mp h
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := reg m0 .r9) (n := 24) h'.1 h'.2
    exact ⟨ent_of_obj hS hmv (fun j hj ↦ (hov j hj).1) (fun j hj ↦ (hov j hj).2) hi,
      fun l hl j hj he ↦ hgv l hl j hj (he ▸ h), .inr (.inr h)⟩

/-- A byte the runtime owned or that was not data memory at the entry is not the function's. -/
theorem not_ent {a : BitVec 64} (h : σ0.own a ∨ Unm m0 a) (he : Ent σ0 S m0 a) : False := by
  rcases h with h | h
  · exact he.2 (.inl h)
  · have := he.1
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- `RtAt` across a walk's writes. -/
theorem rtAt_walk (hpre : ExecuteWithPre PR rt S σ0 T pool wp cell tb sc x PW NP program bl m0)
    (hS : frameSize ≤ S) {σ1 : RtState} {d d' : MachineData} (hrt : RtAt rt σ0 m0 σ1 d)
    (hso : SameOutside d.dmem d'.dmem (W0 m0)) (hk : Kept d.dmem d'.dmem) :
    RtAt rt σ0 m0 σ1 d' :=
  hrt.frame hso hk (fun _ h hf ↦ not_ent hf (w0_facts hpre hS h).1)
    fun l hl i hi h ↦ (w0_facts hpre hS h).2.1 l hl i hi rfl

/-- **A walk's writes leave the hole alone.** -/
theorem hole_walk (hpre : ExecuteWithPre PR rt S σ0 T pool wp cell tb sc x PW NP program bl m0)
    (hS : frameSize ≤ S) {d d' : MachineData} (hk : Kept m0.dmem d.dmem)
    (hso : SameOutside d.dmem d'.dmem (W0 m0)) : HoleKept d d' :=
  HoleKept.of_sameOutside hso fun _ h ↦ hk _ (w0_facts hpre hS h).1.1

/-- A callee's stack is the function's call stack. -/
theorem scratchRet_callee (hrt : RtPre rt S σ0 m0) (hS : Sc + frameSize ≤ S) {d : MachineData}
    (hd : rspOf d = base m0) {a : BitVec 64} (ha : scratchRet d Sc a) : scratchRet m0 S a := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hrt
  have hb := base_toNat (m0 := m0) (by omega)
  unfold scratchRet at ha ⊢
  rw [hd] at ha
  rw [inRange_iff (by rw [rsp_sub (by omega), hb]; omega), rsp_sub (by omega), hb] at ha
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- A callee's scratch stack is the function's outer memory. -/
theorem scratch_out (hrt : RtPre rt S σ0 m0) (hS : Sc + frameSize ≤ S) {d : MachineData}
    (hd : rspOf d = base m0) {a : BitVec 64} (ha : scratch d Sc a) : Out σ0 S m0 a := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hrt
  have hb := base_toNat (m0 := m0) (by omega)
  unfold scratch at ha
  rw [hd, inRange_iff (by rw [rsp_sub (by omega), hb]; omega), rsp_sub (by omega), hb] at ha
  refine .inr ?_
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- A byte of a callee's stack is on the function's. -/
theorem scratch_ret (hrt : RtPre rt S σ0 m0) (hS : Sc + frameSize ≤ S) {d : MachineData}
    (hd : rspOf d = base m0) {a : BitVec 64} (h : scratch d Sc a) : scratchRet m0 S a :=
  scratchRet_callee hrt hS hd (by unfold scratch at h; unfold scratchRet InRange at *; omega)

/-- **A callee's precondition**: entered at the frame's base, the runtime at `σ1`. -/
theorem rtpre_callee (hrt : RtPre rt S σ0 m0) (hS : Sc + frameSize ≤ S) {d : MachineData}
    (hd : rspOf d = base m0) (hk : Kept m0.dmem d.dmem) {σ1 : RtState}
    (h1 : RtAt rt σ0 m0 σ1 d) : RtPre rt Sc σ1 d := by
  obtain ⟨⟨hS0, hS1, hmap⟩, -, -, -, -, hoff⟩ := id hrt
  have hb := base_toNat (m0 := m0) (by omega)
  have hlo := rsp_sub (x := rspOf m0) hS0
  refine ⟨⟨by rw [hd, hb]; omega, by rw [hd, hb]; omega, fun i hi ↦ ?_⟩, h1.1, h1.2.1,
    fun a ha ho ↦ ?_, h1.2.2.1, fun l hl i hi h ↦ hoff l hl i hi (scratchRet_callee hrt hS hd h)⟩
  · have := hk _ (hmap (S - frameSize - Sc + i) (by omega))
    have he : base m0 - BitVec.ofNat 64 Sc + BitVec.ofNat 64 i =
        rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - frameSize - Sc + i) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by rw [rsp_sub (by omega), hb]; omega), rsp_sub (by omega), hb,
        toNat_add_ofNat _ _ (by omega), hlo]
      omega
    rw [hd, he]
    exact this
  · have hs := scratchRet_callee hrt hS hd ha
    unfold scratchRet at hs
    rw [inRange_iff (by omega), hlo] at hs
    obtain ⟨hm, hno⟩ := stack_ok hrt (a := a) (by omega) (by omega)
    rcases h1.2.2.2 a ho with h | h
    · exact hno h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

/-- The regions of an environment that are `frameRs` are the function's bytes. -/
theorem regions_ent (hpre : ExecuteWithPre PR rt S σ0 T pool wp cell tb sc x PW NP program bl m0)
    (hS : frameSize ≤ S) {rs : List (BitVec 64 × Nat)} (he : rs = frameRs m0) {r : Nat}
    {b : BitVec 64} {n : Nat} (h : rs[r]? = some (b, n)) :
    NoWrap b n ∧ ∀ i < n, Ent σ0 S m0 (b + BitVec.ofNat 64 i) := by
  rw [he] at h
  exact (frame_facts hpre hS).1 _ (List.mem_of_getElem? h)

theorem entry_wf (hpre : ExecuteWithPre PR rt S σ0 T pool wp cell tb sc x PW NP program bl m0)
    (hS : frameSize ≤ S) : (entry.envAt k (g0 m0) m0).WFRo := by
  have he : (entry.envAt k (g0 m0) m0).regions = frameRs m0 := entry_regions m0
  obtain ⟨h1, h2⟩ := frame_facts hpre hS
  exact wfro_of (by rw [he]; exact fun q hq ↦ (h1 q hq).1)
    (by rw [he]; exact fun q hq i hi ↦ ((h1 q hq).2 i hi).1) (by rw [he]; exact h2)

/-- The frame's region in an environment whose regions are `frameRs`. -/
theorem region0 {env : Env} (he : env.regions = frameRs m0) :
    env.regions[0]? = some (base m0, frameSize + 8) := by rw [he]; rfl

/-- The result's region. -/
theorem region1 {env : Env} (he : env.regions = frameRs m0) :
    env.regions[1]? = some (reg m0 .rdi, 296) := by rw [he]; rfl

/-- The `Vec`'s region. -/
theorem region2 {env : Env} (he : env.regions = frameRs m0) :
    env.regions[2]? = some (reg m0 .r9, 24) := by rw [he]; rfl

/-- The frame's base in such an environment. -/
theorem base0 {env : Env} (he : env.regions = frameRs m0) : env.base 0 = base m0 :=
  Env.base_eq (region0 he)

/-- **The entry.** -/
theorem entry_at (hpre : ExecuteWithPre PR rt S σ0 T pool wp cell tb sc x PW NP program bl m0)
    (hS : frameSize ≤ S) :
    At2 k m0 frameSize (Out σ0 S m0) NoH entry (fun _ d ↦ d.df = false) (g0 m0)
      ⟨m0, Host.addrOf k⟩ := by
  have hv : (entry.envAt k (g0 m0) m0).base 2 = reg m0 .r9 :=
    Env.base_eq (region2 (entry_regions m0))
  obtain ⟨hmv, -, -⟩ := pre_objs hpre (reg m0 .r9, 24) (mem_objs_v m0)
  have hv2 : fieldOf m0.dmem (reg m0 .r9) 2 = 0 := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine At2.entry2 (rest := [(5, 296), (9, 24)]) (labs := []) (lw := [⟨2, 16, 8, .lit 0⟩])
    (ret := 19) (ro := []) (entry_wf hpre hS) (fun w hw i hi ↦ ?_)
    (fun _ _ _ hr i hi ↦ (regions_ent hpre hS (entry_regions m0) hr).2 i hi |>.2) hpre.2.1
  simp only [List.mem_singleton] at hw
  subst hw
  have hmap : Mapped m0.dmem (reg m0 .r9 + BitVec.ofNat 64 16) 8 := fun j hj ↦ by
    rw [addr_add]; exact hmv _ (by omega)
  have hw0 : word m0.dmem (reg m0 .r9 + BitVec.ofNat 64 16) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [word_toNat hmap]
    unfold fieldOf at hv2
    simpa using hv2
  show m0.dmem.get? ((entry.envAt k (g0 m0) m0).base 2 + BitVec.ofNat 64 (16 + i)) =
    some (Sym.byteOf ((Sym.lit 0).eval (entry.envAt k (g0 m0) m0)) i)
  rw [hv, ← addr_add, get?_of_word hmap hi, hw0]
  rfl

/-- A range of the frame's bytes is a range of region `0`. -/
theorem inLim_frame (hpre : ExecuteWithPre PR rt S σ0 T pool wp cell tb sc x PW NP program bl m0)
    (hS : frameSize ≤ S) {env : Env} (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)}
    {o n : Nat} (hq : (0, o, o + n) ∈ L) {a : BitVec 64}
    (h : InRange (base m0 + BitVec.ofNat 64 o) n a) (hn : 0 < n) (hon : o + n ≤ frameSize + 8) :
    InLim env L a := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hpre.1
  have hfs : frameSize = 672 := rfl
  have hb := base_toNat (m0 := m0) (by omega)
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
    toNat_add_ofNat _ _ (by omega)] at h
  exact ⟨_, hq, base m0, frameSize + 8, region0 he, show (base m0).toNat + o ≤ a.toNat by omega,
    show a.toNat < (base m0).toNat + (o + n) by omega⟩

/-- The `Vec`'s bytes are a range of region `2`. -/
theorem inLim_vec (hpre : ExecuteWithPre PR rt S σ0 T pool wp cell tb sc x PW NP program bl m0)
    {env : Env} (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)}
    (hq : (2, 0, 24) ∈ L) {a : BitVec 64} (h : InRange (reg m0 .r9) 24 a) : InLim env L a := by
  obtain ⟨-, hnw, -⟩ := pre_objs hpre (reg m0 .r9, 24) (mem_objs_v m0)
  replace hnw : NoWrap (reg m0 .r9) 24 := hnw
  rw [inRange_iff hnw] at h
  exact ⟨_, hq, reg m0 .r9, 24, region2 he, by simp only; omega, by simp only; omega⟩

/-- The result's bytes are a range of region `1`. -/
theorem inLim_res (hpre : ExecuteWithPre PR rt S σ0 T pool wp cell tb sc x PW NP program bl m0)
    {env : Env} (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)}
    (hq : (1, 0, 296) ∈ L) {a : BitVec 64} (h : InRange (reg m0 .rdi) 296 a) : InLim env L a := by
  obtain ⟨-, hnw, -⟩ := pre_objs hpre _ (List.mem_cons_self ..)
  replace hnw : NoWrap (reg m0 .rdi) 296 := hnw
  rw [inRange_iff hnw] at h
  exact ⟨_, hq, reg m0 .rdi, 296, region1 he, by simp only; omega, by simp only; omega⟩

/-- A byte a walk wrote is the function's writable memory. -/
theorem inLim_w0' (hpre : ExecuteWithPre PR rt S σ0 T pool wp cell tb sc x PW NP program bl m0)
    (hS : frameSize ≤ S) {env : Env} (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)}
    (hL : L.all okq = true) {a : BitVec 64} (h : InLim env L a) : W0 m0 a :=
  inLim_w0 he hL h ((frame_facts hpre hS).1 _ (List.mem_cons_self ..)).1
    ((frame_facts hpre hS).1 (reg m0 .rdi, 296) (mem_frameRs_res m0)).1
    ((frame_facts hpre hS).1 (reg m0 .r9, 24) (mem_frameRs_v m0)).1

/-- **A frame object of a callee**: `n` bytes from the frame's offset `o ≥ 8`, mapped, not
wrapping, not the runtime's, off the callee's stack. -/
theorem frame_obj (hpre : ExecuteWithPre PR rt S σ0 T pool wp cell tb sc x PW NP program bl m0)
    (hS : Sc + frameSize ≤ S) {d : MachineData} (hd : rspOf d = base m0)
    (hk : Kept m0.dmem d.dmem) {σ1 : RtState} (h1 : ∀ a, σ1.own a → σ0.own a ∨ Unm m0 a)
    {o n : Nat} (ho : 8 ≤ o) (hn : 0 < n) (hon : o + n ≤ frameSize + 8) :
    Mapped d.dmem (base m0 + BitVec.ofNat 64 o) n ∧ NoWrap (base m0 + BitVec.ofNat 64 o) n ∧
      ∀ i < n, ¬σ1.own (base m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
        ¬scratchRet d Sc (base m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hpre.1
  have hfs : frameSize = 672 := rfl
  have hb := base_toNat (m0 := m0) (by omega)
  have hent : ∀ i < n, Ent σ0 S m0 (base m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun i hi ↦ by rw [addr_add]; exact ent_frame hpre.1 (by omega) (by omega)
  refine ⟨fun i hi ↦ hk _ (hent i hi).1, by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega,
    fun i hi ↦ ⟨fun h ↦ not_ent (h1 _ h) (hent i hi), fun h ↦ ?_⟩⟩
  unfold scratchRet at h
  rw [hd, addr_add, inRange_iff (by rw [rsp_sub (by omega), hb]; omega), rsp_sub (by omega), hb,
    toNat_add_ofNat _ _ (by omega), hb] at h
  omega

/-- **A caller's object of a callee**: off the function's stack, so off the callee's. -/
theorem caller_obj (hpre : ExecuteWithPre PR rt S σ0 T pool wp cell tb sc x PW NP program bl m0)
    (hS : Sc + frameSize ≤ S) {d : MachineData} (hd : rspOf d = base m0)
    (hk : Kept m0.dmem d.dmem) {σ1 : RtState} (h1 : ∀ a, σ1.own a → σ0.own a ∨ Unm m0 a)
    {q : BitVec 64 × Nat}
    (hq : q ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48), (reg m0 .r9, 24)]) :
    Mapped d.dmem q.1 q.2 ∧ NoWrap q.1 q.2 ∧ ∀ i < q.2, ¬σ1.own (q.1 + BitVec.ofNat 64 i) ∧
      ¬scratchRet d Sc (q.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hmap, hnw, ho⟩ := pre_objs hpre q hq
  refine ⟨fun i hi ↦ hk _ (hmap i hi), hnw, fun i hi ↦ ⟨fun h ↦ ?_, fun h ↦
    (ho i hi).2 (scratchRet_callee hpre.1 hS hd h)⟩⟩
  rcases h1 _ h with h | h
  · exact (ho i hi).1 h
  · have := hmap i hi
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- A frame range of a walk's is on the call stack. -/
theorem inLim_stack (hpre : ExecuteWithPre PR rt S σ0 T pool wp cell tb sc x PW NP program bl m0)
    (hS : frameSize ≤ S) {env : Env} (he : env.regions = frameRs m0) {a : BitVec 64}
    (h : InLim env [(0, 0, frameSize)] a) : scratchRet m0 S a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [List.mem_singleton] at hq
  subst hq
  rw [region0 he, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hpre.1
  have hfs : frameSize = 672 := rfl
  have hbt := base_toNat (m0 := m0) (by omega)
  simp only at h1 h2
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := base m0) (a := a) (n := frameSize + 8) (by omega)
    (by omega)
  exact scratchRet_frame hpre.1 hS hi

/-- **A byte of the entry's memory off the stack, the `Vec` and the runtime's, at a cut**: the
entry's. -/
theorem stable (hpre : ExecuteWithPre PR rt S σ0 T pool wp cell tb sc x PW NP program bl m0)
    (hS : frameSize ≤ S) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 frameSize (Out σ0 S m0) NoH c P g st)
    (hreg : c.regions g = frameRs m0)
    (hd : c.dirty.all (fun q ↦ (q.1 == 0 && decide (q.2.2 ≤ frameSize)) ||
      (q.1 == 2 && decide (q.2.2 ≤ 24))) = true)
    {a : BitVec 64} (hmap : (m0.dmem.get? a).isSome) (hown : ¬σ0.own a)
    (hoff : ¬scratchRet m0 S a) (hv : ¬InRange (reg m0 .r9) 24 a) :
    st.data.dmem.get? a = m0.dmem.get? a := by
  have hfs : frameSize = 672 := rfl
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hpre.1
  have hbt := base_toNat (m0 := m0) (by omega)
  obtain ⟨-, hnwv, -⟩ := pre_objs hpre (reg m0 .r9, 24) (mem_objs_v m0)
  replace hnwv : NoWrap (reg m0 .r9) 24 := hnwv
  refine hA.frame a fun h ↦ ?_
  rcases h with h | h | h | h
  · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
    have hq' := List.all_eq_true.mp hd q hq
    rw [show (c.envAt k g st.data).regions = c.regions g from rfl, hreg] at hb
    rcases q with ⟨_ | _ | _ | r, lo, hi⟩ <;> simp at hq' <;> simp [frameRs] at hb
    · obtain ⟨rfl, rfl⟩ := hb
      simp only at h1 h2
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := base m0) (a := a) (n := frameSize + 8) (by omega)
        (by omega)
      exact hoff (scratchRet_frame hpre.1 hS hi)
    · obtain ⟨rfl, rfl⟩ := hb
      simp only at h1 h2
      exact hv ((inRange_iff hnwv).mpr ⟨by omega, by omega⟩)
  · exact h
  · rcases h with h | h
    · exact hown h
    · exact hoff (scratchRet_of_out hS h)
  · unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at hmap
    cases hmap

/-- **A byte the runtime owned or that was not data memory**, kept by a leaf's writes to the
function's writable bytes. -/
theorem leaf_keep_fr (hpre : ExecuteWithPre PR rt S σ0 T pool wp cell tb sc x PW NP program bl m0)
    (hS : frameSize ≤ S) {env : Env} (he : env.regions = frameRs m0) {S' : SState}
    {d : MachineData} (hm : Match env S' d) (hwf : env.WFRo) {L : List (Nat × Nat × Nat)}
    (hw : writesWithin S' L = true) (hL : L.all okq = true) {a : BitVec 64}
    (ha : σ0.own a ∨ Unm m0 a) : d.dmem.get? a = env.mem0.get? a :=
  hm.sameOutside_within hwf hw a fun h ↦ not_ent ha (w0_facts hpre hS (inLim_w0' hpre hS he hL h)).1

/-- **A byte off the call stack, the result and the `Vec`**, kept by a leaf's writes. -/
theorem leaf_keep (hpre : ExecuteWithPre PR rt S σ0 T pool wp cell tb sc x PW NP program bl m0)
    (hS : frameSize ≤ S) {env : Env} (he : env.regions = frameRs m0) {S' : SState}
    {d : MachineData} (hm : Match env S' d) (hwf : env.WFRo) {L : List (Nat × Nat × Nat)}
    (hw : writesWithin S' L = true) (hL : L.all okq = true) {a : BitVec 64}
    (ha : ¬scratchRet m0 S a) (hr : ¬InRange (reg m0 .rdi) 296 a)
    (hv : ¬InRange (reg m0 .r9) 24 a) : d.dmem.get? a = env.mem0.get? a := by
  refine hm.sameOutside_within hwf hw a fun h ↦ ?_
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hpre.1
  have hb := base_toNat (m0 := m0) (by omega)
  rcases inLim_w0' hpre hS he hL h with h | h | h
  · exact ha (scratchRet_of_frame hpre.1 hS (o := 0) (n := frameSize) (by decide)
      (by simpa using h))
  · exact hr h
  · exact hv h

/-- **The environment's reads, kept by a leaf's writes.** -/
theorem leaf_reads (hpre : ExecuteWithPre PR rt S σ0 T pool wp cell tb sc x PW NP program bl m0)
    (hS : frameSize ≤ S) {σ1 : RtState}
    {env : Env} (hea : EnvApart S [(reg m0 .rdi, 296), (reg m0 .r9, 24)] σ1 T pool wp cell tb sc m0
      env.mem0) (he : env.regions = frameRs m0) {S' : SState}
    {d' : MachineData} (hm : Match env S' d') (hwf : env.WFRo) {L : List (Nat × Nat × Nat)}
    (hw : writesWithin S' L = true) (hL : L.all okq = true) :
    ∀ q, EnvReads T pool wp cell tb sc env.mem0 q → d'.dmem.get? q = env.mem0.get? q := fun q hq ↦ by
  obtain ⟨-, hns, hnr⟩ := hea q hq
  exact leaf_keep hpre hS he hm hwf hw hL hns (fun h ↦ hnr ⟨_, List.mem_cons_self .., h⟩)
    (fun h ↦ hnr ⟨_, mem_rs_v m0, h⟩)

/-- `EnvGrown` across writes off the environment's reads. -/
theorem EnvGrown.frame' {σ σ' : RtState} {m : MachineData} {d d' : DataMem}
    (h : EnvGrown σ σ' T pool wp cell tb sc m d)
    (hag : ∀ q, EnvReads T pool wp cell tb sc d q → d'.get? q = d.get? q) :
    EnvGrown σ σ' T pool wp cell tb sc m d' := fun q hq ↦ h q ((EnvReads.frame hag q).mp hq)

/-- **`EnvGrown` across two calls.** -/
theorem EnvGrown.trans' {σ0 σ1 σ2 : RtState} {m1 : MachineData} {d2 : DataMem}
    (h1 : EnvGrown σ0 σ1 T pool wp cell tb sc m0 m1.dmem)
    (h2 : EnvGrown σ1 σ2 T pool wp cell tb sc m1 d2) (hk : Kept m0.dmem m1.dmem)
    (hown : ∀ a, σ1.own a → σ0.own a ∨ Unm m0 a) :
    EnvGrown σ0 σ2 T pool wp cell tb sc m0 d2 := fun q hq ↦ by
  obtain ⟨hno, hor⟩ := h2 q hq
  refine ⟨hno, ?_⟩
  rcases hor with h | h | h
  · exact (h1 q h).2
  · exact (hown q h).elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr h)
  · exact .inr (.inr (unm_of_kept hk h))

/-- **A `ret` leaf**: the return, DF clear, `RtPostW` with the result and the `Vec` as the
gift; the leaf wrote only the function's writable bytes. -/
theorem exit_rt (hpre : ExecuteWithPre PR rt S σ0 T pool wp cell tb sc x PW NP program bl m0)
    (hS : frameSize ≤ S) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {S' : SState} {lim : List (Nat × Nat × Nat)}
    (hA : At2 k m0 frameSize (Out σ0 S m0) NoH c P g st) (hreg : c.regions g = frameRs m0)
    (hm : Match (c.envAt k g st.data) S' st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (c.envAt k g st.data)))
    (hok : exitOk frameSize c.toCut S' (.var 16) lim = true)
    (hL : (c.dirty ++ lim).all okq = true) (hdf : st.data.df = false) {σ1 : RtState}
    (hrt : RtAt rt σ0 m0 σ1 st.data) :
    st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ st'.data.df = false ∧
      RtPostW rt S σ0 σ1 (fun p ↦ InRange (reg m0 .rdi) 296 p ∨ InRange (reg m0 .r9) 24 p) m0
        st'.data ∧ SameOutside st.data.dmem st'.data.dmem (W0 m0) := by
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc hok
  have hwl : writesWithin S' lim = true := by
    simp only [exitOk, Bool.and_eq_true] at hok
    exact hok.2
  have hreg' : (c.envAt k g st.data).regions = frameRs m0 := hreg
  have hW : ∀ {L : List (Nat × Nat × Nat)}, L.all okq = true → ∀ a,
      InLim (c.envAt k g st.data) L a → W0 m0 a := fun hL' a h ↦ inLim_w0' hpre hS hreg' hL' h
  have hlimq : lim.all okq = true := by
    rw [List.all_eq_true] at hL ⊢
    exact fun q hq ↦ hL q (List.mem_append_right _ hq)
  have hso := (hm.sameOutside_within hA.wf hwl).mono (hW hlimq)
  have hrt' := rtAt_walk hpre hS hrt hso (hm.kept_ro hA.wf)
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hpre.1
  refine ⟨h1, h2, hm.df.trans hdf, ⟨⟨h3, hrt'.1, hrt'.2.1, h4.mono fun a h ↦ ?_,
    fun a ha ↦ ?_, hrt'.2.2.1⟩, fun a ha ↦ ?_⟩, hso⟩
  · rcases h with h | h | h | h
    · rcases (w0_facts hpre hS (hW hL a h)).2.2 with h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
    · exact h.elim
    · rcases h with h | h
      · exact .inl h
      · refine .inr (.inl ?_)
        unfold scratch
        unfold InRange at h ⊢
        omega
    · exact .inr (.inr (.inr h))
  · rcases hrt'.2.2.2 a ha with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · exact hrt'.2.2.2 a ha

/-- A word of the leaf in region `r`, as a field. -/
theorem field_at {env : Env} {S' : SState} {d : MachineData} (hm : Match env S' d) {r : Nat}
    {b : BitVec 64} {n off : Nat} {v : Sym} (hb : env.regions[r]? = some (b, n))
    (hoff : off + 8 ≤ n) (hw : ∀ t < 8, findWrite r (off + t) S'.mem = some (v, t)) :
    fieldOf d.dmem (b + BitVec.ofNat 64 off) 0 = (v.eval env).toNat := by
  rw [fieldOf_zero]
  exact wordOf_at hm hb hoff hw

end

/-! ## The comparisons -/

section
variable [Kraken.Labels]

/-- The test of a word against a literal. -/
theorem eqLit_spec {env : Env} {j c : Nat} (hc : c < 2 ^ 64) :
    (SBool.cmp .eq .W64 (.var j) (.lit c)).eval env = decide ((env.vars j).toNat = c) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  by_cases h : (env.vars j).toNat = c
  · have he : env.vars j = BitVec.ofNat 64 c :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]; exact h)
    rw [beq_iff_eq.mpr he, decide_eq_true h]
  · have he : env.vars j ≠ BitVec.ofNat 64 c := fun he ↦ h (by
      rw [he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc])
    rw [beq_eq_false_iff_ne.mpr he, decide_eq_false h]

/-- `ja` on `0 > len` is never taken. -/
theorem ja0_spec {env : Env} {j : Nat} :
    ((SBool.cmp .ult .W64 (.lit 0) (.var j)).not.and (SBool.cmp .eq .W64 (.lit 0) (.var j)).not).eval
      env = false := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  by_cases h : env.vars j = 0#64
  · simp [h]
  · have : BitVec.ult (BitVec.ofNat 64 0) (env.vars j) = true := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.zero_mod, decide_eq_true_eq]
      exact Nat.pos_of_ne_zero fun h0 ↦ h (BitVec.eq_of_toNat_eq (by simp [h0]))
    simp [this]

end

/-! ## Bytes and blocks -/

section
variable [Host] {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {m0 : MachineData}
  {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}
  {PW : ProverAsm.Model.Execute.Plan → Prop} {NP : RtState → DataMem → Prop}
  {PR : ProgramRepr} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}

/-- A byte of a range that does not wrap. -/
theorem inRange_of {b : BitVec 64} {n i : Nat} (hnw : NoWrap b n) (hi : i < n) :
    InRange b n (b + BitVec.ofNat 64 i) :=
  (inRange_iff hnw).mpr (range_of_addr hnw hi)

/-- A one-byte word. -/
theorem wordAt1 {d : DataMem} {a : BitVec 64} {u : UInt8} (h : d.get? a = some u) :
    WordAt d a 1 u.toNat := by
  have h0 : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · obtain rfl : i = 0 := by omega
    rw [h0, h]
    rfl
  · show ((List.range 1).map fun i ↦ ((d.get? (a + BitVec.ofNat 64 i)).getD 0).toNat * 256 ^ i).sum =
      u.toNat
    simp only [List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero,
      Nat.mul_one, Nat.add_zero]
    rw [h0, h]
    rfl

/-- An empty `Vec`'s buffer is no block. -/
theorem vecBlock_zero (ptr : Nat) : vecBlock 200 0 ptr = [] := rfl

/-- A `Vec`'s buffer is at most one block. -/
theorem vecBlock_nodup (cap ptr : Nat) : (vecBlock 200 cap ptr).Nodup := by
  unfold vecBlock
  split <;> simp

/-- **Blocks across a call that may move the `Vec`'s buffer**: the blocks handed out since the
call, or the buffer the `Vec` had at the call (`kbl0`, handed out since the entry and live), are
handed out since the entry. -/
theorem owned_vec {σ1 σ2 : RtState} {d : MachineData} (hk : Kept m0.dmem d.dmem)
    (h1 : ∀ a, σ1.own a → σ0.own a ∨ Unm m0 a) (hla1 : LiveApart σ1 d.dmem)
    {kbl0 ebl kbl : List HeapBlock} (hO0 : Owned σ0 m0 σ1 kbl0)
    (hO : Owned σ1 d σ2 (ebl ++ kbl.filter (· ∉ kbl0))) (hkin : ∀ b ∈ kbl, b ∈ kbl0 → b ∈ σ2.live)
    (hkn : kbl.Nodup) : Owned σ0 m0 σ2 (ebl ++ kbl) := by
  have hE : Owned σ1 d σ2 ebl := CpuProve.owned_sub hO (List.sublist_append_left _ _)
  have hF : Owned σ1 d σ2 (kbl.filter (· ∉ kbl0)) := CpuProve.owned_sub hO (List.sublist_append_right _ _)
  have hup : ∀ {b : HeapBlock}, (∀ i < b.2, σ1.own (b.1 + BitVec.ofNat 64 i) ∨
      (d.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone) →
      ∀ i < b.2, σ0.own (b.1 + BitVec.ofNat 64 i) ∨ (m0.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone :=
    fun h i hi ↦ (h i hi).elim (h1 _) fun h ↦ .inr (unm_of_kept hk h)
  refine ⟨List.nodup_append.mpr ⟨hE.1, hkn, fun b hb b' hb' heq ↦ ?_⟩, fun b hb ↦ ?_⟩
  · subst heq
    by_cases h0 : b ∈ kbl0
    · exact not_mem_owned hla1 (hO0.2 b h0).2.1 hE hb
    · have hnd := hO.1
      rw [List.nodup_append] at hnd
      exact hnd.2.2 b hb b (List.mem_filter.mpr ⟨hb', by simpa using h0⟩) rfl
  · rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨h0, hl, hi⟩ := hE.2 b hb
      exact ⟨h0, hl, hup hi⟩
    · by_cases h0 : b ∈ kbl0
      · exact ⟨(hO0.2 b h0).1, hkin b hb h0, (hO0.2 b h0).2.2⟩
      · obtain ⟨hp, hl, hi⟩ := hF.2 b (List.mem_filter.mpr ⟨hb, by simpa using h0⟩)
        exact ⟨hp, hl, hup hi⟩

/-- `EnvGrown` read with scratches of the same workers and offset. -/
theorem EnvGrown.ofSc {σ σ' : RtState} {sc' : Scratches} {m : MachineData} {d : DataMem}
    (htbs : sc'.tbs = sc.tbs) (hoff : sc'.off = sc.off)
    (h : EnvGrown σ σ' T pool wp cell tb sc' m d) : EnvGrown σ σ' T pool wp cell tb sc m d :=
  fun q hq ↦ by
    obtain ⟨hno, hor⟩ := h q ((EnvReads.sc_congr htbs hoff).mpr hq)
    exact ⟨hno, hor.imp_left (EnvReads.sc_congr htbs hoff).mp⟩

/-- The read-only data is data memory at the entry. -/
theorem mapRo (hpre : ExecuteWithPre PR rt S σ0 T pool wp cell tb sc x PW NP program bl m0) :
    ∀ p, InRegions proveRo p → (m0.dmem.get? p).isSome := fun p ⟨r, hr, hp⟩ ↦ by
  have hm' : Mapped m0.dmem r.1 r.2 := by
    rcases hpre.2.2.2.1 with h | h
    · exact (h.2.2.2.2.1 r hr).1
    · exact (h.2.2.2.2.2.2.2.2.2.2.1 r hr).1
  exact mapped_of_inRange hm' hp

end

/-! ## A call of `execute_once` -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {m0 : MachineData}
  {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}
  {PW : ProverAsm.Model.Execute.Plan → Prop} {NP : RtState → DataMem → Prop}
  {PR : ProgramRepr} {XR : ExecRepr Trace Block} {x : Input}
  {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}

/-- **`execute_once`'s precondition at a call of the function's**, entered at the frame's base
with the slot at the frame's offset `o`, the runtime at `σ1` with the scratches `sc1`, from facts
of the state: the caller's objects, the program's blocks and the witness's blocks as at the entry
(`hkeep`, for bytes off the stack and the `Vec`), the `Vec` empty with its old buffer handed out
since the entry. -/
theorem once_pre (hpre : ExecuteWithPre PR rt S σ0 T pool wp cell tb sc x PW NP program bl m0)
    (hS : Sc + frameSize ≤ S) {d : MachineData} (hrsp : rspOf d = base m0)
    (hk : Kept m0.dmem d.dmem) (hdf : d.df = false) {σ1 : RtState} {sc1 : Scratches}
    (hsc1 : sc1.tbs = sc.tbs) (hsc2 : sc1.off = sc.off) (hrt1 : RtAt rt σ0 m0 σ1 d)
    (hkl : KeepsLive σ0 σ1)
    (hstate : ProveState σ1 T pool wp cell tb sc1 d ∨ ProveStateUninit Sc σ1 T pool wp tb sc1 d)
    (hea : EnvApart S [(reg m0 .rdi, 296), (reg m0 .r9, 24)] σ1 T pool wp cell tb sc m0 d.dmem)
    (hro : ∀ p, InRegions proveRo p → d.dmem.get? p = m0.dmem.get? p) (hnp : NP σ1 d.dmem)
    (hkeep : ∀ a, (m0.dmem.get? a).isSome → ¬σ0.own a → ¬scratchRet m0 S a →
      ¬InRange (reg m0 .r9) 24 a → d.dmem.get? a = m0.dmem.get? a)
    (hrsi : reg d .rsi = reg m0 .rsi) (hrdx : reg d .rdx = reg m0 .rdx)
    (hrcx : reg d .rcx = reg m0 .rcx) (hr8 : reg d .r8 = reg m0 .r8) (hr9 : reg d .r9 = reg m0 .r9)
    {o : Nat} (hrdi : reg d .rdi = base m0 + BitVec.ofNat 64 o) (ho : 8 ≤ o)
    (hon : o + 296 ≤ frameSize + 8)
    (hv2 : fieldOf d.dmem (reg m0 .r9) 2 = 0) (hcap : 200 * fieldOf d.dmem (reg m0 .r9) 0 < 2 ^ 63)
    (hkb : ∀ b ∈ vecBlock 200 (fieldOf d.dmem (reg m0 .r9) 0) (fieldOf d.dmem (reg m0 .r9) 1),
      b ∈ σ1.live ∧ b ∉ sc1.blocks T ∧
        ∀ i < b.2, σ0.own (b.1 + BitVec.ofNat 64 i) ∨ Unm m0 (b.1 + BitVec.ofNat 64 i))
    {seg : Bool} (hflag : WordAt d.dmem (rspOf d + 8#64) 1 seg.toNat) :
    ExecuteOncePre PR rt Sc σ1 T pool wp cell tb sc1 x PW NP program bl seg d := by
  have hS1 : frameSize ≤ S := by omega
  obtain ⟨⟨hS0, -, -⟩, -⟩ := id hpre.1
  have hfs : frameSize = 672 := rfl
  have hbt := base_toNat (m0 := m0) (by omega)
  obtain ⟨-, -, hfr0, -, -, hprog, hlive, hoffs, -, ⟨wbl, hwit, hwoff, hwlive, hwv⟩, hlen, hpub, -, -,
    hpw, -, hobjs, -, -, hap⟩ := id hpre
  have hla := hpre.1.2.2.1
  have hown1 := hrt1.2.2.2
  have hcall : ∀ p, scratchRet d Sc p → scratchRet m0 S p := fun p hp ↦
    scratchRet_callee hpre.1 hS hrsp hp
  -- the caller's objects, the program's and the witness's blocks: as at the entry
  have hobjk : ∀ q ∈ [(reg m0 .rsi, 216), (reg m0 .r8, 48)], ∀ i < q.2,
      d.dmem.get? (q.1 + BitVec.ofNat 64 i) = m0.dmem.get? (q.1 + BitVec.ofNat 64 i) := by
    intro q hq i hi
    obtain ⟨hq', hq''⟩ : q ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48),
        (reg m0 .r9, 24)] ∧ q ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)] ++ bl := by
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨mem_objs_si m0, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩
      · rw [List.mem_singleton] at hq
        subst hq
        exact ⟨mem_objs_r8 m0, List.mem_append_left _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))⟩
    obtain ⟨hm, hnw, hoq⟩ := hobjs q hq'
    exact hkeep _ (hm i hi) (hoq i hi).1 (hoq i hi).2 fun hv ↦
      hap _ ⟨q, hq'', inRange_of hnw hi⟩ ⟨_, List.mem_singleton_self _, hv⟩
  have hblk : ∀ b ∈ bl, ∀ i < b.2,
      d.dmem.get? (b.1 + BitVec.ofNat 64 i) = m0.dmem.get? (b.1 + BitVec.ofNat 64 i) :=
    fun b hb i hi ↦ hkeep _ ((hla.2.2 b (hlive b hb)).1 i hi) (hla.1 b (hlive b hb) i hi)
      (hoffs b hb i hi) fun hv ↦ hap _ ⟨b, List.mem_append_right _ hb,
        inRange_of (hla.2.2 b (hlive b hb)).2.1 hi⟩ ⟨_, List.mem_singleton_self _, hv⟩
  have hwk : ∀ b ∈ wbl, ∀ i < b.2,
      d.dmem.get? (b.1 + BitVec.ofNat 64 i) = m0.dmem.get? (b.1 + BitVec.ofNat 64 i) :=
    fun b hb i hi ↦ hkeep _ ((hla.2.2 b (hwlive b hb)).1 i hi) (hla.1 b (hwlive b hb) i hi)
      (hwoff b hb i hi) fun hv ↦ hwv _ ⟨b, hb, inRange_of (hla.2.2 b (hwlive b hb)).2.1 hi⟩
        ⟨_, List.mem_singleton_self _, hv⟩
  have h16 : (rspOf d).toNat % 16 = 8 := by
    have h8 := hfr0.1
    rw [hrsp, hbt]
    omega
  have hea1 : EnvApart S [(reg m0 .rdi, 296), (reg m0 .r9, 24)] σ1 T pool wp cell tb sc1 m0
      d.dmem := fun q hq ↦ hea q ((EnvReads.sc_congr hsc1 hsc2).mp hq)
  refine ⟨rtpre_callee hpre.1 hS hrsp hk hrt1, hdf,
    ProveFrame.callee (n := frameSize) hfr0 hS0 hS hrsp h16 hro, hstate,
    hea1.callee hcall fun p ⟨r, hr, hp⟩ ↦ ?_, ?_, fun b hb ↦ hkl b (hlive b hb),
    fun b hb i hi h ↦ hoffs b hb i hi (hcall _ h), ?_,
    ⟨wbl, fun d' hd' ↦ ?_, fun b hb i hi h ↦ hwoff b hb i hi (hcall _ h)⟩,
    by rw [hrcx]; exact hlen, fun j hj ↦ ?_, by rw [hr9]; exact hv2, by rw [hr9]; exact hcap,
    fun b hb ↦ ?_, hflag, hpw, hnp, fun q hq ↦ ?_⟩
  · -- the objects the callee writes: its slot and the flag in the frame, the `Vec`
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [hrdi] at hp
      exact .inl (scratchRet_of_frame hpre.1 hS1 hon hp)
    · rw [hr9] at hp
      exact .inr ⟨_, mem_rs_v m0, hp⟩
    · rw [hrsp] at hp
      exact .inl (scratchRet_of_frame hpre.1 hS1 (o := 8) (n := 1) (by decide) hp)
  · rw [hrsi]
    exact ProgramRepr.programAt_copy hprog (fun i hi ↦ hobjk _ (List.mem_cons_self ..) i hi) hblk
  · rw [hrdx]
    exact hwit _ hwk
  · rw [hrdx]
    exact hwit d' fun b hb i hi ↦ (hd' b hb i hi).trans (hwk b hb i hi)
  · rw [hr8, ← hpub j hj]
    unfold fieldOf
    exact wordOf_congr fun t ht ↦ by
      rw [addr_add]
      exact hobjk _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)) _ (by simp only; omega)
  · rw [hr9] at hb
    obtain ⟨hl, hns, hfr⟩ := hkb b hb
    exact ⟨hl, hns, fun i hi h ↦ stack_not_fr hpre.1 (hcall _ h) (hfr i hi)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [hrdi]
      exact frame_obj hpre hS hrsp hk hown1 (o := o) (n := 296) ho (by decide) hon
    · rw [hrsi]
      exact caller_obj hpre hS hrsp hk hown1 (mem_objs_si m0)
    · rw [hr8]
      exact caller_obj hpre hS hrsp hk hown1 (mem_objs_r8 m0)
    · rw [hr9]
      exact caller_obj hpre hS hrsp hk hown1 (mem_objs_v m0)
    · rw [hrsp]
      exact frame_obj hpre hS hrsp hk hown1 (o := 8) (n := 1) (by decide) (by decide) (by decide)

/-- **The run's facts after a call of `execute_once`**, from its contract: the call at `d`
(entered at the frame's base, the slot at the frame's offset `o`, the runtime at `σ1` with the
scratches `sc1`, the `Vec`'s buffer handed out since the entry), its return at `d2`. -/
theorem once_post (hpre : ExecuteWithPre PR rt S σ0 T pool wp cell tb sc x PW NP program bl m0)
    (hS : Sc + frameSize ≤ S) {d d2 : MachineData} (hrsp : rspOf d = base m0)
    (hk : Kept m0.dmem d.dmem) {σ1 : RtState} {sc1 : Scratches}
    (hsc1 : sc1.tbs = sc.tbs) (hsc2 : sc1.off = sc.off) (hrt1 : RtAt rt σ0 m0 σ1 d)
    (hkl : KeepsLive σ0 σ1) (hgr1 : EnvGrown σ0 σ1 T pool wp cell tb sc m0 d.dmem)
    (hea : EnvApart S [(reg m0 .rdi, 296), (reg m0 .r9, 24)] σ1 T pool wp cell tb sc m0 d.dmem)
    (hro : ∀ p, InRegions proveRo p → d.dmem.get? p = m0.dmem.get? p) (hh : HoleKept m0 d)
    (hO0 : Owned σ0 m0 σ1
      (vecBlock 200 (fieldOf d.dmem (reg m0 .r9) 0) (fieldOf d.dmem (reg m0 .r9) 1)))
    (hr9 : reg d .r9 = reg m0 .r9) {o : Nat} (hrdi : reg d .rdi = base m0 + BitVec.ofNat 64 o)
    (hon : o + 296 ≤ frameSize + 8) {seg : Bool} {E : Prop} (hE : E) {g : Nat → BitVec 64}
    (hq : ExecuteOncePostM XR rt Sc σ1 T pool wp cell tb sc1 x NP program seg d d2) :
    OnceP XR rt S σ0 m0 program T pool wp cell tb sc NP (fun o ↦ OnceRel T x program seg o ∧ E)
      o g d2 := by
  have hS1 : frameSize ≤ S := by omega
  have hown1 := hrt1.2.2.2
  obtain ⟨σ', ⟨hpost, hown'⟩, hdf2, hh2, hnp2, -, hgr, hkl', sc', hsc1', hsc2', hst', on, hR, ks,
    ebl, kbl, hvec, hO, hkin, hnr, hsl, hslot⟩ := hq
  rw [hr9] at hvec hkl' hO hkin
  rw [hrdi] at hslot
  rw [hrdi, hr9] at hpost
  have hk2 : Kept m0.dmem d2.dmem := hk.trans hpost.1.2
  have hrt2 : RtAt rt σ0 m0 σ' d2 := ⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2,
    fun a ha ↦ (hown' a ha).elim (hown1 a) fun h ↦ .inr (unm_of_kept hk h)⟩
  -- the read-only data, read by the environment, kept by the callee
  have hro2 : ∀ p, InRegions proveRo p → d2.dmem.get? p = m0.dmem.get? p := fun p hp ↦ by
    obtain ⟨hno, hns, hnr0⟩ := hea p (.inl (.inr (.inr (.inr (.inr hp)))))
    rw [← hro p hp]
    refine hpost.2.2.2.1 p fun h ↦ ?_
    rcases h with h | h | h | h
    · exact hno h
    · exact hns (scratch_ret hpre.1 hS hrsp h)
    · rcases h with h | h
      · exact hns (scratchRet_of_frame hpre.1 hS1 hon h)
      · exact hnr0 ⟨_, mem_rs_v m0, h⟩
    · have := hk _ (mapRo hpre p hp)
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  have hgr' : EnvGrown σ1 σ' T pool wp cell tb sc d d2.dmem := EnvGrown.ofSc hsc1 hsc2 hgr
  have hea2 : EnvApart S [(reg m0 .rdi, 296), (reg m0 .r9, 24)] σ' T pool wp cell tb sc m0
      d2.dmem := EnvApart.of_grown hea hgr' fun q hq ↦ by
    have hn : ¬(σ0.own q ∨ Unm m0 q) := by
      rcases hq with h | ⟨r, hr, h⟩
      · exact stack_not_fr hpre.1 h
      · have hr' : r ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48),
            (reg m0 .r9, 24)] := by
          rcases List.mem_cons.mp hr with rfl | hr
          · exact List.mem_cons_self ..
          · rw [List.mem_singleton] at hr
            subst hr
            exact mem_objs_v m0
        obtain ⟨hm', hno, -⟩ := callerObjs_byte (pre_objs hpre) hr' h
        rintro (h | h)
        · exact hno h
        · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm'; cases hm'
    exact ⟨fun ho ↦ hn (hown1 q ho), hk _ (isSome_of_not_unm fun hu ↦ hn (.inr hu))⟩
  refine ⟨hdf2, hh.trans hh2, hro2, σ', hrt2, fun b hb ↦ hkl' b (hkl b hb)
    (not_mem_owned hpre.1.2.2.1 hb hO0), hnp2,
    EnvGrown.trans' hgr1 hgr' hk hown1, sc', hsc1'.trans hsc1, hsc2'.trans hsc2, hst', hea2, on,
    ⟨hR, hE⟩, ks, ebl, kbl, hvec, owned_vec hk hown1 hrt1.2.1 hO0 hO hkin ?_,
    fun q hq ↦ hnr q ((EnvReads.sc_congr hsc1 hsc2).mpr hq), hsl, hslot⟩
  rw [hvec.2.2.2]
  exact vecBlock_nodup _ _

end

/-! ## The entry and the first call -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {m0 : MachineData}
  {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}
  {PW : ProverAsm.Model.Execute.Plan → Prop} {NP : RtState → DataMem → Prop}
  {PR : ProgramRepr} {XR : ExecRepr Trace Block} {x : Input}
  {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}

/-- The slots' ghosts after a call: none below `20`. -/
theorem gC_low {resM : List (Nat × Nat × Nat)} (hres : ∀ q ∈ resM, 20 ≤ q.2.2) {env : Env}
    {d : MachineData} {j : Nat} (hj : j < 20) : gC [] [] resM env d j = env.vars j := by
  have : resM.find? (fun q ↦ q.2.2 == j) = none := by
    rw [List.find?_eq_none]
    intro q hq
    have := hres q hq
    simp only [beq_iff_eq]
    omega
  simp only [gC, List.find?_nil, this]
  rfl

/-- **The entry's walk**: the call of `execute_once` with segments. -/
theorem entry_step (hp : Placed code k) (hone : ExecuteOnceSpec PR XR rt Sc cell tb sc.off x PW NP)
    (hNPf : NPFramed NP) (hS : Sc + frameSize ≤ S)
    (hpre : ExecuteWithPre PR rt S σ0 T pool wp cell tb sc x PW NP program bl m0) :
    Eventually (step1 Host.exe) (fun st' ↦ AtAllocFailure st' ∨ ∃ g',
      At2 k m0 frameSize (Out σ0 S m0) NoH after1
        (OnceP XR rt S σ0 m0 program T pool wp cell tb sc NP (R1 T x program) 328) g' st')
      ⟨m0, Host.addrOf k⟩ := by
  have hS1 : frameSize ≤ S := by omega
  have hfs : frameSize = 672 := rfl
  have hA := entry_at (k := k) hpre hS1
  have hreg : (entry.envAt k (g0 m0) m0).regions = frameRs m0 := entry_regions m0
  obtain ⟨⟨hS0, -, -⟩, -⟩ := id hpre.1
  have hbt := base_toNat (m0 := m0) (by omega)
  have hb0 := base0 hreg
  obtain ⟨-, -, hfr0, hst0, hea0, -, -, -, -, -, -, -, hv0, -, -, hnp, hobjs, -, -, -⟩ := id hpre
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨rfl, trivial⟩ ?_
  refine ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  have hptr : ∀ {r : Reg64} {o : Nat}, wEntry.S0.reg r = some (.ptr 0 o) →
      reg st1.data r = base m0 + BitVec.ofNat 64 o := fun h ↦ by
    show st1.data.regs.get64 _ = _
    rw [hm.regs _ _ h]
    show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 _ = _
    rw [hb0]
    rfl
  have hvar : ∀ (r : Reg64), wEntry.S0.reg r = some (.var r.idx) → reg st1.data r = reg m0 r :=
    fun r h ↦ (hm.regs _ _ h).trans (g0_reg r)
  have hrsp : rspOf st1.data = base m0 := by
    rw [show rspOf st1.data = reg st1.data .rsp from rfl, hptr (o := 0) (by decide +kernel)]
    exact BitVec.add_zero _
  have hrdi : reg st1.data .rdi = base m0 + BitVec.ofNat 64 328 := hptr (by decide +kernel)
  have hr9e : reg st1.data .r9 = reg m0 .r9 := by
    show st1.data.regs.get64 .r9 = _
    rw [hm.regs .r9 (.ptr 2 0) (by decide +kernel)]
    show (entry.envAt k (g0 m0) m0).base 2 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (region2 hreg)]
    exact BitVec.add_zero _
  have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, frameSize)]) (by decide +kernel)
  have hkeepS : ∀ a, ¬scratchRet m0 S a → st1.data.dmem.get? a = m0.dmem.get? a :=
    fun a ha ↦ hso1 a fun h ↦ ha (inLim_stack hpre hS1 hreg h)
  have hso1' : SameOutside m0.dmem st1.data.dmem (W0 m0) :=
    hso1.mono fun a h ↦ inLim_w0' hpre hS1 hreg (by decide) h
  have hrt1 : RtAt rt σ0 m0 σ0 st1.data := rtAt_walk hpre hS1 (rtAt_entry hpre.1) hso1' hk1
  have hh1 : HoleKept m0 st1.data := hole_walk hpre hS1 (Kept.refl _) hso1'
  have hagree0 : ∀ a, ¬σ0.own a → ¬scratchRet m0 S a →
      ¬InRegions [(reg m0 .rdi, 296), (reg m0 .r9, 24)] a →
      st1.data.dmem.get? a = m0.dmem.get? a := fun a _ h _ ↦ hkeepS a h
  have hagr : ∀ q, EnvReads T pool wp cell tb sc m0.dmem q →
      st1.data.dmem.get? q = m0.dmem.get? q :=
    fun q hq ↦ let ⟨h1, h2, h3⟩ := hea0 q hq; hagree0 q h1 h2 h3
  have hro1 : ∀ p, InRegions proveRo p → st1.data.dmem.get? p = m0.dmem.get? p := fun p hp ↦
    hagr p (.inl (.inr (.inr (.inr (.inr hp)))))
  have hscr : ∀ p, scratchRet st1.data Sc p → scratchRet m0 S p := fun p hp ↦
    scratchRet_callee hpre.1 hS hrsp hp
  have hstate1 : ProveState σ0 T pool wp cell tb sc st1.data ∨
      ProveStateUninit Sc σ0 T pool wp tb sc st1.data := by
    rcases hst0 with h | h
    · exact .inl (ProveState.keep_apart h hea0 rfl rfl hk1 hh1 hagree0).1
    · exact .inr (ProveStateUninit.keep_apart h hea0 hk1 hh1 hagree0 hscr)
  -- the `Vec`, off the stack: as at the entry
  obtain ⟨hmv, hnwv, hov⟩ := hobjs (reg m0 .r9, 24) (mem_objs_v m0)
  have hvk : ∀ j < 3, fieldOf st1.data.dmem (reg m0 .r9) j = fieldOf m0.dmem (reg m0 .r9) j :=
    fun j hj ↦ by
      unfold fieldOf
      exact wordOf_congr fun t ht ↦ by
        rw [addr_add]
        exact hkeepS _ (hov _ (by omega)).2
  have hv0' : fieldOf st1.data.dmem (reg m0 .r9) 0 = 0 := (hvk 0 (by decide)).trans hv0
  have hflag : WordAt st1.data.dmem (rspOf st1.data + 8#64) 1 (true : Bool).toNat := by
    have hb := hm.mem 0 _ _ (region0 hreg) 8 (by decide)
    rw [show memByte (entry.envAt k (g0 m0) m0) wEntry.S0.mem 0 (base m0) 8 =
      some (Sym.byteOf ((Sym.lit 1).eval (entry.envAt k (g0 m0) m0)) 0) by
        unfold memByte; rw [show findWrite 0 8 wEntry.S0.mem = some (.lit 1, 0) by decide +kernel]]
      at hb
    rw [hrsp, show (true : Bool).toNat = (Sym.byteOf ((Sym.lit 1).eval
      (entry.envAt k (g0 m0) m0)) 0).toNat by simp only [Sym.eval, Sym.byteOf]; decide]
    exact wordAt1 hb
  have hPre : ExecuteOncePre PR rt Sc σ0 T pool wp cell tb sc x PW NP program bl true st1.data :=
    once_pre hpre hS hrsp hk1 (hm.df.trans hA.p) rfl rfl hrt1 (fun _ h ↦ h) hstate1
      (hea0.frame hagr) hro1 (hNPf σ0 _ _ hnp fun a ho ↦ hkeepS a fun hs ↦ hpre.1.2.2.2.1 a hs ho)
      (fun a _ _ h _ ↦ hkeepS a h) (hvar .rsi (by decide +kernel)) (hvar .rdx (by decide +kernel))
      (hvar .rcx (by decide +kernel)) (hvar .r8 (by decide +kernel)) (hr9e)
      hrdi (by decide) (by decide) ((hvk 2 (by decide)).trans hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [hv0']; decide) (fun b hb ↦ by rw [hv0', vecBlock_zero] at hb; cases hb) hflag
  refine Eventually.mono (At2.callS (Stp := AtAllocFailure) (H' := NoH) hA hm hpc
    (Pc := ExecuteOncePre PR rt Sc σ0 T pool wp cell tb sc x PW NP program bl true)
    (Qc := ExecuteOncePostM XR rt Sc σ0 T pool wp cell tb sc x NP program true)
    (hone σ0 T pool wp sc program bl true rfl) hPre rfl
    (σ := []) (res := []) (resM := resOf 2 0 20 3 ++ resOf 0 328 30 37) (p := 3)
    (lim := [(0, 0, frameSize)]) (clim := [(0, 328, 624), (2, 0, 24)]) (cp := [])
    (Rc := fun a ↦ σ0.own a ∨ scratch st1.data Sc a ∨ (st1.data.dmem.get? a).isNone)
    (B := after1) (P' := OnceP XR rt S σ0 m0 program T pool wp cell tb sc NP (R1 T x program) 328)
    (by decide +kernel) ?_) fun st2 h ↦ h.elim (fun h ↦ .inr ⟨_, h⟩) .inl
  intro st2 hq
  have hq' := hq
  obtain ⟨σ', ⟨hpost, hown'⟩, -⟩ := hq'
  rw [hrdi, hr9e] at hpost
  refine ⟨⟨hpost.2.2.2.1.mono fun a h ↦ ?_, fun a h ↦ ?_, fun r b n hr i hi h ↦ ?_, hpost.1.2,
      hpost.1.1⟩,
    (fun c hc ↦ by cases hc), fresh2_none (by decide : after1.rs.length ≤ 3),
    (fun q hq ↦ by cases hq), (fun q hq ↦ by cases hq),
    fun a h ↦ .inl (covered_all (ex := exOf [] (resOf 2 0 20 3 ++ resOf 0 328 30 37))
      (gC_gok _ _ _ _ _) (by decide +kernel) (h.elim id False.elim)), ?_⟩
  · -- the callee's footprint
    rcases h with h | h | h | h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr (.inl h)))
    · rcases h with h | h
      · exact .inl (inLim_frame hpre hS1 hreg (o := 328) (n := 296) (by decide) h (by decide)
          (by decide))
      · exact .inl (inLim_vec hpre hreg (by decide) h)
    · exact .inr (.inl (.inr (.inr h)))
  · rcases h with h | h | h
    · exact .inl (.inl h)
    · exact .inl (scratch_out hpre.1 hS hrsp h)
    · exact .inr (unm_of_kept hk1 h)
  · have he := (regions_ent hpre hS1 hreg hr).2 i hi
    rcases h with h | h | h
    · exact he.2 (.inl h)
    · exact he.2 (scratch_out hpre.1 hS hrsp h)
    · have := hk1 _ he.1
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  · -- `OnceP` at the slot
    have hO0 : Owned σ0 m0 σ0 (vecBlock 200 (fieldOf st1.data.dmem (reg m0 .r9) 0)
        (fieldOf st1.data.dmem (reg m0 .r9) 1)) := by
      rw [hv0', vecBlock_zero]
      exact ⟨List.nodup_nil, fun _ h ↦ by cases h⟩
    have := once_post (XR := XR) (g := gC [] [] (resOf 2 0 20 3 ++ resOf 0 328 30 37)
        (entry.envAt k (g0 m0) m0) st2.data) hpre hS hrsp hk1 rfl rfl hrt1 (fun _ h ↦ h)
      (fun q hq ↦ ⟨?_, .inl ((EnvReads.frame hagr q).mp hq)⟩) (hea0.frame hagr) hro1 hh1 hO0
      (hr9e) hrdi (by decide) trivial hq
    · exact OnceP.mono_R (fun _ h ↦ h.1) this
    · exact (hea0 q ((EnvReads.frame hagr q).mp hq)).1

end

/-! ## The returns -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {m0 : MachineData}
  {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}
  {PW : ProverAsm.Model.Execute.Plan → Prop} {NP : RtState → DataMem → Prop}
  {PR : ProgramRepr} {XR : ExecRepr Trace Block} {x : Input}
  {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}

/-- The ranges of a leaf that writes the frame, the result, and the `Vec` from its byte `lo`. -/
def okv (lo : Nat) (q : Nat × Nat × Nat) : Bool :=
  (q.1 == 0 && decide (q.2.2 ≤ frameSize)) || (q.1 == 1 && decide (q.2.2 ≤ 296)) ||
    (q.1 == 2 && decide (lo ≤ q.2.1))

/-- **The `Vec`'s bytes below `lo`**, kept by a leaf that writes the frame, the result and the
`Vec` from `lo` on. -/
theorem leaf_keep_vec (hpre : ExecuteWithPre PR rt S σ0 T pool wp cell tb sc x PW NP program bl m0)
    (hS : frameSize ≤ S) {env : Env} (he : env.regions = frameRs m0) {S' : SState}
    {d : MachineData} (hm : Match env S' d) (hwf : env.WFRo) {L : List (Nat × Nat × Nat)}
    (hw : writesWithin S' L = true) {lo : Nat} (hL : L.all (okv lo) = true) {i : Nat} (hi : i < lo)
    (hi24 : i < 24) :
    d.dmem.get? (reg m0 .r9 + BitVec.ofNat 64 i) = env.mem0.get? (reg m0 .r9 + BitVec.ofNat 64 i) := by
  obtain ⟨hff, hpair⟩ := frame_facts hpre hS
  have hpair' : List.Pairwise (fun q q' : BitVec 64 × Nat ↦ Apart q.1 q.2 q'.1 q'.2)
      [(base m0, frameSize + 8), (reg m0 .rdi, 296), (reg m0 .r9, 24)] := hpair
  have hfv : Apart (base m0) (frameSize + 8) (reg m0 .r9) 24 :=
    (List.pairwise_cons.mp hpair').1 (reg m0 .r9, 24) (mem_rs_v m0)
  have hrv : Apart (reg m0 .rdi) 296 (reg m0 .r9) 24 :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp hpair').2).1 (reg m0 .r9, 24)
      (List.mem_singleton_self _)
  have hnwv : NoWrap (reg m0 .r9) 24 := (hff (reg m0 .r9, 24) (mem_frameRs_v m0)).1
  have hr := range_of_addr hnwv hi24
  refine hm.sameOutside_within hwf hw _ fun h ↦ ?_
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hL q hq
  rw [he] at hb
  unfold Apart at hfv hrv
  rcases q with ⟨_ | _ | _ | r, qlo, qhi⟩ <;> simp [okv] at hq' <;> simp [frameRs] at hb
  · obtain ⟨rfl, rfl⟩ := hb
    simp only at h1 h2
    omega
  · obtain ⟨rfl, rfl⟩ := hb
    simp only at h1 h2
    omega
  · obtain ⟨rfl, rfl⟩ := hb
    simp only at h1 h2
    unfold NoWrap at hnwv
    rw [toNat_add_ofNat _ _ (by omega)] at h1
    omega

/-- **A byte off the call stack and the `Vec`**, kept by a leaf's writes to the frame and the
`Vec`. -/
theorem leaf_keep0 (hpre : ExecuteWithPre PR rt S σ0 T pool wp cell tb sc x PW NP program bl m0)
    (hS : frameSize ≤ S) {env : Env} (he : env.regions = frameRs m0) {S' : SState}
    {d : MachineData} (hm : Match env S' d) (hwf : env.WFRo) {L : List (Nat × Nat × Nat)}
    (hw : writesWithin S' L = true)
    (hL : L.all (fun q ↦ (q.1 == 0 && decide (q.2.2 ≤ frameSize)) ||
      (q.1 == 2 && decide (q.2.2 ≤ 24))) = true) {a : BitVec 64}
    (ha : ¬scratchRet m0 S a) (hv : ¬InRange (reg m0 .r9) 24 a) :
    d.dmem.get? a = env.mem0.get? a := by
  refine hm.sameOutside_within hwf hw a fun h ↦ ?_
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hpre.1
  have hfs : frameSize = 672 := rfl
  have hbt := base_toNat (m0 := m0) (by omega)
  obtain ⟨-, hnwv, -⟩ := pre_objs hpre (reg m0 .r9, 24) (mem_objs_v m0)
  replace hnwv : NoWrap (reg m0 .r9) 24 := hnwv
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hL q hq
  rw [he] at hb
  rcases q with ⟨_ | _ | _ | r, lo, hi⟩ <;> simp at hq' <;> simp [frameRs] at hb
  · obtain ⟨rfl, rfl⟩ := hb
    simp only at h1 h2
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := base m0) (a := a) (n := frameSize + 8) (by omega)
      (by omega)
    exact ha (scratchRet_frame hpre.1 hS hi)
  · obtain ⟨rfl, rfl⟩ := hb
    simp only at h1 h2
    exact hv ((inRange_iff hnwv).mpr ⟨by omega, by omega⟩)

/-- **A return from a cut after a call of `execute_once`**: the slot at the frame's region offset
`off` (an execution, copied whole, or an error, its fields copied under the niche `-1`), the run
`R` allows, and `execute_with`'s contract. -/
theorem exit_step (hpre : ExecuteWithPre PR rt S σ0 T pool wp cell tb sc x PW NP program bl m0)
    (hS : frameSize ≤ S) {c : Cut2}
    {R : Except ProverAsm.Model.Execute.ExecError (Option ProverAsm.Model.Execute.Execution) → Prop}
    (hRok : RelOk (Trace := Trace) (Block := Block) T x program R) {off : Nat}
    (hoff : off + 296 ≤ frameSize) {g : Nat → BitVec 64} {st st' : MachineState} {S' : SState}
    (hA : At2 k m0 frameSize (Out σ0 S m0) NoH c
      (OnceP XR rt S σ0 m0 program T pool wp cell tb sc NP R off) g st)
    (hreg : c.regions g = frameRs m0) (hk30 : ⟨0, off, 8, .var 30⟩ ∈ c.S.known)
    (hm : Match (c.envAt k g st.data) S' st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (c.envAt k g st.data)))
    (hok : exitOk frameSize c.toCut S' (.var 16) [(0, 0, frameSize), (1, 0, 296)] = true)
    (hL : (c.dirty ++ [(0, 0, frameSize), (1, 0, 296)]).all okq = true)
    (hw : writesWithin S' [(0, 0, frameSize), (1, 0, 296)] = true)
    (hcase : (copyOk S' 1 0 0 off 296 = true ∧ (g 30).toNat ≠ 2 ^ 64 - 1 ∧
        (g 30).toNat ≠ 2 ^ 64 - 2) ∨
      (copyOk S' 1 8 0 (off + 8) 104 = true ∧
        (∀ t < 8, findWrite 1 (0 + t) S'.mem = some (.lit 18446744073709551615, t)) ∧
        (g 30).toNat = 2 ^ 64 - 2)) :
    Done XR rt S σ0 T pool wp cell tb sc x program m0 st' := by
  have hfs : frameSize = 672 := rfl
  have hreg' : (c.envAt k g st.data).regions = frameRs m0 := hreg
  have hb0 := base0 hreg'
  obtain ⟨hdf, hh, -, σ1, hrt, hkl, -, hgr, sc', hsc1, hsc2, hst, hea, o, hR, ks, ebl, kbl, hvec, hO,
    hnr, hsl, hslot⟩ := hA.p
  obtain ⟨h1, h2, hdf', hpost, hso⟩ := exit_rt hpre hS hA hreg hm hpc hok hL hdf hrt
  have hk1 : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hfr : ∀ a, σ0.own a ∨ Unm m0 a → st'.data.dmem.get? a = st.data.dmem.get? a :=
    fun a ha ↦ leaf_keep_fr hpre hS hreg' hm hA.wf hw (by decide) ha
  have hreads := leaf_reads hpre hS hea hreg' hm hA.wf hw (by decide)
  have hhole : HoleKept st.data st'.data := hole_walk hpre hS hA.kept hso
  obtain ⟨hst', -⟩ := ProveState.keep_apart hst hea hsc1 hsc2 hk1 hhole fun a _ h2 h3 ↦
    leaf_keep hpre hS hreg' hm hA.wf hw (by decide) h2 (fun h ↦ h3 ⟨_, List.mem_cons_self .., h⟩)
      (fun h ↦ h3 ⟨_, mem_rs_v m0, h⟩)
  -- the slot's first word, the cut's ghost `30`
  have h30 : (g 30).toNat = fieldOf st.data.dmem (base m0 + BitVec.ofNat 64 off) 0 := by
    have := wordOf_known hA.m hk30 rfl
    rw [hb0] at this
    rw [fieldOf_zero]
    exact this.symm
  -- the `Vec`, which the leaf does not write
  have hvk : ∀ i < 24, st'.data.dmem.get? (reg m0 .r9 + BitVec.ofNat 64 i) =
      st.data.dmem.get? (reg m0 .r9 + BitVec.ofNat 64 i) := fun i hi ↦
    leaf_keep_vec hpre hS hreg' hm hA.wf hw (lo := 24) (by decide) hi hi
  have hvf : ∀ j < 3, fieldOf st'.data.dmem (reg m0 .r9) j = fieldOf st.data.dmem (reg m0 .r9) j :=
    fun j hj ↦ fieldOf_move (N := 24) hvk (by omega)
  have hvec' : XR.vecAt st'.data.dmem (reg m0 .r9) ks kbl := by
    obtain ⟨hle, hcap, hlanes, hkbl⟩ := hvec
    unfold ExecRepr.vecAt
    rw [hvf 0 (by decide), hvf 1 (by decide), hvf 2 (by decide)]
    refine ⟨hle, hcap, XR.lanesAt_frame hlanes fun i hi ↦ hfr _ ?_, hkbl⟩
    have hc0 : fieldOf st.data.dmem (reg m0 .r9) 0 ≠ 0 := fun h ↦ by
      rw [h] at hle
      have : fieldOf st.data.dmem (reg m0 .r9) 2 = 0 := by omega
      rw [this] at hi
      omega
    have hkm : (BitVec.ofNat 64 (fieldOf st.data.dmem (reg m0 .r9) 1),
        200 * fieldOf st.data.dmem (reg m0 .r9) 0) ∈ ebl ++ kbl := by
      rw [hkbl]
      simp [vecBlock, hc0]
    exact owned_fr hO hkm (Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left _ hle))
  have hebl : ∀ b ∈ ebl, ∀ i < b.2, st'.data.dmem.get? (b.1 + BitVec.ofNat 64 i) =
      st.data.dmem.get? (b.1 + BitVec.ofNat 64 i) := fun b hb i hi ↦
    hfr _ (owned_fr hO (List.mem_append_left _ hb) hi)
  have hslots : SlotsKept σ1 [(reg m0 .rdi, 296), (reg m0 .r9, 24)] := fun q hq i hi ho ↦ by
    have hq' : q ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48), (reg m0 .r9, 24)] := by
      rcases List.mem_cons.mp hq with rfl | hq
      · exact List.mem_cons_self ..
      · rw [List.mem_singleton] at hq
        subst hq
        exact mem_objs_v m0
    obtain ⟨hm', -, hoq⟩ := pre_objs hpre q hq'
    rcases hrt.2.2.2 _ ho with h | h
    · exact (hoq i hi).1 h
    · have := hm' i hi
      unfold Unm at h
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  have hnr' : ∀ q, EnvReads T pool wp cell tb sc st'.data.dmem q → ¬InRegions (ebl ++ kbl) q :=
    fun q hq ↦ hnr q ((EnvReads.frame hreads q).mp hq)
  refine ⟨h1, h2, σ1, hpost, hdf', hh.trans hhole, hslots, hkl, EnvGrown.frame' hgr hreads, sc', hsc1, hsc2,
    hst', ?_⟩
  rcases hcase with ⟨hcp, hn1, hn2⟩ | ⟨hcp, hw0, hn2⟩
  · -- an execution, copied whole
    rw [h30] at hn1 hn2
    have hmove : ∀ i < 296,
        st'.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) =
          st.data.dmem.get? (base m0 + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := fun i hi ↦ by
      have := (leaf_copy hm (region1 hreg') (region0 hreg') (by omega) (by omega) hcp hi).1
      rw [Nat.zero_add] at this
      rw [this, addr_add]
      rfl
    match o, hR, hslot with
    | .ok none, _, hs => exact absurd hs.1 hn1
    | .error e, _, hs => exact absurd hs.1 hn2
    | .ok (some r), hR, ⟨hks, _, _, tr, hx, htd⟩ =>
      obtain ⟨hrel, hpow⟩ := hRok.ok r hR tr
      subst hks
      refine ⟨_, hrel, ebl, kbl, hvec', hO, hnr', hsl, ?_, XR.execAt_move hx (pre_objs hpre _ (List.mem_cons_self ..)).2.1 hmove hebl, htd, hpow⟩
      rw [fieldOf_move (N := 296) hmove (by decide)]
      exact hn1
  · -- an error, its fields copied under the niche `-1`
    rw [h30] at hn2
    have hres0 : fieldOf st'.data.dmem (reg m0 .rdi) 0 = 2 ^ 64 - 1 := by
      have := field_at hm (region1 hreg') (off := 0) (by decide) hw0
      rw [BitVec.add_zero] at this
      rw [this]
      rfl
    have hcpy : ∀ t < 104, st'.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 (8 + t)) =
        st.data.dmem.get? (base m0 + BitVec.ofNat 64 (off + (8 + t))) := fun t ht ↦ by
      rw [← Nat.add_assoc]
      exact (leaf_copy (rd := 1) (dst := 8) (rs := 0) (src := off + 8) (n := 104) hm (region1 hreg')
        (region0 hreg') (by omega) (by omega) hcp ht).1
    have hf : ∀ j < 13, fieldOf st'.data.dmem (reg m0 .rdi) (j + 1) =
        fieldOf st.data.dmem (base m0 + BitVec.ofNat 64 off) (j + 1) := fun j hj ↦ by
      unfold fieldOf
      exact CpuProve.wordOf_move fun t ht ↦ by
        simp only [addr_add, Nat.add_assoc]
        rw [show 8 * (j + 1) + t = 8 + (8 * j + t) by omega, hcpy _ (by omega)]
    match o, hR, hslot with
    | .ok none, _, hs => exact absurd (hs.1.symm.trans hn2) (by decide)
    | .ok (some r), _, hs => exact absurd hn2 hs.2.2.1
    | .error e, hR, ⟨_, hres⟩ =>
      refine ⟨(.error e, ks), hRok.err e hR ks, ebl, kbl, hvec', hO, hnr', hsl, hres0,
        resultAt_exec (resultAt_congr (fun j hj ↦ hf j hj) hres)⟩

end

/-! ## After the first call: the rerun or the return -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {m0 : MachineData}
  {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}
  {PW : ProverAsm.Model.Execute.Plan → Prop} {NP : RtState → DataMem → Prop}
  {PR : ProgramRepr} {XR : ExecRepr Trace Block} {x : Input}
  {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}

/-- The slot's first word, the cut's ghost `30`. -/
theorem ghost30 {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} {off : Nat} (hA : At2 k m0 frameSize (Out σ0 S m0) NoH c P g st)
    (hreg : c.regions g = frameRs m0) (hk30 : ⟨0, off, 8, .var 30⟩ ∈ c.S.known) :
    (g 30).toNat = fieldOf st.data.dmem (base m0 + BitVec.ofNat 64 off) 0 := by
  have := wordOf_known hA.m hk30 rfl
  rw [base0 (env := c.envAt k g st.data) hreg] at this
  rw [fieldOf_zero]
  exact this.symm

/-- **After the first `execute_once`**: `None` truncates the `Vec` (to `0`) and calls
`execute_once` without segments; an error or an execution returns. -/
theorem after1_step (hp : Placed code k) (hone : ExecuteOnceSpec PR XR rt Sc cell tb sc.off x PW NP)
    (hNPf : NPFramed NP) (hS : Sc + frameSize ≤ S)
    (hpre : ExecuteWithPre PR rt S σ0 T pool wp cell tb sc x PW NP program bl m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out σ0 S m0) NoH after1
      (OnceP XR rt S σ0 m0 program T pool wp cell tb sc NP (R1 T x program) 328) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ Done XR rt S σ0 T pool wp cell tb sc x program m0 st' ∨
      AtAllocFailure st' ∨ ∃ g', At2 k m0 frameSize (Out σ0 S m0) NoH after2
        (OnceP XR rt S σ0 m0 program T pool wp cell tb sc NP (R2 T x program) 32) g' st') st := by
  have hS1 : frameSize ≤ S := by omega
  have hfs : frameSize = 672 := rfl
  have hreg : after1.regions g = frameRs m0 := mk_regions hA
  have hreg' : (after1.envAt k g st.data).regions = frameRs m0 := hreg
  have hb0 := base0 hreg'
  obtain ⟨⟨hS0, -, -⟩, -⟩ := id hpre.1
  have hbt := base_toNat (m0 := m0) (by omega)
  have h30 := ghost30 hA hreg (off := 328) (by decide +kernel)
  have hv30 : (after1.envAt k g st.data).vars 30 = g 30 := rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wAfter1 ⟨rfl, rfl, trivial, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · -- `ja` on `0 > len`: never
    rintro st1 ⟨-, hc, -⟩
    have h0 : ((SBool.cmp .ult .W64 (.lit 0) (.var 22)).not.and
        (SBool.cmp .eq .W64 (.lit 0) (.var 22)).not).eval (after1.envAt k g st.data) = true := hc.1
    rw [ja0_spec] at h0
    cases h0
  · -- `None`: the rerun
    rintro st1 ⟨hm, hc, hpc⟩
    have hc2 : (SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551615)).eval
        (after1.envAt k g st.data) = true := hc.2.1
    rw [eqLit_spec (by decide), hv30, h30] at hc2
    have hn1 : fieldOf st.data.dmem (base m0 + BitVec.ofNat 64 328) 0 = 2 ^ 64 - 1 :=
      of_decide_eq_true hc2
    obtain ⟨hdf, hh, hro, σ1, hrt, hkl, hnp, hgr, sc1, hsc1, hsc2, hst, hea, o, hR, ks, ebl, kbl, hvec,
      hO, hnr, hsl, hslot⟩ := hA.p
    -- the first run is `None`
    have ho : o = .ok none := by
      match o, hslot with
      | .ok none, _ => rfl
      | .ok (some r), hs => exact absurd hn1 hs.2.1
      | .error e, hs => exact absurd (hs.1.symm.trans hn1) (by decide)
    subst ho
    have hptr : ∀ {r : Reg64} {o : Nat}, wAfter1.S1.reg r = some (.ptr 0 o) →
        reg st1.data r = base m0 + BitVec.ofNat 64 o := fun h ↦ by
      show st1.data.regs.get64 _ = _
      rw [hm.regs _ _ h]
      show (after1.envAt k g st.data).base 0 + BitVec.ofInt 64 _ = _
      rw [hb0]
      rfl
    have hvar : ∀ (r : Reg64), wAfter1.S1.reg r = some (.var r.idx) → reg st1.data r = reg m0 r :=
      fun r h ↦ (hm.regs _ _ h).trans (hA.fixed.regs r)
    have hrsp : rspOf st1.data = base m0 := by
      rw [show rspOf st1.data = reg st1.data .rsp from rfl, hptr (o := 0) (by decide +kernel)]
      exact BitVec.add_zero _
    have hrdi : reg st1.data .rdi = base m0 + BitVec.ofNat 64 32 := hptr (by decide +kernel)
    have hr9 : reg st1.data .r9 = reg m0 .r9 := by
      show st1.data.regs.get64 .r9 = _
      rw [hm.regs .r9 (.ptr 2 0) (by decide +kernel)]
      show (after1.envAt k g st.data).base 2 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (region2 hreg')]
      exact BitVec.add_zero _
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk01 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
    have hw1 : writesWithin wAfter1.S1 [(0, 0, frameSize), (2, 16, 24)] = true := by decide +kernel
    have hso1 := hm.sameOutside_within hA.wf hw1
    have hso1' : SameOutside st.data.dmem st1.data.dmem (W0 m0) :=
      hso1.mono fun a h ↦ inLim_w0' hpre hS1 hreg' (by decide) h
    have hrt1 : RtAt rt σ0 m0 σ1 st1.data := rtAt_walk hpre hS1 hrt hso1' hk1
    have hh1 : HoleKept st.data st1.data := hole_walk hpre hS1 hA.kept hso1'
    have hreads := leaf_reads hpre hS1 hea hreg' hm hA.wf hw1 (by decide)
    obtain ⟨hst1, hea1⟩ := ProveState.keep_apart hst hea hsc1 hsc2 hk1 hh1 fun a _ h2 h3 ↦
      leaf_keep hpre hS1 hreg' hm hA.wf hw1 (by decide) h2
        (fun h ↦ h3 ⟨_, List.mem_cons_self .., h⟩) (fun h ↦ h3 ⟨_, mem_rs_v m0, h⟩)
    have hro1 : ∀ p, InRegions proveRo p → st1.data.dmem.get? p = m0.dmem.get? p := fun p hp ↦
      (hreads p (.inl (.inr (.inr (.inr (.inr hp)))))).trans (hro p hp)
    have hfr1 : ∀ a, σ0.own a ∨ Unm m0 a → st1.data.dmem.get? a = st.data.dmem.get? a :=
      fun a ha ↦ leaf_keep_fr hpre hS1 hreg' hm hA.wf hw1 (by decide) ha
    have hnp1 : NP σ1 st1.data.dmem := hNPf σ1 _ _ hnp fun a ho ↦ hfr1 a (hrt.2.2.2 a ho)
    have hkeep : ∀ a, (m0.dmem.get? a).isSome → ¬σ0.own a → ¬scratchRet m0 S a →
        ¬InRange (reg m0 .r9) 24 a → st1.data.dmem.get? a = m0.dmem.get? a := fun a h1 h2 h3 h4 ↦
      (leaf_keep0 hpre hS1 hreg' hm hA.wf hw1 (by decide) h3 h4).trans
        (stable hpre hS1 hA hreg (by decide) h1 h2 h3 h4)
    -- the `Vec`: its capacity and buffer as the first run left them, its length `0`
    have hvk : ∀ i < 16, st1.data.dmem.get? (reg m0 .r9 + BitVec.ofNat 64 i) =
        st.data.dmem.get? (reg m0 .r9 + BitVec.ofNat 64 i) := fun i hi ↦
      leaf_keep_vec hpre hS1 hreg' hm hA.wf hw1 (lo := 16) (by decide) hi (by omega)
    have hvf : ∀ j < 2, fieldOf st1.data.dmem (reg m0 .r9) j = fieldOf st.data.dmem (reg m0 .r9) j :=
      fun j hj ↦ fieldOf_move (N := 16) hvk (by omega)
    have hv2 : fieldOf st1.data.dmem (reg m0 .r9) 2 = 0 := by
      have := field_at hm (region2 hreg') (off := 16) (v := .lit 0) (by decide) (by decide +kernel)
      unfold fieldOf at this ⊢
      rw [BitVec.add_zero] at this
      rw [show 8 * 2 = 16 from rfl, this]
      rfl
    obtain ⟨hle, hcap, -, hkbl⟩ := hvec
    have hflag : WordAt st1.data.dmem (rspOf st1.data + 8#64) 1 (false : Bool).toNat := by
      have hb := hm.mem 0 _ _ (region0 hreg') 8 (by decide)
      rw [show memByte (after1.envAt k g st.data) wAfter1.S1.mem 0 (base m0) 8 =
        some (Sym.byteOf ((Sym.lit 0).eval (after1.envAt k g st.data)) 0) by
          unfold memByte; rw [show findWrite 0 8 wAfter1.S1.mem = some (.lit 0, 0) by decide +kernel]]
        at hb
      rw [hrsp, show (false : Bool).toNat = (Sym.byteOf ((Sym.lit 0).eval
        (after1.envAt k g st.data)) 0).toNat by simp only [Sym.eval, Sym.byteOf]; decide]
      exact wordAt1 hb
    have hkb : ∀ b ∈ vecBlock 200 (fieldOf st1.data.dmem (reg m0 .r9) 0)
        (fieldOf st1.data.dmem (reg m0 .r9) 1), b ∈ σ1.live ∧ b ∉ sc1.blocks T ∧
          ∀ i < b.2, σ0.own (b.1 + BitVec.ofNat 64 i) ∨ Unm m0 (b.1 + BitVec.ofNat 64 i) := by
      intro b hb
      rw [hvf 0 (by decide), hvf 1 (by decide), ← hkbl] at hb
      exact ⟨(hO.2 b (List.mem_append_right _ hb)).2.1, hsl b (List.mem_append_right _ hb),
        fun i hi ↦ owned_fr hO (List.mem_append_right _ hb) hi⟩
    have hPre : ExecuteOncePre PR rt Sc σ1 T pool wp cell tb sc1 x PW NP program bl false st1.data :=
      once_pre hpre hS hrsp hk01 (hm.df.trans hdf) hsc1 hsc2 hrt1 hkl (.inl hst1) hea1 hro1 hnp1 hkeep
        (hvar .rsi (by decide +kernel)) (hvar .rdx (by decide +kernel)) (hvar .rcx (by decide +kernel))
        (hvar .r8 (by decide +kernel)) hr9 hrdi (by decide) (by decide) hv2
        (by rw [hvf 0 (by decide)]; exact hcap) hkb hflag
    have hO0 : Owned σ0 m0 σ1 (vecBlock 200 (fieldOf st1.data.dmem (reg m0 .r9) 0)
        (fieldOf st1.data.dmem (reg m0 .r9) 1)) := by
      rw [hvf 0 (by decide), hvf 1 (by decide), ← hkbl]
      exact CpuProve.owned_sub hO (List.sublist_append_right _ _)
    refine Eventually.mono (At2.callS (Stp := AtAllocFailure) (H' := NoH) hA hm hpc
      (Pc := ExecuteOncePre PR rt Sc σ1 T pool wp cell tb sc1 x PW NP program bl false)
      (Qc := ExecuteOncePostM XR rt Sc σ1 T pool wp cell tb sc1 x NP program false)
      (hone σ1 T pool wp sc1 program bl false hsc2) hPre rfl
      (σ := []) (res := []) (resM := resOf 0 32 30 37) (p := 3)
      (lim := [(0, 0, frameSize), (2, 16, 24)]) (clim := [(0, 32, 328), (2, 0, 24)]) (cp := [])
      (Rc := fun a ↦ σ1.own a ∨ scratch st1.data Sc a ∨ (st1.data.dmem.get? a).isNone)
      (B := after2) (P' := OnceP XR rt S σ0 m0 program T pool wp cell tb sc NP (R2 T x program) 32)
      (by decide +kernel) ?_) fun st2 h ↦ h.elim (fun h ↦ .inr (.inr ⟨_, h⟩)) fun h ↦ .inr (.inl h)
    intro st2 hq
    have hq' := hq
    obtain ⟨σ', ⟨hpost, -⟩, -⟩ := hq'
    rw [hrdi, hr9] at hpost
    have hRc : ∀ a, σ1.own a ∨ scratch st1.data Sc a ∨ (st1.data.dmem.get? a).isNone →
        Out σ0 S m0 a ∨ Unm m0 a := fun a h ↦ by
      rcases h with h | h | h
      · exact (hrt1.2.2.2 a h).imp_left .inl
      · exact .inl (scratch_out hpre.1 hS hrsp h)
      · exact .inr (unm_of_kept hk01 h)
    refine ⟨⟨hpost.2.2.2.1.mono fun a h ↦ ?_, hRc, fun r b n hr i hi h ↦ ?_, hpost.1.2,
        hpost.1.1⟩,
      (fun c hc ↦ by cases hc), fresh2_none (by decide : after2.rs.length ≤ 3),
      (fun q hq ↦ by cases hq), (fun q hq ↦ by cases hq),
      fun a h ↦ .inl (covered_all (ex := exOf [] (resOf 0 32 30 37))
        (gC_gok _ _ _ _ _) (by decide +kernel) (h.elim id False.elim)), ?_⟩
    · -- the callee's footprint
      rcases h with h | h | h | h
      · exact .inr (.inl (.inl h))
      · exact .inr (.inl (.inr (.inl h)))
      · rcases h with h | h
        · exact .inl (inLim_frame hpre hS1 hreg' (o := 32) (n := 296) (by decide) h (by decide)
            (by decide))
        · exact .inl (inLim_vec hpre hreg' (by decide) h)
      · exact .inr (.inl (.inr (.inr h)))
    · have he := (regions_ent hpre hS1 hreg' hr).2 i hi
      rcases hRc _ h with h | h
      · exact he.2 h
      · have := he.1
        unfold Unm at h
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
    · -- `OnceP` at the second slot
      exact OnceP.mono_R (fun _ h ↦ h) (once_post hpre hS hrsp hk01 hsc1 hsc2 hrt1 hkl
        (EnvGrown.frame' hgr hreads) hea1 hro1 (hh.trans hh1) hO0 hr9 hrdi (by decide) hR hq)
  · -- an error
    rintro st' ⟨hm, hc, hpc⟩
    have hc1 : (SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551614)).eval
        (after1.envAt k g st.data) = true := hc.1
    rw [eqLit_spec (by decide), hv30] at hc1
    exact .done _ (.inl (exit_step hpre hS1 relOk_R1 (by decide) hA hreg (by decide +kernel) hm hpc
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (.inr ⟨by decide +kernel, by decide +kernel, of_decide_eq_true hc1⟩)))
  · -- an execution
    rintro st' ⟨hm, hc, hpc⟩
    have hc1 : (SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551614)).eval
        (after1.envAt k g st.data) = false := hc.1
    have hc2 : (SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551615)).eval
        (after1.envAt k g st.data) = false := hc.2.1
    rw [eqLit_spec (by decide), hv30] at hc1 hc2
    exact .done _ (.inl (exit_step hpre hS1 relOk_R1 (by decide) hA hreg (by decide +kernel) hm hpc
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (.inl ⟨by decide +kernel, of_decide_eq_false hc2, of_decide_eq_false hc1⟩)))

/-- **After the second `execute_once`**: an error or an execution returns; `None` is dead, the
serial run is never `None`, so `expect`'s panic is never reached. -/
theorem after2_step (hp : Placed code k) (hS : frameSize ≤ S)
    (hpre : ExecuteWithPre PR rt S σ0 T pool wp cell tb sc x PW NP program bl m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out σ0 S m0) NoH after2
      (OnceP XR rt S σ0 m0 program T pool wp cell tb sc NP (R2 T x program) 32) g st) :
    Eventually (step1 Host.exe) (Done XR rt S σ0 T pool wp cell tb sc x program m0) st := by
  have hreg : after2.regions g = frameRs m0 := mk_regions hA
  have h30 := ghost30 hA hreg (off := 32) (by decide +kernel)
  have hv30 : (after2.envAt k g st.data).vars 30 = g 30 := rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wAfter2 ⟨rfl, trivial, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, ?_, trivial⟩
  · -- `None`: dead
    rintro st1 ⟨-, hc, -⟩
    have hc1 : (SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551615)).eval
        (after2.envAt k g st.data) = true := hc.1
    rw [eqLit_spec (by decide), hv30, h30] at hc1
    have hn1 : fieldOf st.data.dmem (base m0 + BitVec.ofNat 64 32) 0 = 2 ^ 64 - 1 :=
      of_decide_eq_true hc1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, o, hR, ks, ebl, -, -, -, -, -, hslot⟩ := hA.p
    exfalso
    match o, hR, hslot with
    | .ok none, hR, _ => exact onceRel_serial_none hR.1
    | .ok (some r), _, hs => exact hs.2.1 hn1
    | .error e, _, hs => exact absurd (hs.1.symm.trans hn1) (by decide)
  · -- an execution
    rintro st' ⟨hm, hc, hpc⟩
    have hc1 : (SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551615)).eval
        (after2.envAt k g st.data) = false := hc.1
    have hc2 : (SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551614)).eval
        (after2.envAt k g st.data) = false := by
      have h : (!(SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551614)).eval
        (after2.envAt k g st.data)) = true := hc.2.1
      simpa using h
    rw [eqLit_spec (by decide), hv30] at hc1 hc2
    exact .done _ (exit_step hpre hS relOk_R2 (by decide) hA hreg (by decide +kernel) hm hpc
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (.inl ⟨by decide +kernel, of_decide_eq_false hc1, of_decide_eq_false hc2⟩))
  · -- an error
    rintro st' ⟨hm, hc, hpc⟩
    have hc1 : (SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551614)).eval
        (after2.envAt k g st.data) = true := by
      have h : (!(SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551614)).eval
        (after2.envAt k g st.data)) = false := hc.1
      simpa using h
    rw [eqLit_spec (by decide), hv30] at hc1
    exact .done _ (exit_step hpre hS relOk_R2 (by decide) hA hreg (by decide +kernel) hm hpc
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (.inr ⟨by decide +kernel, by decide +kernel, of_decide_eq_true hc1⟩))

end

/-- **`execute_with` meets `ExecuteWithSpec`**, from `execute_once`'s contract with the callees'
stack `Sc`, `Sc + 672 ≤ S` (the frame: the six pushes, the 616 bytes, the callees' return
address), the process's environment `NP` the runtime's memory (`NPFramed`). -/
theorem execute_with_spec [Host] {Trace Block : Type} {k : Nat} (hp : Placed code k)
    {PR : ProgramRepr} {XR : ExecRepr Trace Block} {rt : Runtime} {S Sc : Nat}
    {cell tb : BitVec 64} {off : Nat} {x : Input} {PW : ProverAsm.Model.Execute.Plan → Prop}
    {NP : RtState → DataMem → Prop} (hone : ExecuteOnceSpec PR XR rt Sc cell tb off x PW NP)
    (hNPf : NPFramed NP) (hS : Sc + 672 ≤ S) : ExecuteWithSpec PR XR rt S cell tb off x PW NP := by
  intro σ0 T pool wp sc program bl hoff m0 hpre
  subst hoff
  have hS' : Sc + frameSize ≤ S := hS
  have hS1 : frameSize ≤ S := by omega
  rw [show Kraken.label! executeWithLabel = Host.addrOf k from hp.label (j := 0) rfl]
  refine Eventually.bind (entry_step (XR := XR) hp hone hNPf hS' hpre) fun st h ↦ ?_
  rcases h with h | ⟨g, h⟩
  · exact .done _ (.inr h)
  refine Eventually.bind (after1_step hp hone hNPf hS' hpre h) fun st h ↦ ?_
  rcases h with h | h | ⟨g, h⟩
  · exact .done _ (.inl h)
  · exact .done _ (.inr h)
  exact Eventually.mono (after2_step hp hS1 hpre h) fun _ h ↦ .inl h

#guard_axioms execute_with_spec

end

end ProverX64V3Clmul.Shim.ExecuteWith
