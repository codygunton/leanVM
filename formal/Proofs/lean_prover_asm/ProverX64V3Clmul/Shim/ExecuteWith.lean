module

public import ProverX64V3Clmul.Shim.ExecuteWithKit
public meta import ProverX64V3Clmul.Shim.ExecuteWithCuts
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy
import all Init.Data.Nat.Power2.Basic
import Elf.X64.Sym.Cfg.RtPost

/-!
# `execute_with` from `execute_once`'s contract

**`execute_with_spec`**: `execute::execute_with` meets `Form.ExecuteWithSpec` (`Contract/Prove/Form.lean`, for this
line's pool, `Form.poolVocab`), from `execute_once`'s contract (`ExecuteOnceSpec`) with the callees' stack `Sc`,
`Sc + 672 ≤ S`. The state between the calls is `Now` (`Shim/ExecuteWithKit.lean`).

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
open ProverX64V3Clmul.Shim.CpuProve (stack_ok word_toNat wordOf_at wordOf_known copyOk leaf_copy fieldOf_move
  fieldOf_zero resultAt_exec)
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt TableMem TableStep tableNew)
open ProverX64V3Clmul.Execute.ExecOnce (RegionIn)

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

/-! ## The run's facts -/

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

/-- **The run's facts after an `execute_once`**, its result at the frame's region offset `off`: the state (`Now`), the
result's blocks and the lanes' handed out; `TOPOLOGY` initialized with the pool's threads, the entry's if it was; a
result `o` the model allows on them (`R`), the `Vec` its lanes `ks`, the slot as `SlotP`. -/
def OnceP [Kraken.Labels] (XR : ExecRepr Trace Block) (rt : Runtime) (E : PoolEnv) (dt : Option GPowHdr)
    (σ0 : RtState) (m0 : MachineData) (program : ProverAsm.Model.Shim.Program)
    (R : Nat → Except ProverAsm.Model.Execute.ExecError (Option ProverAsm.Model.Execute.Execution) → Prop)
    (off : Nat) (_g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ σ1 E1 dt1 o ks ebl kbl, Now rt E dt σ0 m0 σ1 E1 dt1 (ebl ++ kbl) d ∧ TopologyAt E1.threads d.dmem ∧
    (∀ T, TopologyAt T m0.dmem → E1.threads = T) ∧ R E1.threads o ∧ XR.vecAt d.dmem (reg m0 .r9) ks kbl ∧
    SlotP XR program d.dmem (base m0 + BitVec.ofNat 64 off) ks ebl o

/-- The function's return, its contract's. -/
def Done [Kraken.Labels] (I : PoolEnv → Nat → MachineData → Prop) (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat)
    (σ0 : RtState) (E : PoolEnv) (dt : Option GPowHdr) (x : Input) (program : ProverAsm.Model.Shim.Program)
    (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
    Form.ExecuteWithPost (Form.poolVocab I) XR rt S σ0 E dt x program m0 st.data

/-! ## The walks' writes -/

section
variable [Host] {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {E : PoolEnv} {dt : Option GPowHdr} {m0 : MachineData}
  {PW : ProverAsm.Model.Execute.Plan → Prop} {PR : ProgramRepr} {XR : ExecRepr Trace Block} {x : Input}
  {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {I : PoolEnv → Nat → MachineData → Prop}
  {k : Nat}

/-- **The entry.** -/
theorem entry_at (H : In PR rt S σ0 E dt x PW program bl m0)
    (hS : frameSize ≤ S) :
    At2 k m0 frameSize (Out E dt σ0 S m0) NoH entry (fun _ d ↦ d.df = false) (g0 m0)
      ⟨m0, Host.addrOf k⟩ := by
  have hv : (entry.envAt k (g0 m0) m0).base 2 = reg m0 .r9 :=
    Env.base_eq (region2 (entry_regions m0))
  obtain ⟨hmv, -, -⟩ := H.objsOk (reg m0 .r9, 24) (mem_objs_v m0)
  have hv2 : fieldOf m0.dmem (reg m0 .r9) 2 = 0 := H.len0
  refine At2.entry2 (rest := [(5, 296), (9, 24)]) (labs := []) (lw := [⟨2, 16, 8, .lit 0⟩])
    (ret := 19) (ro := []) (entry_wf H hS) (fun w hw i hi ↦ ?_)
    (fun _ _ _ hr i hi ↦ (regions_ent H hS (entry_regions m0) hr).2 i hi |>.2) H.df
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
theorem inLim_frame (H : In PR rt S σ0 E dt x PW program bl m0)
    (hS : frameSize ≤ S) {env : Env} (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)}
    {o n : Nat} (hq : (0, o, o + n) ∈ L) {a : BitVec 64}
    (h : InRange (base m0 + BitVec.ofNat 64 o) n a) (hn : 0 < n) (hon : o + n ≤ frameSize + 8) :
    InLim env L a := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id H.rt
  have hfs : frameSize = 672 := rfl
  have hb := base_toNat (m0 := m0) (by omega)
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
    toNat_add_ofNat _ _ (by omega)] at h
  exact ⟨_, hq, base m0, frameSize + 8, region0 he, show (base m0).toNat + o ≤ a.toNat by omega,
    show a.toNat < (base m0).toNat + (o + n) by omega⟩

/-- The `Vec`'s bytes are a range of region `2`. -/
theorem inLim_vec (H : In PR rt S σ0 E dt x PW program bl m0)
    {env : Env} (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)}
    (hq : (2, 0, 24) ∈ L) {a : BitVec 64} (h : InRange (reg m0 .r9) 24 a) : InLim env L a := by
  obtain ⟨-, hnw, -⟩ := H.objsOk (reg m0 .r9, 24) (mem_objs_v m0)
  replace hnw : NoWrap (reg m0 .r9) 24 := hnw
  rw [inRange_iff hnw] at h
  exact ⟨_, hq, reg m0 .r9, 24, region2 he, by simp only; omega, by simp only; omega⟩

/-- The result's bytes are a range of region `1`. -/
theorem inLim_res (H : In PR rt S σ0 E dt x PW program bl m0)
    {env : Env} (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)}
    (hq : (1, 0, 296) ∈ L) {a : BitVec 64} (h : InRange (reg m0 .rdi) 296 a) : InLim env L a := by
  obtain ⟨-, hnw, -⟩ := H.objsOk _ (List.mem_cons_self ..)
  replace hnw : NoWrap (reg m0 .rdi) 296 := hnw
  rw [inRange_iff hnw] at h
  exact ⟨_, hq, reg m0 .rdi, 296, region1 he, by simp only; omega, by simp only; omega⟩

/-- A byte a walk wrote is the function's writable memory. -/
theorem inLim_w0' (H : In PR rt S σ0 E dt x PW program bl m0)
    (hS : frameSize ≤ S) {env : Env} (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)}
    (hL : L.all okq = true) {a : BitVec 64} (h : InLim env L a) : W0 m0 a :=
  inLim_w0 he hL h ((frame_facts H hS).1 _ (List.mem_cons_self ..)).1
    ((frame_facts H hS).1 (reg m0 .rdi, 296) (mem_frameRs_res m0)).1
    ((frame_facts H hS).1 (reg m0 .r9, 24) (mem_frameRs_v m0)).1

/-- A frame range of a walk's is on the call stack. -/
theorem inLim_stack (H : In PR rt S σ0 E dt x PW program bl m0)
    (hS : frameSize ≤ S) {env : Env} (he : env.regions = frameRs m0) {a : BitVec 64}
    (h : InLim env [(0, 0, frameSize)] a) : scratchRet m0 S a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [List.mem_singleton] at hq
  subst hq
  rw [region0 he, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id H.rt
  have hfs : frameSize = 672 := rfl
  have hbt := base_toNat (m0 := m0) (by omega)
  simp only at h1 h2
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := base m0) (a := a) (n := frameSize + 8) (by omega)
    (by omega)
  exact scratchRet_frame H.rt hS hi

/-- **A byte neither the function nor its callees write, at a cut**: the entry's. -/
theorem stable (H : In PR rt S σ0 E dt x PW program bl m0)
    (hS : frameSize ≤ S) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 frameSize (Out E dt σ0 S m0) NoH c P g st)
    (hreg : c.regions g = frameRs m0)
    (hd : c.dirty.all (fun q ↦ (q.1 == 0 && decide (q.2.2 ≤ frameSize)) ||
      (q.1 == 2 && decide (q.2.2 ≤ 24))) = true)
    {a : BitVec 64} (ha : Fix E dt σ0 S m0 a) :
    st.data.dmem.get? a = m0.dmem.get? a := by
  obtain ⟨hmap, hown, hoff, hv, hwr, hta⟩ := ha
  have hfs : frameSize = 672 := rfl
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id H.rt
  have hbt := base_toNat (m0 := m0) (by omega)
  obtain ⟨-, hnwv, -⟩ := H.objsOk (reg m0 .r9, 24) (mem_objs_v m0)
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
      exact hoff (scratchRet_frame H.rt hS hi)
    · obtain ⟨rfl, rfl⟩ := hb
      simp only at h1 h2
      exact hv ((inRange_iff hnwv).mpr ⟨by omega, by omega⟩)
  · exact h
  · rcases h with h | h | h | h
    · exact hown h
    · exact hoff (scratchRet_of_out hS h)
    · exact hwr h
    · exact hta h
  · unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at hmap
    cases hmap

/-- **A byte the runtime may take**, kept by a leaf's writes to the function's writable bytes. -/
theorem leaf_keep_src (H : In PR rt S σ0 E dt x PW program bl m0)
    (hS : frameSize ≤ S) {env : Env} (he : env.regions = frameRs m0) {S' : SState}
    {d : MachineData} (hm : Match env S' d) (hwf : env.WFRo) {L : List (Nat × Nat × Nat)}
    (hw : writesWithin S' L = true) (hL : L.all okq = true) {a : BitVec 64}
    (ha : Src E σ0 m0 a) : d.dmem.get? a = env.mem0.get? a :=
  hm.sameOutside_within hwf hw a fun h ↦ (H.mine (w0_facts H hS (inLim_w0' H hS he hL h)).1).2.1 ha

/-- `TOPOLOGY` across the function's own writes. -/
theorem Now.topo {σ1 : RtState} {E1 : PoolEnv} {dt1 : Option GPowHdr} {hd : List HeapBlock} {d d' : MachineData}
    (N : Now rt E dt σ0 m0 σ1 E1 dt1 hd d) (H : In PR rt S σ0 E dt x PW program bl m0) (hS : frameSize ≤ S)
    (hso : SameOutside d.dmem d'.dmem (W0 m0)) {T : Nat} (h : TopologyAt T d.dmem) : TopologyAt T d'.dmem :=
  ProverX64V3Clmul.Runtime.TopologyAt.of_agree h fun _ hi ↦ hso _ fun hw ↦
    (N.mine H (w0_facts H hS hw).1).2.1 (.inl (.inr (.inl
      (ProverAsm.Runtime.inRange_add (Nat.lt_of_lt_of_le hi (by decide))))))

end

/-! ## Words and comparisons -/

section
variable [Host] {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {E : PoolEnv} {dt : Option GPowHdr} {m0 : MachineData}
  {PW : ProverAsm.Model.Execute.Plan → Prop} {PR : ProgramRepr} {XR : ExecRepr Trace Block} {x : Input}
  {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {I : PoolEnv → Nat → MachineData → Prop}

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

section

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

end

/-! ## A call of `execute_once` -/

section
variable [Host] {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {E : PoolEnv} {dt : Option GPowHdr} {m0 : MachineData}
  {PW : ProverAsm.Model.Execute.Plan → Prop} {PR : ProgramRepr} {XR : ExecRepr Trace Block} {x : Input}
  {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {I : PoolEnv → Nat → MachineData → Prop}
  {σ1 : RtState} {E1 : PoolEnv} {dt1 : Option GPowHdr} {kbl0 : List HeapBlock} {d d2 : MachineData}

/-- A callee's scratch stack is the function's outer memory. -/
theorem scratch_out (hrt : RtPre rt S σ0 m0) (hS : Sc + frameSize ≤ S) {d : MachineData}
    (hd : rspOf d = base m0) {a : BitVec 64} (ha : scratch d Sc a) : Out E dt σ0 S m0 a := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hrt
  have hb := base_toNat (m0 := m0) (by omega)
  unfold scratch at ha
  rw [hd, inRange_iff (by rw [rsp_sub (by omega), hb]; omega), rsp_sub (by omega), hb] at ha
  refine .inr (.inl ?_)
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- **A callee's runtime precondition**: entered at the frame's base. -/
theorem rtpre_callee (H : In PR rt S σ0 E dt x PW program bl m0) (hS : Sc + frameSize ≤ S)
    (N : Now rt E dt σ0 m0 σ1 E1 dt1 kbl0 d) (hd : rspOf d = base m0) (hk : Kept m0.dmem d.dmem) :
    RtPre rt Sc σ1 d := by
  obtain ⟨⟨hS0, hS1, hmap⟩, -, -, -, -, hoff⟩ := id H.rt
  have hb := base_toNat (m0 := m0) (by omega)
  have hlo := rsp_sub (x := rspOf m0) hS0
  refine ⟨⟨by rw [hd, hb]; omega, by rw [hd, hb]; omega, fun i hi ↦ ?_⟩, N.rt.1, N.rt.2.1,
    fun a ha ↦ (N.mine H (.inl (scratchRet_callee H.rt hS hd ha))).1, N.rt.2.2.1,
    fun l hl i hi h ↦ hoff l hl i hi (scratchRet_callee H.rt hS hd h)⟩
  have := hk _ (hmap (S - frameSize - Sc + i) (by omega))
  have he : base m0 - BitVec.ofNat 64 Sc + BitVec.ofNat 64 i =
      rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - frameSize - Sc + i) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [rsp_sub (by omega), hb]; omega), rsp_sub (by omega), hb,
      toNat_add_ofNat _ _ (by omega), hlo]
    omega
  rw [hd, he]
  exact this

/-- **A frame object of a callee**: `n` bytes from the frame's offset `o ≥ 8`. -/
theorem frame_obj (H : In PR rt S σ0 E dt x PW program bl m0) (hS : Sc + frameSize ≤ S)
    (N : Now rt E dt σ0 m0 σ1 E1 dt1 kbl0 d) (hd : rspOf d = base m0) (hk : Kept m0.dmem d.dmem) {o n : Nat}
    (ho : 8 ≤ o) (hn : 0 < n) (hon : o + n ≤ frameSize + 8) :
    Mapped d.dmem (base m0 + BitVec.ofNat 64 o) n ∧ NoWrap (base m0 + BitVec.ofNat 64 o) n ∧
      ∀ i < n, ¬σ1.own (base m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
        ¬scratchRet d Sc (base m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id H.rt
  have hfs : frameSize = 672 := rfl
  have hb := base_toNat (m0 := m0) (by omega)
  have hs : ∀ i < n, scratchRet m0 S (base m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun i hi ↦ by rw [addr_add]; exact scratchRet_frame H.rt (by omega) (by omega)
  refine ⟨fun i hi ↦ hk _ (H.mine (.inl (hs i hi))).1,
    by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega,
    fun i hi ↦ ⟨(N.mine H (.inl (hs i hi))).1, fun h ↦ ?_⟩⟩
  unfold scratchRet at h
  rw [hd, addr_add, inRange_iff (by rw [rsp_sub (by omega), hb]; omega), rsp_sub (by omega), hb,
    toNat_add_ofNat _ _ (by omega), hb] at h
  omega

/-- **A caller's object of a callee.** -/
theorem caller_obj (H : In PR rt S σ0 E dt x PW program bl m0) (hS : Sc + frameSize ≤ S)
    (N : Now rt E dt σ0 m0 σ1 E1 dt1 kbl0 d) (hd : rspOf d = base m0) (hk : Kept m0.dmem d.dmem)
    {q : BitVec 64 × Nat} (hq : q ∈ objs m0) :
    Mapped d.dmem q.1 q.2 ∧ NoWrap q.1 q.2 ∧ ∀ i < q.2, ¬σ1.own (q.1 + BitVec.ofNat 64 i) ∧
      ¬scratchRet d Sc (q.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hmap, hnw, ho⟩ := H.objsOk q hq
  exact ⟨fun i hi ↦ hk _ (hmap i hi), hnw, fun i hi ↦ ⟨(N.mine H (.inr ⟨q, hq, inRange_of hnw hi⟩)).1,
    fun h ↦ (ho i hi).2 (scratchRet_callee H.rt hS hd h)⟩⟩

/-- A byte of a block's range, by its offset. -/
theorem off_eq {b p : BitVec 64} : b + BitVec.ofNat 64 (p - b).toNat = p := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

/-- **`execute_once`'s precondition at a call of the function's**, entered at the frame's base with the slot at the
frame's offset `o`, in the state `N`: the `Vec` empty, its buffer `kbl0` handed out since the entry. -/
theorem once_pre (H : In PR rt S σ0 E dt x PW program bl m0) (hS : Sc + frameSize ≤ S)
    (N : Now rt E dt σ0 m0 σ1 E1 dt1 kbl0 d) (hrsp : rspOf d = base m0) (hk : Kept m0.dmem d.dmem)
    (hfix : ∀ a, Fix E dt σ0 S m0 a → d.dmem.get? a = m0.dmem.get? a)
    (hrsi : reg d .rsi = reg m0 .rsi) (hrdx : reg d .rdx = reg m0 .rdx)
    (hrcx : reg d .rcx = reg m0 .rcx) (hr8 : reg d .r8 = reg m0 .r8) (hr9 : reg d .r9 = reg m0 .r9)
    {o : Nat} (hrdi : reg d .rdi = base m0 + BitVec.ofNat 64 o) (ho : 16 ≤ o) (hon : o + 296 ≤ frameSize + 8)
    (hv2 : fieldOf d.dmem (reg m0 .r9) 2 = 0) (hcap : 200 * fieldOf d.dmem (reg m0 .r9) 0 < 2 ^ 63)
    (hkb : kbl0 = vecBlock 200 (fieldOf d.dmem (reg m0 .r9) 0) (fieldOf d.dmem (reg m0 .r9) 1))
    {seg : Bool} (hflag : WordAt d.dmem (rspOf d + 8#64) 1 seg.toNat) :
    ExecuteOncePre PR rt Sc σ1 E1 dt1 x PW program bl seg d := by
  have hS1 : frameSize ≤ S := by omega
  obtain ⟨⟨hS0, hS0', -⟩, -⟩ := id H.rt
  have hfs : frameSize = 672 := rfl
  have hbt := base_toNat (m0 := m0) (by omega)
  have hla := H.rt.2.2.1
  obtain ⟨wbl, hwit, hwlive, hwobj, hwoff⟩ := H.wit
  have hcall : ∀ p, scratchRet d Sc p → scratchRet m0 S p := fun p hp ↦ scratchRet_callee H.rt hS hrsp hp
  have hwk : ∀ b ∈ wbl, ∀ i < b.2,
      d.dmem.get? (b.1 + BitVec.ofNat 64 i) = m0.dmem.get? (b.1 + BitVec.ofNat 64 i) := fun b hb i hi ↦ by
    obtain ⟨hm, hnw, -⟩ := hla.2.2 b (hwlive b hb)
    obtain ⟨h1, h2, h3⟩ := hwoff b hb i hi
    exact hfix _ ⟨hm i hi, hla.1 b (hwlive b hb) i hi, h1,
      fun hv ↦ hwobj _ ⟨b, hb, inRange_of hnw hi⟩ ⟨_, mem_rs_v m0, hv⟩, h2, h3⟩
  have h16 : (rspOf d).toNat % 16 = 8 := by
    have h8 := H.frame.1
    rw [hrsp, hbt]
    omega
  -- what the callee writes: its slot and the flag in the frame, the `Vec`
  have hw3 : ∀ p, InRegions [(reg d .rdi, 296), (reg d .r9, 24), (rspOf d + 8#64, 1)] p →
      scratchRet m0 S p ∨ InRegions (objs m0) p := fun p ⟨r, hr, hp⟩ ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [hrdi] at hp
      exact .inl (scratchRet_of_frame H.rt hS1 hon hp)
    · rw [hr9] at hp
      exact .inr ⟨_, mem_objs_v m0, hp⟩
    · rw [hrsp] at hp
      exact .inl (scratchRet_of_frame H.rt hS1 (o := 8) (n := 1) (by decide) hp)
  have hkl : ∀ b ∈ kbl0, ∀ i < b.2, ¬scratchRet d Sc (b.1 + BitVec.ofNat 64 i) := fun b hb i hi h ↦
    (H.mine (.inl (hcall _ h))).2.1 ((N.out.2 b hb).2.2 i hi)
  -- a range of the frame and a caller's object
  have hsp : ∀ {o n : Nat}, 0 < n → o + n ≤ frameSize + 8 → ∀ q ∈ objs m0, 0 < q.2 →
      Apart (base m0 + BitVec.ofNat 64 o) n q.1 q.2 := fun {o n} hn hon q hq h0 ↦ by
    have h := apart_frame H.rt hS1 h0 fun i hi ↦ ((H.objsOk q hq).2.2 i hi).2
    unfold Apart at h ⊢
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  refine ⟨rtpre_callee H hS N hrsp hk, N.df,
    ProveFrame.callee (n := frameSize) H.frame hS0 hS hrsp h16 fun p hp ↦ hfix p (H.fix_ro hp), N.state,
    ⟨fun p hp ↦ ⟨(N.bytes p hp).1, fun h ↦ (N.mine H (.inl (hcall p h))).2.1 hp,
      fun h ↦ (N.mine H (hw3 p h)).2.1 hp⟩, fun p hp ↦ ?_⟩, ?_, fun b hb ↦ N.keeps b (H.blLive b hb) fun hl ↦ ?_,
    fun b hb i hi h ↦ (H.blOff b hb i hi).1 (hcall _ h), ?_,
    ⟨wbl, fun d' hd' ↦ ?_, fun b hb i hi h ↦ (hwoff b hb i hi).1 (hcall _ h)⟩,
    by rw [hrcx]; exact H.len, fun j hj ↦ ?_, by rw [hr9]; exact hv2, by rw [hr9]; exact hcap,
    fun b hb ↦ ?_, hflag, H.plan, fun q hq ↦ ?_, ?_, fun b hb ↦ ?_, ⟨fun r hr ↦ ?_, ?_⟩, N.table, fun p hp ↦ ?_,
    fun p hp hb ↦ ?_⟩
  · -- what a dispatch writes, off the GOT slots
    rcases N.writes p hp with h | h | h | ⟨b, hb, h⟩
    · exact H.off.2 p h
    · exact PoolEnv.gotApart_fresh H.rt.2.2.2.2.1 (.inl h)
    · exact PoolEnv.gotApart_fresh H.rt.2.2.2.2.1 (.inr h)
    · exact H.off.2 p (line_writes hb h)
  · rw [hrsi]
    exact ProgramRepr.programAt_copy H.prog
      (fun i hi ↦ hfix _ (H.fix_obj (q := (reg m0 .rsi, 216)) (List.mem_cons_self ..) hi))
      fun b hb i hi ↦ hfix _ (H.fix_blk hb hi)
  · have h0 : 0 < b.2 := (hla.2.2 b (H.blLive b hb)).2.2.2.2.1
    exact (H.fix_blk hb h0).2.2.2.2.1 (line_writes hl (ProverAsm.Runtime.inRange_add h0))
  · rw [hrdx]
    exact hwit _ hwk
  · rw [hrdx]
    exact hwit d' fun b hb i hi ↦ (hd' b hb i hi).trans (hwk b hb i hi)
  · rw [hr8, ← H.pub j hj]
    unfold fieldOf
    exact wordOf_congr fun t ht ↦ by
      rw [addr_add]
      exact hfix _ (H.fix_obj (q := (reg m0 .r8, 48)) (List.mem_cons_of_mem _ (List.mem_singleton_self _))
        (by simp only; omega))
  · rw [hr9, ← hkb] at hb
    exact ⟨(N.out.2 b hb).2.1, N.lines b hb, hkl b hb⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [hrdi]
      exact frame_obj H hS N hrsp hk (o := o) (n := 296) (by omega) (by decide) hon
    · rw [hrsi]
      exact caller_obj H hS N hrsp hk (mem_objs_si m0)
    · rw [hr8]
      exact caller_obj H hS N hrsp hk (mem_objs_r8 m0)
    · rw [hr9]
      exact caller_obj H hS N hrsp hk (mem_objs_v m0)
    · rw [hrsp]
      exact frame_obj H hS N hrsp hk (o := 8) (n := 1) (by decide) (by decide) (by decide)
  · -- the read-only data, kept to the call
    have hstk : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := rsp_sub hS0
    have hin : ∀ {o n : Nat}, 8 ≤ o → 0 < n → o + n ≤ frameSize + 8 → RegionIn (base m0 + BitVec.ofNat 64 o, n)
        (TranscriptTier.stackRegion m0 S) := fun ho hn hon ↦ by
      unfold RegionIn TranscriptTier.stackRegion
      simp only
      rw [hstk, toNat_add_ofNat _ _ (by omega), hbt]
      omega
    refine H.statics.frame hk (fun p hp ↦ hfix p (H.fix_st hp))
      (fun p hp ↦ .inr fun hr ↦ (H.fix_st hr).not_src (N.rt.2.2.2 p hp))
      (fun b hb ↦ (N.live b hb).imp_right fun hs r hr ↦ ?_) ?_ fun q hq ↦ ?_
    · obtain ⟨-, hnw, -, -, h0, -⟩ := N.rt.2.1.2.2 b hb
      obtain ⟨hr0, hrn⟩ := static_pos H hr
      refine apart_of_regionsApart hr0 h0 hrn hnw fun p h1 h2 ↦ (H.fix_st ⟨r, hr, h1⟩).not_src ?_
      have := hs _ h2
      rwa [off_eq] at this
    · unfold RegionIn TranscriptTier.stackRegion
      simp only
      rw [hstk, hrsp, rsp_sub (by omega), hbt]
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · rw [hrdi]
        exact .inl (hin (by omega) (by decide) hon)
      · rw [hrsi]
        exact .inr (.inl (mem_objs_si m0))
      · rw [hr8]
        exact .inr (.inl (mem_objs_r8 m0))
      · rw [hr9]
        exact .inr (.inl (mem_objs_v m0))
      · rw [hrsp]
        exact .inl (hin (o := 8) (n := 1) (by decide) (by decide) (by decide))
  · -- the live blocks off the callee's stack and the flag
    have hsc : (rspOf d - BitVec.ofNat 64 Sc).toNat = (rspOf m0).toNat - frameSize - Sc := by
      rw [hrsp, rsp_sub (by omega), hbt]
    rcases N.live b hb with h | h
    · have := H.stack b h
      unfold Apart at this ⊢
      rw [rsp_sub hS0] at this
      rw [hsc]
      omega
    · obtain ⟨-, hnw, -, -, h0, -⟩ := N.rt.2.1.2.2 b hb
      refine apart_of_regionsApart h0 (by omega) hnw (by unfold NoWrap; rw [hsc]; omega) fun p h1 h2 ↦ ?_
      have hs := h _ h1
      rw [off_eq] at hs
      refine (H.mine (.inl ?_)).2.1 hs
      rw [inRange_iff (by rw [hsc]; omega), hsc] at h2
      unfold scratchRet
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
      omega
  · -- the objects do not wrap
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · rw [hrdi]
      exact (frame_obj H hS N hrsp hk (o := o) (n := 296) (by omega) (by decide) hon).2.1
    · rw [hrsi]
      exact (H.objsOk _ (mem_objs_si m0)).2.1
    · rw [hr8]
      exact (H.objsOk _ (mem_objs_r8 m0)).2.1
    · rw [hr9]
      exact (H.objsOk _ (mem_objs_v m0)).2.1
    · rw [hrsp]
      exact (frame_obj H hS N hrsp hk (o := 8) (n := 1) (by decide) (by decide) (by decide)).2.1
  · -- and are pairwise apart
    have hp := H.disj.2
    simp only [objs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hp
    have hf : ∀ q ∈ objs m0, 0 < q.2 → Apart q.1 q.2 (base m0 + 8#64) 1 := fun q hq h0 ↦
      (hsp (o := 8) (n := 1) (by decide) (by decide) q hq h0).symm
    rw [hrdi, hrsi, hr8, hr9, hrsp]
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.Pairwise.nil, and_true, false_implies, implies_true]
    refine ⟨⟨hsp (by decide) hon _ (mem_objs_si m0) (Nat.succ_pos _), hsp (by decide) hon _ (mem_objs_r8 m0) (Nat.succ_pos _),
      hsp (by decide) hon _ (mem_objs_v m0) (Nat.succ_pos _), ?_⟩,
      ⟨hp.2.1.1, hp.2.1.2, hf _ (mem_objs_si m0) (Nat.succ_pos _)⟩,
      ⟨hp.2.2.1, hf _ (mem_objs_r8 m0) (Nat.succ_pos _)⟩, hf _ (mem_objs_v m0) (Nat.succ_pos _)⟩
    unfold Apart
    rw [toNat_add_ofNat _ _ (by omega), show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [hr9, ← hkb]
    refine ⟨fun h ↦ (N.mine H (.inl (hcall p h))).2.2.1 hp, fun h ↦ (N.mine H (hw3 p ?_)).2.2.1 hp, (N.tabOff p hp).2⟩
    rw [hr9]
    exact h
  · rw [hr9, ← hkb] at hp
    exact hp.elim (N.bytes p hb).2.1 fun h ↦ (N.tabOff p h).1 hb

/-- **The state after a call of `execute_once`**, from its contract: what the callee could take or hand out, the
function could (`Src`). -/
theorem once_post (H : In PR rt S σ0 E dt x PW program bl m0) (N : Now rt E dt σ0 m0 σ1 E1 dt1 kbl0 d)
    (hk : Kept m0.dmem d.dmem) (hr9 : reg d .r9 = reg m0 .r9) {o : Nat}
    (hrdi : reg d .rdi = base m0 + BitVec.ofNat 64 o)
    (hkb : kbl0 = vecBlock 200 (fieldOf d.dmem (reg m0 .r9) 0) (fieldOf d.dmem (reg m0 .r9) 1)) {seg : Bool}
    (hq : ExecuteOncePostM XR rt Sc σ1 E1 dt1 x program seg d d2) :
    ∃ σ2 E2 dt2 on ks ebl kbl, Now rt E dt σ0 m0 σ2 E2 dt2 (ebl ++ kbl) d2 ∧ TopologyAt E2.threads d2.dmem ∧
      (∀ T, TopologyAt T d.dmem → E2.threads = T) ∧ OnceRel E2.threads x program seg on ∧
      XR.vecAt d2.dmem (reg m0 .r9) ks kbl ∧ SlotP XR program d2.dmem (base m0 + BitVec.ofNat 64 o) ks ebl on ∧
      Saved d d2 ∧ Kept d.dmem d2.dmem ∧ SameOutside d.dmem d2.dmem fun p ↦
        InRange (base m0 + BitVec.ofNat 64 o) 296 p ∨ InRange (reg m0 .r9) 24 p ∨ scratch d Sc p ∨
          Out E dt σ0 S m0 p ∨ Unm m0 p := by
  obtain ⟨σ2, dt2, hpost, hown, hlive, htab, hstep, hnew, hdf, hhole, -, hkeep, E2, on, hR, ks, ebl, kbl, hvec, hof,
    hkin, ⟨hth, hon, hheld, hby, hwr, hT, htbs⟩, hlines, hls, hnd, htoff, hslot⟩ := hq
  rw [hr9, ← hkb] at hpost hown hlive hnew hkeep hof hkin hls
  rw [hr9] at hvec
  rw [hrdi] at hpost hslot
  rw [hr9, ← hkb] at hby hwr
  have hoff : ∀ {b : HeapBlock}, (∀ i < b.2, Src E σ0 m0 (b.1 + BitVec.ofNat 64 i)) → ∀ {p}, InRange b.1 b.2 p →
      Src E σ0 m0 p := fun h p hp ↦ by
    have := h _ hp
    rwa [off_eq] at this
  have hkb0 : ∀ {p}, InRegions kbl0 p → Src E σ0 m0 p := fun ⟨b, hb, hp⟩ ↦ hoff (N.out.2 b hb).2.2 hp
  have tr : ∀ {p}, SourceOf σ1 d (OnceFreed E1 kbl0) p → Src E σ0 m0 p := fun {p} h ↦ by
    rcases h with h | h | ⟨b, hb | hb, hp⟩
    · exact N.rt.2.2.2 p h
    · exact .inr (.inl (unm_of_kept hk h))
    · exact hkb0 ⟨b, hb, hp⟩
    · exact (N.lineSrc b hb).elim (fun h ↦ .inr (.inr ⟨b, h, hp⟩)) fun h ↦ hoff h hp
  have hnews : ∀ b ∈ tableNew dt dt2, ∀ i < b.2, Src E σ0 m0 (b.1 + BitVec.ofNat 64 i) := fun b hb i hi ↦ by
    cases dt with
    | some g => cases dt2 <;> simp [tableNew] at hb
    | none =>
      cases dt1 with
      | none => exact tr (hnew b hb i hi)
      | some g =>
        cases hstep rfl
        exact N.tabSrc b hb i hi
  have hst2 := ProverX64V3Clmul.Hints.LogMissProof.TableStep.trans N.step hstep
  refine ⟨σ2, E2, dt2, on, ks, ebl, kbl, ?_, hheld.1, hth, hR, hvec, ?_, hpost.1, hpost.1.2, ?_⟩
  · exact
      { df := hdf
        hole := N.hole.trans hhole
        rt := ⟨hpost.2.1, hpost.2.2.1, hpost.got, fun p hp ↦ tr (hown p hp)⟩
        live := fun b hb ↦ (hlive b hb).elim (N.live b) fun h ↦ .inr fun i hi ↦ tr (h i hi)
        keeps := fun b hb hn ↦ by
          have h0 : 0 < b.2 := (H.rt.2.2.1.2.2 b hb).2.2.2.2.1
          refine hkeep b (N.keeps b hb hn) ?_
          rintro (h | h)
          · exact H.live_not_src hb hn h0 ((N.out.2 b h).2.2 0 h0)
          · exact (N.lineSrc b h).elim hn fun h ↦ H.live_not_src hb hn h0 (h 0 h0)
        table := htab
        step := hst2
        tabSrc := hnews
        tabOff := htoff
        on := ⟨hon.1.trans N.on.1, hon.2.1.trans N.on.2.1, hon.2.2.trans N.on.2.2⟩
        state := hheld.2 d2 rfl
        bytes := fun p hp ↦ by
          obtain ⟨h1, h2, h3⟩ := hby p hp
          refine ⟨h1, h2, ?_⟩
          rcases h3 with h | h | h | h
          · exact (N.bytes p h).2.2
          · exact .inr (N.rt.2.2.2 p h)
          · exact .inr (.inr (.inl (unm_of_kept hk h)))
          · exact .inr (hkb0 h)
        writes := fun p hp ↦ by
          rcases hwr p hp with h | h | h | h
          · exact N.writes p h
          · exact .inr (N.rt.2.2.2 p h)
          · exact .inr (.inr (.inl (unm_of_kept hk h)))
          · exact .inr (hkb0 h)
        same := ⟨Nat.le_trans N.same.1 hT, fun i hi ↦
          (htbs i (Nat.lt_of_lt_of_le hi N.same.1)).trans (N.same.2 i hi)⟩
        lineSrc := fun b hb ↦ (hls b hb).elim (N.lineSrc b) fun h ↦ .inr fun i hi ↦ tr (h i hi)
        out := ⟨hnd, fun b hb ↦ by
          by_cases h0 : b ∈ kbl ∧ b ∈ kbl0
          · exact ⟨(N.out.2 b h0.2).1, hkin b h0.1 h0.2, (N.out.2 b h0.2).2.2⟩
          · obtain ⟨h1, h2, h3⟩ := hof.2 b (by
              rcases List.mem_append.1 hb with hb | hb
              · exact List.mem_append_left _ hb
              · exact List.mem_append_right _ (List.mem_filter.2 ⟨hb, decide_eq_true fun h1 ↦ h0 ⟨hb, h1⟩⟩))
            exact ⟨h1, h2, fun i hi ↦ tr (h3 i hi)⟩⟩
        lines := hlines }
  · cases on with
    | error e => exact hslot
    | ok r => cases r <;> exact hslot
  · refine hpost.2.2.2.1.mono fun p h ↦ ?_
    rcases h with h | h | (h | h | h | h | h) | h
    · exact .inr (.inr (.inr (N.rt.2.2.2 p h).out))
    · exact .inr (.inr (.inl h))
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (N.writes_out h)))
    · exact .inr (.inr (.inr (hkb0 h).out))
    · exact .inr (.inr (.inr ((tab_src hst2 hnews h).elim (fun h ↦ .inl (.inr (.inr (.inr h)))) Src.out)))
    · exact .inr (.inr (.inr (.inr (unm_of_kept hk h))))

end

/-! ## The entry and the first call -/

section
variable [Host] {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {E : PoolEnv} {dt : Option GPowHdr} {m0 : MachineData}
  {PW : ProverAsm.Model.Execute.Plan → Prop} {PR : ProgramRepr} {XR : ExecRepr Trace Block} {x : Input}
  {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {I : PoolEnv → Nat → MachineData → Prop}
  {k : Nat}

/-- **The entry's walk**: the call of `execute_once` with segments. -/
theorem entry_step (hp : Placed code k) (hone : ExecuteOnceSpec PR XR rt Sc E.cell E.tb E.sc.off x PW)
    (hS : Sc + frameSize ≤ S) (H : In PR rt S σ0 E dt x PW program bl m0) :
    Eventually (step1 Host.exe) (fun st' ↦ AtAllocFailure st' ∨ ∃ g',
      At2 k m0 frameSize (Out E dt σ0 S m0) NoH after1
        (OnceP XR rt E dt σ0 m0 program (fun T ↦ R1 T x program) 328) g' st')
      ⟨m0, Host.addrOf k⟩ := by
  have hS1 : frameSize ≤ S := by omega
  have hfs : frameSize = 672 := rfl
  have hA := entry_at (k := k) H hS1
  have hreg : (entry.envAt k (g0 m0) m0).regions = frameRs m0 := entry_regions m0
  obtain ⟨⟨hS0, -, -⟩, -⟩ := id H.rt
  have hbt := base_toNat (m0 := m0) (by omega)
  have hb0 := base0 hreg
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
  have hr9 : reg st1.data .r9 = reg m0 .r9 := by
    show st1.data.regs.get64 .r9 = _
    rw [hm.regs .r9 (.ptr 2 0) (by decide +kernel)]
    show (entry.envAt k (g0 m0) m0).base 2 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (region2 hreg)]
    exact BitVec.add_zero _
  have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, frameSize)]) (by decide +kernel)
  have hkeepS : ∀ a, ¬scratchRet m0 S a → st1.data.dmem.get? a = m0.dmem.get? a :=
    fun a ha ↦ hso1 a fun h ↦ ha (inLim_stack H hS1 hreg h)
  have hso1' : SameOutside m0.dmem st1.data.dmem (W0 m0) :=
    hso1.mono fun a h ↦ inLim_w0' H hS1 hreg (by decide) h
  -- the `Vec`, off the stack: as at the entry
  obtain ⟨hmv, hnwv, hov⟩ := H.objsOk (reg m0 .r9, 24) (mem_objs_v m0)
  have hvk : ∀ j < 3, fieldOf st1.data.dmem (reg m0 .r9) j = fieldOf m0.dmem (reg m0 .r9) j :=
    fun j hj ↦ by
      unfold fieldOf
      exact wordOf_congr fun t ht ↦ by
        rw [addr_add]
        exact hkeepS _ (hov _ (by omega)).2
  have hv0' : fieldOf st1.data.dmem (reg m0 .r9) 0 = 0 := (hvk 0 (by decide)).trans H.cap0
  have hflag : WordAt st1.data.dmem (rspOf st1.data + 8#64) 1 (true : Bool).toNat := by
    have hb := hm.mem 0 _ _ (region0 hreg) 8 (by decide)
    rw [show memByte (entry.envAt k (g0 m0) m0) wEntry.S0.mem 0 (base m0) 8 =
      some (Sym.byteOf ((Sym.lit 1).eval (entry.envAt k (g0 m0) m0)) 0) by
        unfold memByte; rw [show findWrite 0 8 wEntry.S0.mem = some (.lit 1, 0) by decide +kernel]]
      at hb
    rw [hrsp, show (true : Bool).toNat = (Sym.byteOf ((Sym.lit 1).eval
      (entry.envAt k (g0 m0) m0)) 0).toNat by simp only [Sym.eval, Sym.byteOf]; decide]
    exact wordAt1 hb
  have N1 := H.now.walk H hS1 hm.df (Kept.refl _) hk1 hso1'
  have hkb : ([] : List HeapBlock) = vecBlock 200 (fieldOf st1.data.dmem (reg m0 .r9) 0)
      (fieldOf st1.data.dmem (reg m0 .r9) 1) := by rw [hv0', vecBlock_zero]
  have hPre : ExecuteOncePre PR rt Sc σ0 E dt x PW program bl true st1.data :=
    once_pre H hS N1 hrsp hk1 (fun a ha ↦ hkeepS a ha.2.2.1) (hvar .rsi (by decide +kernel))
      (hvar .rdx (by decide +kernel)) (hvar .rcx (by decide +kernel)) (hvar .r8 (by decide +kernel)) hr9
      hrdi (by decide) (by decide) ((hvk 2 (by decide)).trans H.len0) (by rw [hv0']; decide) hkb hflag
  refine Eventually.mono (At2.callS (Stp := AtAllocFailure) (H' := NoH) hA hm hpc
    (Pc := ExecuteOncePre PR rt Sc σ0 E dt x PW program bl true)
    (Qc := ExecuteOncePostM XR rt Sc σ0 E dt x program true)
    (hone σ0 E dt program bl true ⟨rfl, rfl, rfl⟩) hPre rfl
    (σ := []) (res := []) (resM := resOf 2 0 20 3 ++ resOf 0 328 30 37) (p := 3)
    (lim := [(0, 0, frameSize)]) (clim := [(0, 328, 624), (2, 0, 24)]) (cp := [])
    (Rc := fun a ↦ Out E dt σ0 S m0 a ∨ Unm m0 a)
    (B := after1) (P' := OnceP XR rt E dt σ0 m0 program (fun T ↦ R1 T x program) 328)
    (by decide +kernel) ?_) fun st2 h ↦ h.elim (fun h ↦ .inr ⟨_, h⟩) .inl
  intro st2 hq
  obtain ⟨σ2, E2, dt2, on, ks, ebl, kbl, N2, htop, hth, hR, hvec, hslot, hsv, hk2, hso2⟩ :=
    once_post H N1 hk1 hr9 hrdi hkb hq
  refine ⟨⟨hso2.mono fun a h ↦ ?_, fun a h ↦ h, fun r b n hr i hi h ↦
      not_ent h ((regions_ent H hS1 hreg hr).2 i hi), hk2, hsv.1⟩,
    (fun c hc ↦ by cases hc), fresh2_none (by decide : after1.rs.length ≤ 3),
    (fun q hq ↦ by cases hq), (fun q hq ↦ by cases hq),
    fun a h ↦ .inl (covered_all (ex := exOf [] (resOf 2 0 20 3 ++ resOf 0 328 30 37))
      (gC_gok _ _ _ _ _) (by decide +kernel) (h.elim id False.elim)),
    ⟨σ2, E2, dt2, on, ks, ebl, kbl, N2, htop, fun T hT ↦ hth T (H.now.topo H hS1 hso1' hT), hR, hvec, hslot⟩⟩
  rcases h with h | h | h | h
  · exact .inl (inLim_frame H hS1 hreg (o := 328) (n := 296) (by decide) h (by decide) (by decide))
  · exact .inl (inLim_vec H hreg (by decide) h)
  · exact .inr (.inl (.inl (scratch_out H.rt hS hrsp h)))
  · exact .inr (.inl h)

end

/-! ## The returns -/

section
variable [Host] {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {E : PoolEnv} {dt : Option GPowHdr} {m0 : MachineData}
  {PW : ProverAsm.Model.Execute.Plan → Prop} {PR : ProgramRepr} {XR : ExecRepr Trace Block} {x : Input}
  {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {I : PoolEnv → Nat → MachineData → Prop}
  {k : Nat}

/-- What the runtime may take, in the form's words (`Form.Source`). -/
theorem Src.source {p : BitVec 64} (h : Src E σ0 m0 p) :
    Form.Source σ0 m0 (Form.Freed (Form.poolVocab I) E []) p :=
  h.imp_right (Or.imp_right fun ⟨b, hb, hp⟩ ↦ ⟨b, .inr hb, hp⟩)

/-- The ranges of a leaf that writes the frame, the result, and the `Vec` from its byte `lo`. -/
def okv (lo : Nat) (q : Nat × Nat × Nat) : Bool :=
  (q.1 == 0 && decide (q.2.2 ≤ frameSize)) || (q.1 == 1 && decide (q.2.2 ≤ 296)) ||
    (q.1 == 2 && decide (lo ≤ q.2.1))

/-- **The `Vec`'s bytes below `lo`**, kept by a leaf that writes the frame, the result and the
`Vec` from `lo` on. -/
theorem leaf_keep_vec (H : In PR rt S σ0 E dt x PW program bl m0)
    (hS : frameSize ≤ S) {env : Env} (he : env.regions = frameRs m0) {S' : SState}
    {d : MachineData} (hm : Match env S' d) (hwf : env.WFRo) {L : List (Nat × Nat × Nat)}
    (hw : writesWithin S' L = true) {lo : Nat} (hL : L.all (okv lo) = true) {i : Nat} (hi : i < lo)
    (hi24 : i < 24) :
    d.dmem.get? (reg m0 .r9 + BitVec.ofNat 64 i) = env.mem0.get? (reg m0 .r9 + BitVec.ofNat 64 i) := by
  obtain ⟨hff, hpair⟩ := frame_facts H hS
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
theorem leaf_keep0 (H : In PR rt S σ0 E dt x PW program bl m0)
    (hS : frameSize ≤ S) {env : Env} (he : env.regions = frameRs m0) {S' : SState}
    {d : MachineData} (hm : Match env S' d) (hwf : env.WFRo) {L : List (Nat × Nat × Nat)}
    (hw : writesWithin S' L = true)
    (hL : L.all (fun q ↦ (q.1 == 0 && decide (q.2.2 ≤ frameSize)) ||
      (q.1 == 2 && decide (q.2.2 ≤ 24))) = true) {a : BitVec 64}
    (ha : ¬scratchRet m0 S a) (hv : ¬InRange (reg m0 .r9) 24 a) :
    d.dmem.get? a = env.mem0.get? a := by
  refine hm.sameOutside_within hwf hw a fun h ↦ ?_
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id H.rt
  have hfs : frameSize = 672 := rfl
  have hbt := base_toNat (m0 := m0) (by omega)
  obtain ⟨-, hnwv, -⟩ := H.objsOk (reg m0 .r9, 24) (mem_objs_v m0)
  replace hnwv : NoWrap (reg m0 .r9) 24 := hnwv
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hL q hq
  rw [he] at hb
  rcases q with ⟨_ | _ | _ | r, lo, hi⟩ <;> simp at hq' <;> simp [frameRs] at hb
  · obtain ⟨rfl, rfl⟩ := hb
    simp only at h1 h2
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := base m0) (a := a) (n := frameSize + 8) (by omega)
      (by omega)
    exact ha (scratchRet_frame H.rt hS hi)
  · obtain ⟨rfl, rfl⟩ := hb
    simp only at h1 h2
    exact hv ((inRange_iff hnwv).mpr ⟨by omega, by omega⟩)

/-- **A return from a cut after a call of `execute_once`**: the slot at the frame's region offset
`off` (an execution, copied whole, or an error, its fields copied under the niche `-1`), the run
`R` allows, and `execute_with`'s contract. -/
theorem exit_step (H : In PR rt S σ0 E dt x PW program bl m0)
    (hS : frameSize ≤ S) {c : Cut2}
    {R : Nat → Except ProverAsm.Model.Execute.ExecError (Option ProverAsm.Model.Execute.Execution) → Prop}
    (hRok : ∀ T, RelOk (Trace := Trace) (Block := Block) T x program (R T)) {off : Nat}
    (hoff : off + 296 ≤ frameSize) {g : Nat → BitVec 64} {st st' : MachineState} {S' : SState}
    (hA : At2 k m0 frameSize (Out E dt σ0 S m0) NoH c (OnceP XR rt E dt σ0 m0 program R off) g st)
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
    Done I XR rt S σ0 E dt x program m0 st' := by
  have hfs : frameSize = 672 := rfl
  have hreg' : (c.envAt k g st.data).regions = frameRs m0 := hreg
  have hb0 := base0 hreg'
  obtain ⟨σ1, E1, dt1, o, ks, ebl, kbl, N, htop, hth, hR, hvec, hslot⟩ := hA.p
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc hok
  have hk1 : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hso : SameOutside st.data.dmem st'.data.dmem (W0 m0) :=
    (hm.sameOutside_within hA.wf hw).mono fun a h ↦ inLim_w0' H hS hreg' (by decide) h
  have N' := N.walk H hS hm.df hA.kept hk1 hso
  have hfr : ∀ a, Src E σ0 m0 a → st'.data.dmem.get? a = st.data.dmem.get? a :=
    fun a ha ↦ leaf_keep_src H hS hreg' hm hA.wf hw (by decide) ha
  -- the slot's first word, the cut's ghost `30`
  have h30 : (g 30).toNat = fieldOf st.data.dmem (base m0 + BitVec.ofNat 64 off) 0 := by
    have := wordOf_known hA.m hk30 rfl
    rw [hb0] at this
    rw [fieldOf_zero]
    exact this.symm
  -- the `Vec`, which the leaf does not write
  have hvk : ∀ i < 24, st'.data.dmem.get? (reg m0 .r9 + BitVec.ofNat 64 i) =
      st.data.dmem.get? (reg m0 .r9 + BitVec.ofNat 64 i) := fun i hi ↦
    leaf_keep_vec H hS hreg' hm hA.wf hw (lo := 24) (by decide) hi hi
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
    exact (N.out.2 _ hkm).2.2 i (Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left _ hle))
  have hebl : ∀ b ∈ ebl, ∀ i < b.2, st'.data.dmem.get? (b.1 + BitVec.ofNat 64 i) =
      st.data.dmem.get? (b.1 + BitVec.ofNat 64 i) := fun b hb i hi ↦
    hfr _ ((N.out.2 b (List.mem_append_left _ hb)).2.2 i hi)
  have hline : ∀ {p b}, b ∈ E.sc.blocks E.T → InRange b.1 b.2 p → E.Writes m0.dmem p :=
    fun hb h ↦ line_writes hb h
  have hleaves : Form.Leaves (Form.poolVocab I) rt S σ0 σ1 E E1 dt dt1
      (fun p ↦ InRange (reg m0 .rdi) 296 p ∨ InRange (reg m0 .r9) 24 p) [] (ebl ++ kbl) m0 st'.data :=
    { post := by
        refine ⟨h3, N'.rt.1, N'.rt.2.1, h4.mono fun a h ↦ ?_, fun p hp ↦ ?_, N'.rt.2.2.1⟩
        · rcases h with h | h | h | h
          · exact .inr ((w0_facts H hS (inLim_w0' H hS hreg' hL h)).2.2.imp_right fun h ↦ .inl (.inl h))
          · exact h.elim
          · rcases h with h | h | h | h
            · exact .inl h
            · refine .inr (.inl ?_)
              unfold scratch
              unfold InRange at h ⊢
              omega
            · exact .inr (.inr (.inl (.inr (.inl h))))
            · exact .inr (.inr (.inl (.inr (.inr (.inl
                (ProverX64V3Clmul.Hints.LogMissProof.TableMem.mono N.step h))))))
          · exact .inr (.inr (.inr h))
        · rcases N'.rt.2.2.2 p hp with h | h | ⟨b, hb, h⟩
          · exact .inl h
          · exact .inr (.inl h)
          · exact .inr (.inr (.inr (.inl (hline hb h))))
      own := fun p hp ↦ (N'.rt.2.2.2 p hp).source
      live := fun b hb ↦ (N'.live b hb).imp_right fun h i hi ↦ (h i hi).source
      keeps := fun b hb hn ↦ N'.keeps b hb fun h ↦ hn (.inr h)
      out := ⟨N'.out.1, fun b hb ↦ ⟨(N'.out.2 b hb).1, (N'.out.2 b hb).2.1, fun i hi ↦
        ((N'.out.2 b hb).2.2 i hi).source⟩⟩
      df := N'.df
      hole := N'.hole
      table := N'.table
      step := N'.step
      tableSrc := fun b hb i hi ↦ (N'.tabSrc b hb i hi).source
      tableOff := N'.tabOff
      state := fun m hmm ↦ PoolEnv.State.keep N'.state (fun q _ ↦ by rw [hmm]) (by rw [hmm]; exact Kept.refl _)
        fun p _ h ↦ by rw [hmm]; exact h
      on := fun _ _ _ h ↦ ⟨N'.on.1.trans h.1, N'.on.2.1.trans h.2.1, N'.on.2.2.trans h.2.2⟩
      threads := hth
      bytes := fun p hp ↦ by
        obtain ⟨q1, q2, q3⟩ := N'.bytes p hp
        refine ⟨q1, q2, ?_⟩
        rcases q3 with h | h | h | ⟨b, hb, h⟩
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inl (.inr (hline hb h))
      writes := fun p hp ↦ by
        rcases N'.writes p hp with h | h | h | ⟨b, hb, h⟩
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inl (hline hb h)
      lines := N'.lines
      lineSrc := fun b hb ↦ (N'.lineSrc b hb).imp_right fun h i hi ↦ (h i hi).source
      same := N'.same }
  have hslots : SlotsKept σ1 [(reg m0 .rdi, 296), (reg m0 .r9, 24)] := fun q hq i hi ho ↦ by
    have hq' : q ∈ objs m0 := by
      rcases List.mem_cons.mp hq with rfl | hq
      · exact List.mem_cons_self ..
      · rw [List.mem_singleton] at hq
        subst hq
        exact mem_objs_v m0
    exact (N.mine H (.inr ⟨q, hq', inRange_of (H.objsOk q hq').2.1 hi⟩)).1 ho
  refine ⟨h1, h2, σ1, E1, dt1, ebl, kbl, hleaves, hslots, N.topo H hS hso htop, ?_⟩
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
      obtain ⟨hrel, hpow⟩ := (hRok E1.threads).ok r hR tr
      subst hks
      refine ⟨_, hrel, hvec', ?_, XR.execAt_move hx hmove hebl, htd, hpow⟩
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
      refine ⟨(.error e, ks), (hRok E1.threads).err e hR ks, hvec', hres0,
        resultAt_exec (resultAt_congr (fun j hj ↦ hf j hj) hres)⟩

end

/-! ## After the first call: the rerun or the return -/

section
variable [Host] {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {E : PoolEnv} {dt : Option GPowHdr} {m0 : MachineData}
  {PW : ProverAsm.Model.Execute.Plan → Prop} {PR : ProgramRepr} {XR : ExecRepr Trace Block} {x : Input}
  {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {I : PoolEnv → Nat → MachineData → Prop}
  {k : Nat}

/-- The slot's first word, the cut's ghost `30`. -/
theorem ghost30 {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} {off : Nat} (hA : At2 k m0 frameSize (Out E dt σ0 S m0) NoH c P g st)
    (hreg : c.regions g = frameRs m0) (hk30 : ⟨0, off, 8, .var 30⟩ ∈ c.S.known) :
    (g 30).toNat = fieldOf st.data.dmem (base m0 + BitVec.ofNat 64 off) 0 := by
  have := wordOf_known hA.m hk30 rfl
  rw [base0 (env := c.envAt k g st.data) hreg] at this
  rw [fieldOf_zero]
  exact this.symm

/-- **After the first `execute_once`**: `None` truncates the `Vec` (to `0`) and calls
`execute_once` without segments; an error or an execution returns. -/
theorem after1_step (hp : Placed code k) (hone : ExecuteOnceSpec PR XR rt Sc E.cell E.tb E.sc.off x PW)
    (hS : Sc + frameSize ≤ S) (H : In PR rt S σ0 E dt x PW program bl m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out E dt σ0 S m0) NoH after1
      (OnceP XR rt E dt σ0 m0 program (fun T ↦ R1 T x program) 328) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ Done I XR rt S σ0 E dt x program m0 st' ∨
      AtAllocFailure st' ∨ ∃ g', At2 k m0 frameSize (Out E dt σ0 S m0) NoH after2
        (OnceP XR rt E dt σ0 m0 program (fun T ↦ R2 T x program) 32) g' st') st := by
  have hS1 : frameSize ≤ S := by omega
  have hfs : frameSize = 672 := rfl
  have hreg : after1.regions g = frameRs m0 := mk_regions hA
  have hreg' : (after1.envAt k g st.data).regions = frameRs m0 := hreg
  have hb0 := base0 hreg'
  obtain ⟨⟨hS0, -, -⟩, -⟩ := id H.rt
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
    obtain ⟨σ1, E1, dt1, o, ks, ebl, kbl, N, htop, hth, hR, hvec, hslot⟩ := hA.p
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
      hso1.mono fun a h ↦ inLim_w0' H hS1 hreg' (by decide) h
    obtain rfl : ebl = [] := hslot.2
    have N1 := N.walk H hS1 hm.df hA.kept hk1 hso1'
    have hfix : ∀ a, Fix E dt σ0 S m0 a → st1.data.dmem.get? a = m0.dmem.get? a := fun a ha ↦
      (leaf_keep0 H hS1 hreg' hm hA.wf hw1 (by decide) ha.2.2.1 ha.2.2.2.1).trans (stable H hS1 hA hreg (by decide) ha)
    -- the `Vec`: its capacity and buffer as the first run left them, its length `0`
    have hvk : ∀ i < 16, st1.data.dmem.get? (reg m0 .r9 + BitVec.ofNat 64 i) =
        st.data.dmem.get? (reg m0 .r9 + BitVec.ofNat 64 i) := fun i hi ↦
      leaf_keep_vec H hS1 hreg' hm hA.wf hw1 (lo := 16) (by decide) hi (by omega)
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
    have hkb : [] ++ kbl = vecBlock 200 (fieldOf st1.data.dmem (reg m0 .r9) 0)
        (fieldOf st1.data.dmem (reg m0 .r9) 1) := by
      rw [hvf 0 (by decide), hvf 1 (by decide), ← hkbl]
      rfl
    have hPre : ExecuteOncePre PR rt Sc σ1 E1 dt1 x PW program bl false st1.data :=
      once_pre H hS N1 hrsp hk01 hfix (hvar .rsi (by decide +kernel)) (hvar .rdx (by decide +kernel))
        (hvar .rcx (by decide +kernel)) (hvar .r8 (by decide +kernel)) hr9 hrdi (by decide) (by decide) hv2
        (by rw [hvf 0 (by decide)]; exact hcap) hkb hflag
    refine Eventually.mono (At2.callS (Stp := AtAllocFailure) (H' := NoH) hA hm hpc
      (Pc := ExecuteOncePre PR rt Sc σ1 E1 dt1 x PW program bl false)
      (Qc := ExecuteOncePostM XR rt Sc σ1 E1 dt1 x program false)
      (hone σ1 E1 dt1 program bl false N.on) hPre rfl
      (σ := []) (res := []) (resM := resOf 0 32 30 37) (p := 3)
      (lim := [(0, 0, frameSize), (2, 16, 24)]) (clim := [(0, 32, 328), (2, 0, 24)]) (cp := [])
      (Rc := fun a ↦ Out E dt σ0 S m0 a ∨ Unm m0 a)
      (B := after2) (P' := OnceP XR rt E dt σ0 m0 program (fun T ↦ R2 T x program) 32)
      (by decide +kernel) ?_) fun st2 h ↦ h.elim (fun h ↦ .inr (.inr ⟨_, h⟩)) fun h ↦ .inr (.inl h)
    intro st2 hq
    obtain ⟨σ2, E2, dt2, on, ks2, ebl2, kbl2, N2, htop2, hth2, hR2, hvec2, hslot2, hsv, hk2, hso2⟩ :=
      once_post H N1 hk01 hr9 hrdi hkb hq
    -- the threads are the first run's
    have hT : E2.threads = E1.threads := hth2 _ (N.topo H hS1 hso1' htop)
    refine ⟨⟨hso2.mono fun a h ↦ ?_, fun a h ↦ h, fun r b n hr i hi h ↦
        not_ent h ((regions_ent H hS1 hreg' hr).2 i hi), hk2, hsv.1⟩,
      (fun c hc ↦ by cases hc), fresh2_none (by decide : after2.rs.length ≤ 3),
      (fun q hq ↦ by cases hq), (fun q hq ↦ by cases hq),
      fun a h ↦ .inl (covered_all (ex := exOf [] (resOf 0 32 30 37))
        (gC_gok _ _ _ _ _) (by decide +kernel) (h.elim id False.elim)),
      ⟨σ2, E2, dt2, on, ks2, ebl2, kbl2, N2, htop2, fun T h ↦ hT.trans (hth T h), ⟨hR2, by rw [hT]; exact hR⟩,
        hvec2, hslot2⟩⟩
    rcases h with h | h | h | h
    · exact .inl (inLim_frame H hS1 hreg' (o := 32) (n := 296) (by decide) h (by decide) (by decide))
    · exact .inl (inLim_vec H hreg' (by decide) h)
    · exact .inr (.inl (.inl (scratch_out H.rt hS hrsp h)))
    · exact .inr (.inl h)
  · -- an error
    rintro st' ⟨hm, hc, hpc⟩
    have hc1 : (SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551614)).eval
        (after1.envAt k g st.data) = true := hc.1
    rw [eqLit_spec (by decide), hv30] at hc1
    exact .done _ (.inl (exit_step H hS1 (fun _ ↦ relOk_R1) (by decide) hA hreg (by decide +kernel) hm hpc
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (.inr ⟨by decide +kernel, by decide +kernel, of_decide_eq_true hc1⟩)))
  · -- an execution
    rintro st' ⟨hm, hc, hpc⟩
    have hc1 : (SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551614)).eval
        (after1.envAt k g st.data) = false := hc.1
    have hc2 : (SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551615)).eval
        (after1.envAt k g st.data) = false := hc.2.1
    rw [eqLit_spec (by decide), hv30] at hc1 hc2
    exact .done _ (.inl (exit_step H hS1 (fun _ ↦ relOk_R1) (by decide) hA hreg (by decide +kernel) hm hpc
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (.inl ⟨by decide +kernel, of_decide_eq_false hc2, of_decide_eq_false hc1⟩)))

/-- **After the second `execute_once`**: an error or an execution returns; `None` is dead, the
serial run is never `None`, so `expect`'s panic is never reached. -/
theorem after2_step (hp : Placed code k) (hS : frameSize ≤ S) (H : In PR rt S σ0 E dt x PW program bl m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out E dt σ0 S m0) NoH after2
      (OnceP XR rt E dt σ0 m0 program (fun T ↦ R2 T x program) 32) g st) :
    Eventually (step1 Host.exe) (Done I XR rt S σ0 E dt x program m0) st := by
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
    obtain ⟨σ1, E1, dt1, o, ks, ebl, kbl, -, -, -, hR, -, hslot⟩ := hA.p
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
    exact .done _ (exit_step H hS (fun _ ↦ relOk_R2) (by decide) hA hreg (by decide +kernel) hm hpc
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
    exact .done _ (exit_step H hS (fun _ ↦ relOk_R2) (by decide) hA hreg (by decide +kernel) hm hpc
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (.inr ⟨by decide +kernel, by decide +kernel, of_decide_eq_true hc1⟩))

end

/-- **`execute_with` meets `Form.ExecuteWithSpec`**, from `execute_once`'s contract with the callees'
stack `Sc`, `Sc + 672 ≤ S` (the frame: the six pushes, the 616 bytes, the callees' return
address). `I` (`Form.EnvVocab.Image`), what the link and the loader fix, is not used: `execute_once`
asks none of it. -/
theorem execute_with_spec [Host] {Trace Block : Type} {k : Nat} (hp : Placed code k)
    {I : PoolEnv → Nat → MachineData → Prop} {PR : ProgramRepr} {XR : ExecRepr Trace Block} {rt : Runtime} {S Sc : Nat}
    {cell tb : BitVec 64} {off : Nat} {x : Input} {PW : ProverAsm.Model.Execute.Plan → Prop}
    (hone : ExecuteOnceSpec PR XR rt Sc cell tb off x PW)
    (hS : Sc + 672 ≤ S) : Form.ExecuteWithSpec (Form.poolVocab I) PR XR rt S cell tb off x PW := by
  intro σ0 E dt program bl hon m0 hpre
  obtain ⟨rfl, rfl, rfl⟩ : E.On cell tb off := hon
  have H := In.of_pre hpre
  have hS' : Sc + frameSize ≤ S := hS
  have hS1 : frameSize ≤ S := by omega
  rw [show Kraken.label! executeWithLabel = Host.addrOf k from hp.label (j := 0) rfl]
  refine Eventually.bind (entry_step (XR := XR) hp hone hS' H) fun st h ↦ ?_
  rcases h with h | ⟨g, h⟩
  · exact .done _ (.inr h)
  refine Eventually.bind (after1_step (I := I) hp hone hS' H h) fun st h ↦ ?_
  rcases h with h | h | ⟨g, h⟩
  · exact .done _ (.inl h)
  · exact .done _ (.inr h)
  exact Eventually.mono (after2_step hp hS1 H h) fun _ h ↦ .inl h

#guard_axioms execute_with_spec

end

end ProverX64V3Clmul.Shim.ExecuteWith
