module

public import ProverX64V3Clmul.Trace.Append.Body.XHead
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Body.XHead

/-!
# The entry of the `XOR` table's inline path (x86-64)

`append_xinline`: from the inline path's entry (`AtXInline`, `.LBB507_66`, block 74), `RowSet::append` runs blocks 74 and 75
(`xinSeg`), which write no memory:

- the task count (R15) is tested: with no task the code goes to `.LBB507_95` (`AtXNone`), the end of the tasks' loop;
- else it loads the job's environment (the word at `F + 96`, `F + 136`: `XWords.data`) into RAX, sets RDI, the task's index, to
  `0` and RDX to the location of the task index's bounds check (`xTaskLoc`), and jumps to the tasks' loop's head
  (`.LBB507_69`, `AtXTask0`).

At both cuts the state is still `XHead` (only RAX, RDI, RDX and the flags changed): `IN_TASK` is still `1` (`XHead.inTask`; the
code clears it at `.LBB507_95`, from its address at `F + 8`), the job's words at `F + 96` to `F + 151` are as at the head
(`XHead.words`), and with two threads or more the way to a dispatch still holds (`AtXTask0.way`, `AtXNone.way`). No contract is
called. The tasks' loop is not here.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- The entry of the `XOR` table's inline path, blocks 74 (`.LBB507_66`) and 75: to the tasks' loop's head or its end. -/
def xinSeg : List Directive := b74 ++ b75

theorem xinSeg_in_code : xinSeg.IsInfixAt code b74Offset :=
  isInfixAt_append_of' b74_in_code b74_next b75_in_code

theorem xinSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed xinSeg (K + b74Offset) :=
  Placed.infix hp xinSeg_in_code (append_ne_nil (ne_nil_of_length b74_length (by decide)))

/-- The entry's start: region 0 the frame, read only. -/
def xinS : SState := initRo [0] [176] [(.rsp, .ptr 0 8)]

/-- The location the inline path passes to the bounds check of a task's index (`.LBB507_649`), in RDX. -/
def xTaskLoc : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.134"

end

set_option Elab.async false

-- The inline path's entry, from `.LBB507_66` to the tasks' loop's head or end.
sym_walk wXIn := run xinSeg (jumpTable xinSeg) [] 0 xinS

@[expose] public section

section
variable [Host]

/-- **At the tasks' loop's head, task `0`** (`.LBB507_69`): one task at least, the head's state (`XHead`), RAX the job's environment
`F + 136` (the word at `F + 96`), RDI `0`, RDX `xTaskLoc`. -/
def AtXTask0 (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (st : MachineState) : Prop :=
  ∃ dS σT hv dT σ hc cp dp dJ σ' d2, st.pc = Kraken.label! ".LRowSetAppend_69" ∧
    ((C.Q .xor).idx (C.Q .xor).P 0 < 2 ∨ C.T < 2) ∧ 0 < (C.Q .xor).idx (C.Q .xor).P 0 ∧
    XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 st.data ∧ reg st.data .rax = slot C.F 136 ∧
    reg st.data .rdi = BitVec.ofNat 64 0 ∧ reg st.data .rdx = (Kraken.label! xTaskLoc).toBitVec

/-- **At the tasks' loop's end with no task** (`.LBB507_95`): the head's state (`XHead`). -/
def AtXNone (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (st : MachineState) : Prop :=
  ∃ dS σT hv dT σ hc cp dp dJ σ' d2, st.pc = Kraken.label! ".LRowSetAppend_95" ∧
    (C.Q .xor).idx (C.Q .xor).P 0 = 0 ∧ XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 st.data

end

end

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {K0 : Nat} {m : MachineData}

/-- The head's state survives a run that keeps memory, the direction flag and RSP, RBX, R13 and R15. -/
theorem XHead.of_regs {dS dT dJ d2 : DataMem} {σT σ σ' : RtState} {hv hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64}
    {md md' : MachineData} (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 md) (hd : md'.dmem = md.dmem)
    (hdf : md'.df = md.df) (hsp : reg md' .rsp = reg md .rsp) (hbx : reg md' .rbx = reg md .rbx)
    (h13 : reg md' .r13 = reg md .r13) (h15 : reg md' .r15 = reg md .r15) :
    XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 md' := by
  have hf := r.frame
  refine ⟨r.start, r.loop, r.rsz, r.call, r.rt2, hd ▸ r.kept, hd ▸ r.same, hd ▸ r.rs, hd ▸ r.inTask, hd ▸ r.topo,
    hd ▸ r.dst, ⟨hsp.trans hf.rsp, hdf.trans hf.df, hd ▸ hf.cap, hd ▸ hf.ptr, hd ▸ hf.wn, hd ▸ hf.wend, hd ▸ hf.last,
      hd ▸ hf.wtls, hd ▸ hf.wsf, hf.le, fun hk ↦ hd ▸ hf.wpp hk, hd ▸ hf.wP⟩,
    hd ▸ r.words, hd ▸ r.tasks, hd ▸ r.tlive, hd ▸ r.saved, hbx.trans r.rbx, h13.trans r.r13, h15.trans r.r15⟩

theorem AtXTask0.way {st : MachineState} (r : AtXTask0 rt S C m st) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) :
    ∃ σ, PoolWayNew rt C m σ C.lines st.data.dmem := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hx, -⟩ := r
  exact XHead.way hx h hT

theorem AtXNone.way {st : MachineState} (r : AtXNone rt S C m st) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) :
    ∃ σ, PoolWayNew rt C m σ C.lines st.data.dmem := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hx⟩ := r
  exact XHead.way hx h hT

/-! ## The run -/

/-- **The entry of `RowSet::append`'s `XOR` inline path** (x86-64): from the inline path (`AtXInline`), for a call with
`AppendCallPre`, the pinned code, placed at `K0`, tests the task count and reaches the tasks' loop's end with no task (`AtXNone`),
or its head for task `0` (`AtXTask0`), memory unchanged. No contract is called: it takes no premise but the call's. -/
theorem append_xinline (hcode : Placed code K0) (h : AppendCallPre rt S Sw Sd C m) {st : MachineState}
    (hs : AtXInline rt S C m st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtXTask0 rt S C m st' ∨ AtXNone rt S C m st') st := by
  obtain ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, hpc, hfew, r⟩ := hs
  have hp : Placed xinSeg (K0 + b74Offset) := xinSeg_placed hcode
  have hF : FrameFit S C.F := h.frameFit
  have hrf := r.frame
  have hn64 : (C.Q .xor).idx (C.Q .xor).P 0 < 2 ^ 64 := by
    have := hrf.le
    have := hv.cap.isLt
    omega
  -- The walk: region 0 the frame.
  let env : Env := { Env.ofMachine st.data [(C.F - 8#64, 176)] with roRegions := [0] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨fun i hi ↦ (r.rs.lowOk _ (frame_low hF hi)).1, hF.noWrap⟩, trivial⟩ ?_
    intro r' r'' b b' n n' hr _ h1 _
    have hr1 : r' < 1 := (List.getElem?_eq_some_iff.mp h1).1
    exact absurd (List.mem_singleton.mpr (by omega)) hr
  have hm0 : Match env xinS st.data := by
    refine match_ofMachine_ro ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = C.F - 8#64 + BitVec.ofInt 64 8
    rw [hrf.rsp, fb_add8]
  have c_n : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r15) (.reg .r15)) (.lit 0)).eval env =
      decide ((C.Q .xor).idx (C.Q .xor).P 0 = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .r15) (reg st.data .r15)) (BitVec.ofNat 64 0) = _
    rw [r.r15]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    exact eq_apply hn64 (by decide)
  -- Memory, the direction flag, RSP, RBX, R13 and R15 as at the entry, so the head's state holds.
  have keep : ∀ {S' : SState} {d : MachineData}, Match env S' d → S'.mem = [] → S'.reg .rsp = some (.ptr 0 8) →
      S'.reg .rbx = some (.reg .rbx) → S'.reg .r13 = some (.reg .r13) → S'.reg .r15 = some (.reg .r15) →
      XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 d := fun hm hmem hsp hbx h13 h15 ↦
    r.of_regs (hm.dmem_eq_ro hwf hmem) hm.df ((hm.regs .rsp _ hsp).trans ((fb_add8 C.F).trans hrf.rsp.symm))
      (hm.regs .rbx _ hbx) (hm.regs .r13 _ h13) (hm.regs .r15 _ h15)
  have hpc0 : st.pc = Host.addrOf (K0 + b74Offset + 0) := hpc.trans (hp.label rfl)
  refine walk_then hp wXIn hwf ⟨trivial, trivial, trivial⟩ hpc0 hm0 ⟨?_, ?_, trivial⟩
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_n] at hc1
    exact .done _ (.inr ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, hpc', of_decide_eq_true hc1,
      keep hm' rfl rfl rfl rfl rfl⟩)
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_n] at hc1
    have hrax : reg d .rax = slot C.F 136 := by
      have hL : env.load 0 104 8 = slot C.F 136 := by
        rw [frame_load (env := env) rfl rfl r.words.data, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact (hm'.regs .rax (.load 0 104 8) rfl).trans hL
    exact .done _ (.inl ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, hpc', hfew,
      Nat.pos_of_ne_zero (of_decide_eq_false hc1), keep hm' rfl rfl rfl rfl rfl, hrax, hm'.regs .rdi (.lit 0) rfl,
      hm'.regs .rdx (.label xTaskLoc) rfl⟩)

end

end

#guard_axioms append_xinline
#guard_axioms XHead.of_regs
#guard_axioms AtXTask0.way
#guard_axioms AtXNone.way

end ProverX64V3Clmul.Trace.Append.Body
