module

public import ProverX64V3Clmul.Shim.ProgramNew.Entry.RefusedDef
import ProverAsm.Runtime.AtomicLoad
import ProverAsm.Heavy

/-!
# The first allocation of `Program::new`: the cause of its failure (x86-64)

**`firstAllocCause`**: `FirstAllocCause` from `calloc`'s contract. In three parts:

- `null_way`: from `calloc`'s return with a null, one machine step for each instruction of `callocWay`, to `raw_vec::handle_error` with RDI `8`. A walk's `Eventually` names no state in between, so
  each step is taken alone (`way_step`);
- `block_arm`: with a block, to the first instruction's arm, as in `from_ent2`;
- the way from the entry to the call and its return, as in `entry_step`, with the cause at the cut after the call (`P2C`).

**Limits**: those of `FirstAllocCause` and of `FreshRefusal`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Entry

open ProverAsm.Commit.X64 (toNat_sub_ofNat)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverAsm.Model.Execute (Op RHint)
open ProverAsm.Model.Shim (busBits)
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false
set_option linter.unusedSectionVars false

open ProverX64V3Clmul.DispKit ProverX64V3Clmul.Runtime

/-! ## The instructions of the way -/

/-- The symbolic state and the exit after directive `i` from `S`. -/
def opAt (i : Nat) (S : SState) : Option (SState × Exit) :=
  match Isa.ProgramNew.code[i]? with
  | some (.instr (.regular .W64 _ op)) => stepOp op S
  | _ => none

/-- `opAt`, where there is a result. -/
def next (i : Nat) (S : SState) : SState × Exit := (opAt i S).getD (S, .fall)

/-- The states after `testq`, `je`, `movl`, `jmp`, `movq` and `callq`. -/
def s34 : SState × Exit := next 34 ent2.S
def s35 : SState × Exit := next 35 s34.1
def s93 : SState × Exit := next 93 s35.1
def s94 : SState × Exit := next 94 s93.1
def s22 : SState × Exit := next 22 s94.1
def s23 : SState × Exit := next 23 s22.1

/-- Each instruction is one that the symbolic executor steps. -/
theorem way_some : (opAt 34 ent2.S).isSome ∧ (opAt 35 s34.1).isSome ∧ (opAt 93 s35.1).isSome ∧ (opAt 94 s93.1).isSome ∧ (opAt 22 s94.1).isSome ∧ (opAt 23 s22.1).isSome := by
  decide +kernel

theorem x34 : s34.2 = .fall := by rfl
theorem x35 : s35.2 = .cond (.cmp .eq .W64 (.bin .and .W64 (.var 31) (.var 31)) (.lit 0)) ".LProgramNew_8" := by rfl
theorem x93 : s93.2 = .fall := by rfl
theorem x94 : s94.2 = .jump ".LProgramNew_2" := by rfl
theorem x22 : s22.2 = .fall := by rfl
theorem x23 : s23.2 = .call rawVecHandleErrorLabel := by rfl

/-- The handler's first argument is the alignment `8`. -/
theorem rdi23 : s23.1.reg .rdi = some (.lit 8) := by decide +kernel

theorem ent2_free : stFree none ent2.S = true := by decide +kernel

section
variable [Host] {k : Nat} {env : Env}

/-- **An instruction of the way is one machine step.** -/
theorem next_step (hp : Placed Isa.ProgramNew.code k) (hwf : env.WFRo) {i : Nat} {S : SState} (hs : (opAt i S).isSome) (hret : env.ret = (Host.addrOf (k + 23 + 1)).toBitVec)
    (hc : i = 23 ∨ ∀ l, (next i S).2 ≠ .call l) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) :
    step1 Host.exe st fun st' ↦ Match env (next i S).1 st'.data ∧ PcOk env (next i S).2 (Host.addrOf (k + i + 1)) st' := by
  have hn : opAt i S = some (next i S) := by
    unfold next
    obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp hs
    rw [h]
    rfl
  generalize next i S = q at hn hc ⊢
  unfold opAt at hn
  split at hn
  · rename_i op hi
    have hdp : [Kraken.Directive.instr (.regular .W64 _ op)].IsInfixAt Host.prog (k + i) :=
      List.isInfixAt_iff_getElem?.mpr fun j hj ↦ by
        obtain rfl : j = 0 := by simpa using hj
        exact hp.1.getElem?_of hi rfl
    obtain ⟨d, pc⟩ := st
    obtain rfl : pc = _ := hpc
    refine stepOp_step1 hdp hwf hm hn fun l hl ↦ ?_
    rcases hc with rfl | hc
    · exact hret
    · exact absurd hl (hc l)
  · cases hn

end

section
variable [Host] {rt : Runtime} {S Sc : Nat} {r : Run} {s0 : MachineState}

/-- The way's address of a directive. -/
theorem on_way {k d : Nat} {a : Int64} (h : a = Host.addrOf (k + d)) (hd : d ∈ callocWay) : OnCallocWay k a := ⟨d, hd, h⟩

/-- **Back from `calloc`, with the cause of a null**: `P2`, and if the block is null, this state is the return of a call that failed. -/
def P2C (rt : Runtime) (s0 : MachineState) (r : Run) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P2 rt r g d ∧ (g 31 = 0 → RefusedAt rt s0 ⟨d, Host.addrOf (r.k + ent2.i)⟩)

/-- **From a null to the handler**, each state on `callocWay`. -/
theorem null_way (hp : Placed Isa.ProgramNew.code r.k) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} (hA : r.At S ent2 P g st) (h0 : g 31 = 0) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∧ RunsBy Host.exe (fun x ↦ ¬ OnCallocWay r.k x.pc) st st') st := by
  obtain ⟨y1, y2, y3, y4, y5, y6⟩ := way_some
  let env : Env := { ent2.envAt r.k g st.data with ret := (Host.addrOf (r.k + 23 + 1)).toBitVec }
  have hwf : env.WFRo := ⟨hA.wf.noWrap, hA.wf.mapped, hA.wf.disjointOf⟩
  have hm : Match env ent2.S st.data := Match.ret hA.m ent2_free
  have lab : ∀ {j : Nat} {l : Label}, Isa.ProgramNew.code[j]? = some (.label l) → Kraken.label! l = Host.addrOf (r.k + (j + 1)) := fun h ↦
    (hp.label h).trans (addrOf_label (hp.1.getElem?_of h rfl)).symm
  have l8 : Kraken.label! ".LProgramNew_8" = Host.addrOf (r.k + 93) := lab (j := 92) (by decide +kernel)
  have l2 : Kraken.label! ".LProgramNew_2" = Host.addrOf (r.k + 22) := lab (j := 21) (by decide +kernel)
  have hpc : st.pc = Host.addrOf (r.k + 34) := hA.pc
  refine way_step (on_way hpc (by decide)) (next_step hp hwf y1 rfl (.inr fun l h ↦ by cases x34.symm.trans h) hpc hm) fun a1 ⟨m1, p1⟩ ↦ ?_
  replace p1 : a1.pc = Host.addrOf (r.k + 35) := by rwa [show (next 34 ent2.S).2 = _ from x34] at p1
  refine way_step (on_way p1 (by decide)) (next_step hp hwf y2 rfl (.inr fun l h ↦ by cases x35.symm.trans h) p1 m1) fun a2 ⟨m2, p2⟩ ↦ ?_
  replace p2 : a2.pc = Host.addrOf (r.k + 93) := by
    rw [show (next 35 s34.1).2 = _ from x35] at p2
    refine p2.trans ((ite_eq_left ?_).trans l8)
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 31) (g 31)) (BitVec.ofNat 64 0) = true
    rw [h0]
    decide
  refine way_step (on_way p2 (by decide)) (next_step hp hwf y3 rfl (.inr fun l h ↦ by cases x93.symm.trans h) p2 m2) fun a3 ⟨m3, p3⟩ ↦ ?_
  replace p3 : a3.pc = Host.addrOf (r.k + 94) := by rwa [show (next 93 s35.1).2 = _ from x93] at p3
  refine way_step (on_way p3 (by decide)) (next_step hp hwf y4 rfl (.inr fun l h ↦ by cases x94.symm.trans h) p3 m3) fun a4 ⟨m4, p4⟩ ↦ ?_
  replace p4 : a4.pc = Host.addrOf (r.k + 22) := by
    rw [show (next 94 s93.1).2 = _ from x94] at p4
    exact p4.trans l2
  refine way_step (on_way p4 (by decide)) (next_step hp hwf y5 rfl (.inr fun l h ↦ by cases x22.symm.trans h) p4 m4) fun a5 ⟨m5, p5⟩ ↦ ?_
  replace p5 : a5.pc = Host.addrOf (r.k + 23) := by rwa [show (next 22 s94.1).2 = _ from x22] at p5
  refine way_step (on_way p5 (by decide)) (next_step hp hwf y6 rfl (.inl rfl) p5 m5) fun a6 ⟨m6, p6⟩ ↦ ?_
  rw [show (next 23 s22.1).2 = _ from x23] at p6
  exact .done _ ⟨.of_raw p6.1 (lit_ne m6 (n := 8) rdi23 (by decide)), .refl _⟩

/-- **From a block to the first instruction's arm**, as `from_ent2` has it, without the null's arm. -/
theorem block_arm (hr : r.Ok rt S) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState} (hA : r.At S ent2 (P2 rt r) g st) (h31 : g 31 ≠ 0) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ j, r.In S (arm j) (PArm rt r 0 j) st') st := by
  have hpre := hr.2
  have hN := pre_len hpre
  obtain ⟨⟨hn0, h30, h40, h55⟩, hcase⟩ := hA.p
  refine At2.walk hr.1 hA wEnt2 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_, trivial⟩
  · -- a null block: dead
    have h2 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 31) (g 31)) (BitVec.ofNat 64 0) = true := hc.1
    rw [and64, eq64] at h2
    exact absurd (by simpa using h2) h31
  · -- the block: to `ent3`
    have hB := hcase.resolve_left h31
    have hk0 : KeptRel (rtRel r.σ0.own) r.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have h23 : g 23 = addrOf gPowTablesLabel :=
      base_ghost hA (r := 8) (j := 23) (n := 56) (l := gPowTablesLabel) rfl (by decide)
    have hcp : ∀ i < 128, (ent2.envAt r.k g st.data).mem0.get? (reg r.m0 .rsi + BitVec.ofNat 64 i) =
        r.m0.dmem.get? (reg r.m0 .rsi + BitVec.ofNat 64 i) := fun i hi =>
      cp_kept hr hS hA (by decide) rfl hi
    have hb2 : (ent2.envAt r.k g st.data).base 2 = reg r.m0 .rsi :=
      (Env.base_eq (show (ent2.envAt r.k g st.data).regions[2]? = some (g 4, 128) from rfl)).trans
        (hA.fixed.regs .rsi)
    have h35 : gOf σE3 (ent2.envAt r.k g st.data) 35 = BitVec.ofNat 64 (bsWord r.cbs 8 8) :=
      cp_load hpre hb2 hcp (by decide)
    -- the instruction's first byte, as at the entry
    have hbyte : st'.data.dmem.get? (BitVec.ofNat 64 (bsWord r.cbs 8 8) + BitVec.ofNat 64 0) =
        r.m0.dmem.get? (BitVec.ofNat 64 (bsWord r.cbs 8 8) + BitVec.ofNat 64 0) := by
      obtain ⟨hmi, hnt⟩ := instr0 hr hn0 (o := 0) (by decide)
      have hc0 : ent2.rs[0]? = some (17, fsz + 8) := rfl
      rw [hm.sameOutside_within hA.wf wE3 _ fun ha =>
        hmi.2.2 (frame_stack hpre hS (Enc.inLim_frame hpre hS hA hc0 (by decide) ha).1
          (Enc.inLim_frame hpre hS hA hc0 (by decide) ha).2)]
      exact mine_kept hpre hS hA (by decide) hmi (by rw [h23]; exact hnt)
    have htag : (tagSym.eval (ent3.envAt r.k (gOf σE3 (ent2.envAt r.k g st.data)) st'.data)).toNat =
        opTag (r.prog[0]'hn0) := by
      have hb11 : (ent3.envAt r.k (gOf σE3 (ent2.envAt r.k g st.data)) st'.data).base 11 =
          BitVec.ofNat 64 (bsWord r.cbs 8 8) := by
        refine (Env.base_eq (show (ent3.envAt r.k (gOf σE3 (ent2.envAt r.k g st.data))
          st'.data).regions[11]? = some (gOf σE3 (ent2.envAt r.k g st.data) 35, 48) from rfl)).trans ?_
        exact h35
      show (UnOp.apply (.zext .W8) .W32
        ((ent3.envAt r.k (gOf σE3 (ent2.envAt r.k g st.data)) st'.data).load 11 0 1)).toNat = _
      rw [env_load, hb11, wordOf_one]
      have hlt : ((st'.data.dmem.get? (BitVec.ofNat 64 (bsWord r.cbs 8 8) + BitVec.ofNat 64 0)).getD
          0).toNat < 256 := UInt8.toNat_lt _
      rw [show (ent3.envAt r.k (gOf σE3 (ent2.envAt r.k g st.data)) st'.data).mem0 = st'.data.dmem
        from rfl, zext8 hlt]
      exact tag_byte hr hn0 hbyte
    have ht6 := opTag_lt (r.prog[0]'hn0)
    have hP3 : P3 rt r (gOf σE3 (ent2.envAt r.k g st.data)) st'.data :=
      ⟨⟨hn0, h30, h40, h55⟩, (buf_leaf hr hS hA (by decide) hm wE3 hB : Buf rt r g st'.data), h35, h40,
        hn0, htag⟩
    have h17 := base17 hA
    have h5 := hA.fixed.regs .rdi
    have hA3 : r.At S ent3 (P3 rt r) (gOf σE3 (ent2.envAt r.k g st.data)) st' :=
      hA.next (B := ent3) hm hpc (σ := σE3) (p := 11) (lim := limF) eE3
        (fresh3 hr hS hn0 hk0 (g := gOf σE3 (ent2.envAt r.k g st.data)) h17 h5 h23 h35)
        (fun q hq => by cases hq)
        (fun q hq => by
          change q ∈ [(tagSym, 6)] at hq
          rw [List.mem_singleton] at hq
          subst hq
          show (tagSym.eval _).toNat < 6
          rw [htag]
          exact ht6)
        (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) cE3 h)) .inr)
        hP3
    exact (from_ent3 hr hS hA3)
  · -- `n = 0` with a block: dead
    exfalso
    have h1 : (!(CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 30) (g 30)) (BitVec.ofNat 64 0))) =
      false := hc.1
    rw [and64, eq64, h30] at h1
    have h0 : (BitVec.ofNat 64 r.prog.length == BitVec.ofNat 64 0) = true := by
      revert h1
      cases (BitVec.ofNat 64 r.prog.length == BitVec.ofNat 64 0) <;> decide
    have := (ofNat_beq_zero (lt64 hN)).mp h0
    omega


/-- **From `calloc`'s return**: to the handler, with the cause, or to the first instruction's arm. -/
theorem from_ent2C (hr : r.Ok rt S) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState} (hA : r.At S ent2 (P2C rt s0 r) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ FreshRefusal rt (OnCallocWay r.k) s0 st' ∨ ∃ j, r.In S (arm j) (PArm rt r 0 j) st') st := by
  by_cases h0 : g 31 = 0
  · have hs := hA.p.2 h0
    rw [← hA.pc] at hs
    exact (null_way hr.1 hA h0).mono fun _ h ↦ .inl ⟨h.1, st, hs, on_way hA.pc (by decide +kernel), h.2⟩
  · exact (block_arm hr hS { hA with p := hA.p.1 } h0).mono fun _ ↦ .inr

end

public section

/-- **`Program::new`'s first allocation**: a stop of the handler on this path comes from the refusal of this `calloc`. -/
theorem firstAllocCause [Host] {rt : Runtime} {S Sc : Nat} (hcal : CallocSpec rt Sc) (hS : Sc + fsz ≤ S) : FirstAllocCause rt S := by
  intro s0 r hr hs0
  suffices h : Eventually (step1 Host.exe) (fun st ↦ (FreshRefusal rt (OnCallocWay r.k) s0 st ∨ (∃ j, r.In S (arm j) (PArm rt r 0 j) st) ∨ r.In S err (PErr rt r) st) ∨
      ¬ Runs Host.exe s0 st) ⟨r.m0, Host.addrOf r.k⟩ from
    (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) h).mono fun _ h ↦ h.1.resolve_right fun hn ↦ hn (hs0.trans h.2)
  have hpre := hr.2
  have hS0 : fsz ≤ S := by omega
  have hN := pre_len hpre
  have hA := (entry_at (k := r.k) hpre hS0).toRel (rel := rtRel r.σ0.own)
  let E := entry.envAt r.k (g0 r.m0) r.m0
  have hb2 : E.base 2 = reg r.m0 .rsi :=
    (Env.base_eq (show E.regions[2]? = some (g0 r.m0 4, 128) from rfl)).trans (hA.fixed.regs .rsi)
  have hx : E.load 2 16 8 = BitVec.ofNat 64 r.prog.length := by
    rw [cp_load hpre hb2 (fun _ _ => rfl) (by decide), pre_n hpre]
  have hcap := cap_eval hN hx
  have hrs : entry.rs.take 11 = baseRs := by decide
  refine At2.walk hr.1 hA wEnt ⟨trivial, trivial, rfl, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
      fun st' ⟨_, hc, _⟩ => ?_, trivial⟩
  · -- `n = 0`: to `err`
    have h0 : r.prog.length = 0 := by
      have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 2 16 8) (.load 2 16 8)) (.lit 0)).eval E =
        true := hc.1
      rw [n0_eval hx] at h1
      exact (ofNat_beq_zero (lt64 hN)).mp h1
    have hnil : r.prog = [] := List.eq_nil_of_length_eq_zero h0
    have herr : ∃ e, programNewE r.prog = .error e :=
      Valid.programNewE_err_n (by rw [hnil]; intro op h; cases h) fun ⟨hp, _⟩ => by
        have := Nat.pos_of_isPowerOfTwo hp
        omega
    refine .done _ (.inl (.inr (.inr ⟨_, hA.next (B := err) hm hpc (σ := σErr) (p := 11) (lim := limF)
      eErr (fresh2_none (le_of_eq rfl)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) cErr h)) .inr)
      ⟨herr, ?_⟩⟩)))
    show RtIn False rt r.σ0 r.m0 [] st'.data
    exact Err.RtIn.leaf hpre hS0 hA hrs (rtIn0 hr) hm (by decide) wErr
  · -- `n ≠ 0` and `128 n = 0`: dead
    exfalso
    have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 2 16 8) (.load 2 16 8)) (.lit 0)).eval E =
      false := hc.1
    have h2 : (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 (.load 2 16 8) (.lit 7))
      (.bin .shl .W64 (.load 2 16 8) (.lit 7))) (.lit 0)).eval E = true := hc.2.1
    rw [n0_eval hx] at h1
    rw [n128_eval hN hx] at h2
    have := (ofNat_beq_zero (mul_lt hN (le_refl _))).mp h2
    have h1' : r.prog.length ≠ 0 := fun h => by
      rw [(ofNat_beq_zero (lt64 hN)).mpr h] at h1
      cases h1
    omega
  · -- `calloc(128 n, 1)`
    have h2 : (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 (.load 2 16 8) (.lit 7))
      (.bin .shl .W64 (.load 2 16 8) (.lit 7))) (.lit 0)).eval E = false := hc.1
    rw [n128_eval hN hx] at h2
    have hn0 : r.prog.length ≠ 0 := fun h => by
      rw [(ofNat_beq_zero (mul_lt hN (le_refl _))).mpr (by omega)] at h2
      cases h2
    obtain ⟨hdf1, σ1, hB1⟩ := Err.RtIn.leaf hpre hS0 hA hrs (rtIn0 hr) hm (by decide) wCal
    have hrsp := Err.rsp_call hA (by decide) hm rspCal
    have hk0 : KeptRel (rtRel r.σ0.own) r.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hrdi : reg st'.data .rdi = BitVec.ofNat 64 (128 * r.prog.length) := by
      rw [show reg st'.data .rdi = _ from hm.regs .rdi _ rdiCal]
      show BinOp.apply .shl .W64 (E.load 2 16 8) (BitVec.ofNat 64 7) = _
      rw [hx, shl7_n hN]
    have hrsi : reg st'.data .rsi = BitVec.ofNat 64 1 := hm.regs .rsi _ rsiCal
    have hsz : (reg st'.data .rdi).toNat * (reg st'.data .rsi).toNat = 128 * r.prog.length := by
      rw [hrdi, hrsi, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (mul_lt hN (le_refl _)), Nat.mod_eq_of_lt (show 1 < 2 ^ 64 by decide),
        Nat.mul_one]
    have hPc : RtPre rt Sc σ1 st'.data ∧ 0 < (reg st'.data .rdi).toNat * (reg st'.data .rsi).toNat ∧
        st'.data.df = false :=
      ⟨rtPre_call hpre hS hB1.1 hk0 hrsp, by rw [hsz]; omega, hdf1⟩
    by_cases hr0 : Runs Host.exe s0 st'
    swap
    · exact .done _ (.inr hr0)
    refine Eventually.bind (At2.call (B := ent2) (P' := P2C rt s0 r) (H' := Hp r.σ0 r.m0) hA hm hpc
      (calloc_refused hcal σ1) ⟨hPc, (show (⟨st'.data, Kraken.label! "calloc"⟩ : MachineState) = st' by rw [← hpc.1]) ▸ hr0⟩ rfl (σ := σCal) (res := [(.rax, 31)]) (resM := []) (p := 11) (lim := limF)
      (clim := []) (cp := [])
      (Rc := fun a => σ1.own a ∨ scratch st'.data Sc a ∨ False ∨ (st'.data.dmem.get? a).isNone)
      chkCal ?_) fun st2 h2 => (from_ent2C hr hS0 h2).mono fun _ h => .inl (h.imp_right .inl)
    rintro st2 ⟨⟨⟨σ2, hal, hz⟩, hdf2⟩, href⟩
    have hpost := hal.1
    have hNG : NG r (gC σCal [(.rax, 31)] [] E st2.data) := by
      refine ⟨Nat.pos_of_ne_zero hn0, hx, ?_, ?_⟩
      · show BinOp.apply .shl .W64 (E.load 2 16 8) (BitVec.ofNat 64 4) = _
        rw [hx, shl4_n hN]
      · show BinOp.apply .shl .W64 (E.load 2 16 8) (BitVec.ofNat 64 7) = _
        rw [hx, shl7_n hN]
    refine ⟨Iv.rt_callEff hpre hS hA (by decide) (by decide) hm hrsp hB1.1 hpost.toFree (fun _ h => h.elim),
      (fun c hc => by cases hc), fresh2_none (le_of_eq rfl), (fun q hq => by cases hq),
      (fun q hq => by cases hq),
      fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 31)] []) (gC_gok _ _ _ _ _)
        covCal h)) (fun h => .inr (.inl h)), ⟨hNG, ?_⟩, fun h0 => hpc.2 ▸ href h0⟩
    rcases hal.2.1 with ⟨h0, -⟩ | ⟨h0, hH, halign, hl⟩
    · exact .inl h0
    · rw [hsz] at hH hl halign
      obtain ⟨-, hbytes⟩ := hz h0
      rw [hsz] at hbytes
      refine .inr ⟨h0, halign 3 (by decide)
          (show 2 ^ 3 ≤ 128 * r.prog.length by rw [show (2 : Nat) ^ 3 = 8 from rfl]; omega),
        Iv.rtIn_iff.mpr ⟨hdf2, σ2,
          (Iv.RtB.alloc hpre hS hB1 hk0 hrsp hpost hH (by omega) hl hal.2.2).1⟩, ?_⟩
      refine wordsAt_zeros ?_
      rw [show 8 * (r.prog.length <<< busBits) = 128 * r.prog.length by
        simp only [busBits, Nat.shiftLeft_eq]; omega]
      exact hbytes
  · -- the capacity check failed: dead under `n < 2^56`
    exfalso
    have h4 : capC.eval E = false := hc.1
    rw [hcap] at h4
    cases h4


end

#guard_axioms null_way
#guard_axioms firstAllocCause

end ProverX64V3Clmul.Shim.ProgramNew.Entry
