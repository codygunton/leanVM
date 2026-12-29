module

public import ProverX64V3Clmul.Runtime.StopIn
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Trace.Append.Body.MulResize
public import ProverX64V3Clmul.Trace.Append.Body.Tls
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Mul
public meta import ProverX64V3Clmul.Trace.Append.States

/-!
# The `MUL` table's job, from the resize's start (x86-64)

- `tab_to_jobR`: `mul_to_job` for a table's code `T` placed by `Tab.At`, its walks at a layout `Y` (`RszAs`, `CopyAs`);
  `tab_to_job`: with no register renamed (`Tab.RszOk`, `MalOk`, `Tab.CopyOk`).
- `mul_to_job`: from the resize's start (`RStart`, `.LBB507_114`, directive 0 of `mulTab.seg`), the function placed at `K0`
  (`Placed code K0`, which places `mulTab.seg`, `.fail`, `.rsv`, `.fail2`: `mulTab_at`), under `malloc`'s and
  `do_reserve_and_handle`'s contracts, `RowSet::append` reaches the job (`MJob`, `.LBB507_146`, directive 203) with the body's
  `AState` and `dst` (`DstOk`), R12 `X.tls`: with a chunk through `mul_resize` and the copy (`copy_spec_r12`, `mul_copyOk`),
  with none from the resize's end directly; or a stop (a chunk's allocation fails, `.LRowSetAppend_690`, or `dst`'s,
  `.LRowSetAppend_697`).
- `mul_job_words`: from the job, the job's words in the frame (`XWords`: `dst`'s `Vec` `{C, dp, C}` at `F + 104`, the closure's
  environment at `F + 136`, its address at `F + 96`), the task count in R15, to directive 214 (`cmpb $0, (%r12)`, `IN_TASK`'s
  test through R12), memory changed only in the job's words, R12 still `X.tls` (`MJobW`). Unlike `XOR`'s job, there is no call
  of `__tls_get_addr`: R12 holds the frame's word at `F + 8` (`RFacts.wtls`), loaded at `.LBB507_116` or `.LBB507_121`
  (`MRszEnd`) and kept by the allocation loop, the copy and the job's head.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open ProverX64V3Clmul.Runtime (AllocEnds ReserveStopFor GrowOneStopFor)
open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

set_option Elab.async false

-- The job's head, from `.LBB507_146` to `IN_TASK`'s test.
sym_walk mulJobW := run mulTab.seg (jumpTable mulTab.seg) [214] 203 frS

section
variable [Host]

/-- **At `MUL`'s job** (`.LBB507_146`, directive 203): `end`'s chunks, the body's `AState`, `dst` (`DstOk`); RSP the frame, RAX
`dst`, R13 the chunks' count, R12 the frame's word at `F + 8`. -/
@[expose] public def MJob (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 203) ∧ ∃ σ hc cp dp,
    AState rt S m0 K X σ hc cp (chunksOf X.E) (chunksOf X.E) st.data.dmem ∧ DstOk X σ hc cp dp st.data.dmem ∧
    reg st.data .rsp = X.F ∧ st.data.df = false ∧ reg st.data .rax = dp ∧
    reg st.data .r13 = BitVec.ofNat 64 (chunksOf X.E) ∧ reg st.data .r12 = X.tls

/-- **At a table's job, at the layout `Y`** (directive `Y.cc.job`): `MJob`, the registers read through `Y.c`, and R12 the frame's
word at `F + 8` only if the layout loads it (`Y.tls`). -/
@[expose] public def MJobR (Y : RszLay) (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + Y.cc.job) ∧ ∃ σ hc cp dp,
    AState rt S m0 K X σ hc cp (chunksOf X.E) (chunksOf X.E) st.data.dmem ∧ DstOk X σ hc cp dp st.data.dmem ∧
    reg (Y.c.view st.data) .rsp = X.F ∧ st.data.df = false ∧ reg (Y.c.view st.data) .rax = dp ∧
    reg (Y.c.view st.data) .r13 = BitVec.ofNat 64 (chunksOf X.E) ∧ (Y.tls = true → reg (Y.c.view st.data) .r12 = X.tls)

/-- **The job's words written** (directive 214, `IN_TASK`'s test): the job's state (`AState`, `dst`) at its memory `dJ`; from
there memory changed only in the job's words (or the call's stack, which the head does not write); the job's words (`XWords`);
RSP the frame, R13 the chunks' count, R12 the frame's word at `F + 8` (`IN_TASK`'s test reads through it), R15 the task count
(the tasks' `Vec`'s length at `F + 72`). -/
@[expose] public def MJobW (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 214) ∧ ∃ σ hc cp dp, ∃ dJ : DataMem,
    AState rt S m0 K X σ hc cp (chunksOf X.E) (chunksOf X.E) dJ ∧ DstOk X σ hc cp dp dJ ∧
    Kept dJ st.data.dmem ∧ SameOutside dJ st.data.dmem (fun q ↦ jobW X.F q ∨ callSt X.F S q) ∧
    XWords X.F (chunksOf X.E) dp st.data.dmem ∧ reg st.data .rsp = X.F ∧ st.data.df = false ∧
    reg st.data .r13 = BitVec.ofNat 64 (chunksOf X.E) ∧ reg st.data .r12 = X.tls ∧
    ∀ v, WordAt dJ (slot X.F 72) 8 v → reg st.data .r15 = BitVec.ofNat 64 v

end

public section

variable [Host]

/-- **A table's resize and copy, to the job**, or a stop: its code placed (`Tab.At`), its walks at the layout `Y` (`RszAs`,
`CopyAs`). -/
theorem tab_to_jobR {Stp : MachineState → Prop} [AllocEnds Stp] {T : Tab} {Y : RszLay} (hR : RszAs T Y) (hC : CopyAs Y.c T Y.cc) {k k1 k2 k3 : Nat} (hT : T.At k k1 k2 k3)
    (hfail : FailStops Stp T) {rt : Runtime} {S : Nat} (hmal : MallocSpec rt S)
    (hres : ReserveStopFor Stp coreReserveSym 24 8 rt S) {m0 : MachineData} {K : BitVec 64 → Prop}
    {X : RCtx} (hy : RHyp S X.F K X.hb) (hx : RFacts T X) (hi : RInit rt S m0 K X X.d0)
    {st : MachineState} (h : RStart k X st) :
    Eventually (step1 Host.exe) (fun st' ↦ MJobR Y k rt S m0 K X st' ∨ Stp st') st := by
  refine Eventually.bind (tab_resizeR (Stp := Stp) hR hfail hT.seg hT.rsv hmal hres hy hx hi h) fun st1 h1 ↦ ?_
  rcases h1 with ⟨σ, hc, cp, hs, hrsp, hdf, hr12, ⟨hpc, h0, hrbp, hr13⟩ | ⟨hpc, h0, hrax, hr13⟩⟩ | h1
  · refine (copy_specR (Stp := Stp) hC hT.seg hT.fail2 hmal hy
      ⟨hpc, h0, σ, hc, cp, hs, hrsp, hdf, hrbp, hr13⟩ rfl).mono fun st' h' ↦ h'.imp_left ?_
    rintro ⟨dp, hpc', σ', hc', cp', hcs, hrsp', hdf', hrax', hr13', -, hr12'⟩
    exact ⟨hpc', σ', hc', cp', dp, hcs.ast, hcs.dstOk', hrsp', hdf', hrax', hr13', fun hb ↦ hr12'.trans (hr12 hb)⟩
  · exact .done _ (.inl ⟨hpc, σ, hc, cp, BitVec.ofNat 64 8, hs, .none h0, hrsp, hdf, hrax, by rw [h0]; exact hr13, hr12⟩)
  · exact .done _ (.inr h1)

/-- `tab_to_jobR` for a table with no register renamed: its walks `Tab.RszOk`, `MalOk`, `Tab.CopyOk`. -/
theorem tab_to_job {Stp : MachineState → Prop} [AllocEnds Stp] {T : Tab} (hR : T.RszOk) (hM : MalOk T) (hC : T.CopyOk) {k k1 k2 k3 : Nat} (hT : T.At k k1 k2 k3)
    {rt : Runtime} {S : Nat} (hmal : MallocSpec rt S)
    (hres : ReserveStopFor Stp coreReserveSym 24 8 rt S) {m0 : MachineData} {K : BitVec 64 → Prop}
    {X : RCtx} (hy : RHyp S X.F K X.hb) (hx : RFacts T X) (hi : RInit rt S m0 K X X.d0)
    {st : MachineState} (h : RStart k X st) :
    Eventually (step1 Host.exe) (fun st' ↦ MJob k rt S m0 K X st' ∨ Stp st') st :=
  (tab_to_jobR (Stp := Stp) (hR.as hM) (tab_copyOk hC).as hT (hR.failStops (Stp := Stp) hT.fail) hmal hres hy hx hi h).mono fun _ h' ↦ h'.imp_left fun
    ⟨hpc, σ, hc, cp, dp, h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨hpc, σ, hc, cp, dp, h1, h2, h3, h4, h5, h6, h7 rfl⟩

/-- **`MUL`'s resize and copy, to the job** (`tab_to_job` at the `MUL` table's code), or a stop. -/
theorem mul_to_job {Stp : MachineState → Prop} [AllocEnds Stp] {K0 : Nat} (hcode : Placed code K0) {rt : Runtime} {S : Nat} (hmal : MallocSpec rt S)
    (hres : ReserveStopFor Stp coreReserveSym 24 8 rt S) {m0 : MachineData} {K : BitVec 64 → Prop}
    {X : RCtx} (hy : RHyp S X.F K X.hb) (hx : RFacts mulTab X) (hi : RInit rt S m0 K X X.d0)
    {st : MachineState} (h : RStart (K0 + b141Offset) X st) :
    Eventually (step1 Host.exe) (fun st' ↦ MJob (K0 + b141Offset) rt S m0 K X st' ∨ Stp st') st :=
  tab_to_job (Stp := Stp) mulTab_rszOk mulMalOk mulTab_copyOk (mulTab_at hcode) hmal hres hy hx hi h

/-- **A table's job's words**: from the job to `IN_TASK`'s test (directive 214), R12 kept, for a table's code `seg` whose walk
there is `MUL`'s (`hW`). -/
theorem tab_job_words {seg : List Directive}
    (hW : run seg (jumpTable seg) [214] 203 frS = run mulTab.seg (jumpTable mulTab.seg) [214] 203 frS)
    {k : Nat} (hp : Placed seg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} (hy : RHyp S X.F K X.hb) {st : MachineState} (h : MJob k rt S m0 K X st) :
    Eventually (step1 Host.exe) (MJobW k rt S m0 K X) st := by
  obtain ⟨hpc, σ, hc, cp, dp, hs, hd, hrsp, hdf, hrax, hr13, hr12⟩ := h
  have hF := hy.frame
  have hC64 : chunksOf X.E < 2 ^ 64 := by
    have := hs.capC
    have := hc.cap.isLt
    omega
  let env : Env := Env.ofMachine st.data [(X.F - 8#64, 176)]
  have hfm : Mapped st.data.dmem (X.F - 8#64) 176 := fun i hi ↦ (hs.rs.lowOk _ (frame_low hF hi)).1
  have hwf : env.WF := Env.wf_of ⟨⟨hfm, hF.noWrap⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hb0 : env.regions[0]? = some (X.F - 8#64, 176) := rfl
  have hm0 : Match env frS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8
    rw [hrsp, fb_add8]
  refine walk_then hp (hW.trans mulJobW) hwf.toWFRo ⟨trivial, trivial⟩ hpc hm0 ⟨?_, trivial⟩
  rintro ⟨d1, pc1⟩ ⟨hm1, -, hpc1⟩
  simp only [Stop.Ok] at hpc1
  subst hpc1
  have hwi : writesIn [0] mulJobW.S0 = true := by decide
  have hko : keepsOff 0 176 [(0, 8), (104, 136), (144, 160)] mulJobW.S0.mem = true := by decide
  have hk01 : Kept st.data.dmem d1.dmem := hm1.kept hwf
  have hpt : ∀ {x : Int} (o : Nat), x = ((o + 8 : Nat) : Int) → (Sym.ptr 0 x).eval env = slot X.F o :=
    fun o hx' ↦ ptr_slot X.F o hx'
  have hr13v : ((Sym.reg .r13).eval env).toNat = chunksOf X.E := by
    show (reg st.data .r13).toNat = _
    rw [hr13, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hC64]
  have w1 : XWords X.F (chunksOf X.E) dp d1.dmem := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := frame_write hm1 hb0 (o := 96) (by omega)
        (wroteAt_get (show wroteAt 0 (96 + 8) 8 (.ptr 0 144) mulJobW.S0.mem = true by decide))
      rwa [hpt (x := 144) 136 rfl] at this
    · have := frame_write hm1 hb0 (o := 104) (by omega)
        (wroteAt_get (show wroteAt 0 (104 + 8) 8 (.reg .r13) mulJobW.S0.mem = true by decide))
      rwa [hr13v] at this
    · have := frame_write hm1 hb0 (o := 112) (by omega)
        (wroteAt_get (show wroteAt 0 (112 + 8) 8 (.reg .rax) mulJobW.S0.mem = true by decide))
      rwa [show (Sym.reg .rax).eval env = dp from hrax] at this
    · have := frame_write hm1 hb0 (o := 120) (by omega)
        (wroteAt_get (show wroteAt 0 (120 + 8) 8 (.reg .r13) mulJobW.S0.mem = true by decide))
      rwa [hr13v] at this
    · have := frame_write hm1 hb0 (o := 136) (by omega)
        (wroteAt_get (show wroteAt 0 (136 + 8) 8 (.ptr 0 64) mulJobW.S0.mem = true by decide))
      rwa [hpt (x := 64) 56 rfl] at this
    · have := frame_write hm1 hb0 (o := 144) (by omega)
        (wroteAt_get (show wroteAt 0 (144 + 8) 8 (.ptr 0 112) mulJobW.S0.mem = true by decide))
      rwa [hpt (x := 112) 104 rfl] at this
  have hout : ∀ q, ¬ InRange (X.F - 8#64) 176 q → d1.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    get?_of_unwritten hm1 hwf.toWFRo (rs := [0]) hwi fun r' hr b sz hb hin ↦ by
      rw [List.mem_singleton] at hr
      subst hr
      rw [hb0] at hb
      cases hb
      exact hq hin
  refine .done _ ⟨rfl, σ, hc, cp, dp, st.data.dmem, hs, hd, hk01, fun q hq ↦ ?_, w1,
    (hm1.regs .rsp _ rfl).trans (fb_add8 X.F), hm1.df.trans hdf, (hm1.regs .r13 _ rfl).trans hr13,
    (hm1.regs .r12 _ rfl).trans hr12, fun v hv ↦ (hm1.regs .r15 _ rfl).trans (frame_load (o := 72) rfl rfl hv)⟩
  simp only [not_or] at hq
  obtain ⟨hj, hcs⟩ := hq
  by_cases hin : InRange (X.F - 8#64) 176 q
  · exact frame_same hm1 hwf.toWFRo hb0 (rs := []) hwi
      (P := fun i ↦ ∃ ab ∈ [((0 : Nat), (8 : Nat)), (104, 136), (144, 160)], ab.1 ≤ i ∧ i < ab.2)
      (fun i hi hP ↦ keepsOff_none hko hi fun ab hab h ↦ hP ⟨ab, hab, h⟩)
      (fun hin' hP ↦ (written_w hF hin' hP).elim hj hcs) (fun r' hr ↦ by cases hr)
  · exact hout q hin

/-- **`MUL`'s job's words** (`tab_job_words` at the `MUL` table's code). -/
theorem mul_job_words {k : Nat} (hp : Placed mulTab.seg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} (hy : RHyp S X.F K X.hb) {st : MachineState} (h : MJob k rt S m0 K X st) :
    Eventually (step1 Host.exe) (MJobW k rt S m0 K X) st :=
  tab_job_words rfl hp hy h

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.tab_to_jobR
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.tab_to_job
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_to_job
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.tab_job_words
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_job_words
