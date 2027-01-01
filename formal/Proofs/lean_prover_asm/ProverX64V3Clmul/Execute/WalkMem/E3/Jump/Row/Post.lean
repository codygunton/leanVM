module

public import ProverX64V3Clmul.Runtime.GrowOneAbort
public import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.RowWalks
public import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.Body
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.NewChunkCall
public import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.Model

/-!
# `walk::<Mem>`'s `Jump` handler (x86-64): the row and the branch

From the chunk test (3949, `AtRow`): the row count a multiple of `CHUNK`, the push into a new chunk
(`newChunkG`, 4002), else into the last one (`push_inChunkG`, 4023), both `Deref`'s at `jumpPush`, to
the branch 4051 (`PushOut`, `row_push`). There (`wBr`) `c`'s low lane zero goes to the back edge 5720 with the
model's not-taken step (`runOp_jump_go`): `OpPost`'s first branch (`branch`); else to the jump's
logarithms at 4053 (`AtJump`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Jump

open ProverX64V3Clmul.Runtime (GrowOneAbortFor)
open ProverX64V3Clmul.Runtime (AllocAbort FailStop)
open ProverAsm.Model.Trace (esCnt esBc cntBump readCountsN rowCounts countsOf rowCounts_one
  rowCounts_three esCnt_append esBc_append)

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E3
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail (reg_kept rsp_R PushOut RowOf3 FrameKept
  newChunkG push_inChunkG)
open LeanVM.Semantics (LeanIsaInstruction)
open ProverAsm.Model.Execute (emitOf Mem maxCells)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Runtime.X64.GrowOneCopies (drowVecGrowOneSym)

@[expose] public section

/-! ## The row count's test -/

/-- The `Jrow` table's row count's test (`movzwl 1640(%rsp)`; `test $16383`): its low 14 bits
zero. -/
theorem chunkTestJ_eval [Kraken.Labels] {env : Env} {n : Nat}
    (h : env.load 0 1648 2 = BitVec.ofNat 64 (n % 256 ^ 2)) :
    (SBool.cmp .eq .W32 (.bin .and .W32 (.un (.zext .W16) .W32 (.load 0 1648 2)) (.lit 16383))
      (.lit 0)).eval env = decide (n % chunkRows = 0) := by
  show CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (UnOp.apply (.zext .W16) .W32 (env.load 0 1648 2))
    (BitVec.ofNat 64 16383)) (BitVec.ofNat 64 0) = _
  rw [h]
  have e : n % 65536 % 4294967296 &&& 16383 = n % chunkRows := by
    rw [Nat.mod_eq_of_lt (a := n % 65536) (by omega),
      show (16383 : Nat) = 2 ^ 14 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_mod_of_dvd _ (by decide)]
  simp only [CmpOp.apply]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro he
    have := congrArg BitVec.toNat he
    simp [UnOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth] at this
    omega
  · intro he
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth]
    omega

variable [Host] {k : Nat} {c : Ctx} {s0 : LS} {L : Nat} {m0 : MachineData}

/-- **A leaf that wrote nothing**, RSP `R`: the cut carried. -/
theorem JRun.quiet (h0 : On c s0 L m0) {s : LS} {m : MachineData} (h : JRun c s0 L m0 s m)
    {m' : MachineData} (hd : m'.dmem = m.dmem) (hrsp : rspOf m' = c.R) (hdf : m'.df = m.df) :
    JRun c s0 L m0 s m' :=
  ⟨h.on.congr hd (hrsp.trans h.on.rsp.symm) hdf,
    Step.trans h0 h.on h.step (Step.of_fixed h.on (fun p hp ↦ by rw [hd]; exact hp)
      (W := fun _ ↦ False) (fun p _ ↦ by rw [hd]) (fun _ hp ↦ hp.elim)),
    fun p hp ↦ by rw [hd]; exact h.keeps p hp, hd ▸ h.pc, hd ▸ h.steps, hd ▸ h.count, h.same,
    fun n hn ↦ hd ▸ h.rowsW n hn⟩

omit [Host] in
/-- **The step's row**: a `JUMP`'s emit is on the `Jrow` table (`4`), its row of three counts; the
pc and `fp`. -/
theorem emit_jump {oc od of : Nat}
    (hins : OpIns (.jump oc od of) (ProverAsm.Model.Trace.insAt c.prog s0.r.pc))
    (hpc : s0.r.pc < 2 ^ 32) (hfp : s0.r.fp < 2 ^ 32) :
    tableOf (emitOf c.prog s0.mem s0.r (.jump oc od of)).ins = 4 ∧
      RowOf3 (emitOf c.prog s0.mem s0.r (.jump oc od of)) ∧
      (emitOf c.prog s0.mem s0.r (.jump oc od of)).pc.toNat = s0.r.pc ∧
      (emitOf c.prog s0.mem s0.r (.jump oc od of)).fp.toNat = s0.r.fp := by
  obtain ⟨a, b, c', hI⟩ : ∃ a b c', (emitOf c.prog s0.mem s0.r (.jump oc od of)).ins =
      .jump a b c' := by
    revert hins
    simp only [emitOf]
    cases ProverAsm.Model.Trace.insAt c.prog s0.r.pc <;> simp [OpIns]
  refine ⟨by rw [hI]; rfl, ⟨by rw [hI]; rfl, fun cs br hcs ↦ ?_⟩, ?_, ?_⟩
  · simp only [rowFields, hI]
    match cs, hcs with
    | [_, _, _], _ => rfl
  · simp only [emitOf]; exact Nat.mod_eq_of_lt hpc
  · simp only [emitOf]; exact Nat.mod_eq_of_lt hfp

/-- **`Jump`'s cut at its push**. -/
theorem JRun.pushRun {s : LS} {m : MachineData} (h : JRun c s0 L m0 s m) : PushRun c s0 L m0 s m :=
  ⟨h.on, h.step, h.keeps, h.pc, h.steps, h.same⟩

omit [Host] in
/-- The `Jrow` table's address. -/
theorem rows4 (c : Ctx) : c.rows + BitVec.ofNat 64 (32 * 4) = c.slot 1616 := by
  simp only [Ctx.rows, Ctx.slot, BitVec.add_assoc]; rfl

/-- **The row** (3949 to 4051): from `AtRow`, the step's row pushed into the `Jrow` table (a new
chunk or the last one), its counts the three reads' (`48(%rsp)`, `448(%rsp)`, R12), the steps'; the
branch (`PushOut`), or a stop. -/
theorem row_push (hpl : Placed ExecuteMem.code k) (hmal : MallocSpec c.rt c.S)
    (hgo : GrowOneAbortFor drowVecGrowOneSym 24 8 c.rt c.S) {oc od of : Nat}
    (hpre : OpPre c s0 L (.jump oc od of) m0) {s : LS} {m : MachineData}
    (hA : AtRow c s0 L m0 oc od of s m) :
    Eventually (step1 Host.exe) (fun st ↦
      PushOut c k jumpPush s0 L m0 m (emitOf c.prog s0.mem s0.r (.jump oc od of)) s.mem st ∨ AllocAbort st)
      ⟨m, Host.addrOf (k + 3949)⟩ := by
  have h0 := hpre.on
  have hon := hA.run.on
  have hrh : s.rh = s0.rh := hA.run.same.2.2.2.1
  have hwf : (c.env m [] [] 0).WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hm : Match (c.env m [] [] 0) sNone m :=
    hon.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨n, hn⟩ := hon.rowsAt (j := 4) (by decide)
  rw [rows4, hrh] at hn
  have hsl : ∀ o : Nat, c.slot 1616 + BitVec.ofNat 64 o = c.slot (1616 + o) := fun o ↦
    (c.slot_shift 1616 o).symm
  have hcount : WordAt m.dmem (c.slot 1640) 8 n := by
    have := hn.2.1; rwa [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, hsl] at this
  have hfpW : WordAt m.dmem (c.slot 92) 4 s0.r.fp := hA.run.same.1 ▸ hon.held.fp
  obtain ⟨htab, he3, hepc, hefp⟩ := emit_jump (c := c) (s0 := s0) hA.op.ins (E1.wordAt_lt hA.run.pc)
    (E1.wordAt_lt hfpW)
  have htest := chunkTestJ_eval (env := c.env m [] [] 0) (n := n)
    (slot_load (o := 1640) (wordAt_low (n := 2) (m := 6) hcount))
  obtain ⟨⟨t0m, t0r⟩, ⟨t1m, t1r⟩⟩ := tLeaves
  have t0r' := leafRegs_spec t0r
  have t1r' := leafRegs_spec t1r
  -- The row's counts: the three reads' (`48(%rsp)`, `448(%rsp)`, R12), the steps'.
  have hle := hA.op.cnt.1
  have hle1 := hle.read (s0.r.fp + oc)
  have hle2 := hle1.read (s0.r.fp + od)
  have e1 := Xor.counts_le_read hle (s0.r.fp + oc)
  have e2 := Xor.counts_le_read hle1 (s0.r.fp + od)
  have hcs := hA.op.cnt.2.1
  have hst := hA.op.cnt.2.2.2
  have hm32 : ProverAsm.Model.Execute.maxSteps = 134217728 := by decide
  rw [hm32] at hst
  have hu0 : (s0.mem.read (s0.r.fp + oc)).2.1 < 2 ^ 32 := by
    rw [read_count_cnt]; have := hle (s0.r.fp + oc); show (s0.mem.cells (s0.r.fp + oc)).count < _; omega
  have hu1 : (readD s0.mem (s0.r.fp + oc) (s0.r.fp + od)).2.1 < 2 ^ 32 := by
    show ((s0.mem.read (s0.r.fp + oc)).2.2.read (s0.r.fp + od)).2.1 < _
    rw [read_count_cnt]
    have := hle1 (s0.r.fp + od)
    show ((s0.mem.read (s0.r.fp + oc)).2.2.cells (s0.r.fp + od)).count < _
    omega
  have hu2 : (readF s0.mem (s0.r.fp + oc) (s0.r.fp + od) (s0.r.fp + of)).2.1 < 2 ^ 32 := by
    show (((s0.mem.read (s0.r.fp + oc)).2.2.read (s0.r.fp + od)).2.2.read (s0.r.fp + of)).2.1 < _
    rw [read_count_cnt]
    have := hle2 (s0.r.fp + of)
    show (((s0.mem.read (s0.r.fp + oc)).2.2.read (s0.r.fp + od)).2.2.cells (s0.r.fp + of)).count <
      _
    omega
  have mkC : ∀ {S : SState} {st1 : MachineState}, Match (c.env m [] [] 0) S st1.data →
      S.mem = [] → S.reg .r12 = some (.reg .r12) →
      jumpPush.CountsAt c st1.data (s0.mem.read (s0.r.fp + oc)).2.1
        (readD s0.mem (s0.r.fp + oc) (s0.r.fp + od)).2.1
        (readF s0.mem (s0.r.fp + oc) (s0.r.fp + od) (s0.r.fp + of)).2.1
        (s0.r.bytecodeCount s0.r.pc - 1) := by
    intro S st1 hm1 hmem h12
    have hd : st1.data.dmem = m.dmem := hm1.dmem_eq_ro hwf hmem
    refine ⟨by rw [hd]; exact hA.n48, fun h ↦ by simp [jumpPush] at h, fun o ho ↦ ?_,
      (reg_kept hm1 h12).trans hA.r12, by rw [hd]; exact hA.run.count, hu0, hu1, hu2,
      hpre.bc_prev.2⟩
    simp [jumpPush] at ho
    subst ho
    rw [hd]; exact hA.n448
  have hL : jumpPush.Low := ⟨by decide, fun o h ↦ by simp [jumpPush] at h; omega⟩
  have hcsE : [(s0.mem.read (s0.r.fp + oc)).2.1, (readD s0.mem (s0.r.fp + oc) (s0.r.fp + od)).2.1,
      (readF s0.mem (s0.r.fp + oc) (s0.r.fp + od) (s0.r.fp + of)).2.1] =
      rowCounts (emitOf c.prog s0.mem s0.r (.jump oc od of)) (esCnt s0.es) := by
    rw [← hpre.rows.1, rowCounts_three he3.1 rfl]
    simp only [readF, readD, read_count_cnt, read_cnt]
  have hbrE : s0.r.bytecodeCount s0.r.pc - 1 =
      esBc s0.es (emitOf c.prog s0.mem s0.r (.jump oc od of)).pc.toNat := by
    rw [hepc]; exact hpre.bc_prev.1
  -- At a leaf that wrote nothing: the cut, the rows, `PushOut` back at `m`.
  have quiet : ∀ {S : SState} {st1 : MachineState}, Match (c.env m [] [] 0) S st1.data →
      S.mem = [] → S.reg .rsp = some (.ptr 0 8) → S.reg .rbp = some (.reg .rbp) →
      JRun c s0 L m0 s st1.data ∧ st1.data.dmem = m.dmem ∧ reg st1.data .rbp = reg m .rbp ∧
        RowsAt st1.data.dmem (c.slot 1616) (tableHdr s0.rh 4) n ∧
        ∀ {R' : MachineState → Prop}, (∀ st, PushOut c k jumpPush s0 L m0 st1.data
          (emitOf c.prog s0.mem s0.r (.jump oc od of)) s.mem st → R' st) →
          ∀ st, PushOut c k jumpPush s0 L m0 st1.data (emitOf c.prog s0.mem s0.r (.jump oc od of)) s.mem st →
            R' st := by
    intro S st1 hm1 hmem hrsp hrbp
    have hd : st1.data.dmem = m.dmem := hm1.dmem_eq_ro hwf hmem
    exact ⟨hA.run.quiet h0 hd (rsp_R hm1 hrsp) hm1.df, hd, reg_kept hm1 hrbp, hd ▸ hn,
      fun hR st hP ↦ hR st hP⟩
  -- `PushOut` from a machine of `m`'s memory and RBP.
  have back : ∀ {m1 : MachineData}, m1.dmem = m.dmem → reg m1 .rbp = reg m .rbp → ∀ st,
      PushOut c k jumpPush s0 L m0 m1 (emitOf c.prog s0.mem s0.r (.jump oc od of)) s.mem st ∨ AllocAbort st →
      PushOut c k jumpPush s0 L m0 m (emitOf c.prog s0.mem s0.r (.jump oc od of)) s.mem st ∨ AllocAbort st := by
    rintro m1 hd hb st (⟨hpc, hk, hf, hr, s', a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ | h)
    · exact .inl ⟨hpc, hk, fun p hp ht ↦ (hf p hp ht).trans (by rw [hd]), hr.trans hb, s', a1, a2, a3, a4, a5, a6, a7, a8, a9, fun n hn ↦ a10 n (by rw [hd]; exact hn)⟩
    · exact .inr h
  refine walk_then hpl wT hwf ⟨trivial, trivial, trivial⟩ rfl hm
    ⟨fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, trivial⟩
  · -- A multiple of `CHUNK`: a new chunk.
    have hz : n % chunkRows = 0 := by have := htest.symm.trans hc.1; simpa using this
    obtain ⟨hrun, hd, hrbp, hrows, -⟩ := quiet hm1 t0m (t0r' (.rsp, .ptr 0 8) (by simp))
      (t0r' (.rbp, .reg .rbp) (by simp))
    rw [state_eta hpc1]
    exact (newChunkG newChunkWalks_jump rowWalks_jump (by decide) rfl rfl hmal hgo hpl h0 hrun.pushRun
      (by rw [show tableAddr c jumpPush.j = c.slot 1616 from rows4 c]; exact hrows) hz htab he3
      hepc hefp hL (mkC hm1 t0m (t0r' (.r12, .reg .r12) (by simp))) hcsE hbrE).mono (back hd hrbp)
  · -- Else the last chunk.
    have hz : n % chunkRows ≠ 0 := by have := htest.symm.trans hc.1; simpa using this
    obtain ⟨hrun, hd, hrbp, hrows, -⟩ := quiet hm1 t1m (t1r' (.rsp, .ptr 0 8) (by simp))
      (t1r' (.rbp, .reg .rbp) (by simp))
    have hptr : reg st1.data .r14 = (tableHdr s0.rh 4).outer.ptr := by
      have := hn.1.2.1
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, hsl] at this
      have hl : (c.env m [] [] 0).load 0 1632 8 = BitVec.ofNat 64 (tableHdr s0.rh 4).outer.ptr.toNat :=
        slot_load (o := 1624) this
      refine (hm1.regs .r14 _ (t1r' (.r14, .load 0 1632 8) (by simp))).trans ?_
      show (c.env m [] [] 0).load 0 1632 8 = _
      rw [hl]
      simp
    have hlen : reg st1.data .rbx = BitVec.ofNat 64 (tableHdr s0.rh 4).chunks.length := by
      refine (hm1.regs .rbx _ (t1r' (.rbx, .load 0 1640 8) (by simp))).trans ?_
      have := hn.1.2.2.1
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, hsl] at this
      exact slot_load (o := 1632) this
    rw [state_eta hpc1]
    exact (push_inChunkG rowWalks_jump (by decide) rfl hpl h0 hrun.pushRun hrows hz hptr hlen htab he3
      hepc hefp (mkC hm1 t1m (t1r' (.r12, .reg .r12) (by simp))) hcsE hbrE).mono (back hd hrbp)

/-! ## The branch -/

/-- **At the jump's logarithms** (4053): the three words in `K`, `c`'s low limb nonzero; the loop
in `s'` past the reads and the row's push, a `Step` from the entry, the fixed locals kept; `d`'s low
lane in RBP, `f`'s at `128(%rsp)`; the pc's `u32` and the step count as at the entry. -/
structure AtJump (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (oc od of : Nat)
    (m : MachineData) : Prop where
  op : JOp c s0 oc od of
  kc : InK (s0.mem.read (s0.r.fp + oc)).1
  kd : InK (readD s0.mem (s0.r.fp + oc) (s0.r.fp + od)).1
  kf : InK (readF s0.mem (s0.r.fp + oc) (s0.r.fp + od) (s0.r.fp + of)).1
  c0 : (s0.mem.read (s0.r.fp + oc)).1.c0 ≠ 0
  keeps : KeepsSlots c m0 m
  on : ∃ s' : LS, On c s' L m ∧ Step c s0 s' [] m0 m ∧
    s'.mem = (readF s0.mem (s0.r.fp + oc) (s0.r.fp + od) (s0.r.fp + of)).2.2 ∧ s'.r = s0.r ∧
    s'.ks = s0.ks ∧ s'.es = s0.es ++ [emitOf c.prog s0.mem s0.r (.jump oc od of)] ∧ s'.hk = s0.hk
  rbp : reg m .rbp = BitVec.ofNat 64 (readD s0.mem (s0.r.fp + oc) (s0.r.fp + od)).1.c0.lane.toNat
  f128 : WordAt m.dmem (c.slot 128) 8
    (readF s0.mem (s0.r.fp + oc) (s0.r.fp + od) (s0.r.fp + of)).1.c0.lane.toNat
  pc : WordAt m.dmem (c.slot 20) 4 s0.r.pc
  steps : WordAt m.dmem (c.slot 1232) 8 s0.r.steps

omit [Host] in
/-- The counts past three reads: at most three more. -/
theorem counts_read3 {x : Mem GPow} (h : x.CountsLe) (a b f : Nat) :
    (readF x a b f).2.2.CountsLe ∧ (readF x a b f).2.2.counts ≤ x.counts + 3 := by
  have h1 := h.read a
  have h2 := h1.read b
  refine ⟨h2.read f, ?_⟩
  have e1 := Xor.counts_le_read h a
  have e2 := Xor.counts_le_read h1 b
  have e3 := Xor.counts_le_read h2 f
  show (((x.read a).2.2.read b).2.2.read f).2.2.counts ≤ _
  omega

/-- **The branch** (4051): `c`'s low lane (`96(%rsp)`) zero, the back edge 5720 with the model's
step (`OpPost`'s first branch); else on to 4053 (`AtJump`). -/
theorem branch (hpl : Placed ExecuteMem.code k) {oc od of : Nat}
    (hpre : OpPre c s0 L (.jump oc od of) m0) {s : LS} {m : MachineData}
    (hA : AtRow c s0 L m0 oc od of s m) {st : MachineState}
    (hP : PushOut c k jumpPush s0 L m0 m (emitOf c.prog s0.mem s0.r (.jump oc od of)) s.mem st)
    (taken : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 4053) →
      AtJump c s0 L m0 oc od of st'.data →
      Eventually (step1 Host.exe) (OpPost c k s0 L (.jump oc od of) m0) st') :
    Eventually (step1 Host.exe) (OpPost c k s0 L (.jump oc od of) m0) st := by
  obtain ⟨hpc, hk, hfk, hrbp, s', hon, hst, hmem, hr, hks, hes, hhk, hrdi, h1232, -⟩ := hP
  have hnw := hon.frame_noWrap
  have hc96 : WordAt st.data.dmem (c.slot 96) 8 (s0.mem.read (s0.r.fp + oc)).1.c0.lane.toNat :=
    hfk.slotWord (by decide) hnw (o := 96) (by decide) (by decide) (by decide) hA.c96
  have hwf : (c.env st.data [] [] 0).WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hm : Match (c.env st.data [] [] 0) sNone st.data :=
    hon.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  have hzE : (SBool.cmp .eq .W64 (.load 0 104 8) (.lit 0)).eval (c.env st.data [] [] 0) =
      decide ((s0.mem.read (s0.r.fp + oc)).1.c0 = 0) := by
    show CmpOp.apply .eq .W64 ((c.env st.data [] [] 0).load 0 104 8) (BitVec.ofNat 64 0) = _
    rw [slot_load (o := 96) hc96]
    simp only [K_eq_zero_iff, CmpOp.apply, low_W64]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj,
      E1.toNat_ofNat_lt (UInt64.toNat_lt _)]
    rfl
  obtain ⟨bm, brsp, brdi, brbp⟩ := lBr
  refine walk_then hpl wBr hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, trivial⟩
  all_goals
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro hwf bm
    have hon1 : On c s' L st1.data := hon.congr hd ((rsp_R hm1 brsp).trans hon.rsp.symm) hm1.df
    have hst1 : Step c s0 s' [] m0 st1.data := Step.trans hpre.on hon hst
      (Step.of_fixed hon (fun p hp ↦ by rw [hd]; exact hp) (W := fun _ ↦ False)
        (fun p _ ↦ by rw [hd]) (fun _ hp ↦ hp.elim))
    have hk1 : KeepsSlots c m0 st1.data := fun p hp ↦ by rw [hd]; exact hk p hp
  · -- `c`'s low limb zero: the back edge.
    have hz : (s0.mem.read (s0.r.fp + oc)).1.c0 = 0 := by
      have := hzE.symm.trans hc.1; simpa using this
    have hop := hA.op
    have hrun := runOp_jump_go c.plan s0.ks s0.mem s0.r oc od of hop.lt.1 hop.lt.2.1 hop.lt.2.2
      hA.kc hA.kd hA.kf
    rw [ite_eq_right_of_eq_false _ _ (by simpa using hz)] at hrun
    obtain ⟨hle', hc'⟩ := counts_read3 hop.cnt.1 (s0.r.fp + oc) (s0.r.fp + od) (s0.r.fp + of)
    have hfp : s0.r.fp < 2 ^ 32 := E1.wordAt_lt hpre.on.held.fp
    refine .done _ (.inl ⟨hk1, .inl ⟨{ s' with r := { s'.r with pc := s0.r.pc + 1 } },
      hon1.withPc (s0.r.pc + 1), hst1.withR { s'.r with pc := s0.r.pc + 1 }, ?_, hes, hpc1,
      (reg_kept hm1 brdi).trans hrdi, by rw [hr], by rw [hr]; exact hfp,
      wordAt_keep h1232 fun p _ ↦ by rw [hd], ?_⟩⟩)
    · rw [hrun, hmem, hA.mem, hr, hks]; rfl
    · refine ⟨by rw [hmem, hA.mem]; exact hle', ?_, fun i ↦ ?_⟩
      · show s'.mem.counts ≤ 30 * (s0.r.steps + 1)
        rw [hmem, hA.mem]
        have := hop.cnt.2.1
        omega
      · show s'.r.bytecodeCount i ≤ s0.r.steps + 1
        rw [hr]; exact hop.cnt.2.2.1 i
  · -- Else the jump's logarithms.
    have hnz : (s0.mem.read (s0.r.fp + oc)).1.c0 ≠ 0 := by
      have := hzE.symm.trans hc.1; simpa using this
    exact taken st1 hpc1 ⟨hA.op, hA.kc, hA.kd, hA.kf, hnz, hk1,
      ⟨s', hon1, hst1, hmem.trans hA.mem, hr, hks, hes, hhk⟩,
      (reg_kept hm1 brbp).trans (hrbp.trans hA.rbp),
      hd ▸ hfk.slotWord (by decide) hnw (o := 128) (by decide) (by decide) (by decide) hA.f128,
      hd ▸ hfk.slotWord (by decide) hnw (o := 20) (by decide) (by decide) (by decide) hA.run.pc,
      hd ▸ h1232⟩

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Jump
