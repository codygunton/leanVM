module

public import ProverX64V3Clmul.Execute.WalkMem.Fails
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.BackQuotKit
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.BackQuotWalks
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.BackTests
public import ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs.Get
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `Xor`/`Mul` handler (x86-64): the back-solve's quotient

`quotOk`: from `AtSolve` (`5384`) the walk `qK` reads the known operand `k`'s word (its cell
covered: `k` is written). Zero: `ExecError::new(BackSolveThroughZero)` and the error exit
(`quot_zero`, `E4.Deref.err_exit`). Else (`quot_prod`): `m = φ(k) · φ²(k)` (`qB`), the norm's
`c0` and `F64::inv` of it (`qC`, the call as one on the `Mem` that leaves it), `t = m · n⁻¹`
(`qD`), the quotient `c · t` (`qQ`) at `1024(%rsp)`, `720(%rsp)` and RBX, whose value is
`quotOf` (`quot_toE`); then the unknown operand's cover test and `Mem::grow` (`grow_put`) to the
put (`6292`, `AtQPut`).

`F64::inv`'s contract (`InvPre`, `InvPost`) and its stack within the callees' `S` are hypotheses.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Xor

open ProverX64V3Clmul.Runtime (AllocAbort FailStop)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegRun (pageCells cellAddr)
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail (rsp_R rsp_call reg_ma reg_kept atR atR_rsp
  grow_used)
open ProverAsm.FieldE (F192 mul mulBase inv64)
open ProverAsm.Model.Execute (Op maxCells Mem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s0 : LS} {L : Nat} {m0 : MachineData} {a b cc : Nat}

/-! ## The operands -/

omit [Host] in
/-- The known operand is written. -/
theorem knownOf_written {x : Mem GPow} {aa ab : Nat} (h : x.isWritten aa ≠ x.isWritten ab) :
    x.isWritten (knownOf x aa ab) = true := by
  unfold knownOf
  cases ha : x.isWritten aa
  · rw [ha] at h
    cases hb : x.isWritten ab
    · exact absurd hb.symm h
    · simpa [ha] using hb
  · simp [ha]

omit [Host] in
/-- A written cell is covered. -/
theorem lt_of_written {x : Mem GPow} {i : Nat} (h : x.isWritten i = true) : i < x.used := by
  by_contra hge
  rw [isWritten_ge (Nat.le_of_not_lt hge)] at h
  exact absurd h (by decide)

omit [Host] in
theorem knownOf_lt {x : Mem GPow} {aa ab : Nat} (ha : aa < maxCells) (hb : ab < maxCells) :
    knownOf x aa ab < maxCells := by
  unfold knownOf; split <;> assumption

omit [Host] in
theorem unknownOf_lt {x : Mem GPow} {aa ab : Nat} (ha : aa < maxCells) (hb : ab < maxCells) :
    unknownOf x aa ab < maxCells := by
  unfold unknownOf; split <;> assumption

omit [Host] in
/-- A covered cell's word, the cell's. -/
theorem word_cell {x : Mem GPow} {i : Nat} (h : i < x.used) : x.word i = (x.cells i).word :=
  E2.FieldLimbs.word_of_lt h

/-- **The quotient's put's facts that the machine keeps**: the registers RBP, R12, R13, R14, R15
and the slots `96`, `112`, `128`. -/
structure QKeep (c : Ctx) (s0 : LS) (a b cc : Nat) (m : MachineData) : Prop where
  t96 : WordAt m.dmem (c.slot 96) 4 (unknownOf s0.mem (s0.r.fp + a) (s0.r.fp + b))
  rbp : reg m .rbp = BitVec.ofNat 64 (s0.r.fp + a)
  r14 : reg m .r14 = BitVec.ofNat 64 (s0.r.fp + a)
  r12 : reg m .r12 = BitVec.ofNat 64 (s0.r.fp + b)
  r13 : reg m .r13 = BitVec.ofNat 64 (s0.r.fp + b)
  tag : TagR15 false m
  c128 : WordAt m.dmem (c.slot 128) 8 (s0.r.fp + cc)
  c112 : WordAt m.dmem (c.slot 112) 8 (s0.r.fp + cc)

omit [Host] in
/-- `QKeep` carried by kept registers and slots. -/
theorem QKeep.next {m m' : MachineData} (h : QKeep c s0 a b cc m)
    (hr : ∀ x ∈ keepQ, reg m' x = reg m x)
    (hs : ∀ {o n v : Nat}, o ∈ [96, 112, 128] → n ≤ 8 → 0 < n →
      WordAt m.dmem (c.slot o) n v → WordAt m'.dmem (c.slot o) n v) : QKeep c s0 a b cc m' where
  t96 := hs (by simp) (by decide) (by decide) h.t96
  rbp := (hr .rbp (by simp [keepQ])).trans h.rbp
  r14 := (hr .r14 (by simp [keepQ])).trans h.r14
  r12 := (hr .r12 (by simp [keepQ])).trans h.r12
  r13 := (hr .r13 (by simp [keepQ])).trans h.r13
  tag := by unfold TagR15; rw [hr .r15 (by simp [keepQ])]; exact h.tag
  c128 := hs (by simp) (by decide) (by decide) h.c128
  c112 := hs (by simp) (by decide) (by decide) h.c112

omit [Host] in
/-- A slot of `[96, 112, 128]` lies in the frame. -/
theorem slot_qkeep {o n : Nat} (ho : o ∈ [96, 112, 128]) (hn : n ≤ 8) : o + 8 + n ≤ frameBytes := by
  have : frameBytes = 2696 := rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  omega

/-! ## The zero -/

/-- **`k`'s word zero** (`7974`): `ExecError::new(BackSolveThroughZero)`, then the error exit. -/
theorem quot_zero (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) (h0 : On c s0 L m0) {st : MachineState}
    (hrun : XRun c s0 L m0 s0 st.data) (hop : XOp c s0 false a b cc)
    (hwc : s0.mem.isWritten (s0.r.fp + cc) = true)
    (hwne : s0.mem.isWritten (s0.r.fp + a) ≠ s0.mem.isWritten (s0.r.fp + b))
    (hz : s0.mem.word (knownOf s0.mem (s0.r.fp + a) (s0.r.fp + b)) = 0)
    (hpc : st.pc = Host.addrOf (k + 7974)) :
    Eventually (step1 Host.exe) (fun st' ↦ XErr c k s0 L m0 false a b cc st' ∨ FailStop (OpFails c s0 (arithOp false a b cc) ∧ c.Wide) st') st := by
  have hon := hrun.on
  have hwf : (c.env st.data [] [] (Host.addrOf (k + 7982)).toBitVec).WFRo :=
    hon.env_wf (by simp) (by simp) (by simp)
  have hm : Match (c.env st.data [] [] (Host.addrOf (k + 7982)).toBitVec) sNone st.data :=
    hon.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  have hprog : WordAt st.data.dmem (c.slot 40) 8 c.ph.program.toNat :=
    hon.slot (w := (40, 8, c.ph.program.toNat)) (by simp [slotWords])
  have hrunOp : ProverAsm.Model.Execute.runOp c.plan s0.ks s0.mem s0.r (arithOp false a b cc) =
      .error .backSolveThroughZero := by
    rw [runOp_arith, runArith_mul_zero _ _ _ _ _ hop.ltA hop.ltB hop.ltC hwc hwne hz]
    rfl
  refine walk_then hpl qZ hwf ⟨rfl, trivial⟩ hpc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  refine (E4.Deref.err_exit hpl hS hbaby qZ_leaf (by decide) (by decide) (by decide) qZR' qZR_ret
    hon hm1 hpc1 hprog).mono ?_
  rintro st' (⟨hpc', kl, s', eb, hon', hstep, herr, hfresh, -⟩ | hstop)
  · exact .inl ⟨fun p hp ↦ (kl p (.inl hp)).trans (hrun.keeps p hp), hpc', s', eb,
      .backSolveThroughZero, hon', Step.trans h0 hon hrun.step hstep, herr, hfresh, hrunOp⟩
  · exact .inr (hstop.with ⟨_, hrunOp⟩)

/-! ## The cover test of the unknown operand -/

/-- **`Mem::grow(ma, t)`** (`.LBB484_1011`, 6886), `t` at `48(%rsp)` at or past `used`: at the put
(`6292`) the loop with the `Mem` grown (the runtime and the headers perhaps changed), a step, RBX
and the quotient's registers and the frame above `R` kept; or a stop. -/
theorem grow_put (hpl : Placed ExecuteMem.code k) (hg : MemGrowSpec c.rt c.S)
    {s : LS} {st1 : MachineState} (hon1 : On c s L st1.data)
    (hpc1 : st1.pc = Host.addrOf (k + 6886)) {t : Nat} (ht : t < 2 ^ 32)
    (h48 : WordAt st1.data.dmem (c.slot 48) 8 t) (hge : s.mem.used ≤ t) {R : MachineState → Prop} {F : Prop}
    (hstop : ∀ st, FailStop F st → Eventually (step1 Host.exe) R st)
    (cont : ∀ st4 : MachineState, st4.pc = Host.addrOf (k + 6292) →
      ∀ (σ' : RtState) (hm' : MemHdrs) (tb' : Option Hints.GPowHdr),
      On c { s with σ := σ', mem := s.mem.grow t, hm := hm', tb := tb' } L st4.data →
      Step c s { s with σ := σ', mem := s.mem.grow t, hm := hm', tb := tb' } [] st1.data st4.data →
      (∀ x ∈ Reg64.rbx :: keepQ, reg st4.data x = reg st1.data x) →
      (∀ p, InRange c.R walkFrame p → st4.data.dmem.get? p = st1.data.dmem.get? p) →
      Eventually (step1 Host.exe) R st4) :
    Eventually (step1 Host.exe) R st1 := by
  have hwfG : (c.env st1.data [] [] (Host.addrOf (k + 6890)).toBitVec).WFRo :=
    hon1.env_wf (by simp) (by simp) (by simp)
  have hmG : Match (c.env st1.data [] [] (Host.addrOf (k + 6890)).toBitVec) sNone st1.data :=
    hon1.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨⟨hwG, hfG, hrspG, hrdiG, hrsiG, hkG⟩, ⟨hmemR, hrspR, hkR⟩⟩ := qG_leaves
  have hcs : ∀ x ∈ Reg64.rbx :: keepQ, calleeSaved x = true := by decide
  refine walk_then hpl qG hwfG ⟨rfl, trivial⟩ hpc1 hmG ⟨fun st2 ⟨hm2, _, hpc2⟩ ↦ ?_, trivial⟩
  obtain ⟨honv, hstv, hfrv⟩ := hon1.retLeaf hwfG hm2 hwG hfG (m' := atR c st2.data) rfl rfl
    (atR_rsp _)
  have hk2 : ∀ x ∈ Reg64.rbx :: keepQ, reg st2.data x = reg st1.data x := fun x hx ↦
    reg_kept hm2 (hkG x hx)
  have hrsi : reg st2.data .rsi = BitVec.ofNat 64 t := by
    show st2.data.regs.get64 .rsi = _
    rw [hm2.regs .rsi _ hrsiG]
    exact E3.slot_load (o := 48) h48
  refine honv.growCall hg hpc2 rfl (hm2.df.trans hon1.df) (rsp_call hm2 hrspG)
    (reg_ma hm2 hrdiG) hrsi ht hge hstop fun st3 hpc3 σ' hm' tb' hon3 hst3 hcs3 hfr3 ↦ ?_
  have hwf3 : (c.env st3.data [] [] 0).WFRo := hon3.env_wf (by simp) (by simp) (by simp)
  have hm3 : Match (c.env st3.data [] [] 0) sNone st3.data :=
    hon3.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  refine walk_then hpl qR hwf3 ⟨trivial, trivial⟩ hpc3 hm3 ⟨fun st4 ⟨hm4, _, hpc4⟩ ↦ ?_, trivial⟩
  have hd4 : st4.data.dmem = st3.data.dmem := hm4.dmem_eq_ro hwf3 hmemR
  have hon4 := hon3.congr hd4 ((rsp_R hm4 hrspR).trans hon3.rsp.symm) hm4.df
  have hst4 : Step c s { s with σ := σ', mem := s.mem.grow t, hm := hm', tb := tb' } []
      st1.data st4.data :=
    Step.trans hon1 honv hstv (Step.trans honv hon3 hst3 (Step.of_fixed hon3
      (fun p hp ↦ by rw [hd4]; exact hp) (W := fun _ ↦ False) (fun p _ ↦ by rw [hd4])
      (fun _ hp ↦ hp.elim)))
  refine cont st4 hpc4 σ' hm' tb' hon4 hst4
    (fun x hx ↦ (reg_kept hm4 (hkR x hx)).trans ((hcs3 x (hcs x hx)).trans (hk2 x hx)))
    fun p hp ↦ ?_
  rw [hd4, hfr3 p hp]
  exact hfrv p hp

/-! ## At the put -/

/-- **The quotient computed**, at the loop's state `s`: the cut carried, the kept facts, the
quotient at `1024(%rsp)`, `720(%rsp)`, `728(%rsp)`, RBX, the unknown operand at `48(%rsp)`. -/
structure QOut (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (a b cc : Nat) (s : LS)
    (m : MachineData) : Prop where
  run : XRun c s0 L m0 s m
  keep : QKeep c s0 a b cc m
  q : SegWalk.WordE m.dmem (c.slot 1024)
    (quotOf s0.mem (s0.r.fp + a) (s0.r.fp + b) (s0.r.fp + cc))
  q0 : WordAt m.dmem (c.slot 720) 8
    (quotOf s0.mem (s0.r.fp + a) (s0.r.fp + b) (s0.r.fp + cc)).c0.lane.toNat
  q1 : WordAt m.dmem (c.slot 728) 8
    (quotOf s0.mem (s0.r.fp + a) (s0.r.fp + b) (s0.r.fp + cc)).c1.lane.toNat
  q2 : reg m .rbx =
    BitVec.ofNat 64 (quotOf s0.mem (s0.r.fp + a) (s0.r.fp + b) (s0.r.fp + cc)).c2.lane.toNat
  t48 : WordAt m.dmem (c.slot 48) 8 (unknownOf s0.mem (s0.r.fp + a) (s0.r.fp + b))

/-- `QOut` carried by a step that keeps RBX, the quotient's registers and the frame above `R`. -/
theorem QOut.next (h0 : On c s0 L m0) {s s' : LS} {m m' : MachineData}
    (h : QOut c s0 L m0 a b cc s m) (hon : On c s' L m') (hst : Step c s s' [] m m')
    (hr : ∀ x ∈ Reg64.rbx :: keepQ, reg m' x = reg m x)
    (hfr : ∀ p, InRange c.R walkFrame p → m'.dmem.get? p = m.dmem.get? p) :
    QOut c s0 L m0 a b cc s' m' := by
  have hnw := h.run.on.frame_noWrap
  have kw : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n → WordAt m.dmem (c.slot o) n v →
      WordAt m'.dmem (c.slot o) n v := fun hle hn hw ↦
    wordAt_keep hw fun p hp ↦ hfr p (E3.slot_above hnw hle hn hp)
  have e8 : c.slot 1024 + 8#64 = c.slot 1032 := by unfold Ctx.slot; rw [BitVec.add_assoc]; rfl
  have e16 : c.slot 1024 + 16#64 = c.slot 1040 := by unfold Ctx.slot; rw [BitVec.add_assoc]; rfl
  obtain ⟨w0, w1, w2⟩ := h.q
  rw [e8] at w1
  rw [e16] at w2
  exact
    { run := h.run.next h0 hon hst hfr
      keep := h.keep.next (fun x hx ↦ hr x (List.mem_cons_of_mem _ hx)) fun ho hn hn0 hw ↦
        kw (slot_qkeep ho hn) hn0 hw
      q := ⟨kw (by decide) (by decide) w0, by rw [e8]; exact kw (by decide) (by decide) w1,
        by rw [e16]; exact kw (by decide) (by decide) w2⟩
      q0 := kw (by decide) (by decide) h.q0
      q1 := kw (by decide) (by decide) h.q1
      q2 := (hr .rbx (by simp)).trans h.q2
      t48 := kw (by decide) (by decide) h.t48 }

/-- **At the quotient's put** from `QOut`, the `Mem` covering the unknown operand. -/
theorem QOut.atQPut {s : LS} {m : MachineData} (h : QOut c s0 L m0 a b cc s m)
    (hop : XOp c s0 false a b cc) (hsame : SameRun s0 s)
    (hmem : s.mem = s0.mem.ensure (unknownOf s0.mem (s0.r.fp + a) (s0.r.fp + b)))
    (hwc : s0.mem.isWritten (s0.r.fp + cc) = true)
    (hwne : s0.mem.isWritten (s0.r.fp + a) ≠ s0.mem.isWritten (s0.r.fp + b))
    (hnz : s0.mem.word (knownOf s0.mem (s0.r.fp + a) (s0.r.fp + b)) ≠ 0) :
    AtQPut c s0 L m0 a b cc s m :=
  ⟨h.run, hop, hsame, hmem, hwc, hwne, hnz, h.q, h.q0, h.q1, h.q2, h.t48, h.keep.t96, h.keep.rbp,
    h.keep.r14, h.keep.r12, h.keep.r13, h.keep.tag, h.keep.c128, h.keep.c112⟩

/-! ## The quotient -/

/-- **At `k`'s word's test passed** (`6124`): the loop at the entry's `s0`, `k`'s word not zero and
its lanes in RDI, RAX, RSI; RCX `ac`'s page, RDX its offset there. -/
structure AtProd (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (a b cc : Nat)
    (m : MachineData) : Prop where
  run : XRun c s0 L m0 s0 m
  op : XOp c s0 false a b cc
  wc : s0.mem.isWritten (s0.r.fp + cc) = true
  wne : s0.mem.isWritten (s0.r.fp + a) ≠ s0.mem.isWritten (s0.r.fp + b)
  nz : s0.mem.word (knownOf s0.mem (s0.r.fp + a) (s0.r.fp + b)) ≠ 0
  rdi : reg m .rdi =
    (s0.mem.cells (knownOf s0.mem (s0.r.fp + a) (s0.r.fp + b))).word.c0.lane.toBitVec
  rax : reg m .rax =
    (s0.mem.cells (knownOf s0.mem (s0.r.fp + a) (s0.r.fp + b))).word.c1.lane.toBitVec
  rsi : reg m .rsi =
    (s0.mem.cells (knownOf s0.mem (s0.r.fp + a) (s0.r.fp + b))).word.c2.lane.toBitVec
  rcx : reg m .rcx = s0.hm.pg ((s0.r.fp + cc) / pageCells)
  rdx : reg m .rdx = BitVec.ofNat 64 (SegRun.cellBytes * ((s0.r.fp + cc) % pageCells))
  keep : QKeep c s0 a b cc m

omit [Host] in
/-- A word's `ofNat` of its `toNat`. -/
theorem ofNat_toNat64 (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The quotient** (`6124` to the put `6292`): `m`, the norm's inverse (`F64::inv`), `t`, `c · t`,
then the unknown operand's cover test and `Mem::grow`. -/
theorem quot_prod (hpl : Placed ExecuteMem.code k) (hg : MemGrowSpec c.rt c.S)
    (hbaby : BabyBlocksPos)
    (hInv : Spec (Kraken.Labels.label! invLabel) Field.Inv.InvPre Field.Inv.InvPost)
    (hIS : Field.Inv.invStack ≤ c.S) (h0 : On c s0 L m0) {m : MachineData}
    (P : AtProd c s0 L m0 a b cc m) :
    Eventually (step1 Host.exe) (fun st' ↦
      (st'.pc = Host.addrOf (k + 6292) ∧ ∃ s, AtQPut c s0 L m0 a b cc s st'.data) ∨ AllocAbort st')
      ⟨m, Host.addrOf (k + 6124)⟩ := by
  have hon := P.run.on
  have H := hon.held
  have hnw := hon.frame_noWrap
  have hmc : maxCells = 2 ^ 28 := rfl
  set x := s0.mem with hx
  set ka := knownOf x (s0.r.fp + a) (s0.r.fp + b) with hka
  set kc := s0.r.fp + cc with hkc
  set tu := unknownOf x (s0.r.fp + a) (s0.r.fp + b) with htu
  have hklt : ka < x.used := lt_of_written (knownOf_written P.wne)
  have hclt : kc < x.used := lt_of_written P.wc
  have htu28 : tu < maxCells := unknownOf_lt P.op.ltA P.op.ltB
  have hpgc : kc < pageCells * x.pages := Nat.lt_of_lt_of_le hclt H.mem.mem.usedLe
  have hL64 : ∀ q : LeanVM.Parameters.K, q.lane.toNat < 2 ^ 64 := fun q ↦ q.lane.toNat_lt
  set kF : F192 := laneF (x.cells ka).word with hkF
  set cF : F192 := laneF (x.cells kc).word with hcF
  /- 6124 → 6181: `m`'s product; `c`'s lanes at `48(%rsp)`, `56(%rsp)`, RBX. -/
  set envB := c.env m [(cellAddr s0.hm.pg kc, 32), (addrOf lcpi0Label, 16)] [5, 6] 0 with henvB
  have hb5 : envB.regions[5]? = some (cellAddr s0.hm.pg kc, 32) := rfl
  have hb6 : envB.regions[6]? = some (addrOf lcpi0Label, 16) := rfl
  have hwfB : envB.WFRo := hon.env_wf_ro (fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact (E3.On.cellEx_ok hon hpgc).1 _ (by simp [E3.cellEx])
      · exact hon.roData_ok lookup0_mem_roData)
    (fun j hj ↦ by simp at hj; interval_cases j <;> simp)
  have hmB : Match envB sQB m := by
    refine hon.handler_match (regs := []) (ws := lkWords 6)
      (al := [(.bin .add .W64 (.reg .rdx) (.reg .rcx), 5, 0)]) (labs := [(lcpi0Label, 6)])
      (bd := alignFact 6 16 :: alignSlots [48]) (fun l hl ↦ ?_) (fun q hq ↦ ?_)
      (fun _ h ↦ absurd h List.not_mem_nil) (hon.lk_ws (Env.base_eq hb6)) (fun p hp ↦ ?_)
    · simp only [List.mem_singleton] at hl; subst hl; exact Env.base_eq hb6
    · simp only [alignSlots, List.map, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact hon.lk_align (Env.base_eq hb6)
      · exact E4.Deref.On.slot_align hon (o := 48) (by decide) (by decide)
    · simp only [List.mem_singleton] at hp; subst hp
      show BinOp.apply .add .W64 (reg m .rdx) (reg m .rcx) = envB.base 5 + BitVec.ofInt 64 0
      rw [Env.base_eq hb5, P.rdx, P.rcx, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      simp only [BinOp.apply, low_W64, ext_W64]
      unfold cellAddr
      exact BitVec.add_comm _ _
  have hcell := H.mem.mem.pages.cell kc hpgc
  have hlaneC : ∀ {o w : Nat}, WordAt m.dmem (cellAddr s0.hm.pg kc + BitVec.ofNat 64 o) 8 w →
      envB.load 5 o 8 = BitVec.ofNat 64 w := fun hw ↦
    E1.load_of_wordAt (by rw [Env.base_eq hb5]; exact hw)
  have hc0 : envB.load 5 0 8 = cF.c0 := (hlaneC (o := 0) (by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hcell.c0)).trans
    (ofNat_lane _)
  have hc1 : envB.load 5 8 8 = cF.c1 := (hlaneC (o := 8) hcell.c1).trans (ofNat_lane _)
  have hc2 : envB.load 5 16 8 = cF.c2 := (hlaneC (o := 16) hcell.c2).trans (ofNat_lane _)
  have hkE : kOfEnv envB = kF := by
    show (⟨reg m .rdi, reg m .rax, reg m .rsi⟩ : F192) = _
    rw [P.rdi, P.rax, P.rsi]; rfl
  set mF : F192 := opF BQ.mT envB with hmFdef
  have hmF : mF = mul kF.frobenius kF.frobenius.frobenius := by rw [hmFdef, mT_eval, hkE]
  obtain ⟨hwB, hfB, hrspB, hrbxB, hr8B, h56B, h64B, h7B, h0B, h6B, hkB⟩ := qB_leaf
  refine walk_then hpl qB hwfB ⟨trivial, trivial⟩ rfl hmB ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
  obtain ⟨hx3, keep3⟩ := P.run.slotLeaf h0 hwfB hm3 hrspB hwB hfB (by decide) (by decide)
  have hon3 := hx3.on
  have hreg3 : ∀ y ∈ Reg64.rax :: .rsi :: keepQ, reg st3.data y = reg m y := fun y hy ↦
    reg_kept hm3 (hkB y hy)
  have hK3 : QKeep c s0 a b cc st3.data :=
    P.keep.next (fun y hy ↦ hreg3 y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)))
      fun ho hn hn0 hw ↦ keep3 (slot_qkeep ho hn) hn0 (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl <;> simp [limQB]) hw
  have h48c : WordAt st3.data.dmem (c.slot 48) 8 cF.c0.toNat := by
    have := E3.Set.spill_word hm3 (o := 48) (by decide) h56B
    rwa [show (Sym.load 5 0 8).eval envB = cF.c0 from hc0] at this
  have h56c : WordAt st3.data.dmem (c.slot 56) 8 cF.c1.toNat := by
    have := E3.Set.spill_word hm3 (o := 56) (by decide) h64B
    rwa [show (Sym.load 5 8 8).eval envB = cF.c1 from hc1] at this
  have hrbx3 : reg st3.data .rbx = cF.c2 := (hm3.regs .rbx _ hrbxB).trans hc2
  have hr83 : reg st3.data .r8 = mF.c2 := hm3.regs .r8 _ hr8B
  have hV7 : VLanes st3.data .mm7 [mF.c0, mF.c1] := vlanes_of (hm3.vregs _ _ h7B) rfl
  have hV0 : VLanes st3.data .mm0 [reg m .rdi] := vlanes_of (hm3.vregs _ _ h0B) rfl
  have hV6 : VLanes st3.data .mm6
      [BitVec.ofNat 64 Field.Powers.gSpillLo, BitVec.ofNat 64 Field.Powers.gSpillHi] :=
    vlanes_of (hm3.vregs _ _ h6B) rfl
  /- 6181 → `F64::inv` → 6210: the norm's `c0`, its inverse; `m` at `448(%rsp)`, `720(%rsp)`. -/
  set envC := c.env st3.data [] [] (Host.addrOf (k + 6210)).toBitVec with henvC
  have hb0C : envC.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hwfC : envC.WFRo := hon3.env_wf (by simp) (by simp) (by simp)
  have hv0C : (Sym.vreg .mm0 0).eval envC = reg m .rdi := vreg_eval hV0 rfl (by decide)
  have hv70C : (Sym.vreg .mm7 0).eval envC = mF.c0 := vreg_eval hV7 rfl (by decide)
  have hv71C : (Sym.vreg .mm7 1).eval envC = mF.c1 := vreg_eval hV7 rfl (by decide)
  have hmC : Match envC sQC st3.data := by
    refine Match.withV (hon3.handler_match (regs := []) (ws := []) (al := []) (labs := [])
      (bd := alignSlots [448, 720]) (by simp) (fun q hq ↦ ?_) (by simp) (by simp)
      (by simp)) fun p hp ↦ ?_
    · simp only [alignSlots, List.map, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact E4.Deref.On.slot_align hon3 (o := 448) (by decide) (by decide)
      · exact E4.Deref.On.slot_align hon3 (o := 720) (by decide) (by decide)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact vecOk_of hV0 (by simp only [List.map_cons, List.map_nil]; rw [hv0C])
      · exact vecOk_of hV7 (by simp only [vLanes, List.map_cons, List.map_nil]; rw [hv70C, hv71C])
      · exact vecOk_of hV6 rfl
  have hkC : kOfC envC = kF := by
    show (⟨(Sym.vreg .mm0 0).eval envC, reg st3.data .rax, reg st3.data .rsi⟩ : F192) = _
    rw [hv0C, hreg3 .rax (by simp), hreg3 .rsi (by simp)]
    exact hkE
  have hmCF : mOfC envC = mF := by
    show (⟨(Sym.vreg .mm7 0).eval envC, (Sym.vreg .mm7 1).eval envC, reg st3.data .r8⟩ : F192) = _
    rw [hv70C, hv71C, hr83]
  obtain ⟨hwC, hfC, hrspC, hrdiC, h456C, h464C, h728C, hkC'⟩ := qC_leaf
  refine walk_then hpl qC hwfC ⟨rfl, trivial⟩ hpc3 hmC ⟨fun st4 ⟨hm4, _, hpc4⟩ ↦ ?_, trivial⟩
  obtain ⟨hk4, hs4, hW4, kl4⟩ := hon3.leafW hwfC hm4 hwC hfC
  have hrsp4 : rspOf st4.data = c.R - 8#64 := rsp_call hm4 hrspC
  have hdf4 : st4.data.df = false := hm4.df.trans hon3.df
  have PC := hon3.memCallPre hrsp4 hdf4 hk4 hs4 fun p hp ↦ ⟨(hW4 p hp).1, (hW4 p hp).2.1⟩
  have hrdi4 : reg st4.data .rdi = BQ.rdiT.eval envC := hm4.regs .rdi _ hrdiC
  have hI := invSpec' hInv (R := MemCallPre c.rt c.S s0.σ c.ma s0.hm s0.mem s0.tb)
  unfold invLabel at hI
  refine call_leafS hpc4
    (Q := fun d d' ↦ Field.Inv.InvPost d d' ∧ MemCallPre c.rt c.S s0.σ c.ma s0.hm s0.mem s0.tb d)
    hI ⟨invPre_of PC hIS, PC⟩ (fun st5 hpc5 hrsp5 hq5 ↦ ?_) fun st h ↦ .done _ (.inr h)
  obtain ⟨hq5, -⟩ := hq5
  have hpost := memCallPost_inv PC hIS hq5 (ret := fun _ _ ↦ True) trivial
  have hrsp5' : rspOf st5.data = c.R := by rw [hrsp5, hrsp4]; exact BitVec.sub_add_cancel _ _
  obtain ⟨σ', hm', tb', hon5, hst5, -, hfr5⟩ := hon3.of_memCall hrsp4 hk4 hs4 hW4 hpost
    (fun p hp ↦ absurd hp (Nat.not_lt_zero _)) hrsp5' hbaby
  set s1 : LS := { s0 with σ := σ', mem := s0.mem, hm := hm', tb := tb' } with hs1
  have kl5 : KeepsLocals c false st3.data st5.data := fun p hp ↦
    (hfr5 p (E3.local_above hnw hp) (Nat.not_lt_zero _)).trans (kl4 p hp)
  have keep5 : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n →
      limQC.all (fun q ↦ decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1)) = true →
      WordAt st3.data.dmem (c.slot o) n v → WordAt st5.data.dmem (c.slot o) n v :=
    fun hle hn hmiss hw ↦ wordAt_keep hw fun p hp ↦
      (hfr5 p (E3.slot_above hnw hle hn hp) (Nat.not_lt_zero _)).trans
        (hs4 p (slot_notLim hb0C hnw (by decide) hle hn hmiss hp))
  have up5 : ∀ {o v : Nat}, o + 8 + 8 ≤ frameBytes → WordAt st4.data.dmem (c.slot o) 8 v →
      WordAt st5.data.dmem (c.slot o) 8 v := fun hle hw ↦
    wordAt_keep hw fun p hp ↦ hfr5 p (E3.slot_above hnw hle (by decide) hp) (Nat.not_lt_zero _)
  have hx5 : XRun c s0 L m0 s1 st5.data :=
    hx3.next' h0 hon5 hst5 kl5 (keep5 (by decide) (by decide) (by decide) hx3.count)
  have hcs : ∀ y ∈ Reg64.rbx :: keepQ, calleeSaved y = true := by decide
  have hreg5 : ∀ y ∈ Reg64.rbx :: keepQ, reg st5.data y = reg st3.data y := fun y hy ↦
    (hq5.2.2.1.1 y (hcs y hy)).trans (reg_kept hm4 (hkC' y hy))
  have hK5 : QKeep c s0 a b cc st5.data :=
    hK3.next (fun y hy ↦ hreg5 y (List.mem_cons_of_mem _ hy)) fun ho hn hn0 hw ↦
      keep5 (slot_qkeep ho hn) hn0 (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl <;> simp [limQC] <;> omega) hw
  have hrax5 : reg st5.data .rax = inv64 (mul kF mF).c0 := by
    rw [hq5.1, hrdi4, rdiT_eval, hkC, hmCF]
  have h448 : WordAt st5.data.dmem (c.slot 448) 8 mF.c0.toNat := up5 (by decide) (by
    have := E3.Set.spill_word hm4 (o := 448) (by decide) h456C; rwa [hv70C] at this)
  have h456 : WordAt st5.data.dmem (c.slot 456) 8 mF.c1.toNat := up5 (by decide) (by
    have := E3.Set.spill_word hm4 (o := 456) (by decide) h464C; rwa [hv71C] at this)
  have h720 : WordAt st5.data.dmem (c.slot 720) 8 mF.c2.toNat := up5 (by decide) (by
    have := E3.Set.spill_word hm4 (o := 720) (by decide) h728C
    rwa [show (Sym.reg .r8).eval envC = mF.c2 from hr83] at this)
  have h48c5 := keep5 (by decide) (by decide) (by decide) h48c
  have h56c5 := keep5 (by decide) (by decide) (by decide) h56c
  /- 6210 → 6237: `t = m · n⁻¹`. -/
  set envD := c.env st5.data [(addrOf lcpi0Label, 16)] [5] 0 with henvD
  have hb5D : envD.regions[5]? = some (addrOf lcpi0Label, 16) := rfl
  have hwfD : envD.WFRo := On.val_wf hon5 0
  have hmD : Match envD sQD st5.data := by
    refine hon5.handler_match (regs := []) (ws := lkWords 5) (al := []) (labs := [(lcpi0Label, 5)])
      (bd := alignFact 5 16 :: alignSlots [448]) (fun l hl ↦ ?_) (fun q hq ↦ ?_)
      (fun _ h ↦ absurd h List.not_mem_nil) (hon5.lk_ws (Env.base_eq hb5D))
      (fun _ h ↦ absurd h List.not_mem_nil)
    · simp only [List.mem_singleton] at hl; subst hl; exact Env.base_eq hb5D
    · simp only [alignSlots, List.map, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact hon5.lk_align (Env.base_eq hb5D)
      · exact E4.Deref.On.slot_align hon5 (o := 448) (by decide) (by decide)
  have hmD' : mOfEnv envD = mF := by
    show (⟨envD.load 0 (448 + 8) 8, envD.load 0 (456 + 8) 8, envD.load 0 (720 + 8) 8⟩ : F192) = _
    rw [E3.slot_load h448, E3.slot_load h456, E3.slot_load h720, ofNat_toNat64, ofNat_toNat64,
      ofNat_toNat64]
  set tF : F192 := opF BQ.tT envD with htFdef
  have htF : tF = mulBase mF (reg st5.data .rax) := by rw [htFdef, tT_eval, hmD']; rfl
  obtain ⟨hmemD, hrspD, hrdxD, h1D, h8D, hkD⟩ := qD_leaf
  refine walk_then hpl qD hwfD ⟨trivial, trivial⟩ hpc5 hmD ⟨fun st6 ⟨hm6, _, hpc6⟩ ↦ ?_, trivial⟩
  have hd6 : st6.data.dmem = st5.data.dmem := hm6.dmem_eq_ro hwfD hmemD
  have hx6 : XRun c s0 L m0 s1 st6.data := hx5.same h0 hd6 (rsp_R hm6 hrspD) hm6.df
  have hon6 := hx6.on
  have hreg6 : ∀ y ∈ Reg64.rbx :: keepQ, reg st6.data y = reg st5.data y := fun y hy ↦
    reg_kept hm6 (hkD y hy)
  have hV1 : VLanes st6.data .mm1 [tF.c0, tF.c1] := vlanes_of (hm6.vregs _ _ h1D) rfl
  have hV8 : VLanes st6.data .mm8
      [BitVec.ofNat 64 Field.Powers.gSpillLo, BitVec.ofNat 64 Field.Powers.gSpillHi] :=
    vlanes_of (hm6.vregs _ _ h8D) rfl
  have hrdx6 : reg st6.data .rdx = tF.c2 := hm6.regs .rdx _ hrdxD
  /- 6237 → 6292 or 6886: the quotient `c · t`. -/
  set envE := c.env st6.data [] [] 0 with henvE
  have hb0E : envE.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hwfE : envE.WFRo := hon6.env_wf (by simp) (by simp) (by simp)
  have hv10 : (Sym.vreg .mm1 0).eval envE = tF.c0 := vreg_eval hV1 rfl (by decide)
  have hv11 : (Sym.vreg .mm1 1).eval envE = tF.c1 := vreg_eval hV1 rfl (by decide)
  have hmE : Match envE sQE st6.data := by
    refine Match.withV (hon6.handler_match (regs := []) (ws := []) (al := []) (labs := [])
      (bd := alignSlots [48, 720, 1024]) (by simp) (fun q hq ↦ ?_) (by simp) (by simp)
      (by simp)) fun p hp ↦ ?_
    · simp only [alignSlots, List.map, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact E4.Deref.On.slot_align hon6 (o := 48) (by decide) (by decide)
      · exact E4.Deref.On.slot_align hon6 (o := 720) (by decide) (by decide)
      · exact E4.Deref.On.slot_align hon6 (o := 1024) (by decide) (by decide)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact vecOk_of hV1 (by simp only [vLanes, List.map_cons, List.map_nil]; rw [hv10, hv11])
      · exact vecOk_of hV8 rfl
  have hcE : cOfEnv envE = cF := by
    show (⟨envE.load 0 (48 + 8) 8, envE.load 0 (56 + 8) 8, reg st6.data .rbx⟩ : F192) = _
    rw [E3.slot_load (by rw [hd6]; exact h48c5), E3.slot_load (by rw [hd6]; exact h56c5),
      ofNat_toNat64, ofNat_toNat64, hreg6 .rbx (by simp), hreg5 .rbx (by simp), hrbx3]
  have htE : tOfEnv envE = tF := by
    show (⟨(Sym.vreg .mm1 0).eval envE, (Sym.vreg .mm1 1).eval envE, reg st6.data .rdx⟩ : F192) = _
    rw [hv10, hv11, hrdx6]
  set qF : F192 := opF BQ.qT envE with hqFdef
  have hqF : qF = mul cF tF := by rw [hqFdef, qT_eval, hcE, htE]
  have hquot : laneF (quotOf x (s0.r.fp + a) (s0.r.fp + b) kc) = qF := by
    have h := quot_toE (k := kF) (c := cF) (m := mF) (t := tF) (i := reg st5.data .rax) hmF hrax5
      htF hqF
    rw [show quotOf x (s0.r.fp + a) (s0.r.fp + b) kc = qF.toE by
      rw [h]; unfold quotOf; rw [word_cell hclt, word_cell hklt]; rfl]
    rfl
  have hq0 : ((BQ.qT 0).eval envE).toNat = (quotOf x (s0.r.fp + a) (s0.r.fp + b) kc).c0.lane.toNat := by
    rw [show (BQ.qT 0).eval envE = qF.c0 from rfl, ← hquot]; rfl
  have hq1 : ((BQ.qT 1).eval envE).toNat = (quotOf x (s0.r.fp + a) (s0.r.fp + b) kc).c1.lane.toNat := by
    rw [show (BQ.qT 1).eval envE = qF.c1 from rfl, ← hquot]; rfl
  have hq2 : (BQ.qT 2).eval envE =
      BitVec.ofNat 64 (quotOf x (s0.r.fp + a) (s0.r.fp + b) kc).c2.lane.toNat := by
    rw [show (BQ.qT 2).eval envE = qF.c2 from rfl, ← hquot, ofNat_laneNat]; rfl
  have htu96 : (Sym.load 0 104 4).eval envE = BitVec.ofNat 64 tu :=
    E3.slot_load (o := 96) (by rw [hd6]; exact hK5.t96)
  obtain ⟨hwE, hfE, hrspE, hrbxE, h56E, h728E, h736E, h1032E, h1040E, h1048E, hkE'⟩ := qQ_leaf
  have hu64 : x.used < 2 ^ 64 := by have := E1.wordAt_lt H.mem.mem.used; simpa using this
  have hused : envE.load 2 736 8 = BitVec.ofNat 64 x.used :=
    E3.mem_load (o := 736) hon6.held.mem.mem.used
  have hle := E3.Set.grow_eval (t := .load 0 104 4) hused htu96 hu64 (by omega)
  -- The quotient computed, at `st7`.
  have out : ∀ st7 : MachineState, Match envE qQ.S0 st7.data → QOut c s0 L m0 a b cc s1 st7.data := by
    intro st7 hm7
    obtain ⟨hx7, keep7⟩ := hx6.slotLeaf h0 hwfE hm7 hrspE hwE hfE (by decide) (by decide)
    have hK6 : QKeep c s0 a b cc st6.data :=
      hK5.next (fun y hy ↦ hreg6 y (List.mem_cons_of_mem _ hy)) fun _ _ _ hw ↦ by
        rw [hd6]; exact hw
    have hK7 : QKeep c s0 a b cc st7.data :=
      hK6.next (fun y hy ↦ reg_kept hm7 (hkE' y hy)) fun ho hn hn0 hw ↦
        keep7 (slot_qkeep ho hn) hn0 (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with rfl | rfl | rfl <;> simp [limQE] <;> omega) hw
    have w0 := E3.Set.spill_word hm7 (o := 1024) (by decide) h1032E
    have w1 := E3.Set.spill_word hm7 (o := 1032) (by decide) h1040E
    have w2 := E3.Set.spill_word hm7 (o := 1040) (by decide) h1048E
    have w720 := E3.Set.spill_word hm7 (o := 720) (by decide) h728E
    have w728 := E3.Set.spill_word hm7 (o := 728) (by decide) h736E
    have w48 := E3.Set.spill_word hm7 (o := 48) (by decide) h56E
    rw [hq0] at w0 w720
    rw [hq1] at w1 w728
    rw [htu96, E1.toNat_ofNat_lt (by omega)] at w48
    have e8 : c.slot 1024 + 8#64 = c.slot 1032 := by unfold Ctx.slot; rw [BitVec.add_assoc]; rfl
    have e16 : c.slot 1024 + 16#64 = c.slot 1040 := by unfold Ctx.slot; rw [BitVec.add_assoc]; rfl
    have w2' : WordAt st7.data.dmem (c.slot 1040) 8
        (quotOf x (s0.r.fp + a) (s0.r.fp + b) kc).c2.lane.toNat := by
      have := w2
      rwa [show (BQ.qT 2).eval envE = _ from hq2, E1.toNat_ofNat_lt (hL64 _)] at this
    exact ⟨hx7, hK7, ⟨w0, by rw [e8]; exact w1, by rw [e16]; exact w2'⟩, w720, w728,
      (hm7.regs .rbx _ hrbxE).trans hq2, w48⟩
  have hsame : SameRun s0 s1 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine walk_then hpl qQ_eq hwfE ⟨trivial, trivial, trivial⟩ hpc6 hmE
    ⟨fun st7 ⟨hm7, hc7, hpc7⟩ ↦ ?_, fun st7 ⟨hm7, hc7, hpc7⟩ ↦ ?_, trivial⟩
  · -- `used ≤ t`: `Mem::grow(ma, t)`, then the put.
    have hge : x.used ≤ tu := by
      have := hle.symm.trans hc7.1; simpa using this
    have O := out st7 hm7
    refine grow_put hpl hg O.run.on hpc7 (t := tu) (by omega) O.t48 hge
      (F := False) (fun st h ↦ .done _ (.inr (h.abort id))) fun st8 hpc8 σ'' hm'' tb'' hon8 hst8 hr8 hfr8 ↦
        .done _ (.inl ⟨hpc8, _, (O.next h0 hon8 hst8 hr8 hfr8).atQPut P.op hsame
          (ensure_of_ge hge).symm P.wc P.wne P.nz⟩)
  · -- `t < used`: the put.
    have hlt : tu < x.used := by
      have := hle.symm.trans hc7.1; simpa using this
    exact .done _ (.inl ⟨hpc7, s1, (out st7 hm7).atQPut P.op hsame (ensure_of_lt' hlt).symm P.wc
      P.wne P.nz⟩)

/-- **From `AtSolve`** (`5384`): `k`'s word (`qK`), zero (`quot_zero`) or not (`quot_prod`). -/
theorem quot_solve (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hg : MemGrowSpec c.rt c.S) (hbaby : BabyBlocksPos)
    (hInv : Spec (Kraken.Labels.label! invLabel) Field.Inv.InvPre Field.Inv.InvPost)
    (hIS : Field.Inv.invStack ≤ c.S) (h0 : On c s0 L m0) {m : MachineData}
    (hA : AtSolve c s0 L m0 a b cc m) :
    Eventually (step1 Host.exe) (fun st' ↦ XErr c k s0 L m0 false a b cc st' ∨
      (st'.pc = Host.addrOf (k + 6292) ∧ ∃ s, AtQPut c s0 L m0 a b cc s st'.data) ∨ FailStop (OpFails c s0 (arithOp false a b cc) ∧ c.Wide) st')
      ⟨m, Host.addrOf (k + 5384)⟩ := by
  have hon := hA.run.on
  have H := hon.held
  have hmc : maxCells = 2 ^ 28 := rfl
  set x := s0.mem with hx
  set ka := knownOf x (s0.r.fp + a) (s0.r.fp + b) with hka
  have hklt : ka < x.used := lt_of_written (knownOf_written hA.wne)
  have hka28 : ka < maxCells := knownOf_lt hA.op.ltA hA.op.ltB
  have hu64 : x.used < 2 ^ 64 := by have := E1.wordAt_lt H.mem.mem.used; simpa using this
  have hpg : ka < pageCells * x.pages := Nat.lt_of_lt_of_le hklt H.mem.mem.usedLe
  have hpgi : ka / pageCells < x.pages := by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hpg
  obtain ⟨-, -, hnz⟩ := E3.On.cellEx_ok hon hpg
  set ret := (Host.addrOf (k + 8090)).toBitVec
  set env1 := c.env m (E3.cellEx s0.hm ka ++ [(addrOf zeroWordLabel, 24)]) [5, 6, 7] ret with henv1
  have hb5 : env1.regions[5]? = some (s0.hm.pt.ptr + BitVec.ofNat 64 (8 * (ka / pageCells)), 8) :=
    rfl
  have hb6 : env1.regions[6]? = some (cellAddr s0.hm.pg ka, 32) := rfl
  have hb7 : env1.regions[7]? = some (addrOf zeroWordLabel, 24) := rfl
  have hwf : env1.WFRo := E3.On.cell_wf_ro hon hpg (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact hon.roData_ok zeroWord_mem_roData)
    (fun j hj ↦ by simp at hj; interval_cases j <;> simp) _
  have hr8 : env1.regs .r8 = BitVec.ofNat 64 ka := hA.r8
  have hptr : env1.load 2 8 8 = s0.hm.pt.ptr :=
    (E3.mem_load (o := 8) H.mem.mem.pages.hdr.2).trans
      (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have hpgp : env1.load 5 0 8 = s0.hm.pg (ka / pageCells) := by
    refine (E1.load_of_wordAt (v := (s0.hm.pg (ka / pageCells)).toNat) ?_).trans
      (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
    rw [Env.base_eq hb5, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact H.mem.mem.pages.ptr _ hpgi
  have hcellA : (E4.Deref.cellOf 5 (.reg .r8)).eval env1 = cellAddr s0.hm.pg ka :=
    E3.cell_eval hpgp (E3.low16_eval hr8) (Nat.mod_lt _ (by decide))
  have hz0 : ∀ b' : BitVec 64, b' + BitVec.ofInt 64 0 = b' := fun b' ↦ BitVec.add_zero b'
  have hm : Match env1 sQK m := by
    refine hon.handler_match (regs := [(.rdi, .load 2 8 8)]) (ws := [])
      (al := [(E4.Deref.entryOf (.un .trunc .W32 (.reg .r8)), 5, 0),
        (E4.Deref.cellOf 5 (.reg .r8), 6, 0)]) (labs := [(zeroWordLabel, 7)]) (bd := [])
      (fun l hl ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) (fun p hp ↦ ?_)
      (fun _ h ↦ absurd h List.not_mem_nil) (fun p hp ↦ ?_)
    · simp only [List.mem_singleton] at hl; subst hl; exact Env.base_eq hb7
    · simp only [List.mem_singleton] at hp; subst hp
      exact hA.rdi.trans hptr.symm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · show (E4.Deref.entryOf (.un .trunc .W32 (.reg .r8))).eval env1 = env1.base 5 + _
        rw [Env.base_eq hb5, hz0]
        exact E3.entry_eval hptr (E3.pageS_eval hr8 (Nat.lt_of_lt_of_le hka28 (by decide)))
      · show (E4.Deref.cellOf 5 (.reg .r8)).eval env1 = env1.base 6 + _
        rw [Env.base_eq hb6, hz0]
        exact hcellA
  have hnull := nullK_eval hcellA hnz
  have hcell := H.mem.mem.pages.cell ka hpg
  have hlane : ∀ {o w : Nat}, WordAt m.dmem (cellAddr s0.hm.pg ka + BitVec.ofNat 64 o) 8 w →
      env1.load 6 o 8 = BitVec.ofNat 64 w := fun hw ↦
    E1.load_of_wordAt (by rw [Env.base_eq hb6]; exact hw)
  have hs0 : (BQ.selK 0).eval env1 = (x.cells ka).word.c0.lane.toBitVec := by
    rw [selK_eval hnull, hlane (o := 0) (by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hcell.c0), ofNat_lane]
  have hs8 : (BQ.selK 8).eval env1 = (x.cells ka).word.c1.lane.toBitVec := by
    rw [selK_eval hnull, hlane (o := 8) hcell.c1, ofNat_lane]
  have hs16 : (BQ.selK 16).eval env1 = (x.cells ka).word.c2.lane.toBitVec := by
    rw [selK_eval hnull, hlane (o := 16) hcell.c2, ofNat_lane]
  have hzc : BQ.zeroC.eval env1 = decide (x.word ka = 0) := by
    rw [zeroK_eval hs0 hs8 hs16, word_cell hklt]
  obtain ⟨hmemK, hrspK, hrdiK, hraxK, hrsiK, hkK⟩ := qK_leaf
  refine walk_then hpl qK hwf ⟨trivial, rfl, trivial, trivial, trivial⟩ rfl hm
    ⟨fun st ⟨_, hc, _⟩ ↦ ?_, fun st ⟨_, hc, _⟩ ↦ (hon.page_deadR hc.1 (b := .reg .rsi) hpg
      (E3.pageS_eval hr8 (Nat.lt_of_lt_of_le hka28 (by decide))) hA.rsi).elim, fun st ⟨hm', hc, hpc⟩ ↦ ?_, fun st ⟨hm', hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `used ≤ k`: never, `k` is covered.
    exfalso
    have h' : decide (x.used ≤ ka) = true :=
      (leC_eval (env := env1) (x := .reg .rax) (y := .reg .r8) hA.rax hr8 hu64
        (Nat.lt_of_lt_of_le hka28 (by decide))).symm.trans hc.1
    exact absurd (of_decide_eq_true h') (Nat.not_le.mpr hklt)
  all_goals
    have hd : st.data.dmem = m.dmem := hm'.dmem_eq_ro hwf hmemK
    have hrun : XRun c s0 L m0 s0 st.data := hA.run.same h0 hd (rsp_R hm' hrspK) hm'.df
  · -- `k`'s word zero: the error.
    have hz : x.word ka = 0 := by
      have := hzc.symm.trans hc.1; simpa using this
    exact quot_zero hpl hS hbaby h0 hrun hA.op hA.wc hA.wne hz hpc |>.mono fun st' h ↦
      h.elim .inl fun h ↦ .inr (.inr h)
  · -- Not zero: the quotient.
    have hnz' : x.word ka ≠ 0 := by
      have := hzc.symm.trans hc.1; simpa using this
    have hreg : ∀ y ∈ Reg64.rcx :: .rdx :: .rbx :: keepQ, reg st.data y = reg m y := fun y hy ↦
      reg_kept hm' (hkK y hy)
    have hK : QKeep c s0 a b cc st.data :=
      { t96 := by rw [hd]; exact hA.t96
        rbp := (hreg .rbp (by simp [keepQ])).trans hA.rbp
        r14 := (hreg .r14 (by simp [keepQ])).trans hA.r14
        r12 := (hreg .r12 (by simp [keepQ])).trans hA.r12
        r13 := (hreg .r13 (by simp [keepQ])).trans hA.r13
        tag := by unfold TagR15; rw [hreg .r15 (by simp [keepQ])]; exact hA.tag
        c128 := by rw [hd]; exact hA.c128
        c112 := by rw [hd]; exact hA.c112 }
    obtain ⟨d, pc⟩ := st
    change pc = _ at hpc
    subst hpc
    exact (quot_prod hpl hg hbaby hInv hIS h0
      { run := hrun, op := hA.op, wc := hA.wc, wne := hA.wne, nz := hnz'
        rdi := (hm'.regs .rdi _ hrdiK).trans hs0
        rax := (hm'.regs .rax _ hraxK).trans hs8
        rsi := (hm'.regs .rsi _ hrsiK).trans hs16
        rcx := (hreg .rcx (by simp)).trans hA.rcx
        rdx := (hreg .rdx (by simp)).trans hA.rdx
        keep := hK }).mono fun st' h ↦ .inr (h.imp_right .inl)

/-- **The quotient**: `QuotOk`, from `ExecError::new`'s, `Mem::grow`'s and `F64::inv`'s
contracts, `F64::inv`'s stack within the callees'. -/
theorem quotOk {K : MemWalkKit} {rt : Runtime} {S : Nat} (hS : ExecErrorNewAllocSpec rt S)
    (hg : MemGrowSpec rt S) (hbaby : BabyBlocksPos)
    (hInv : Spec (Kraken.Labels.label! invLabel) Field.Inv.InvPre Field.Inv.InvPost)
    (hIS : Field.Inv.invStack ≤ S) : QuotOk K rt S := by
  intro k hpl c s0 L a b cc m0 m hK hrt hSS hpre hA
  subst hrt hSS
  exact quot_solve hpl hS hg hbaby hInv hIS hpre.on hA

end

#guard_axioms quotOk

end ProverX64V3Clmul.Execute.WalkMem.E3.Xor
