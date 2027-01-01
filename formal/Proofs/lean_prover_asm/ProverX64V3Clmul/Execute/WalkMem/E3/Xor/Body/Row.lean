module

public import ProverX64V3Clmul.Runtime.GrowOneAbort
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.RowWalks
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.NewChunkCall
public import ProverX64V3Clmul.Execute.WalkMem.RowChunk
public import ProverX64V3Clmul.Execute.WalkMem.E3.Row
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `Xor`/`Mul` handler (x86-64): the row

From the result's bump (`5590`, `AtBump`) to the back edge (`5720`, `RowPost`): `rB`,
`Machine::bump` of `ac` (`On.bumpLeaf`), the bounds panic excluded (`ac` covered); then by R15's
tag the op's table (`rowTable`), its `n` rows a multiple of `CHUNK` (a new chunk) or not (the last
chunk). Both pushes are `Deref`'s, at the op's copy (`xorPush`, `mulPush`): `push_inChunkG` and
`newChunkG` (`rowPush`). `rowOk`: `RowOk` from `malloc`'s and `grow_one<Drow>`'s contracts.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Xor

open ProverX64V3Clmul.Runtime (GrowOneAbortFor)
open ProverX64V3Clmul.Runtime (AllocAbort FailStop)
open ProverAsm.Model.Trace (esCnt esBc cntBump readCountsN rowCounts countsOf rowCounts_one
  rowCounts_three esCnt_append esBc_append)

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail
open ProverX64V3Clmul.Execute.SegRun (cellAddr pageCells cellBytes)
open ProverAsm.Model.Execute (Mem maxCells emitOf)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Runtime.X64.GrowOneCopies (drowVecGrowOneSym)
open LeanVM.Semantics (LeanIsaInstruction)

@[expose] public section

/-- The op's table in the `RowSet`: `Xor`'s `0` (`1488(%rsp)`), `Mul`'s `1` (`1520(%rsp)`). -/
def rowTable (isXor : Bool) : Nat := if isXor then 0 else 1

/-- **Past the result's bump**: `XRun`, the op, the run as at the entry, the `Mem` `xp` bumped at
`ac`. -/
structure AtRow [Host] (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (isXor : Bool)
    (a b cc : Nat) (xp : Mem GPow) (s : LS) (m : MachineData) : Prop where
  run : XRun c s0 L m0 s m
  op : XOp c s0 isXor a b cc
  same : SameRun s0 s
  mem : s.mem = (xp.bump (s0.r.fp + cc)).2

/-! ## The op's row -/

/-- **The op's row**: its table, three counts, the row's fields `pc`, `fp`, the counts, `br`. -/
theorem ins_row {isXor : Bool} {a b cc : Nat} {ins : LeanIsaInstruction}
    (h : OpIns (arithOp isXor a b cc) ins) :
    tableOf ins = rowTable isXor ∧ countsOf ins = 3 ∧
      ∀ (e : ProverAsm.Model.Trace.Emit) cs br, e.ins = ins → rowFields e cs br =
        [(0, 4, e.pc.toNat), (4, 4, e.fp.toNat)] ++
          (List.range cs.length).map (fun i ↦ (8 + 4 * i, 4, cs.getD i 0)) ++
          [(8 + 4 * cs.length, 4, br)] := by
  cases isXor <;> cases ins <;> simp only [arithOp, OpIns, Bool.false_eq_true, ite_true,
    ite_false] at h <;> exact ⟨rfl, rfl, fun e cs br he ↦ by simp only [rowFields, he]⟩

/-- `emitOf` of the op: the pc, `fp` and the program's instruction. -/
theorem emit_arith (prog : LeanVM.Semantics.LeanIsaProgram) (x : Mem GPow)
    (r : ProverAsm.Model.Execute.Run) (isXor : Bool) (a b cc : Nat) :
    (emitOf prog x r (arithOp isXor a b cc)).pc = UInt32.ofNat r.pc ∧
      (emitOf prog x r (arithOp isXor a b cc)).fp = UInt32.ofNat r.fp ∧
      (emitOf prog x r (arithOp isXor a b cc)).ins = ProverAsm.Model.Trace.insAt prog r.pc := by
  cases isXor <;> exact ⟨rfl, rfl, rfl⟩

/-! ## The tests -/

section
variable [Kraken.Labels] {env : Env}

/-- **The row count's test** (`movzwl`; `test $16383`) at region `0`'s `o`: its low 14 bits zero. -/
theorem chunkTest_at {o n : Nat} (h : env.load 0 o 2 = BitVec.ofNat 64 (n % 256 ^ 2)) :
    (SBool.cmp .eq .W32 (.bin .and .W32 (.un (.zext .W16) .W32 (.load 0 o 2)) (.lit 16383))
      (.lit 0)).eval env = decide (n % chunkRows = 0) := by
  show CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (UnOp.apply (.zext .W16) .W32 (env.load 0 o 2))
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

end

/-! ## The table past the bump -/

variable [Host] {k : Nat} {c : Ctx} {s0 : LS} {L : Nat} {m0 m : MachineData}

omit [Host] in
/-- A word of table `j`'s 32 bytes, a frame slot. -/
theorem rows_word (c : Ctx) (j o : Nat) :
    c.rows + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o = c.slot (1488 + 32 * j + o) := by
  rw [rows_slot]; exact (c.slot_shift _ _).symm

/-- **The op's table past the bump**: at `st1` (the loop at `s1`, the frame above `R` as at `m`),
its `n` rows; at `m`, as a walk loads them, its row count's test, its chunks' pointer and count. -/
theorem table_at {s1 : LS} {st1 : MachineData} (hon1 : On c s1 L st1)
    (hnw : NoWrap (c.R - 8#64) frameBytes)
    (hfr : ∀ p, InRange c.R walkFrame p → st1.dmem.get? p = m.dmem.get? p) (isXor : Bool)
    (ex : List Region) (ro : List Nat) (ret : BitVec 64) :
    ∃ n, RowsAt st1.dmem (c.rows + BitVec.ofNat 64 (32 * rowTable isXor))
        (tableHdr s1.rh (rowTable isXor)) n ∧
      (SBool.cmp .eq .W32 (.bin .and .W32 (.un (.zext .W16) .W32
        (.load 0 (1488 + 32 * rowTable isXor + 24 + 8) 2)) (.lit 16383)) (.lit 0)).eval
          (c.env m ex ro ret) = decide (n % chunkRows = 0) ∧
      (c.env m ex ro ret).load 0 (1488 + 32 * rowTable isXor + 8 + 8) 8 =
        (tableHdr s1.rh (rowTable isXor)).outer.ptr ∧
      (c.env m ex ro ret).load 0 (1488 + 32 * rowTable isXor + 16 + 8) 8 =
        BitVec.ofNat 64 (tableHdr s1.rh (rowTable isXor)).chunks.length := by
  have hj : rowTable isXor < 6 := by cases isXor <;> decide
  have hle : ∀ o ∈ [8, 16, 24], 1488 + 32 * rowTable isXor + o + 8 + 8 ≤ frameBytes := by
    cases isXor <;> decide
  obtain ⟨n, hn⟩ := hon1.rowsAt hj
  have back : ∀ o v, o ∈ [8, 16, 24] →
      WordAt st1.dmem (c.rows + BitVec.ofNat 64 (32 * rowTable isXor) + BitVec.ofNat 64 o) 8 v →
      WordAt m.dmem (c.slot (1488 + 32 * rowTable isXor + o)) 8 v := fun o v ho hw ↦
    wordAt_keep (rows_word c _ o ▸ hw) fun p hp ↦ (hfr p (slot_above hnw (hle o ho) (by decide) hp)).symm
  refine ⟨n, hn, chunkTest_at (slot_load (E3.wordAt_low (n := 2) (m := 6)
    (back 24 n (by simp) hn.2.1))), ?_, slot_load (back 16 _ (by simp) hn.1.2.2.1)⟩
  rw [slot_load (back 8 _ (by simp) hn.1.2.1), BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## The push -/

/-- **The op's step**: its table, its row of three counts (`RowOf3`), the pc and `fp`. -/
theorem AtRow.emit {isXor : Bool} {a b cc : Nat} {xp : Mem GPow} {s : LS}
    (h : AtRow c s0 L m0 isXor a b cc xp s m) :
    tableOf (emitOf c.prog s0.mem s0.r (arithOp isXor a b cc)).ins = rowTable isXor ∧
      RowOf3 (emitOf c.prog s0.mem s0.r (arithOp isXor a b cc)) ∧
      (emitOf c.prog s0.mem s0.r (arithOp isXor a b cc)).pc.toNat = s0.r.pc ∧
      (emitOf c.prog s0.mem s0.r (arithOp isXor a b cc)).fp.toNat = s0.r.fp := by
  obtain ⟨hEpc, hEfp, hEins⟩ := emit_arith c.prog s0.mem s0.r isXor a b cc
  obtain ⟨htab, hc3, hrowf⟩ := ins_row h.op.ins
  have hfpW : WordAt m.dmem (c.slot 92) 4 s0.r.fp := h.same.1 ▸ h.run.on.held.fp
  refine ⟨by rw [hEins]; exact htab, ⟨by rw [hEins]; exact hc3, fun cs br hcs ↦ ?_⟩, ?_, ?_⟩
  · rw [hrowf _ cs br hEins]
    match cs, hcs with
    | [_, _, _], _ => rfl
  · rw [hEpc]; exact Nat.mod_eq_of_lt (E1.wordAt_lt h.run.pc)
  · rw [hEfp]; exact Nat.mod_eq_of_lt (E1.wordAt_lt hfpW)

/-- **The op's cut at its push**, past the bump. -/
theorem AtRow.pushRun {isXor : Bool} {a b cc : Nat} {xp : Mem GPow} {s : LS}
    (h : AtRow c s0 L m0 isXor a b cc xp s m) : PushRun c s0 L m0 s m :=
  ⟨h.run.on, h.run.step, h.run.keeps, h.run.pc, h.run.steps, h.same⟩

/-- **The op's push** at its copy `D` of `Rows::push` (`D.j` the op's table), past the bump: the
table's `n` rows a multiple of `CHUNK`, into a new chunk (from `D.iM`, `newChunkG`); else into the
last chunk (from `D.i0`, `D.rP` the chunks' pointer, RBX their count, `push_inChunkG`); the back
edge (`D.iE`, `RowPost`), or a stop. -/
theorem rowPush {isXor : Bool} {D : PushCode} (hNW : NewChunkWalksAt D) (hRW : RowWalksAt D)
    (hD : rowTable isXor = D.j) (hE : D.iE = 5720) (hcs : calleeSaved D.rK = true)
    (hmal : MallocSpec c.rt c.S)
    (hgo : GrowOneAbortFor drowVecGrowOneSym 24 8 c.rt c.S) (hpl : Placed ExecuteMem.code k)
    (h0 : On c s0 L m0) {a b cc : Nat} {xp : Mem GPow} {s : LS}
    (h : AtRow c s0 L m0 isXor a b cc xp s m) {n : Nat}
    (hn : RowsAt m.dmem (tableAddr c D.j) (tableHdr s0.rh D.j) n) (hL : D.Low)
    {u0 u1 u2 ub : Nat} (hC : D.CountsAt c m u0 u1 u2 ub)
    (hcsE : [u0, u1, u2] = rowCounts (emitOf c.prog s0.mem s0.r (arithOp isXor a b cc)) (esCnt s0.es))
    (hbrE : ub = esBc s0.es s0.r.pc) :
    (n % chunkRows = 0 → Eventually (step1 Host.exe)
      (fun st ↦ RowPost c k s0 L m0 isXor a b cc xp st ∨ AllocAbort st) ⟨m, Host.addrOf (k + D.iM)⟩) ∧
    (n % chunkRows ≠ 0 → reg m D.rP = (tableHdr s0.rh D.j).outer.ptr →
      reg m .rbx = BitVec.ofNat 64 (tableHdr s0.rh D.j).chunks.length →
      Eventually (step1 Host.exe)
        (fun st ↦ RowPost c k s0 L m0 isXor a b cc xp st ∨ AllocAbort st) ⟨m, Host.addrOf (k + D.i0)⟩) := by
  obtain ⟨htab, he3, hepc, hefp⟩ := h.emit
  have hj : D.j < 6 := by rw [← hD]; cases isXor <;> decide
  have hsz : rowBytes.getD D.j 0 = 24 := by rw [← hD]; cases isXor <;> rfl
  have post : ∀ st, PushOut c k D s0 L m0 m (emitOf c.prog s0.mem s0.r (arithOp isXor a b cc))
      s.mem st → RowPost c k s0 L m0 isXor a b cc xp st := fun st hp ↦ by
    have H := hp.post hE
    rw [h.mem] at H; exact H
  have hbrE' : ub = esBc s0.es (emitOf c.prog s0.mem s0.r (arithOp isXor a b cc)).pc.toNat := by
    rw [hepc]; exact hbrE
  exact ⟨fun hmod ↦ (newChunkG hNW hRW hj hsz hcs hmal hgo hpl h0 h.pushRun hn hmod (htab.trans hD) he3
      hepc hefp hL hC hcsE hbrE').mono fun st ↦ Or.imp_left (post st),
    fun hmod h13 hbx ↦ (push_inChunkG hRW hj hsz hpl h0 h.pushRun (by rw [← tab_slot]; exact hn)
      hmod h13 hbx (htab.trans hD) he3 hepc hefp hC hcsE hbrE').mono fun st ↦ Or.imp_left (post st)⟩

/-! ## The row -/

/-- **The row** (`5590`): the result's bump, then the push into the op's table's last chunk or a
new one (`rowPush`), from `malloc`'s and `grow_one<Drow>`'s contracts. -/
theorem rowOk {K : MemWalkKit} {rt : Runtime} {S : Nat} (hmal : MallocSpec rt S)
    (hgo : GrowOneAbortFor drowVecGrowOneSym 24 8 rt S) : RowOk K rt S := by
  intro k hpl c s0 L isXor a b cc m0 x1 s m hK hrt hS hpre h
  subst hrt hS
  have h0 := hpre.on
  have hon := h.run.on
  have H := hon.held
  have hnw := hon.frame_noWrap
  -- The cell's count below `2^32 - 1`: the counts at most `30 · steps + 2`.
  have hcnt : (s.mem.cells (s0.r.fp + cc)).count + 1 < 2 ^ 32 := by
    obtain ⟨-, hle, hcs, -⟩ := h.solved
    obtain ⟨-, hc30, -, hst⟩ := h.op.cnt
    have h1 := hle.read (s0.r.fp + a)
    have h2 := h1.read (s0.r.fp + b)
    have hsc := ProverAsm.Model.Execute.Mem.sameCounts_put h.put
    have e1 : (readA x1 (s0.r.fp + a)).2.2.counts ≤ x1.counts + 1 := counts_le_read hle _
    have e2 : (readB x1 (s0.r.fp + a) (s0.r.fp + b)).2.2.counts ≤
        (readA x1 (s0.r.fp + a)).2.2.counts + 1 := counts_le_read h1 _
    have hcl : (s.mem.cells (s0.r.fp + cc)).count ≤
        (readB x1 (s0.r.fp + a) (s0.r.fp + b)).2.2.counts := by
      have := (hsc.countsLe h2) (s0.r.fp + cc)
      rwa [hsc.2] at this
    have hm : ProverAsm.Model.Execute.maxSteps = 134217728 := by decide
    rw [hm] at hst
    omega
  set ac := s0.r.fp + cc with hac
  have hlt : ac < s.mem.used := h.used
  -- The row's counts: `aa`'s and `ab`'s reads' (`448(%rsp)`, R14), `ac`'s before its bump (R12,
  -- `rB`'s), from `x1`, whose counts are the entry's (both `runArith`'s and `finish`'s steps add
  -- the three cells), so the steps' (`OpPre.rows`).
  have hsc : s.mem.cnt = cntBump (cntBump x1.cnt (s0.r.fp + a)) (s0.r.fp + b) := by
    rw [ProverAsm.Model.Execute.Mem.cnt_put h.put]
    show ((x1.read _).2.2.read _).2.2.cnt = _
    rw [read_cnt, read_cnt]
  have hx1 : x1.cnt = s0.mem.cnt := by
    have hfin : finish isXor x1 s0.r (s0.r.fp + a) (s0.r.fp + b) ac =
        .ok ((s.mem.bump ac).2, { s0.r with pc := s0.r.pc + 1 }) := by
      rw [finish_eq, h.put]; rfl
    have hA := ProverAsm.Model.Execute.runArith_cnt isXor s0.mem s0.r a b cc _
      (h.solved.1.trans hfin)
    have hB : ProverAsm.Model.Execute.Adds x1 (s.mem.bump ac).2
        [s0.r.fp + a, s0.r.fp + b, s0.r.fp + cc] :=
      (((ProverAsm.Model.Execute.adds_read x1 _).trans
        (ProverAsm.Model.Execute.adds_read _ _)).keep
        (ProverAsm.Model.Execute.Mem.cnt_put h.put)).trans (ProverAsm.Model.Execute.adds_bump _ _)
    funext i
    have e1 : (s.mem.bump ac).2.cnt i =
        s0.mem.cnt i + [s0.r.fp + a, s0.r.fp + b, s0.r.fp + cc].count i := hA i
    have e2 : (s.mem.bump ac).2.cnt i =
        x1.cnt i + [s0.r.fp + a, s0.r.fp + b, s0.r.fp + cc].count i := hB i
    omega
  have hcsE : [(readA x1 (s0.r.fp + a)).2.1, (readB x1 (s0.r.fp + a) (s0.r.fp + b)).2.1,
      (s.mem.cells ac).count] =
      rowCounts (emitOf c.prog s0.mem s0.r (arithOp isXor a b cc)) (esCnt s0.es) := by
    obtain ⟨-, hc3, -⟩ := ins_row h.op.ins
    have h3 : countsOf (emitOf c.prog s0.mem s0.r (arithOp isXor a b cc)).ins = 3 := by
      rw [(emit_arith c.prog s0.mem s0.r isXor a b cc).2.2]; exact hc3
    have hcells : (emitOf c.prog s0.mem s0.r (arithOp isXor a b cc)).cells =
        [s0.r.fp + a, s0.r.fp + b, s0.r.fp + cc] := by cases isXor <;> rfl
    rw [← hpre.rows.1, rowCounts_three h3 hcells, ← hx1, ← hsc]
    show [(x1.read _).2.1, ((x1.read _).2.2.read _).2.1, _] = _
    rw [read_count_cnt, read_count_cnt, read_cnt]
    rfl
  have hpg : ac < pageCells * s.mem.pages := Nat.lt_of_lt_of_le hlt H.mem.mem.usedLe
  have hpgi : ac / pageCells < s.mem.pages := by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hpg
  -- At `5590`: the cell `ac`, R12 its page, R13 its index.
  set env := c.env m (E3.cellEx s.hm ac) [5] 0 with henv
  have hwf : env.WFRo := E3.On.cell_wf hon hpg 0
  have hb5 := E3.cellEx_base5 (c := c) (s := s) m ac [5] 0
  have hb6 := E3.cellEx_base6 (c := c) (s := s) m ac [5] 0
  have hptr : env.load 2 8 8 = s.hm.pt.ptr :=
    (mem_load (o := 8) H.mem.mem.pages.hdr.2).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have hpgp : env.load 5 0 8 = s.hm.pg (ac / pageCells) := by
    refine (E1.load_of_wordAt ?_).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
    rw [hb5, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact H.mem.mem.pages.ptr _ hpgi
  have hz : ∀ b : BitVec 64, b + BitVec.ofInt 64 0 = b := fun b ↦ BitVec.add_zero b
  have hm : Match env E3.Set.s3709 m :=
    hon.handler_match (by simp) (by simp) (by simp) (by simp) (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · show E3.Set.entryB.eval _ = _ + _
        rw [hb5, hz]
        exact E3.entry_eval hptr h.r12
      · show E3.Set.cellB.eval _ = _ + _
        rw [hb6, hz]
        exact E3.cell_eval hpgp h.r13 (Nat.mod_lt _ (by decide)))
  -- The page check: `ac`'s page in the table.
  have hlen : env.load 2 16 8 = BitVec.ofNat 64 s.mem.pages := mem_load (o := 16) H.mem.mem.pages.len
  have hp64 : s.mem.pages < 2 ^ 64 := by
    have := E1.wordAt_lt H.mem.mem.pages.len; simpa using this
  have hpage : SBool.eval env (.cmp .ult .W64 (.reg .r12) (.load 2 16 8)) = true := by
    show CmpOp.apply .ult .W64 (reg m .r12) (env.load 2 16 8) = _
    rw [h.r12, hlen]
    have hp32 : (s0.r.fp + cc) / 2 ^ 16 < 2 ^ 64 := by
      have := h.op.ltC; unfold maxCells at this; omega
    have hpgi' : (s0.r.fp + cc) / 2 ^ 16 < s.mem.pages := hpgi
    simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult,
      E1.toNat_ofNat_lt hp32, E1.toNat_ofNat_lt hp64]
    simpa using hpgi'
  -- A bumped leaf: past the bump, the frame above `R` as at `m`.
  have bumped : ∀ (st1 : MachineState) (S' : SState), S' ∈ [rB.S1, rB.S2, rB.S3, rB.S4] →
      Match env S' st1.data →
      AtRow c s0 L m0 isXor a b cc s.mem { s with mem := (s.mem.bump ac).2 } st1.data ∧
        ∀ p, InRange c.R walkFrame p → st1.data.dmem.get? p = m.dmem.get? p := by
    intro st1 S' hS' hm1
    obtain ⟨hbl, hrsp, -⟩ := rB_leaves S' hS'
    obtain ⟨hon1, hst1, -, hfr1⟩ :=
      hon.bumpLeaf hlt hcnt hm1 hbl (m' := st1.data) rfl rfl (rsp_R hm1 hrsp)
    exact ⟨⟨h.run.next h0 hon1 hst1 hfr1, h.op, h.same, rfl⟩, hfr1⟩
  have hrh : s.rh = s0.rh := h.same.2.2.2.1
  -- The row's counts' sources past `rB`, below `2^32`.
  have hm32 : ProverAsm.Model.Execute.maxSteps = 134217728 := by decide
  have hu0 : (readA x1 (s0.r.fp + a)).2.1 < 2 ^ 32 := by
    rw [read_count_cnt]
    have h1 := h.solved.2.1 (s0.r.fp + a)
    have h2 := h.solved.2.2.1
    have h3 := h.op.cnt.2.1
    have h4 := h.op.cnt.2.2.2
    rw [hm32] at h4
    show (x1.cells _).count < _
    omega
  have hu1 : (readB x1 (s0.r.fp + a) (s0.r.fp + b)).2.1 < 2 ^ 32 := by
    show ((x1.read _).2.2.read _).2.1 < _
    rw [read_count_cnt]
    have h1 := (h.solved.2.1.read (s0.r.fp + a)) (s0.r.fp + b)
    have h2 := counts_le_read h.solved.2.1 (s0.r.fp + a)
    have h3 := h.solved.2.2.1
    have h4 := h.op.cnt.2.1
    have h5 := h.op.cnt.2.2.2
    rw [hm32] at h5
    show ((x1.read _).2.2.cells _).count < _
    omega
  have hu2 : (s.mem.cells ac).count < 2 ^ 32 := by omega
  have mkC : ∀ (D : PushCode) (st1 : MachineState) (S' : SState), D.c0 = 448 → D.c1 = none →
      D.rK = .r14 → S' ∈ [rB.S1, rB.S2, rB.S3, rB.S4] → Match env S' st1.data →
      (∀ p, InRange c.R walkFrame p → st1.data.dmem.get? p = m.dmem.get? p) →
      D.CountsAt c st1.data (readA x1 (s0.r.fp + a)).2.1 (readB x1 (s0.r.fp + a) (s0.r.fp + b)).2.1
        (s.mem.cells ac).count (s0.r.bytecodeCount s0.r.pc - 1) := by
    intro D st1 S' h0' h1' hK' hS' hm1 hfr1
    obtain ⟨-, -, h14, h12⟩ := rB_leaves S' hS'
    refine ⟨?_, fun _ ↦ ?_, (fun o ho ↦ by rw [h1'] at ho; cases ho), ?_, ?_, hu0, hu1, hu2,
      hpre.bc_prev.2⟩
    · rw [h0']
      exact wordAt_keep h.cntA fun p hp ↦ hfr1 p (slot_above hnw (by decide) (by decide) hp)
    · rw [hK']
      exact (reg_kept hm1 h14).trans h.cntB
    · exact (hm1.regs .r12 _ h12).trans (hon.cell_count hlt 0)
    · exact wordAt_keep h.run.count fun p hp ↦ hfr1 p (slot_above hnw (by decide) (by decide) hp)
  have hLX : xorPush.Low := ⟨by decide, fun o h ↦ by simp [xorPush] at h⟩
  have hLM : mulPush.Low := ⟨by decide, fun o h ↦ by simp [mulPush] at h⟩
  obtain ⟨h13X, hbxX, h13M, hbxM⟩ := rB_last
  have hpanic := rB_panic
  refine walk_then hpl rB hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ rfl hm
    ⟨fun st1 ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_,
      fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, trivial⟩
  · -- The page past the table: excluded.
    have h1 : (!(SBool.eval env (.cmp .ult .W64 (.reg .r12) (.load 2 16 8)))) = true := hc.1
    rw [hpage] at h1
    cases h1
  · -- `Xor`, a new chunk (`5670`).
    have hX : isXor = true := (tag_eval h.tag rfl).symm.trans hc.2.1
    subst hX
    obtain ⟨hA, hfr1⟩ := bumped st1 _ (by simp only [List.mem_cons, true_or]) hm1
    obtain ⟨n, hn, htest, -, -⟩ := table_at hA.run.on hnw hfr1 true (E3.cellEx s.hm ac) [5] 0
    have hz : n % chunkRows = 0 := by have := htest.symm.trans hc.1; simpa using this
    rw [hrh] at hn
    rw [state_eta hpc1]
    exact (rowPush newChunkWalks_xor rowWalks_xor rfl rfl rfl hmal hgo hpl h0 hA hn hLX
      (mkC xorPush st1 _ rfl rfl rfl (by simp) hm1 hfr1) hcsE hpre.bc_prev.1).1 hz
  · -- `Xor`, the last chunk (`5691`).
    have hX : isXor = true := (tag_eval h.tag rfl).symm.trans hc.2.1
    subst hX
    obtain ⟨hA, hfr1⟩ := bumped st1 _ (by simp only [List.mem_cons, true_or, or_true]) hm1
    obtain ⟨n, hn, htest, hp, hl⟩ := table_at hA.run.on hnw hfr1 true (E3.cellEx s.hm ac) [5] 0
    have hmod : n % chunkRows ≠ 0 := by have := htest.symm.trans hc.1; simpa using this
    rw [hrh] at hn hp hl
    rw [state_eta hpc1]
    exact (rowPush newChunkWalks_xor rowWalks_xor rfl rfl rfl hmal hgo hpl h0 hA hn hLX
      (mkC xorPush st1 _ rfl rfl rfl (by simp) hm1 hfr1) hcsE hpre.bc_prev.1).2 hmod
      ((hm1.regs .r13 _ h13X).trans hp) ((hm1.regs .rbx _ hbxX).trans hl)
  · -- `Mul`, a new chunk (`5620`).
    have hX : isXor = false := by
      have := (tag_eval h.tag rfl).symm.trans hc.2.1; simpa using this
    subst hX
    obtain ⟨hA, hfr1⟩ := bumped st1 _ (by simp only [List.mem_cons, true_or, or_true]) hm1
    obtain ⟨n, hn, htest, -, -⟩ := table_at hA.run.on hnw hfr1 false (E3.cellEx s.hm ac) [5] 0
    have hz : n % chunkRows = 0 := by have := htest.symm.trans hc.1; simpa using this
    rw [hrh] at hn
    rw [state_eta hpc1]
    exact (rowPush newChunkWalks_mul rowWalks_mul rfl rfl rfl hmal hgo hpl h0 hA hn hLM
      (mkC mulPush st1 _ rfl rfl rfl (by simp) hm1 hfr1) hcsE hpre.bc_prev.1).1 hz
  · -- `Mul`, the last chunk (`5641`).
    have hX : isXor = false := by
      have := (tag_eval h.tag rfl).symm.trans hc.2.1; simpa using this
    subst hX
    obtain ⟨hA, hfr1⟩ := bumped st1 _ (by simp only [List.mem_cons, true_or, or_true]) hm1
    obtain ⟨n, hn, htest, hp, hl⟩ := table_at hA.run.on hnw hfr1 false (E3.cellEx s.hm ac) [5] 0
    have hmod : n % chunkRows ≠ 0 := by have := htest.symm.trans hc.1; simpa using this
    rw [hrh] at hn hp hl
    rw [state_eta hpc1]
    exact (rowPush newChunkWalks_mul rowWalks_mul rfl rfl rfl hmal hgo hpl h0 hA hn hLM
      (mkC mulPush st1 _ rfl rfl rfl (by simp) hm1 hfr1) hcsE hpre.bc_prev.1).2 hmod
      ((hm1.regs .r13 _ h13M).trans hp) ((hm1.regs .rbx _ hbxM).trans hl)

end

#guard_axioms rowOk

end ProverX64V3Clmul.Execute.WalkMem.E3.Xor
