module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.RowLast
public import ProverX64V3Clmul.Execute.WalkMem.RowChunk
public import ProverX64V3Clmul.Execute.WalkMem.E3.Row
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `Xor`/`Mul` handler (x86-64): the row

From the result's bump (`5590`, `AtBump`) to the back edge (`5720`, `RowPost`): `rB`,
`Machine::bump` of `ac` (`On.bumpLeaf`), the bounds panic excluded (`ac` covered); then by R15's
tag the op's table (`rowTable`), its `n` rows a multiple of `CHUNK` (a new chunk, `NewChunkXOk`) or
not (the last chunk, `push_last`). `rowOk`: `RowOk` from `NewChunkXOk`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Xor

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail
open ProverX64V3Clmul.Execute.SegRun (cellAddr pageCells cellBytes)
open ProverAsm.Model.Execute (Mem maxCells emitOf)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The push into a new chunk** (`5670` for `Xor`, `5620` for `Mul`), past the bump: the op's
table's `n` rows a multiple of `CHUNK`; the back edge with the row pushed, or a stop (as `Deref`'s
`NewChunkOk`). -/
def NewChunkXOk [Host] (K : MemWalkKit) (rt : Runtime) (S : Nat) : Prop :=
  ∀ k, Placed ExecuteMem.code k → ∀ (c : Ctx) s0 L (isXor : Bool) a b cc m0 xp s m n,
    c.K = K → c.rt = rt → c.S = S → On c s0 L m0 → AtRow c s0 L m0 isXor a b cc xp s m →
    RowsAt m.dmem (tableAddr c (rowTable isXor)) (tableHdr s0.rh (rowTable isXor)) n →
    n % chunkRows = 0 →
    Eventually (step1 Host.exe) (fun st' ↦ RowPost c k s0 L m0 isXor a b cc xp st' ∨ AtStop st')
      ⟨m, Host.addrOf (k + if isXor then 5670 else 5620)⟩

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

/-- **R15's tag** against `0`: `Xor`. -/
theorem tag_eval {isXor : Bool} {m : MachineData} (h : TagR15 isXor m)
    (hr : env.regs .r15 = reg m .r15) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .r15) (.reg .r15)) (.lit 0)).eval env = isXor := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (env.regs .r15) (env.regs .r15))
    (BitVec.ofNat 64 0) = _
  unfold TagR15 at h
  rw [hr]
  cases isXor <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h <;>
    simp [CmpOp.apply, BinOp.apply, low, ext, Width.bits, h]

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
  refine ⟨n, hn, chunkTest_at (slot_load (WordAt.low (n := 2) (m := 6)
    (back 24 n (by simp) hn.2.1))), ?_, slot_load (back 16 _ (by simp) hn.1.2.2.1)⟩
  rw [slot_load (back 8 _ (by simp) hn.1.2.1), BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## The row -/

/-- **The row** (`5590`): the result's bump, then the push into the op's table's last chunk
(`push_last`) or a new one (`NewChunkXOk`). -/
theorem rowOk {K : MemWalkKit} {rt : Runtime} {S : Nat} (hnc : NewChunkXOk K rt S) :
    RowOk K rt S := by
  intro k hpl c s0 L isXor a b cc m0 x1 s m hK hrt hS h0 h
  have hon := h.run.on
  have H := hon.held
  have hnw := hon.frame_noWrap
  -- The cell's count below `2^32 - 1`: the counts at most `30 · steps + 2`.
  have hcnt : (s.mem.cells (s0.r.fp + cc)).count + 1 < 2 ^ 32 := by
    obtain ⟨-, hle, hcs⟩ := h.solved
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
    rw [state_eta hpc1]
    exact hnc k hpl c s0 L true a b cc m0 s.mem _ st1.data n hK hrt hS h0 hA (hrh ▸ hn) hz
  · -- `Xor`, the last chunk (`5691`).
    have hX : isXor = true := (tag_eval h.tag rfl).symm.trans hc.2.1
    subst hX
    obtain ⟨hA, hfr1⟩ := bumped st1 _ (by simp only [List.mem_cons, true_or, or_true]) hm1
    obtain ⟨n, hn, htest, hp, hl⟩ := table_at hA.run.on hnw hfr1 true (E3.cellEx s.hm ac) [5] 0
    have hmod : n % chunkRows ≠ 0 := by have := htest.symm.trans hc.1; simpa using this
    rw [hrh] at hn hp hl
    rw [state_eta hpc1]
    exact push_last hpl h0 rowWalks_xor hA hn hmod ((hm1.regs .r13 _ h13X).trans hp)
      ((hm1.regs .rbx _ hbxX).trans hl)
  · -- `Mul`, a new chunk (`5620`).
    have hX : isXor = false := by
      have := (tag_eval h.tag rfl).symm.trans hc.2.1; simpa using this
    subst hX
    obtain ⟨hA, hfr1⟩ := bumped st1 _ (by simp only [List.mem_cons, true_or, or_true]) hm1
    obtain ⟨n, hn, htest, -, -⟩ := table_at hA.run.on hnw hfr1 false (E3.cellEx s.hm ac) [5] 0
    have hz : n % chunkRows = 0 := by have := htest.symm.trans hc.1; simpa using this
    rw [state_eta hpc1]
    exact hnc k hpl c s0 L false a b cc m0 s.mem _ st1.data n hK hrt hS h0 hA (hrh ▸ hn) hz
  · -- `Mul`, the last chunk (`5641`).
    have hX : isXor = false := by
      have := (tag_eval h.tag rfl).symm.trans hc.2.1; simpa using this
    subst hX
    obtain ⟨hA, hfr1⟩ := bumped st1 _ (by simp only [List.mem_cons, true_or, or_true]) hm1
    obtain ⟨n, hn, htest, hp, hl⟩ := table_at hA.run.on hnw hfr1 false (E3.cellEx s.hm ac) [5] 0
    have hmod : n % chunkRows ≠ 0 := by have := htest.symm.trans hc.1; simpa using this
    rw [hrh] at hn hp hl
    rw [state_eta hpc1]
    exact push_last hpl h0 rowWalks_mul hA hn hmod ((hm1.regs .r13 _ h13M).trans hp)
      ((hm1.regs .rbx _ hbxM).trans hl)

end

#guard_axioms rowOk

end ProverX64V3Clmul.Execute.WalkMem.E3.Xor
