module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.Common
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Common

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the bumps

From `5262` (`AtTail`), `Machine::bump` of `a2` (R13), then of `a3` (R15), each after
`Mem::grow` when the cell is past `used` (`tail_bumps`). The bounds panics (8083) are excluded
(the cells are covered). At `5309` (the `Drow` table's row count `n` a multiple of `CHUNK`: a new
chunk) or `5330` (else; R13 the chunks' pointer, RBX their count), the loop holds the machine
`derefBumps`.

- `OpRun.next`: an op handler's cut, carried by a step that keeps the frame above `R`.
- `On.retLeaf`: a leaf that wrote only the return slot, at RSP `R`.
- `On.growCall`: `Mem::grow`'s call and return from a machine at RSP `R - 8`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E3 ProverX64V3Clmul.Execute.WalkMem.E3.Set
open ProverX64V3Clmul.Execute.SegRun (pageCells)
open ProverAsm.Model.Execute (Mem maxCells)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- The machine `m` with RSP `R`: a call leaf's state seen from the caller's frame. -/
def atR (c : Ctx) (m : MachineData) : MachineData := { m with regs := m.regs.set64 .rsp c.R }

/-! ## Words -/

omit [Host] in
theorem wordOf_add (d : DataMem) (a : BitVec 64) (n m : Nat) :
    wordOf d a (n + m) = wordOf d a n + 256 ^ n * wordOf d (a + BitVec.ofNat 64 n) m := by
  unfold wordOf
  rw [List.range_add, List.map_append, List.sum_append, List.map_map, ← List.sum_map_mul_left]
  congr 2
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, BitVec.add_assoc, ← BitVec.ofNat_add, pow_add]
  ring

/-- **A word's low bytes**: the first `n` of its `n + m` bytes hold it modulo `256 ^ n`. -/
theorem WordAt.low {d : DataMem} {a : BitVec 64} {n m v : Nat} (h : WordAt d a (n + m) v) :
    WordAt d a n (v % 256 ^ n) := by
  refine ⟨fun i hi ↦ h.1 i (by omega), ?_⟩
  rw [← h.2, wordOf_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  exact wordOf_lt' d a n
where
  wordOf_lt' (d : DataMem) (a : BitVec 64) (n : Nat) : wordOf d a n < 256 ^ n := by
    induction n with
    | zero => simp [wordOf]
    | succ n ih =>
      rw [wordOf_add, pow_succ]
      have h1 : wordOf d (a + BitVec.ofNat 64 n) 1 < 256 := by
        simp only [wordOf, List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          pow_zero, mul_one, add_zero]
        exact UInt8.toNat_lt _
      have : 256 ^ n * wordOf d (a + BitVec.ofNat 64 n) 1 ≤ 256 ^ n * 255 :=
        Nat.mul_le_mul_left _ (by omega)
      omega

variable [Host] {k : Nat} {c : Ctx} {s0 s : LS} {L : Nat} {m0 m : MachineData}

theorem atR_rsp (m : MachineData) : rspOf (atR c m) = c.R := get64_set64_self _ _ _

/-! ## The handler's cut, carried -/

/-- **An op handler's cut, carried** by a step to `s'` at `m'` that keeps the frame above `R`. -/
theorem OpRun.next (h0 : On c s0 L m0) (h : OpRun c s0 L m0 s m) {s' : LS} {m' : MachineData}
    (hon : On c s' L m') (hst : Step c s s' [] m m')
    (hfr : ∀ p, InRange c.R walkFrame p → m'.dmem.get? p = m.dmem.get? p) :
    OpRun c s0 L m0 s' m' := by
  have hnw := h.on.frame_noWrap
  have hk : KeepsLocals c false m m' := fun p hp ↦ hfr p (local_above hnw hp)
  exact ⟨hon, Step.trans h0 h.on h.step hst, fun p hp ↦ (hk p (.inl hp)).trans (h.keeps p hp),
    h.iter.keep hk, wordAt_keep h.count fun p hp ↦ hfr p (slot_above hnw (by decide) (by decide) hp)⟩

/-- **A leaf that wrote nothing**, RSP `R`: the cut carried. -/
theorem OpRun.same (h0 : On c s0 L m0) (h : OpRun c s0 L m0 s m) {m' : MachineData}
    (hd : m'.dmem = m.dmem) (hrsp : rspOf m' = c.R) (hdf : m'.df = m.df) : OpRun c s0 L m0 s m' :=
  h.next h0 (h.on.congr hd (hrsp.trans h.on.rsp.symm) hdf)
    (Step.of_fixed h.on (fun p hp ↦ by rw [hd]; exact hp) (W := fun _ ↦ False)
      (fun p _ ↦ by rw [hd]) (fun _ hp ↦ hp.elim))
    fun p _ ↦ by rw [hd]

/-- **A leaf that wrote only the return slot** (region `0`'s `[0, 8)`), at a machine with its memory
and RSP `R`: the loop at `s`, a step, the frame above `R` kept. -/
theorem On.retLeaf (h : On c s L m) {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    (hwf : (c.env m ex ro ret).WFRo) {S : SState} {st : MachineData}
    (hm : Match (c.env m ex ro ret) S st) (hw : writesWithin S [(0, 0, 8)] = true)
    (hok : frameFree false ro [(0, 0, 8)] = true) {m' : MachineData} (hd : m'.dmem = st.dmem)
    (hdf : m'.df = st.df) (hrsp : rspOf m' = c.R) :
    On c s L m' ∧ Step c s s [] m m' ∧ ∀ p, InRange c.R walkFrame p → m'.dmem.get? p = m.dmem.get? p := by
  obtain ⟨hk, hs, hW, -⟩ := h.leafW hwf hm hw hok
  have hk' : Kept m.dmem m'.dmem := by rw [hd]; exact hk
  have hs' : SameOutside m.dmem m'.dmem (LeafW c m ex ro ret [(0, 0, 8)]) := by rw [hd]; exact hs
  exact ⟨h.of_frame hrsp (hdf.trans (hm.df.trans h.df)) hk' hs' hW,
    Step.of_fixed h hk' hs' fun p hp ↦ c.frame_or_name (hW p hp).1,
    fun p hp ↦ hs' p (not_leafW_ret h.frame_noWrap hp)⟩

/-! ## `Mem::grow` -/

/-- **`Mem::grow(ma, a)`**, called at `st1` (RSP `R - 8`, the memory of `mv`, at which the loop is
at `s`), `a` at or past `used`: at the return `j`, the loop at `s` with the `Mem` grown, a step from
`mv`, the callee-saved registers and the frame above `R` kept; or a stop. -/
theorem On.growCall (hg : MemGrowSpec c.rt c.S) (hbaby : BabyBlocksPos) {mv : MachineData}
    (h : On c s L mv) {env : Env} {j : Nat} {st1 : MachineState}
    (hpc : Stop.Ok env k st1 (.call memGrowLabel j)) (hd : st1.data.dmem = mv.dmem)
    (hdf : st1.data.df = false) (hrsp : rspOf st1.data = c.R - 8#64)
    (hrdi : reg st1.data .rdi = c.ma) {a : Nat} (hrsi : reg st1.data .rsi = BitVec.ofNat 64 a)
    (ha : a < 2 ^ 32) (hle : s.mem.used ≤ a) {R : MachineState → Prop}
    (hstop : ∀ st, AtStop st → Eventually (step1 Host.exe) R st)
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + j) →
      ∀ (σ' : RtState) (hm' : MemHdrs) (tb' : Option Hints.GPowHdr),
      On c { s with σ := σ', mem := s.mem.grow a, hm := hm', tb := tb' } L st2.data →
      Step c s { s with σ := σ', mem := s.mem.grow a, hm := hm', tb := tb' } [] mv st2.data →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) →
      (∀ p, InRange c.R walkFrame p → st2.data.dmem.get? p = mv.dmem.get? p) →
      Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st1 := by
  have hk : Kept mv.dmem st1.data.dmem := by rw [hd]; exact fun _ hp ↦ hp
  have hs : SameOutside mv.dmem st1.data.dmem (fun _ ↦ False) := fun p _ ↦ by rw [hd]
  have hpre := h.memCallPre hrsp hdf hk hs (fun _ h ↦ h.elim)
  have hrsiN : (reg st1.data .rsi).toNat = a := by rw [hrsi, E1.toNat_ofNat_lt (by omega)]
  refine call_leafS hpc (hg s.σ s.hm s.mem s.tb)
    ⟨by rw [hrdi]; exact hpre, by rw [hrsiN]; exact ha, by rw [hrsiN]; exact hle⟩
    (fun st2 hpc2 hrsp2 hQ ↦ ?_) hstop
  rw [hrdi, hrsiN] at hQ
  have hrsp2' : rspOf st2.data = c.R := by rw [hrsp2, hrsp]; exact BitVec.sub_add_cancel _ _
  have hsv : Saved st1.data st2.data := by
    obtain ⟨-, σ'', hm'', tb'', hrp, -⟩ := hQ
    exact hrp.1
  obtain ⟨σ', hm', tb', hon, hstep, -, hfr⟩ :=
    h.of_memCall hrsp hk hs (fun _ h ↦ h.elim) hQ (fun _ h ↦ h.elim) hrsp2' hbaby
  exact cont st2 hpc2 σ' hm' tb' hon hstep (fun r hr ↦ hsv.1 r hr)
    fun p hp ↦ (hfr p hp id).trans (by rw [hd])

/-! ## The model through the bumps -/

theorem grow_bump {x : Mem GPow} {a : Nat} (h : x.used ≤ a) : ((x.grow a).bump a).2 = (x.bump a).2 := by
  have e : x.ensure a = x.grow a := by unfold Mem.ensure; simp [h]
  rw [← e, bump_ensure]

theorem grow_used {x : Mem GPow} {a : Nat} : (x.grow a).used = a + 1 := by
  simp [Mem.grow, Mem.reserve]

theorem grow_cells {x : Mem GPow} {a : Nat} : (x.grow a).cells = x.cells := by
  simp [Mem.grow, Mem.reserve]

theorem grow_counts {x : Mem GPow} {a : Nat} : (x.grow a).counts = x.counts := by
  simp [Mem.grow, Mem.reserve]

theorem bump_used_of_lt {x : Mem GPow} {a : Nat} (h : a < x.used) : (x.bump a).2.used = x.used := by
  rw [bump_of_lt h]

/-! ## The bumps -/

/-- **The `Drow` table's rows** (`RowSet`'s table `3`, at `1584(%rsp)`). -/
theorem On.rows3 (h : On c s L m) : ∃ n, RowsAt m.dmem (c.slot 1584) (tableHdr s.rh 3) n := by
  obtain ⟨hl, hall⟩ := h.held.rows
  have h3 : 3 < s.rh.length := by omega
  obtain ⟨n, hn⟩ := hall 3 h3
  have hh : tableHdr s.rh 3 = s.rh[3] := by simp [tableHdr, List.getD_eq_getElem?_getD, h3]
  have ha : c.rows + BitVec.ofNat 64 (32 * 3) = c.slot 1584 := by
    simp only [Ctx.rows, Ctx.slot, BitVec.add_assoc]; rfl
  exact ⟨n, by rw [hh, ← ha]; exact hn⟩

/-- **After the bumps**: the loop at `s'` (`OpRun`), the machine `x`, the rest the entry's. -/
structure Bumped (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (x : Mem GPow) (s' : LS)
    (m : MachineData) : Prop where
  run : OpRun c s0 L m0 s' m
  mem : s'.mem = x
  same : s'.r = s0.r ∧ s'.ks = s0.ks ∧ s'.es = s0.es ∧ s'.rh = s0.rh ∧ s'.hk = s0.hk

/-- **At a bump of the cell `a` in register `r`**: the loop at `s` (`OpRun`), `a` covered, the
machine bumped there the bumps' so far; R13 `a2`, R15 `a3`. -/
structure AtBump (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (a2 a3 : Nat) (s : LS)
    (m : MachineData) : Prop where
  run : OpRun c s0 L m0 s m
  same : s.r = s0.r ∧ s.ks = s0.ks ∧ s.es = s0.es ∧ s.rh = s0.rh ∧ s.hk = s0.hk
  lt2 : a2 < maxCells
  lt3 : a3 < maxCells
  r13 : reg m .r13 = BitVec.ofNat 64 a2
  r15 : reg m .r15 = BitVec.ofNat 64 a3

/-- The cell's page within the table: `a < used ≤ CELLS · pages`. -/
theorem page_lt {x : Mem GPow} {d : DataMem} {ma : BitVec 64} {hm : MemHdrs}
    (H : MemFullAt d ma hm x) {a : Nat} (h : a < x.used) : a / pageCells < x.pages := by
  rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]
  exact Nat.lt_of_lt_of_le h H.mem.usedLe

/-- `used ≤ a`, as the walk's check (`usedLe`) evaluates it. -/
theorem usedLe_eval [Kraken.Labels] {env : Env} {r : Reg64} {a u : Nat}
    (hu : env.load 2 736 8 = BitVec.ofNat 64 u) (hr : env.regs r = BitVec.ofNat 64 a)
    (hu64 : u < 2 ^ 64) (ha : a < 2 ^ 64) : (usedLe r).eval env = decide (u ≤ a) :=
  grow_eval (t := .reg r) hu hr hu64 ha


/-! ## A leaf's registers -/

section
variable {ex : List Region} {ro : List Nat} {ret : BitVec 64} {S : SState} {st : MachineData}

/-- RSP `.ptr 0 0`: `R - 8`, a call's. -/
theorem rsp_call (hm : Match (c.env m ex ro ret) S st) (h : S.reg .rsp = some (.ptr 0 0)) :
    rspOf st = c.R - 8#64 := by
  show st.regs.get64 .rsp = _
  rw [hm.regs .rsp _ h]
  have := eval_ptr (env := c.env m ex ro ret) (show (c.env m ex ro ret).regions[0]? =
    some (c.R - 8#64, frameBytes) from rfl) 0
  simpa using this

/-- RSP `.ptr 0 8`: `R`. -/
theorem rsp_R (hm : Match (c.env m ex ro ret) S st) (h : S.reg .rsp = some (.ptr 0 8)) :
    rspOf st = c.R := by
  show st.regs.get64 .rsp = _
  rw [hm.regs .rsp _ h]
  exact (eval_ptr (show (c.env m ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) from rfl)
    8).trans (BitVec.sub_add_cancel _ _)

/-- A register `.ptr 2 0`: the `Mem`. -/
theorem reg_ma (hm : Match (c.env m ex ro ret) S st) {r : Reg64} (h : S.reg r = some (.ptr 2 0)) :
    reg st r = c.ma := by
  show st.regs.get64 r = _
  rw [hm.regs r _ h]
  have := eval_ptr (env := c.env m ex ro ret) (show (c.env m ex ro ret).regions[2]? =
    some (c.ma, memBytes) from rfl) 0
  simpa using this

/-- A register kept by the leaf. -/
theorem reg_kept (hm : Match (c.env m ex ro ret) S st) {r : Reg64} (h : S.reg r = some (.reg r)) :
    reg st r = reg m r :=
  hm.regs r _ h

end

/-! ## The bump of `a2` -/

/-- **From `5262` to the bump of `a2`** (`5265`): `Mem::grow(a2)` first when `used ≤ a2`. At `5265`
the loop at `s1`, `a2` covered, the machine bumped there `x`'s. -/
theorem to_bump2 (hpl : Placed ExecuteMem.code k) (hg : MemGrowSpec c.rt c.S)
    (hbaby : BabyBlocksPos) (h0 : On c s0 L m0) {a2 a3 : Nat} (h : AtBump c s0 L m0 a2 a3 s m)
    (hrsi : reg m .rsi = c.ma) {R : MachineState → Prop}
    (hstop : ∀ st, AtStop st → Eventually (step1 Host.exe) R st)
    (cont : ∀ st : MachineState, st.pc = Host.addrOf (k + 5265) → ∀ s1 : LS,
      AtBump c s0 L m0 a2 a3 s1 st.data → a2 < s1.mem.used →
      (s1.mem.bump a2).2 = (s.mem.bump a2).2 → s1.mem.cells = s.mem.cells →
      s1.mem.counts = s.mem.counts → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + 5262)⟩ := by
  have hon := h.run.on
  have H := hon.held
  let env := c.env m [] [] (Host.addrOf (k + 6757)).toBitVec
  have hwf : env.WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hb2 : env.regions[2]? = some (c.ma, memBytes) := rfl
  have hm : Match env s5262 m := hon.handler_match (by simp) (by simp) (fun p hp ↦ by
      simp only [List.mem_singleton] at hp
      subst hp
      show reg m .rsi = _
      rw [hrsi]
      have := eval_ptr hb2 0
      simpa using this.symm) (by simp) (by simp)
  have ha2 : a2 < 2 ^ 32 := by have := h.lt2; unfold maxCells at this; omega
  have hused : env.load 2 736 8 = BitVec.ofNat 64 s.mem.used := mem_load (o := 736) H.mem.mem.used
  have hu64 : s.mem.used < 2 ^ 64 := by have := E1.wordAt_lt H.mem.mem.used; simpa using this
  have hle := usedLe_eval (r := .r13) hused h.r13 hu64 (by omega)
  obtain ⟨hw0, hrsp0, hrdi0, hrsi0, h13a, h15a, hmem1, hrsp1, h13b, h15b⟩ := l5262
  refine walk_then hpl w5262 hwf ⟨rfl, trivial⟩ rfl hm
    ⟨fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, trivial⟩
  · -- `used ≤ a2`: `Mem::grow(a2)`, then on to the bump.
    have hge : s.mem.used ≤ a2 := by
      have := hle.symm.trans hc.1; simpa using this
    obtain ⟨honv, hstv, hfrv⟩ := hon.retLeaf hwf hm1 hw0 (by decide) (m' := atR c st1.data) rfl rfl
      (atR_rsp _)
    have hrunv := h.run.next h0 honv hstv hfrv
    refine honv.growCall hg hbaby hpc1 rfl (hm1.df.trans hon.df) (rsp_call hm1 hrsp0)
      (reg_ma hm1 hrdi0) ((reg_kept hm1 (r := .r13) h13a ▸ hm1.regs .rsi _ hrsi0).trans
        (by rw [show (Sym.reg .r13).eval env = reg m .r13 from rfl, h.r13])) ha2 hge hstop
      fun st2 hpc2 σ' hm' tb' hon2 hst2 hcs hfr2 ↦ ?_
    have hrun2 := hrunv.next h0 hon2 hst2 hfr2
    have h13 : reg st2.data .r13 = BitVec.ofNat 64 a2 :=
      (hcs .r13 rfl).trans ((reg_kept hm1 h13a).trans h.r13)
    have h15 : reg st2.data .r15 = BitVec.ofNat 64 a3 :=
      (hcs .r15 rfl).trans ((reg_kept hm1 h15a).trans h.r15)
    -- `Mem::grow`'s return: on to the bump.
    have hwf2 : (c.env st2.data [] [] 0).WFRo := hon2.env_wf (by simp) (by simp) (by simp)
    have hm2 : Match (c.env st2.data [] [] 0) sNone st2.data :=
      hon2.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
    obtain ⟨hmem3, hrsp3, h13c, h15c⟩ := l6757
    refine walk_then hpl w6757 hwf2 ⟨trivial, trivial⟩ hpc2 hm2
      ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
    have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq_ro hwf2 hmem3
    have hrun3 := hrun2.same h0 hd3 (rsp_R hm3 hrsp3) hm3.df
    exact cont st3 hpc3 _ ⟨hrun3, h.same, h.lt2, h.lt3, (reg_kept hm3 h13c).trans h13,
      (reg_kept hm3 h15c).trans h15⟩ (by rw [grow_used]; omega) (grow_bump hge) grow_cells
      grow_counts
  · -- `a2 < used`: on to the bump.
    have hlt : a2 < s.mem.used := by
      have := hle.symm.trans hc.1; simpa using this
    have hd1 : st1.data.dmem = m.dmem := hm1.dmem_eq_ro hwf hmem1
    exact cont st1 hpc1 s ⟨h.run.same h0 hd1 (rsp_R hm1 hrsp1) hm1.df, h.same, h.lt2, h.lt3,
      (reg_kept hm1 h13b).trans h.r13, (reg_kept hm1 h15b).trans h.r15⟩ hlt rfl rfl rfl

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail
