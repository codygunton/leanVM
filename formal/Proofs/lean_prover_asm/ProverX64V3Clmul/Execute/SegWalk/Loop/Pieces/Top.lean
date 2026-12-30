module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.Env
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Run
public import ProverX64V3Clmul.Execute.SegWalk.Loop.EnvIn
public import ProverX64V3Clmul.Execute.Word
public meta import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.Env
public meta import ProverX64V3Clmul.Execute.SegWalk.Loop.Inv
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
import Mathlib.Tactic.IntervalCases
public meta import ProverAsm.Heavy

-- `segJtTargets`' labels (`s!".LSegmentsSegment_{n}"`), reduced by the kernel.
import all Init.Data.Repr
/-!
# `walk::<Segment>`'s hint loop's body and the hint dispatch (x86-64)

`.LBB520_31` (directive 256), the hint loop's body: the `i`th hint of the pc's list at `hp + 40 i`
(`hp` at slot `472`), its stream's index at `sp + 4 i` (`sp` at slot `512`) into R14D, the index to
slot `112`, the hint to RDI and slot `32`, then the jump through `.LJTI520_0` by the hint's tag
(`hintEntries`). `top_piece`: from `TopSt`, `HintSt` at the hint's handler (`Pieces.top`).

The walk's extra regions (`topEx`, all read-only): `5` the hint (40 bytes), `6` its stream's index
(4), `7` the jump table (`.LJTI520_0`, 64). The tag (the hint's first `u32`) is below 16
(`topBd`), which bounds the table's indexed load.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.Word (add64_eval)
open ProverX64V3Clmul.Execute.SegRun (segBytes SegJtAt segJtLabel segJtTargets segJtRegions)
open ProverX64V3Clmul.Execute.WalkMem (hintTag ListAt)
open ProverAsm.Model.Execute (walkHead)
open ProverX64V3Clmul.Hints (inRange_off0)

@[expose] public section

/-- `5 i` as the code forms it (`leaq (%rsi,%rsi,4)`). -/
def topI5 : Sym := .bin .add .W64 (.reg .rsi) (.bin .mul .W64 (.reg .rsi) (.lit 4))

/-- The hint's address: the hints' pointer (slot `472`) plus `40 i`. -/
def topHintA : Sym := .bin .add .W64 (.load 0 480 8) (.bin .mul .W64 topI5 (.lit 8))

/-- The stream's index's address: the indices' pointer (slot `512`) plus `4 i`. -/
def topSidA : Sym := .bin .add .W64 (.load 0 520 8) (.bin .mul .W64 (.reg .rsi) (.lit 4))

/-- The jump's target: the table's base plus its entry at the tag. -/
def topJmp : Sym :=
  .bin .add .W64 (.label (segJtLabel 0))
    (.un (.sext .W32) .W64 (.loadx 7 0 (.bin .mul .W64 (.load 5 0 4) (.lit 4)) 4))

/-- The walk's state at the body. -/
def topS : SState :=
  handlerS [40, 4, 64] [5, 6, 7] [] [] [(topHintA, 5, 0), (topSidA, 6, 0)] [(segJtLabel 0, 7)]
    [(.load 5 0 4, 16)]

/-- The body's writes: the hint to slot `32`, the index to slot `112`. -/
def topLim : List (Nat × Nat × Nat) := [(0, 40, 48), (0, 120, 128)]

/-- The body's extra regions: the hint, its stream's index, the jump table. -/
def topEx [Kraken.Labels] (hp sp : BitVec 64) (i : Nat) : List Region :=
  [(hintAddr hp i, 40), (sp + BitVec.ofNat 64 (4 * i), 4), (addrOf (segJtLabel 0), 64)]

end

set_option Elab.async false

sym_walk wTop := run code [] [] 256 topS

public section

/-- **The leaves**: one, the jump by the tag. -/
theorem top_leaves : run code [] [] 256 topS = some [⟨[], wTop.S0, .jmpAt topJmp⟩] := by
  rw [wTop]; rfl

/-- The body's leaf: its writes; R14 the stream's index, RDI the hint; R10, RSP, R15 kept. -/
theorem top_leaf : wTop.S0.mem = [⟨0, 40, 8, topHintA⟩, ⟨0, 120, 8, .reg .rsi⟩] ∧
    wTop.S0.reg .r14 = some (.load 6 0 4) ∧ wTop.S0.reg .rdi = some topHintA ∧
    wTop.S0.reg .r10 = some (.reg .r10) ∧ wTop.S0.reg .rsp = some (.ptr 0 8) ∧
    wTop.S0.reg .r15 = some (.reg .r15) := by
  decide +kernel

theorem top_lim : writesWithin wTop.S0 topLim = true ∧ frameFree true [5, 6, 7] topLim = true := by
  decide +kernel

/-- **The hint handlers' entries are `.LJTI520_0`'s targets.** -/
theorem hintEntry_label : ∀ t < 16, SegmentsSegment.code[hintEntry t]? = ((segJtTargets 0)[t]?).map .label := by
  decide +kernel

/-! ## The pass's facts -/

variable [Host] {E : RunCfg} {k : Nat} {c : Ctx} {a : Start}

omit [Host] in
/-- A pass's pc is in the program: the head's test passed. -/
theorem Pass.pcLtSize {s0 : LS} (pass : Pass c a s0) (hne : 0 < c.plan.prog.size) :
    s0.r.pc < c.plan.prog.size := by
  have h := pass.head
  unfold walkHead at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · omega

/-- **A hint handler's entry**, the code at `k`: the table's target `t`. -/
theorem hintEntry_addr (hpl : Placed code k) {t : Nat} (ht : t < 16) :
    (Kraken.label! ((segJtTargets 0)[t]'(by simp [segJtTargets]; omega))) =
      Host.addrOf (k + hintEntry t) := by
  apply hpl.label
  rw [hintEntry_label t ht, List.getElem?_eq_getElem]
  rfl

/-- **The hint loop's body**: from `TopSt`, the hint's handler's entry (`Pieces.top`). -/
theorem top_piece (hR : E.Ok) (hCI : CallIn E c a) (hpl : Placed code k) {s0 : LS} {i : Nat} {st : MachineState}
    (h : TopSt k c a s0 i st) :
    Eventually E.tr (fun st ↦ HintSt k c a s0 i st ∨ E.Stp st) st := by
  obtain ⟨hpc, s, l, hi, pass, hl, hup, hks, hrows, hon, acc, hit, w792, w472, w512, hrsi,
    hr10⟩ := h
  have H := hon.held
  have hM : MemOk a s.r s.mem := pass.mem.hints hup
  have hL := hCI.loopIn hon acc.toAcc hM
  have hpcLt := pass.pcLtSize H.plan.nonempty
  set pc := s0.r.pc with hpcd
  set hp := (c.lp pc).1 with hhpd
  set sp := (c.lp pc).2 with hspd
  -- The pc's list: its hints at `hp`, its stream indices at `sp`.
  obtain ⟨-, -, e1, e2, hLA⟩ := H.listAt hpcLt hl
  obtain ⟨htag, hfields, -, hsidW⟩ := hLA.hint i hi
  rw [e1] at htag hfields
  have esp : c.ph.streams + BitVec.ofNat 64 (4 * (c.ph.lfirst (c.ph.atv pc - 1) + i)) =
      sp + BitVec.ofNat 64 (4 * i) := by
    rw [hspd, e2, Nat.mul_add, add_ofNat_add]
  rw [esp] at hsidW
  set h := l.hints[i].1 with hh
  set sid := l.hints[i].2 with hsidd
  have htag16 : hintTag h < 16 := hintTag_lt h
  have hlenLt : l.hints.length < 2 ^ 64 := by
    have := LoopEnv.lt_of_wordAt w792; simpa using this
  have hsidLt : sid < 2 ^ 32 := by have := LoopEnv.lt_of_wordAt hsidW; simpa using this
  -- The plan's ranges: the hint's 40 bytes, the stream index's 4, among the shared reads.
  have hqH : PlanRange c (hintAddr hp i, 40) :=
    .inr (.inr (.inr (.inr ⟨pc, hpcLt, l, hl, i, hi, .inl rfl⟩)))
  have hqS : PlanRange c (sp + BitVec.ofNat 64 (4 * i), 4) :=
    .inr (.inr (.inr (.inr ⟨pc, hpcLt, l, hl, i, hi, .inr rfl⟩)))
  have hrd : ∀ {q : Region}, PlanRange c q → 0 < q.2 → Mapped st.data.dmem q.1 q.2 ∧
      NoWrap q.1 q.2 ∧ ∀ r ∈ c.loopRegs, Apart q.1 q.2 r.1 r.2 :=
    fun hq hq0 ↦ H.planRange_ex hq hq0
  -- The jump table.
  have hjtR : (addrOf (segJtLabel 0), 64) ∈ segJtRegions := by simp [segJtRegions, segJtTargets]
  obtain ⟨hjnw, -, -, hjap, -, -⟩ := H.jt.2 _ hjtR
  have hjmap : Mapped st.data.dmem (addrOf (segJtLabel 0)) 64 := by
    intro j hj
    obtain ⟨v, hv, -⟩ := H.jt.1 0 (by decide) (j / 4)
      (by simp only [segJtTargets, List.length_map, List.length_cons, List.length_nil]; omega)
    have := hv.1 (j % 4) (Nat.mod_lt _ (by decide))
    rwa [← add_ofNat_add, show 4 * (j / 4) + j % 4 = j by omega] at this
  -- The environment.
  set ex := topEx hp sp i with hex
  set env := c.env st.data ex [5, 6, 7] 0 with henv
  have hb0 : env.base 0 = c.R - 8#64 := c.env_base c.loopRegs_frame
  have hr0 : env.regions[0]? = some (c.R - 8#64, frameRegBytes) :=
    LoopEnv.env_fixed c.loopRegs_frame
  have hb5 : env.base 5 = hintAddr hp i := c.env_base_ex (m := st.data) (ro := [5, 6, 7]) (ret := 0) (n := 5) (j := 0)
    (r := (hintAddr hp i, 40)) (by rw [hex]; rfl)
  have hb6 : env.base 6 = sp + BitVec.ofNat 64 (4 * i) := c.env_base_ex (m := st.data) (ro := [5, 6, 7]) (ret := 0) (n := 6) (j := 1)
    (r := (sp + BitVec.ofNat 64 (4 * i), 4)) (by rw [hex]; rfl)
  have hb7 : env.base 7 = addrOf (segJtLabel 0) := c.env_base_ex (m := st.data) (ro := [5, 6, 7]) (ret := 0) (n := 7) (j := 2)
    (r := (addrOf (segJtLabel 0), 64)) (by rw [hex]; rfl)
  have hwf : env.WFRo := by
    refine hon.env_wf (fun e he ↦ ?_) (fun e he r hr ↦ ?_) (fun j j' e e' _ hro hj hj' ↦ ?_)
    · simp only [hex, topEx, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨(hrd hqH (by simp)).1, (hrd hqH (by simp)).2.1⟩
      · exact ⟨(hrd hqS (by simp)).1, (hrd hqS (by simp)).2.1⟩
      · exact ⟨hjmap, hjnw⟩
    · simp only [hex, topEx, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact (hrd hqH (by simp)).2.2 r hr
      · exact (hrd hqS (by simp)).2.2 r hr
      · exact hjap r ((c.loopRegs_sublist s).subset hr)
    · exfalso
      have hjl : j < 3 := by
        have := (List.getElem?_eq_some_iff.mp hj).1; simpa [hex, topEx] using this
      have hjl' : j' < 3 := by
        have := (List.getElem?_eq_some_iff.mp hj').1; simpa [hex, topEx] using this
      rcases hro with hro | hro <;> apply hro <;> simp <;> omega
  -- The words the walk loads.
  have hslot : ∀ {o v : Nat}, WordAt st.data.dmem (c.slot o) 8 v →
      env.load 0 (o + 8) 8 = BitVec.ofNat 64 v :=
    fun {o _} hw ↦ LoopEnv.load_of_wordAt hb0 (by rw [c.slot_eq]; exact hw)
  have h0 : ∀ b : BitVec 64, b + BitVec.ofNat 64 0 = b := fun b ↦ by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hTag : env.load 5 0 4 = BitVec.ofNat 64 (hintTag h) :=
    LoopEnv.load_of_wordAt (o := 0) hb5 (by rw [h0]; exact htag)
  have hSid : env.load 6 0 4 = BitVec.ofNat 64 sid :=
    LoopEnv.load_of_wordAt (o := 0) hb6 (by rw [h0]; exact hsidW)
  have hrsi' : st.data.regs.get64 .rsi = BitVec.ofNat 64 i := hrsi
  have hHintA : topHintA.eval env = hintAddr hp i := by
    show BinOp.apply .add .W64 (env.load 0 (472 + 8) 8)
      (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (st.data.regs.get64 .rsi)
        (BinOp.apply .mul .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 4)))
        (BitVec.ofNat 64 8)) = _
    rw [hslot w472, hrsi']
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [LoopEnv.i5_mul8]
    rfl
  have hSidA : topSidA.eval env = sp + BitVec.ofNat 64 (4 * i) := by
    show BinOp.apply .add .W64 (env.load 0 (512 + 8) 8)
      (BinOp.apply .mul .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 4)) = _
    rw [hslot w512, hrsi']
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [LoopEnv.mul4]
  have hm : Match env topS st.data := by
    refine hon.handler_match (fun l hl ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ by cases hq)
      (fun w hw ↦ by cases hw) (fun q hq ↦ ?_)
    · simp only [List.mem_singleton] at hl
      subst hl
      exact hb7
    · simp only [List.mem_singleton] at hq
      subst hq
      show (env.load 5 0 4).toNat < 16
      rw [hTag, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact htag16
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show topHintA.eval env = env.base 5 + BitVec.ofInt 64 0
        rw [hHintA, hb5]; simp
      · show topSidA.eval env = env.base 6 + BitVec.ofInt 64 0
        rw [hSidA, hb6]; simp
  obtain ⟨hmem, hr14, hrdi, hr10l, hrsp, hr15⟩ := top_leaf
  refine (hL.fixed hR).walkX hR (fun e he ↦ ?_) (fun j e hj hn ↦ ?_) hpl top_leaves hwf ⟨trivial, trivial⟩ hpc hm
    ⟨fun st' ⟨hm', _, hpc'⟩ ↦ ?_, trivial⟩
  · simp only [hex, topEx, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact hL.plan H hqH
    · exact hL.plan H hqS
    · exact fun q hq ↦ hL.jt _ q ⟨_, hjtR, hq⟩
  · have hjl : j < 3 := by
      have := (List.getElem?_eq_some_iff.mp hj).1; simpa [hex, topEx] using this
    exact absurd (by simp; omega) hn
  obtain ⟨hon', hstep, hs⟩ := hon.leaf hwf hm' hrsp hr15 top_lim.1 top_lim.2
  have hown : s.mem.seg.own = a.x0.2.2.1.own := (hintsUpTo_grows hup).1.trans pass.own
  have hnwF : NoWrap (c.R - 8#64) frameRegBytes := (hon.loop_ok _ (List.mem_append_left _
    List.mem_cons_self)).2
  have hok := hon.frameFree_ok (ex := ex) (ret := 0) top_lim.2
  -- Off the frame, memory is as it was.
  have hoff : ∀ p, ¬ c.inFrame p → st'.data.dmem.get? p = st.data.dmem.get? p :=
    fun p hp ↦ hs p fun hw ↦ hp (hok p hw).1
  have hkeep : ∀ {o n v : Nat}, topLim.all (fun q ↦ q.1 == 0 && (decide (q.2.2 ≤ o + 8) ||
      decide (o + 8 + n ≤ q.2.1))) = true → o + 8 + n ≤ frameRegBytes →
      WordAt st.data.dmem (c.slot o) n v → WordAt st'.data.dmem (c.slot o) n v :=
    fun hl ho hw ↦ slot_kept hr0 hs hl ho hnwF hw
  have hwr : ∀ {o : Nat} {v : Sym}, (∀ j < 8, findWrite 0 (o + 8 + j) wTop.S0.mem = some (v, j)) →
      o + 16 ≤ frameRegBytes → WordAt st'.data.dmem (c.slot o) 8 (v.eval env).toNat :=
    fun hfw ho ↦ slot_written hr0 hm' hfw ho
  have hreg : ∀ {r : Reg64} {v : Sym}, wTop.S0.reg r = some v → reg st'.data r = v.eval env :=
    fun h ↦ hm'.regs _ _ h
  -- The written words.
  have w112 : WordAt st'.data.dmem (c.slot 112) 8 i := by
    have := hwr (o := 112) (v := .reg .rsi) (fun j hj ↦ by
      rw [hmem]; interval_cases j <;> rfl) (by decide)
    rwa [show (Sym.reg .rsi).eval env = st.data.regs.get64 .rsi from rfl, hrsi',
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  have w32 : WordAt st'.data.dmem (c.slot 32) 8 (hintAddr hp i).toNat := by
    have := hwr (o := 32) (v := topHintA) (fun j hj ↦ by
      rw [hmem]; interval_cases j <;> rfl) (by decide)
    rwa [hHintA] at this
  -- The iteration's locals, the hints' run keeping the pc and `fp`.
  have hregs := hintsUpTo_regs hup
  obtain ⟨i12, i184, i136, i64, i128, i96, i104⟩ := hit
  have hiter : IterLocals c s.r.pc s.r.fp st'.data.dmem := by
    rw [hregs.1, hregs.2.1]
    exact ⟨hkeep (by decide) (by decide) i12, hkeep (by decide) (by decide) i184,
      hkeep (by decide) (by decide) i136, hkeep (by decide) (by decide) i64,
      hkeep (by decide) (by decide) i128, hkeep (by decide) (by decide) i96,
      hkeep (by decide) (by decide) i104⟩
  -- The hint's bytes, off the frame.
  have hHint : ∀ j < 40, st'.data.dmem.get? (hintAddr hp i + BitVec.ofNat 64 j) =
      st.data.dmem.get? (hintAddr hp i + BitVec.ofNat 64 j) :=
    fun j hj ↦ hoff _ (H.reads_off ((H.planReads _ hqH).2 j hj))
  -- The jump.
  obtain ⟨v, hvw, hvt⟩ := H.jt.1 0 (by decide) (hintTag h) (by simp [segJtTargets]; omega)
  have hJ : topJmp.eval env = (Host.addrOf (k + hintEntry (hintTag h))).toBitVec := by
    have hmul : (Sym.bin .mul .W64 (.load 5 0 4) (.lit 4)).eval env =
        BitVec.ofNat 64 (4 * hintTag h) := by
      show BinOp.apply .mul .W64 (env.load 5 0 4) (BitVec.ofNat 64 4) = _
      rw [hTag]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact LoopEnv.mul4 _
    have hld : env.load 7 (0 + (BitVec.ofNat 64 (4 * hintTag h)).toNat) 4 =
        BitVec.ofNat 64 v.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.zero_add]
      exact LoopEnv.load_of_wordAt hb7 hvw
    have hsx : UnOp.apply (.sext .W32) .W64 (BitVec.ofNat 64 v.toNat) = v.signExtend 64 := by
      show ext .W64 ((low .W32 (BitVec.ofNat 64 v.toNat)).signExtend 64) = _
      have : low .W32 (BitVec.ofNat 64 v.toNat) = v := by
        apply BitVec.eq_of_toNat_eq
        simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        have := v.isLt
        omega
      rw [this, ext_W64]
    show BinOp.apply .add .W64 (Kraken.Labels.label! (segJtLabel 0)).toBitVec
      (UnOp.apply (.sext .W32) .W64 (env.load 7 (0 + ((Sym.bin .mul .W64 (.load 5 0 4)
        (.lit 4)).eval env).toNat) 4)) = _
    rw [hmul, hld, hsx, add64_eval, ← hintEntry_addr hpl htag16]
    exact hvt
  refine .done _ (.inl ⟨s, l, h, sid, hi, pass, hl, (Prod.eta _).symm, hup, hks, hrows,
    ⟨hon', hiter, ⟨w112, hkeep (by decide) (by decide) w792, hkeep (by decide) (by decide) w472,
      hkeep (by decide) (by decide) w512⟩, ?_, w32, ?_, ?_, ?_, ⟨htag.of_agree fun j hj ↦ hHint j (by omega),
      c.LK.hintAt_frame _ _ _ _ hfields hHint⟩, H.planReads _ hqH,
      c.planWF.1 _ l hl _ (List.getElem_mem hi), fun hsn ↦ ?_, c.planWF.2 _ l hl _ (List.getElem_mem hi),
      (hon'.held.refs pc hpcLt l hl i hi).1, (hon'.held.refs pc hpcLt l hl i hi).2,
      fun k hk ↦ pass.ownPaged k (by rw [← segOwn_congr hown]; exact hk)⟩,
    acc.step hon hown hstep (hon.rowsOld hoff) hon' rfl, ?_⟩)
  · rw [hreg hrdi, hHintA]
  · rw [hreg hr14, show (Sym.load 6 0 4).eval env = env.load 6 0 4 from rfl, hSid]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  · rw [hreg hr14, show (Sym.load 6 0 4).eval env = env.load 6 0 4 from rfl, hSid]
  · rw [hreg hr10l]; exact hr10
  · have h1 := (c.planWF.streams _ l hl).1 _ (List.getElem_mem hi) hsn
    have h2 := hCI.model.streams
    have h3 := hM.streams
    show sid < _
    omega
  · rw [hpc']
    show Int64.ofBitVec (topJmp.eval env) = _
    rw [hJ, Int64.ofBitVec_toBitVec]

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.top_piece

end ProverX64V3Clmul.Execute.SegWalk.Loop
