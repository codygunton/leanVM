module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.CellKit
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Calls

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the `Cell` mode's put

`Machine::put(a, v)` inlined at `5007` (`a3`, R15) and `5216` (`a2`, R13), the word `v` at
`1024(%rsp)` and `1680(%rsp)`:

- the conditions' meaning (`noConf_sem`, `conf_sem`, `link_sem`, `saysEq_spec`, `saysNe_spec`);
- `ModeRun.errCallE`: a call of `Mem::conflict` or `Mem::spread` into `144(%rsp)` from a cut;
- `On.errLeafExit`, `retErr`: a return walk's error exit (`errLeaves`), the error at the result;
- `retOk`: a return walk's bumps (`okLeaves`);
- `cell_put`: from the put's cut, the bumps with `put a v` done, its error, or a stop.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes

open ProverX64V3Clmul.Runtime (AllocAbort FailStop)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegRun (CellAt cellAddr pageCells cellBytes stateCode ErrAt walkResBytes)
open ProverX64V3Clmul.Execute.SegWalk (NewErrAt errBytes u32Arg WordE)
open ProverX64V3Clmul.Execute.WalkMem.E3.Set (state_eval low8_replaceLow stateCode_lt stateCode_eq_two
  stateCode_eq_one word_eq out_free slots_of_out out_not_local not_out KeepsLocals.slots
  KeepsSlots.trans)
open ProverX64V3Clmul.Hints (GPowHdr inRange_off0)
open ProverAsm.Model.Execute (maxCells Cell CellState Mem derefMode Fault)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E K)
open LeanVM.Semantics (DerefMode)

@[expose] public section

/-! ## The conditions' meaning -/

section
variable [Kraken.Labels] {env : Env} {cs : List (SBool × Bool)}

omit [Kraken.Labels] in
theorem contains_mem {α : Type} [DecidableEq α] {l : List α} {a : α} (h : l.contains a = true) :
    a ∈ l := by simpa using h

/-- A condition of the leaf holds. -/
theorem cond_of (h : CondsOk env cs) {p : SBool × Bool} (hp : cs.contains p = true) :
    p.1.eval env = p.2 :=
  mem_of_allOf h (contains_mem hp)

/-- A condition the leaf holds (`hasC`). -/
theorem condC_of (h : CondsOk env cs) {p : SBool × Bool} (hp : hasC cs p = true) :
    p.1.eval env = p.2 := by
  unfold hasC at hp
  rcases Bool.or_eq_true_iff.mp hp with h1 | h1
  · exact mem_of_allOf h (contains_mem h1)
  · obtain ⟨q, b⟩ := p
    cases q with
    | not q =>
      have := mem_of_allOf h (contains_mem h1)
      simp only at this ⊢
      show (!q.eval env) = b
      rw [this]; cases b <;> rfl
    | _ => simp at h1

theorem eqM_eval (t : Sym) : (eqM t).eval env = decide (t.eval env = BitVec.ofNat 64 nicheM) := by
  show CmpOp.apply .eq .W64 (t.eval env) (BitVec.ofNat 64 nicheM) = _
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  exact Bool.eq_iff_iff.mpr (by simp)

/-- The conditions say `t` is the niche: it is. -/
theorem saysEq_spec (h : CondsOk env cs) {t : Sym} (hs : saysEq t cs = true) :
    t.eval env = BitVec.ofNat 64 nicheM := by
  unfold saysEq at hs
  rcases Bool.or_eq_true_iff.mp hs with h1 | h1
  · have := condC_of h h1
    rw [eqM_eval] at this
    simpa using this
  · have := condC_of h h1
    simp only [SBool.eval, eqM_eval] at this
    simpa using this

/-- The conditions say `t` is not the niche: it is not. -/
theorem saysNe_spec (h : CondsOk env cs) {t : Sym} (hs : saysNe t cs = true) :
    t.eval env ≠ BitVec.ofNat 64 nicheM := by
  unfold saysNe at hs
  rcases Bool.or_eq_true_iff.mp hs with h1 | h1
  · have := condC_of h h1
    rw [eqM_eval] at this
    simpa using this
  · have := condC_of h h1
    simp only [SBool.eval, eqM_eval] at this
    simpa using this

/-- The state's test against `2`. -/
theorem cSt_eval {n : Nat} (h : env.load 6 28 1 = BitVec.ofNat 64 n) (hn : n < 256) (b : Bool) :
    (cSt b).1.eval env = !decide (n = 2) := by
  show (!(SBool.cmp .eq .W8 (.un (.zext .W8) .W32 (.load 6 28 1)) (.lit 2)).eval env) = _
  rw [state_eval h hn (by decide)]

/-- A lane's test. -/
theorem cLane_eval {off w w' : Nat} {t : Sym} (h : env.load 6 off 8 = BitVec.ofNat 64 w)
    (h' : t.eval env = BitVec.ofNat 64 w') (hw : w < 2 ^ 64) (hw' : w' < 2 ^ 64) (b : Bool) :
    (cLane off t b).1.eval env = !decide (w = w') := by
  show (!(SBool.cmp .eq .W64 (.load 6 off 8) t).eval env) = _
  rw [lane2_eval h h' hw hw']

/-- The linked test, whatever the merge's target `x`. -/
theorem cLink_eval {n : Nat} (h : env.load 6 28 1 = BitVec.ofNat 64 n) (hn : n < 256) (x : Sym)
    (b : Bool) : (cLink x b).1.eval env = !decide (n = 1) := by
  have hc := state_eval h hn (v := 1) (by decide)
  show (!(low .W8 (BinOp.apply .merge .W8 _ _) == low .W8 (BitVec.ofNat 64 1))) = _
  simp only [BinOp.apply, low, Width.bits, low8_replaceLow]
  rw [← hc]
  show (!(BitVec.setWidth 8 (if SBool.eval env _ then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) ==
    BitVec.setWidth 8 (BitVec.ofNat 64 1))) = _
  cases SBool.eval env _ <;> rfl

/-- **The word's lanes as the put reads them** (`t`, a `PutKind`'s `lanes`): `v`'s. -/
abbrev LanesAre (env : Env) (t : Sym × Sym × Sym) (v : E) : Prop :=
  t.1.eval env = BitVec.ofNat 64 v.c0.lane.toNat ∧ t.2.1.eval env = BitVec.ofNat 64 v.c1.lane.toNat ∧
    t.2.2.eval env = BitVec.ofNat 64 v.c2.lane.toNat

/-- **The cell and the word, as the put reads them**: the cell's state and lanes, the word's lanes
`t`. -/
structure PutVals (env : Env) (t : Sym × Sym × Sym) (x : Cell) (v : E) : Prop where
  st : env.load 6 28 1 = BitVec.ofNat 64 (stateCode x.state)
  c0 : env.load 6 0 8 = BitVec.ofNat 64 x.word.c0.lane.toNat
  c1 : env.load 6 8 8 = BitVec.ofNat 64 x.word.c1.lane.toNat
  c2 : env.load 6 16 8 = BitVec.ofNat 64 x.word.c2.lane.toNat
  v : LanesAre env t v

variable {t : Sym × Sym × Sym}

theorem PutVals.lane0 {x : Cell} {v : E} (P : PutVals env t x v) (b : Bool) :
    (cLane 0 t.1 b).1.eval env = !decide (x.word.c0.lane.toNat = v.c0.lane.toNat) :=
  cLane_eval P.c0 P.v.1 (UInt64.toNat_lt _) (UInt64.toNat_lt _) b

theorem PutVals.lane1 {x : Cell} {v : E} (P : PutVals env t x v) (b : Bool) :
    (cLane 8 t.2.1 b).1.eval env = !decide (x.word.c1.lane.toNat = v.c1.lane.toNat) :=
  cLane_eval P.c1 P.v.2.1 (UInt64.toNat_lt _) (UInt64.toNat_lt _) b

theorem PutVals.lane2 {x : Cell} {v : E} (P : PutVals env t x v) (b : Bool) :
    (cLane 16 t.2.2 b).1.eval env = !decide (x.word.c2.lane.toNat = v.c2.lane.toNat) :=
  cLane_eval P.c2 P.v.2.2 (UInt64.toNat_lt _) (UInt64.toNat_lt _) b

/-- **No conflict**: not written, or written with the word. -/
theorem noConf_sem {x : Cell} {v : E} (P : PutVals env t x v) (h : CondsOk env cs)
    (hc : noConf t cs = true) : ¬ (x.state = .written ∧ x.word ≠ v) := by
  rintro ⟨hw, hne⟩
  unfold noConf at hc
  rcases Bool.or_eq_true_iff.mp hc with h1 | h1
  · have := condC_of h h1
    rw [cSt_eval P.st (stateCode_lt _)] at this
    simp only [cSt, Bool.not_eq_true', decide_eq_false_iff_not] at this
    exact this ((stateCode_eq_two _).mpr hw)
  · simp only [Bool.and_eq_true] at h1
    obtain ⟨⟨h0, h8⟩, h16⟩ := h1
    have e0 := condC_of h h0
    have e8 := condC_of h h8
    have e16 := condC_of h h16
    rw [P.lane0] at e0
    rw [P.lane1] at e8
    rw [P.lane2] at e16
    simp only [cLane, Bool.not_eq_false', decide_eq_true_eq] at e0 e8 e16
    exact hne (word_eq e0 e8 e16)

/-- **A conflict**: written with another word. -/
theorem conf_sem {x : Cell} {v : E} (P : PutVals env t x v) (h : CondsOk env cs)
    (hc : conf t cs = true) : x.state = .written ∧ x.word ≠ v := by
  unfold conf at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
  obtain ⟨hs, hl⟩ := hc
  have e := condC_of h hs
  rw [cSt_eval P.st (stateCode_lt _)] at e
  simp only [cSt, Bool.not_eq_false', decide_eq_true_eq] at e
  refine ⟨(stateCode_eq_two _).mp e, fun hxv ↦ ?_⟩
  subst hxv
  rcases hl with (h0 | h8) | h16
  · have := condC_of h h0; rw [P.lane0] at this; simp [cLane] at this
  · have := condC_of h h8; rw [P.lane1] at this; simp [cLane] at this
  · have := condC_of h h16; rw [P.lane2] at this; simp [cLane] at this

/-- **Linked**, by CL. -/
theorem link_sem {x : Cell} {v : E} (P : PutVals env t x v) (h : CondsOk env cs) {lk : Sym}
    {b : Bool} (hc : hasC cs (cLink lk b) = true) : (x.state = .linked ↔ b = false) := by
  have e := condC_of h hc
  rw [cLink_eval P.st (stateCode_lt _)] at e
  rw [← stateCode_eq_one]
  cases b <;> simp_all [cLink]

end

/-! ## A call into `144(%rsp)` -/

variable [Host] {c : Ctx} {s0 s : LS} {L : Nat} {m0 m m' : MachineData} {o1 a2 a3 : Nat}

/-- Region `0`'s `o + 8` is the frame slot `o`. -/
theorem base0_slot {ex : List Region} {ro : List Nat} {ret : BitVec 64} (o : Nat) :
    (c.env m ex ro ret).base 0 + BitVec.ofNat 64 (o + 8) = c.slot o := by
  rw [E1.env_base0]; simpa using (c.slot_add o 0).symm

/-- A word's lanes at the slot `o`, kept where `lim`'s region-`0` ranges miss them. -/
theorem wordE_kept (h : On c s L m) {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    (hwf : (c.env m ex ro ret).WFRo) {S : SState} (hm : Match (c.env m ex ro ret) S m')
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) (hro : 0 ∉ ro) {o : Nat}
    (hle : o + 8 + 24 ≤ frameBytes)
    (hmiss : ∀ j ∈ [0, 8, 16], lim.all (fun q ↦ if q.1 = 0 then
      decide (q.2.2 ≤ o + j + 8) || decide (o + j + 8 + 8 ≤ q.2.1)
      else decide (q.2.2 ≤ ((fixedSizes ++ ex.map (·.2))[q.1]?).getD 0)) = true)
    {v : E} (hv : WordE m.dmem (c.slot o) v) : WordE m'.dmem (c.slot o) v := by
  obtain ⟨h0, h8, h16⟩ := wordE_lanes hv
  have k : ∀ j ∈ [0, 8, 16], ∀ {w : Nat}, WordAt m.dmem (c.slot (o + j)) 8 w →
      WordAt m'.dmem (c.slot (o + j)) 8 w := fun j hj {_} hw' ↦
    h.slot_kept hwf hm hw hro (by simp at hj; omega) (by decide) (hmiss j hj) hw'
  refine ⟨?_, ?_, ?_⟩
  · simpa using k 0 (by simp) (by simpa using h0)
  · rw [← c.slot_shift]; exact k 8 (by simp) h8
  · rw [← c.slot_shift]; exact k 16 (by simp) h16

/-- **A call of `Mem::conflict` or `Mem::spread`** (a walk `wC<j>` to its call, back at `i`) from a
cut of the modes: RDI `144(%rsp)`, RSI the `Mem`, EDX the cell `a`, RCX the word's slot `ov`
(`WordE`). The callee's contract on `MemCallPre`, `ErrArgs` writes `144(%rsp)`'s 104 bytes into
some `x'` with blocks `eb` (`ret'`). At the return: the loop with the callee's `Mem`, a step from
the entry handing out `eb`, the fixed locals kept, the frame above `R` but `144(%rsp)` and the
callee-saved registers kept, the cut again when `eb` is empty; or a stop. -/
theorem ModeRun.errCallE {k : Nat} (hpl : Placed ExecuteMem.code k) (h0 : On c s0 L m0)
    {st : MachineState} (h : ModeRun c s0 L m0 o1 a2 a3 s st.data) {j i : Nat} {l : Label}
    {S : SState} (hw : NativeRustcX64.Sym.run ExecuteMem.code jt [] j sNone = some [⟨[], S, .call l i⟩])
    (hS : callLeaf S = true) (hpc : st.pc = Host.addrOf (k + j))
    (hrdi : reg st.data .rdi = c.slot 144) (hrsi : reg st.data .rsi = c.ma) {a : Nat}
    (hrdx : u32Arg st.data .rdx = a) {ov : Nat} (hrcx : reg st.data .rcx = c.slot ov)
    (hov : ov + 8 + 24 ≤ frameBytes ∧ 256 ≤ ov + 8) {v : E} (hv : WordE st.data.dmem (c.slot ov) v)
    {P : MachineData → Prop} {Stp : MachineData → MachineState → Prop} {Q : MachineData → MachineData → Prop}
    (hspec : ∀ m, ProverX64V3Clmul.Runtime.SpecAt (Kraken.label! l) m (P m) (Stp m) (Q m))
    (hP : ∀ m1, reg m1 .rsi = c.ma → u32Arg m1 .rdx = a →
      MemCallPre c.rt c.S s.σ c.ma s.hm s.mem s.tb m1 → ErrArgs s.σ c.S c.ma s.hm s.mem s.tb v m1 →
      P m1)
    {ret' : Mem GPow → List Region → MemHdrs → MachineData → Prop}
    (hQ : ∀ m1 m', reg m1 .rdi = c.slot 144 → reg m1 .rsi = c.ma → u32Arg m1 .rdx = a →
      Held c s m1.dmem → Q m1 m' → ∃ (x' : Mem GPow) (eb : List Region),
        MemCallPost c.rt c.S s.σ c.ma s.hm s.mem s.tb x' (InRange (c.slot 144) errBytes) eb
          (ret' x' eb) m1 m')
    (hbaby : BabyBlocksPos) {R : MachineState → Prop}
    (hstop : ∀ m1, u32Arg m1 .rdx = a → reg m1 .rsi = c.ma → Held c s m1.dmem → ∀ st, Stp m1 st → Eventually (step1 Host.exe) R st)
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + i) →
      ∀ (x' : Mem GPow) (eb : List Region) (σ' : RtState) (hm' : MemHdrs) (tb' : Option GPowHdr),
      On c { s with σ := σ', mem := x', hm := hm', tb := tb' } L st2.data →
      Step c s0 { s with σ := σ', mem := x', hm := hm', tb := tb' } eb m0 st2.data →
      KeepsSlots c m0 st2.data → ret' x' eb hm' st2.data →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st.data r) →
      (eb = [] → ModeRun c s0 L m0 o1 a2 a3 { s with σ := σ', mem := x', hm := hm', tb := tb' }
        st2.data) →
      Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st := by
  have hon := h.run.on
  have hnw := hon.frame_noWrap
  obtain ⟨hwf, hm⟩ := hon.none_match (Host.addrOf (k + i)).toBitVec
  refine walk_then hpl hw hwf ⟨rfl, trivial⟩ hpc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  simp only [callLeaf, Bool.and_eq_true, beq_iff_eq] at hS
  obtain ⟨⟨hrsp1, hwr⟩, hregs⟩ := hS
  have hr1 : ∀ r, r ≠ .rsp → reg st1.data r = reg st.data r := fun r hr ↦ by
    have hmem : r ∈ allRegs := by cases r <;> simp [allRegs]
    have := List.all_eq_true.mp hregs r hmem
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, hr, false_or] at this
    exact hm1.regs r _ this
  have hu1 : u32Arg st1.data .rdx = a := by unfold u32Arg; rw [hr1 .rdx (by decide)]; exact hrdx
  have hrsi1 : reg st1.data .rsi = c.ma := (hr1 .rsi (by decide)).trans hrsi
  have hrdi1 : reg st1.data .rdi = c.slot 144 := (hr1 .rdi (by decide)).trans hrdi
  have hrcx1 : reg st1.data .rcx = c.slot ov := (hr1 .rcx (by decide)).trans hrcx
  have hb0 : (c.env st.data [] [] (Host.addrOf (k + i)).toBitVec).regions[0]? =
      some (c.R - 8#64, frameBytes) := rfl
  have hrsp : rspOf st1.data = c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm1.regs .rsp _ hrsp1]
    have := eval_ptr hb0 0
    simpa using this
  have hok : frameFree false [] [(0, 0, 8)] = true := by decide
  obtain ⟨hk, hs, hW, -⟩ := hon.leafW hwf hm1 hwr hok
  have hv1 : WordE st1.data.dmem (c.slot ov) v :=
    wordE_kept hon hwf hm1 hwr (by simp) hov.1 (fun j hj ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl <;> simp) hv
  have hargs : ErrArgs s.σ c.S c.ma s.hm s.mem s.tb v st1.data :=
    hon.errArgs hrsp hk hs (fun p hp ↦ (hW p hp).2.1) hrdi1 (oo := 144) (by decide) hrcx1
      hov.1 (by have : errBytes = 104 := rfl; omega) hv1
  have H1 : Held c s st1.data.dmem := hon.held.of_agree hk fun p hp ↦ hs p fun hw' ↦ (hW p hw').2.1 hp
  refine hon.memCall_leaf hwf hm1 hrsp1 hwr hok hpc1 (hspec _)
    (fun hpre ↦ hP _ hrsi1 hu1 hpre hargs) (Wc := InRange (c.slot 144) errBytes) (ret' := ret')
    (fun m' hq ↦ hQ _ m' hrdi1 hrsi1 hu1 H1 hq) (out_free hon) hbaby (hstop _ hu1 hrsi1 H1)
    fun st2 hpc2 x' eb σ' hm' tb' hon2 hstep2 hret hkeep1 hsv hfr _ ↦ ?_
  have hkeepF : ∀ p, InRange c.R walkFrame p → ¬ InRange (c.slot 144) errBytes p →
      st2.data.dmem.get? p = st.data.dmem.get? p := fun p hp hn ↦
    (hfr p hp hn).trans (hs p (E3.not_leafW_ret hnw hp))
  have hks : KeepsSlots c m0 st2.data :=
    KeepsSlots.trans h.run.keeps (KeepsSlots.trans (KeepsLocals.slots hkeep1) (slots_of_out hnw hfr))
  have hsaved : ∀ r, calleeSaved r = true → reg st2.data r = reg st.data r := fun r hr ↦
    (hsv.1 r hr).trans (hr1 r (by rintro rfl; cases hr))
  have wk : ∀ {o n w : Nat}, o + 8 + n ≤ frameBytes → 0 < n → 256 ≤ o + 8 →
      WordAt st.data.dmem (c.slot o) n w → WordAt st2.data.dmem (c.slot o) n w :=
    fun hle hn h256 hw' ↦ wordAt_keep hw' fun p hp ↦
      hkeepF p (E3.slot_above hnw hle hn hp) (not_out hnw hle hn h256 hp)
  refine cont st2 hpc2 x' eb σ' hm' tb' hon2 (Step.trans h0 hon h.run.step hstep2) hks hret
    hsaved fun heb ↦ ?_
  subst heb
  exact ⟨⟨hon2, Step.trans h0 hon h.run.step hstep2, hks,
    h.run.iter.of_keep fun p hp ↦ hkeepF p (E3.local_above (hl := false) hnw (.inr (.inl hp)))
      fun hw' ↦ out_not_local hon hw' (.inr (.inl hp)),
    wk (by decide) (by decide) (by decide) h.run.count⟩,
    h.lt2, h.lt3, h.same, wk (by decide) (by decide) (by decide) h.r1⟩

/-! ## The error's exit -/

/-- **An error leaf** (`errLeaf`, from a cut with no extra region) after a call that left a
`NewErrAt` at `144(%rsp)`, its fault's tag `t ≠ 5`: the loop still at `s`, the locals kept, every
step to `m` one to the leaf, the error at the result. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.errLeafExit (h : On c s L m) {ret : BitVec 64}
    {S : SState} (hm : Match (c.env m [] [] ret) S m') (hS : errLeaf S) {f : Nat → Option UInt8}
    {pc t : Nat} {eb : List Region} (hnew : NewErrAt m.dmem (c.slot 144) f pc eb)
    (ht : WordAt m.dmem (c.slot 144 + 24#64) 4 t) (h5 : t ≠ 5) (hpcI : c.PcIs pc) :
    On c s L m' ∧ KeepsLocals c false m m' ∧
      (∀ {s0 : LS} {eb0 : List Region} {m0 : MachineData}, Step c s0 s eb0 m0 m →
        Step c s0 s eb0 m0 m') ∧ ErrFor c m'.dmem eb t := by
  obtain ⟨hrsp, hww, hff, hcp⟩ := hS
  set env := c.env m [] [] ret with henv
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb1 : env.regions[1]? = some (c.res, walkResBytes) := rfl
  have hwf : env.WFRo := h.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hnw := h.frame_noWrap
  have hk : Kept m.dmem m'.dmem := hm.kept_ro hwf
  have hs := hm.sameOutside_within hwf hww
  have hok := h.spills_ok (ex := []) (ret := ret) hff
  have hmemR : (c.res, walkResBytes) ∈ c.fixedRegs := by simp [Ctx.fixedRegs]
  have hnwR : NoWrap c.res walkResBytes := h.fixed_noWrap hmemR
  have split : ∀ p, limW env (errLim ++ [(1, 0, 104)]) p →
      limW env errLim p ∨ InRange c.res walkResBytes p := by
    rintro p ⟨q, hq, b, sz, hb, h1, h2⟩
    rcases List.mem_append.mp hq with hq | hq
    · exact .inl ⟨q, hq, b, sz, hb, h1, h2⟩
    · right
      rw [List.mem_singleton.mp hq] at hb h1 h2
      have hb' : (c.res, walkResBytes) = (b, sz) := Option.some.inj (hb1.symm.trans hb)
      have hbr : b = c.res := (congrArg Prod.fst hb').symm
      rw [hbr] at h1 h2
      have hnwR' := hnwR
      unfold NoWrap at hnwR'
      rw [Runtime.inRange_iff hnwR']
      have : walkResBytes = 104 := rfl
      simp only at h1 h2
      omega
  have hrsp' : rspOf m' = c.R := by
    show m'.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    exact (eval_ptr hb0 8).trans (BitVec.sub_add_cancel _ _)
  have hdf : m'.df = false := hm.df.trans h.df
  have hW : ∀ p, limW env (errLim ++ [(1, 0, 104)]) p →
      InRegions c.fixedRegs p ∧ ¬ HeldReads c s p ∧ ¬ slotBytes c p := fun p hp ↦
    (split p hp).elim (fun hl ↦ ⟨c.frame_or_name (hok p hl).1.1, (hok p hl).1.2⟩)
      fun hr ↦ ⟨⟨_, hmemR, hr⟩, h.res_not_heldReads hr, fun hl ↦
        h.res_not_frame hr (local_inFrame (hl := false) hnw (.inl hl))⟩
  have hmap : ∀ j < 104, (env.mem0.get? (env.base 0 + BitVec.ofNat 64 (152 + j))).isSome :=
    fun j hj ↦ by
      rw [Env.base_eq hb0]
      exact (h.held.frame_mapped (Hints.inRange_off0 (b := c.R - 8#64) (n := frameBytes)
        (by have : frameBytes = 2696 := rfl; omega))).1
  refine ⟨h.of_fixed hrsp' hdf hk hs hW, fun p hp ↦ hs p fun hw' ↦ (split p hw').elim
      (fun hl ↦ (hok p hl).2 hp) (fun hr ↦ h.res_not_frame hr (local_inFrame hnw hp)),
    fun hst ↦ hst.then_fixed h hk hs fun p hp ↦ (hW p hp).1,
    ErrFor.of_copy hnew ht h5 hpcI fun i hi ↦ ?_⟩
  have := Match.copy_bytes' hm hcp hb1 (by decide) hmap i (by have : errBytes = 104 := rfl; omega)
  rw [Nat.zero_add] at this
  rw [this, Env.base_eq hb0, show 152 + i = 144 + 8 + i by omega, ← c.slot_add]
  rfl

/-- Every leaf at a cut returns nowhere. -/
theorem retOk_at {env : Env} {k : Nat} {st : Stop} (h : atStop st = true) : st.RetOk env k := by
  cases st <;> trivial

/-- **A return walk's bumps**: `t` the niche (`okLeaves`), from the cut: `AtTail` at `5262`. -/
theorem retOk {k : Nat} (hpl : Placed ExecuteMem.code k) {st : MachineState}
    (H : ModeRun c s0 L m0 o1 a2 a3 s st.data) {i : Nat} {cuts : List Nat} {lv : List Leaf}
    {t : Sym} (hw : NativeRustcX64.Sym.run ExecuteMem.code jt cuts i sNone = some lv)
    (hk : okLeaves t lv = true) (hpc : st.pc = Host.addrOf (k + i))
    (ht : t.eval (c.env st.data [] [] 0) = BitVec.ofNat 64 nicheM)
    (h13 : reg st.data .r13 = BitVec.ofNat 64 a2) (h15 : reg st.data .r15 = BitVec.ofNat 64 a3)
    {R : MachineState → Prop}
    (cont : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 5262) →
      AtTail c s0 L m0 o1 a2 a3 s st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hwf, hm⟩ := H.run.on.none_match 0
  have hall := List.all_eq_true.mp hk
  refine walk_cases hpl hw hwf (fun lf hlf ↦ retOk_at (Bool.and_eq_true_iff.mp (hall lf hlf)).1)
    hpc hm fun lf hlf st' ⟨hm', hc, hpc'⟩ ↦ ?_
  have := (Bool.and_eq_true_iff.mp (hall lf hlf)).2
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  rcases this with ⟨⟨hst, hT⟩, -⟩ | hne
  · rw [hst] at hpc'
    exact cont st' hpc' (H.tailLeaf hm' hT h13 h15)
  · exact absurd ht (saysNe_spec hc hne)

/-- **A return walk's error exit**: `t` not the niche (`errLeaves`), a `NewErrAt` at `144(%rsp)`
(its tag not `5`): the error exit with the error at the result. -/
theorem retErr {k : Nat} (hpl : Placed ExecuteMem.code k) {st : MachineState}
    (hon : On c s L st.data) {i : Nat} {cuts : List Nat} {lv : List Leaf}
    {t : Sym} (hw : NativeRustcX64.Sym.run ExecuteMem.code jt cuts i sNone = some lv)
    (hk : errLeaves t lv = true) (hpc : st.pc = Host.addrOf (k + i))
    (ht : t.eval (c.env st.data [] [] 0) ≠ BitVec.ofNat 64 nicheM) {f : Nat → Option UInt8}
    {pc tag : Nat} {eb : List Region} (hnew : NewErrAt st.data.dmem (c.slot 144) f pc eb)
    (htag : WordAt st.data.dmem (c.slot 144 + 24#64) 4 tag) (h5 : tag ≠ 5) (hpcI : c.PcIs pc)
    {R : MachineState → Prop}
    (cont : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 7658) → On c s L st'.data →
      KeepsLocals c false st.data st'.data →
      (∀ {s0 : LS} {eb0 : List Region} {m0 : MachineData}, Step c s0 s eb0 m0 st.data →
        Step c s0 s eb0 m0 st'.data) → ErrFor c st'.data.dmem eb tag →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hwf, hm⟩ := hon.none_match 0
  have hall := List.all_eq_true.mp hk
  refine walk_cases hpl hw hwf (fun lf hlf ↦ retOk_at (Bool.and_eq_true_iff.mp (hall lf hlf)).1)
    hpc hm fun lf hlf st' ⟨hm', hc, hpc'⟩ ↦ ?_
  have := (Bool.and_eq_true_iff.mp (hall lf hlf)).2
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  rcases this with ⟨⟨hst, hE⟩, -⟩ | heq
  · rw [hst] at hpc'
    obtain ⟨hon', kl, hlift, herr⟩ := hon.errLeafExit hm' hE hnew htag h5 hpcI
    exact cont st' hpc' hon' kl hlift herr
  · exact absurd (saysEq_spec hc heq) ht

/-- The result's first word, as a return walk loads it. -/
theorem load152 {ret : BitVec 64} {v : Nat} (h : WordAt m.dmem (c.slot 144) 8 v) :
    (Sym.load 0 152 8).eval (c.env m [] [] ret) = BitVec.ofNat 64 v :=
  E1.load_of_wordAt (by rw [base0_slot 144]; exact h)

/-- An error's first word (its capacity, below `2^63`) is not `Ok`'s niche. -/
theorem newErr_ne {ret : BitVec 64} {f : Nat → Option UInt8} {pc : Nat} {eb : List Region}
    (h : NewErrAt m.dmem (c.slot 144) f pc eb) :
    (Sym.load 0 152 8).eval (c.env m [] [] ret) ≠ BitVec.ofNat 64 nicheM := by
  obtain ⟨cap, ptr, hcap, hcap63, -⟩ := h
  rw [load152 hcap]
  intro he
  have := congrArg BitVec.toNat he
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  unfold nicheM at this
  omega

omit [Host] in
/-- A conflict's or a spread's error has the tag `0`. -/
theorem newErr_tag {d : DataMem} {f : Nat → Option UInt8} {pc : Nat} {eb : List Region}
    (h : NewErrAt d (c.slot 144) f pc eb) (h0 : ∀ i < 4, f i = some 0) :
    WordAt d (c.slot 144 + 24#64) 4 0 :=
  WalkMem.NewErrAt.tag h (t := 0) (by decide) fun i hi ↦ (h0 i hi).trans (by simp)

/-! ## The put -/

/-- A frame pointer the walk formed, region `0`'s `o + 8`: the frame slot `o`. -/
theorem ptr0_slot {ex : List Region} {ro : List Nat} {ret : BitVec 64} (o : Nat) :
    (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval (c.env m ex ro ret) = c.slot o := by
  have hb0 : (c.env m ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  exact (eval_ptr hb0 (o + 8)).trans (by simpa using (c.slot_add o 0).symm)

/-- **At a call of `Mem::conflict` or `Mem::spread`** (`errCall S ri ov`), from a leaf of a walk at
`m` whose register `ri` is the cell `a` and R11 the `Mem`: RDI `144(%rsp)`, RSI the `Mem`, EDX `a`,
RCX the slot `ov`, R13 and R15 kept. -/
theorem errCall_regs {ex : List Region} {ro : List Nat} {ret : BitVec 64} {S : SState}
    (hm : Match (c.env m ex ro ret) S m') {ri : Reg64} {ov a : Nat} (hS : errCall S ri ov)
    (hri : reg m ri = BitVec.ofNat 64 a) (ha : a < 2 ^ 32) :
    reg m' .rdi = c.slot 144 ∧ reg m' .rsi = c.ma ∧ u32Arg m' .rdx = a ∧
      reg m' .rcx = c.slot ov ∧ reg m' .r13 = reg m .r13 ∧ reg m' .r15 = reg m .r15 := by
  obtain ⟨hdi, hsi, hdx, hcx, hk⟩ := hS
  refine ⟨(hm.regs .rdi _ hdi).trans (ptr0_slot 144), (hm.regs .rsi _ hsi).trans (ptr2_eval _ _ _ _),
    u32Arg_of ((hm.regs .rdx _ hdx).trans (trunc32_eval hri ha)) ha,
    (hm.regs .rcx _ hcx).trans (ptr0_slot ov), hm.regs .r13 _ (hk .r13 (by simp)),
    hm.regs .r15 _ (hk .r15 (by simp))⟩

/-- **A put** (`Machine::put(a, v)` inlined, laid out as `pk`), from its cut `j` in the state
`S0`: the cell `a` below `used` (`ri` the cell), the word `v` at `1024(%rsp)` and
`pk.ovS(%rsp)`, its lanes as the put compares them `pk.lanes`; stored and not linked: `pk.jOk`,
on to the bumps by `hok`; linked: `Mem::spread` (`jSp`); written with another word:
`Mem::conflict` (`jCf`); the bounds panic, a stop. The modes' end with `derefMode` the put's
(`hmode`). -/
theorem put_run {k : Nat} (hpl : Placed ExecuteMem.code k) (h0 : On c s0 L m0) {st : MachineState}
    (H : ModeRun c s0 L m0 o1 a2 a3 s st.data) {j jSp iSp jCf iCf : Nat} {ri : Reg64}
    {pk : PutKind} {S0 : SState}
    {cP cS cC : List Nat} {lv lvS lvC : List Leaf} {Ssp Scf : SState}
    (hw : NativeRustcX64.Sym.run ExecuteMem.code jt cP j S0 = some lv)
    (hcls : putLeaves pk ri jSp jCf lv = true)
    (hwSp : NativeRustcX64.Sym.run ExecuteMem.code jt [] jSp sNone =
      some [⟨[], Ssp, .call memSpreadLabel iSp⟩]) (hSsp : callLeaf Ssp = true)
    (hwS : NativeRustcX64.Sym.run ExecuteMem.code jt cS iSp sNone = some lvS)
    (hkS : okLeaves (.load 0 152 8) lvS = true ∧ errLeaves (.load 0 152 8) lvS = true)
    (hwCf : NativeRustcX64.Sym.run ExecuteMem.code jt [] jCf sNone =
      some [⟨[], Scf, .call memConflictLabel iCf⟩]) (hScf : callLeaf Scf = true)
    (hwC : NativeRustcX64.Sym.run ExecuteMem.code jt cC iCf sNone = some lvC)
    (hkC : errLeaves (.load 0 152 8) lvC = true)
    (hpc : st.pc = Host.addrOf (k + j)) {a : Nat} (hlt : a < s.mem.used) (ha : a < 2 ^ 32)
    (hm : Match (c.env st.data (E3.cellEx s.hm a) [5] 0) S0 st.data)
    (hri : reg st.data ri = BitVec.ofNat 64 a) (hpg : reg st.data (pk.pg.getD ri) = BitVec.ofNat 64 a)
    (h13 : reg st.data .r13 = BitVec.ofNat 64 a2) (h15 : reg st.data .r15 = BitVec.ofNat 64 a3)
    {v : E} (hv1 : WordE st.data.dmem (c.slot 1024) v)
    (hv2 : WordE st.data.dmem (c.slot pk.ovS) v)
    (hov : pk.ovS + 8 + 24 ≤ frameBytes ∧ 256 ≤ pk.ovS + 8)
    (ht : LanesAre (c.env st.data (E3.cellEx s.hm a) [5] 0) pk.lanes v)
    (hconf : MemConflictSpec c.rt c.S) (hspread : MemSpreadSpec c.rt c.S) (hbaby : BabyBlocksPos)
    {x : Mem GPow} {mode : DerefMode} (hmode : derefMode x s0.r a2 a3 mode = s.mem.put a v)
    (hok : ∀ st' : MachineState, st'.pc = Host.addrOf (k + pk.jOk) →
      ModeRun c s0 L m0 o1 a2 a3 { s with mem := stored s.mem a v } st'.data →
      reg st'.data pk.okR.1 = pk.okR.2.eval (c.env st.data (E3.cellEx s.hm a) [5] 0) →
      reg st'.data .r13 = BitVec.ofNat 64 a2 → reg st'.data .r15 = BitVec.ofNat 64 a3 →
      (∀ st'' : MachineState, st''.pc = Host.addrOf (k + 5262) →
        AtTail c s0 L m0 o1 a2 a3 { s with mem := stored s.mem a v } st''.data →
        Eventually (step1 Host.exe) (ModesPost c k s0 L m0 o1 mode a2 a3 x) st'') →
      Eventually (step1 Host.exe) (ModesPost c k s0 L m0 o1 mode a2 a3 x) st') :
    Eventually (step1 Host.exe) (ModesPost c k s0 L m0 o1 mode a2 a3 x) st := by
  have hon := H.run.on
  have E := hon.cellEnv hlt 0
  have P : PutVals (c.env st.data (E3.cellEx s.hm a) [5] 0) pk.lanes (s.mem.cells a) v :=
    ⟨E.state, E.l0, E.l8, E.l16, ht⟩
  have hex : (E3.cellEx s.hm a).map (·.2) = [8, 32] := rfl
  have hall := List.all_eq_true.mp hcls
  refine walk_cases hpl hw E.wf (fun lf hlf ↦ retOk_at (Bool.and_eq_true_iff.mp (hall lf hlf)).1)
    hpc hm fun lf hlf st' ⟨hm', hc, hpc'⟩ ↦ ?_
  have hk := (Bool.and_eq_true_iff.mp (hall lf hlf)).2
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk
  -- The word's copy at `ovS(%rsp)`, kept by a store.
  have keptE : storeLeaf lf.S → WordE st'.data.dmem (c.slot pk.ovS) v := fun hS ↦
    wordE_kept hon E.wf hm' hS.2.1 (by simp) hov.1 (fun _ _ ↦ by rw [hex]; rfl) hv2
  rcases hk with ((⟨⟨⟨⟨⟨hst, hS⟩, hokR⟩, hkp⟩, hnc⟩, hl⟩ | ⟨⟨⟨⟨hst, hS⟩, hec⟩, hnc⟩, hl⟩) |
    ⟨⟨⟨⟨hst, hmem⟩, hrsp⟩, hec⟩, hcf⟩) | ⟨-, hpast⟩
  · -- Stored, not linked: on to the bumps.
    have hput := put_store hlt (noConf_sem P hc hnc)
      (fun hlk ↦ absurd ((link_sem P hc hl).mp hlk) (by decide))
    rw [hst] at hpc'
    exact hok st' hpc' (H.store h0 hlt hm' hS hv1) (hm'.regs _ _ hokR)
      ((hm'.regs .r13 _ (hkp .r13 (by simp))).trans h13)
      ((hm'.regs .r15 _ (hkp .r15 (by simp))).trans h15)
      fun st'' hpc'' hT ↦ .done _ (.inl ⟨hpc'', _, hT, hmode.trans hput⟩)
  · -- Stored, linked: `Mem::spread`.
    have hput := put_spread hlt (noConf_sem P hc hnc) ((link_sem P hc hl).mpr rfl)
    rw [hst] at hpc'
    have H' := H.store h0 hlt hm' hS hv1
    obtain ⟨hrdi, hrsi, hu, hrcx, k13, k15⟩ := errCall_regs hm' hec hri ha
    refine H'.errCallE hpl h0 hwSp hSsp hpc' hrdi hrsi hu hrcx (ov := pk.ovS) hov
      (keptE hS) ((hspread _ _ _ _ v).part fun (n : TextCalls c.rt c.S) ↦ n.spread _ _ _ _ v).at
      (fun m1 hrsi1 hu1 hpre hargs ↦ ⟨by rw [hrsi1]; exact hpre, by rw [hrsi1]; exact hargs⟩)
      (ret' := fun x' eb hm' m' ↦
        ((stored s.mem a v).spread a v = .ok x' ∧ eb = [] ∧
          WordAt m'.dmem (c.slot 144) 8 (2 ^ 64 - 1)) ∨
        ((∃ e, (stored s.mem a v).spread a v = .error e) ∧
          (∃ f pc, NewErrAt m'.dmem (c.slot 144) f pc eb ∧ (∀ i < 4, f i = some 0) ∧ c.PcIs pc) ∧
          ∀ b ∈ eb, b ∉ ({ s with mem := x', hm := hm' } : LS).blocks))
      (fun m1 m'' hrdi1 hrsi1 hu1 H1 hq ↦ ?_) hbaby
      (fun m1 hu1 hr1 H1 st h ↦ by
        refine ModesPost.stop st (h.imp ?_)
        rintro ⟨⟨e, he⟩, hw⟩
        rw [hu1] at he
        exact ⟨⟨e, hmode.trans (hput.trans he)⟩, H1.wideMem hr1 hw⟩)
      fun st2 hpc2 x' eb σ' hm' tb' hon2 hstep2 hks2 hret hsv hrun ↦ ?_
    · simp only [hrsi1, hrdi1, hu1] at hq
      cases hx : (stored s.mem a v).spread a v with
      | ok x' =>
        rw [hx] at hq
        exact ⟨x', [], hq.ret_mono fun _ _ hw' ↦ .inl ⟨rfl, rfl, hw'⟩⟩
      | error e =>
        rw [hx] at hq
        obtain ⟨x', eb, hpost⟩ := hq
        obtain ⟨σ'', hhd⟩ := hpost.eb_handed
        exact ⟨x', eb, hpost.ret_mono fun hm' m3 ⟨f, pc, hnew, hpcw, h0', hnot⟩ ↦
          .inr ⟨⟨e, rfl⟩, ⟨f, pc, hnew, h0', pcIs_of_mem H1 hpcw⟩,
            H1.fresh_of_call (WalkMem.NewErrAt.pos hnew) rfl hhd hnot⟩⟩
    have h13' : reg st2.data .r13 = BitVec.ofNat 64 a2 := (hsv .r13 rfl).trans (k13.trans h13)
    have h15' : reg st2.data .r15 = BitVec.ofNat 64 a3 := (hsv .r15 rfl).trans (k15.trans h15)
    rcases hret with ⟨hx, rfl, hniche⟩ | ⟨⟨e, hx⟩, ⟨f, pc, hnew, h0', hpcI⟩, hfresh⟩
    · exact retOk hpl (hrun rfl) hwS hkS.1 hpc2 (load152 hniche) h13' h15'
        fun st3 hpc3 hT ↦ .done _ (.inl ⟨hpc3, _, hT, hmode.trans (hput.trans hx)⟩)
    · exact retErr hpl hon2 hwS hkS.2 hpc2 (newErr_ne hnew) hnew (newErr_tag hnew h0') (by decide) hpcI
        fun st3 hpc3 hon3 kl3 hlift herr ↦ .done _ (.inr (.inl ⟨KeepsSlots.trans hks2
          (KeepsLocals.slots kl3), hpc3, _, eb, e, hon3, hlift hstep2, herr.congr (spread_tag hx), hfresh,
          hmode.trans (hput.trans hx)⟩))
  · -- Written with another word: `Mem::conflict`.
    have hput := put_conflict hlt (conf_sem P hc hcf)
    rw [hst] at hpc'
    have hww : writesWithin lf.S [] = true := by simp [writesWithin, hmem]
    have H' := H.leaf E.wf hm' hrsp hww (by decide) (by simp) rfl rfl
    have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq_ro E.wf hmem
    obtain ⟨hrdi, hrsi, hu, hrcx, -, -⟩ := errCall_regs hm' hec hri ha
    refine H'.errCallE hpl h0 hwCf hScf hpc' hrdi hrsi hu hrcx (ov := 1024) ⟨by decide, by decide⟩
      (by rw [hd]; exact hv1) ((hconf _ _ _ _ v).part fun (n : TextCalls c.rt c.S) ↦ n.conflict _ _ _ _ v).at
      (fun m1 hrsi1 hu1 hpre hargs ↦ ⟨by rw [hrsi1]; exact hpre, by rw [hrsi1]; exact hargs,
        by rw [hu1]; exact hlt⟩)
      (ret' := fun x' eb hm' m' ↦ x' = s.mem ∧
        (∃ f pc, NewErrAt m'.dmem (c.slot 144) f pc eb ∧ (∀ i < 4, f i = some 0) ∧ c.PcIs pc) ∧
        ∀ b ∈ eb, b ∉ ({ s with mem := x', hm := hm' } : LS).blocks)
      (fun m1 m'' hrdi1 hrsi1 hu1 H1 hq ↦ ?_) hbaby (fun _ _ hr1 H1 st h ↦ ModesPost.stop st ((h.imp (H1.wideMem hr1)).with ⟨_, hmode.trans hput⟩))
      fun st2 hpc2 x' eb σ' hm' tb' hon2 hstep2 hks2 hret hsv hrun ↦ ?_
    · obtain ⟨eb, hpost⟩ := hq
      rw [hrsi1, hrdi1] at hpost
      obtain ⟨σ'', hhd⟩ := hpost.eb_handed
      exact ⟨s.mem, eb, hpost.ret_mono fun hm' m3 ⟨f, pc, hnew, hpcw, h0', hnot⟩ ↦
        ⟨rfl, ⟨f, pc, hnew, h0', pcIs_of_mem H1 hpcw⟩, H1.fresh_of_call (WalkMem.NewErrAt.pos hnew) rfl hhd hnot.1⟩⟩
    obtain ⟨rfl, ⟨f, pc, hnew, h0', hpcI⟩, hfresh⟩ := hret
    exact retErr hpl hon2 hwC hkC hpc2 (newErr_ne hnew) hnew (newErr_tag hnew h0') (by decide) hpcI
      fun st3 hpc3 hon3 kl3 hlift herr ↦ .done _ (.inr (.inl ⟨KeepsSlots.trans hks2
        (KeepsLocals.slots kl3), hpc3, _, eb, _, hon3, hlift hstep2, herr.congr (put_tag hput), hfresh,
        hmode.trans hput⟩))
  · -- The bounds panic: dead, the cell is below `used`.
    exact (hon.page_dead (condC_of hc hpast) (Nat.lt_of_lt_of_le hlt hon.held.mem.mem.usedLe) (E3.pageS_eval (r := pk.pg.getD ri) hpg ha)).elim

/-- **The `Cell` put** (`5007`: `a3`, R15; `5216`: `a2`, R13), from its cut (`sPut ra`): the cell
`a` below `used` (R12 its page, `ra` and `ri` the cell), the word `v` at `1024(%rsp)` and
`1680(%rsp)`; `put_run`. -/
theorem cell_put {k : Nat} (hpl : Placed ExecuteMem.code k) (h0 : On c s0 L m0) {st : MachineState}
    (H : ModeRun c s0 L m0 o1 a2 a3 s st.data) {j jSp iSp jCf iCf : Nat} {ra ri : Reg64}
    {cP cS cC c46 : List Nat} {lv lvS lvC lv46 : List Leaf} {Ssp Scf : SState}
    (hw : NativeRustcX64.Sym.run ExecuteMem.code jt cP j (sPut ra) = some lv)
    (hcls : putLeaves cellKind ri jSp jCf lv = true)
    (hwSp : NativeRustcX64.Sym.run ExecuteMem.code jt [] jSp sNone =
      some [⟨[], Ssp, .call memSpreadLabel iSp⟩]) (hSsp : callLeaf Ssp = true)
    (hwS : NativeRustcX64.Sym.run ExecuteMem.code jt cS iSp sNone = some lvS)
    (hkS : okLeaves (.load 0 152 8) lvS = true ∧ errLeaves (.load 0 152 8) lvS = true)
    (hwCf : NativeRustcX64.Sym.run ExecuteMem.code jt [] jCf sNone =
      some [⟨[], Scf, .call memConflictLabel iCf⟩]) (hScf : callLeaf Scf = true)
    (hwC : NativeRustcX64.Sym.run ExecuteMem.code jt cC iCf sNone = some lvC)
    (hkC : errLeaves (.load 0 152 8) lvC = true)
    (hw46 : NativeRustcX64.Sym.run ExecuteMem.code jt c46 5246 sNone = some lv46)
    (hk46 : okLeaves (.reg .rax) lv46 = true)
    (hpc : st.pc = Host.addrOf (k + j)) {a : Nat} (hlt : a < s.mem.used) (ha : a < 2 ^ 32)
    (hra : reg st.data ra = BitVec.ofNat 64 a) (hri : reg st.data ri = BitVec.ofNat 64 a)
    (h11 : reg st.data .r11 = c.ma) (h12 : reg st.data .r12 = BitVec.ofNat 64 (a / pageCells))
    (h13 : reg st.data .r13 = BitVec.ofNat 64 a2) (h15 : reg st.data .r15 = BitVec.ofNat 64 a3)
    {v : E} (hv1 : WordE st.data.dmem (c.slot 1024) v) (hv2 : WordE st.data.dmem (c.slot 1680) v)
    (hconf : MemConflictSpec c.rt c.S) (hspread : MemSpreadSpec c.rt c.S) (hbaby : BabyBlocksPos)
    {x : Mem GPow} (hmode : derefMode x s0.r a2 a3 .cell = s.mem.put a v) :
    Eventually (step1 Host.exe) (ModesPost c k s0 L m0 o1 .cell a2 a3 x) st := by
  obtain ⟨w0, w8, w16⟩ := wordE_lanes hv1
  exact put_run hpl h0 H hw hcls hwSp hSsp hwS hkS hwCf hScf hwC hkC hpc hlt ha
    (H.run.on.putMatch hlt hra h11 h12) hri hri h13 h15 hv1 hv2 ⟨by decide, by decide⟩
    ⟨E3.slot_load (o := 1024) w0, E3.slot_load (o := 1024 + 8) w8, E3.slot_load (o := 1024 + 16) w16⟩
    hconf hspread hbaby hmode fun st' hpc' H' hrax h13' h15' cont ↦
      retOk hpl H' hw46 hk46 hpc' hrax h13' h15' cont

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes
