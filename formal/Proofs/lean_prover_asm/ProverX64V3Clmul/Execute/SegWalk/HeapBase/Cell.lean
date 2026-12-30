module

public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Event
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Bump

/-!
# `heap_base::<Segment>` (x86-64): the cell, to `observe`'s end

From `60` (`AtCell`), the cell's state, its owner (R15B) and `next` decide `observe`'s end
(`cell60`, over `wCell_run`'s leaves):

- the cell written, or unwritten and its own: the machine kept (`obs_keep`);
- linked and its own or in `next`: the segment given up (`Body.abandon`, `obs_abandon`);
- otherwise an `Unwritten(cell)` event (`obs_event`): pushed at `84` (`push84`), after
  `grow_one<Event>` when the events' `Vec` is full (`grow237`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.HeapBase

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegWalk.Callee (walk_in call_in)
open ProverAsm.Statement.RawVec (eventGrowOneSym)
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment2 (code)
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt)
open LeanVM LeanVM.Parameters
open ProverAsm.Model.Execute (Cell CellState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegMem inRange)

public section

/-- Neither unwritten nor linked: written. -/
theorem state_written {x : CellState} (hu : decide (x = .unwritten) = false)
    (hl : (!decide (x = .linked)) = true) : x = .written := by
  cases x <;> simp_all

/-- Not unwritten, linked. -/
theorem state_linked {x : CellState} (hl : (!decide (x = .linked)) = false) : x = .linked := by
  cases x <;> simp_all

variable [Host] {k : Nat} {c : Ctx}

omit [Host] in
/-- The frame's `28 + i` (`i < 4`): a byte of the call's stack above a callee's return address. -/
theorem Ctx.Pre.frame28 [Host] (P : c.Pre) {i : Nat} (hi : i < 4) :
    scratchRet c.m0 c.S (c.F + BitVec.ofNat 64 28 + BitVec.ofNat 64 i) ∧
      c.R.toNat - 72 ≤ (c.F + BitVec.ofNat 64 28 + BitVec.ofNat 64 i).toNat := by
  have hT := P.T80'
  have htop := P.top
  have hF := P.F_toNat
  have hS80 : c.S = c.T + 80 := rfl
  have e : (c.F + BitVec.ofNat 64 28 + BitVec.ofNat 64 i).toNat = c.R.toNat - 80 + 28 + i := by
    rw [toNat_add_of_lt (by rw [toNat_add_of_lt (by rw [hF]; omega), hF]; omega),
      toNat_add_of_lt (by rw [hF]; omega), hF]
  rw [P.scratchRet_iff, e]
  omega

/-- **`grow_one<Event>`, then the push** (`237`): a body state of `slot`'s machine, RDI the
segment, EDX the cell saved at the frame's `28`, R15 the events' length, R13, RBP, RBX the cell's
limbs, `observe` recording the event. The grown `Vec` has room (`GrownVec`); back at `238`, EDX
reloaded, the event is pushed (`push84`). -/
theorem grow237 (hp : Placed code k) (P : c.Pre)
    (hG : GrowOneE c.E eventGrowOneSym 32 8 c.rt c.T) {σ1 : RtState} {h1 : SegHdrs}
    {tb1 : Option GPowHdr} {st : MachineState} (B : Body c σ1 h1 (slotS c) tb1 st.data)
    (hsave : WordAt st.data.dmem (c.F + BitVec.ofNat 64 28) 4 c.cell)
    (hrdi : reg st.data .rdi = c.sa)
    (h15 : reg st.data .r15 = BitVec.ofNat 64 (slotS c).seg.events.size)
    (h13 : reg st.data .r13 = (slotC c).word.c0.lane.toBitVec)
    (hbp : reg st.data .rbp = (slotC c).word.c1.lane.toBitVec)
    (hbx : reg st.data .rbx = (slotC c).word.c2.lane.toBitVec)
    (hev : obsS c.s c.cell = (slotS c).event (.unwritten c.cell))
    (hfull : (slotS c).seg.events.size = h1.x.events.cap.toNat)
    (hpc : st.pc = Host.addrOf (k + 237))
    (cont : ∀ st' : MachineState, ObsDone k c st' → Eventually c.E.tr (Goal c) st') :
    Eventually c.E.tr (Goal c) st := by
  obtain ⟨hm, hwf⟩ := B.match_plain P (Host.addrOf (k + 238)).toBitVec
  obtain ⟨okG, rdiG, r12G, r13G, rbpG, rbxG, r15G⟩ := wCallG_leaf
  refine walk_in P.acc.ok hp wCallG hwf (henv_in0 (B.base P)) ⟨rfl, trivial⟩ hpc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  obtain ⟨hr1, hdf1, hk1, hw1, hout1⟩ := B.callLeaf P hwf hm1 okG
  have hpre := B.callPre P hr1 hdf1 hk1 hw1
  have hrdi1 : reg st1.data .rdi = c.sa + BitVec.ofNat 64 SegVec.events.off := by
    rw [show reg st1.data .rdi = reg st.data .rdi from hm1.regs _ _ rdiG, hrdi]
    exact (BitVec.add_zero _).symm
  have hr12_1 : reg st1.data .r12 = c.sa := henv_reg_ptr hm1 henv_base1 r12G
  refine call_in (env := henv c.F c.sa c.out st.data [] [] (fun _ ↦ 0) _) hpc1
    (growVec_seg .events hG σ1 c.sa h1 (slotS c) c.pg c.pgt c.ga c.n c.gh tb1)
    ⟨⟨hpre, hrdi1⟩, B.growIn P hr1 .events hrdi1 hpre.toSegOn
      (P.2.room.eventsFit (n := 0) (s' := slotS c) (congrArg Array.size (SegMem.slot_events c.s c.cell)) hfull.symm)⟩
    (fun st2 hpc2 hrsp2 hpost ↦ ?_) fun st' h ↦ .done _ (.inr h)
  have hkeep := fun {p} ↦ B.toBody0.ofCall_keeps P hr1 hk1 hw1 hpost (p := p)
  obtain ⟨σ2, h2, tb2, B2, hret, hsv⟩ := B.toBody0.ofCall P hr1 hk1 hw1 hout1 hpost
    (by rw [hrsp2, hr1]; exact P.ret80) rfl
  have B2' : Body c σ2 h2 (slotS c) tb2 st2.data := ⟨B2, (hsv .r12 rfl).trans hr12_1⟩
  have hsave2 : WordAt st2.data.dmem (c.F + BitVec.ofNat 64 28) 4 c.cell :=
    WordAt.of_agree hsave fun i hi ↦ by
      obtain ⟨h1', h2'⟩ := P.frame28 hi
      exact hkeep h1' h2'
  have kept : ∀ r, calleeSaved r = true → wCallG.S0.reg r = some (.reg r) →
      reg st2.data r = reg st.data r := fun r hr hS ↦
    (hsv r hr).trans (hm1.regs _ _ hS)
  obtain ⟨hm3, hwf3⟩ := B2'.match_plain P 0
  obtain ⟨qW, r12W, rdxW, r15W, r13W, rbpW, rbxW⟩ := wGrown_leaf
  refine walk_in P.acc.ok hp wGrown hwf3 (henv_in0 (B2.base P)) ⟨trivial, trivial⟩ hpc2 hm3
    ⟨fun st3 ⟨hm4, _, hpc3⟩ ↦ ?_, trivial⟩
  have B3 := B2'.quiet P hwf3 hm4 qW (henv_reg_ptr hm4 henv_base1 r12W)
  obtain ⟨y, rfl, -, hlty⟩ := hret
  have hrdx3 : reg st3.data .rdx = BitVec.ofNat 64 c.cell :=
    (hm4.regs _ _ rdxW).trans (LoopEnv.load_of_wordAt (o := 28) henv_base0 hsave2)
  have A : AtPush c st3.data :=
    ⟨⟨σ2, _, tb2, B3, hlty⟩,
      by rw [show reg st3.data .r15 = reg st2.data .r15 from hm4.regs _ _ r15W,
        kept .r15 rfl r15G, h15],
      by rw [hrdx3]; exact low32_ofNat c.cell_lt,
      by rw [show reg st3.data .r13 = reg st2.data .r13 from hm4.regs _ _ r13W,
        kept .r13 rfl r13G, h13],
      by rw [show reg st3.data .rbp = reg st2.data .rbp from hm4.regs _ _ rbpW,
        kept .rbp rfl rbpG, hbp],
      by rw [show reg st3.data .rbx = reg st2.data .rbx from hm4.regs _ _ rbxW,
        kept .rbx rfl rbxG, hbx],
      hev⟩
  exact Eventually.bindR (push84 hp P A hpc3) cont

/-- **The cell at `60` to `observe`'s end**: `AtCell`, over `wCell`'s leaves; `cont` from
`observe`'s end. -/
theorem cell60 (hp : Placed code k) (P : c.Pre)
    (hG : GrowOneE c.E eventGrowOneSym 32 8 c.rt c.T) {st : MachineState} (A : AtCell c st.data)
    (hpc : st.pc = Host.addrOf (k + 60))
    (cont : ∀ st' : MachineState, ObsDone k c st' → Eventually c.E.tr (Goal c) st') :
    Eventually c.E.tr (Goal c) st := by
  obtain ⟨⟨σ1, h1, tb1, B⟩, hcell, hoff, hrdx, hr15⟩ := A
  set x := slotC c with hx
  set s1 := slotS c with hs1
  set env := henv c.F c.sa c.out st.data [(reg st.data .rax, 32)] [3] (fun _ ↦ 0) 0 with henvDef
  have hb3 : env.base 3 = reg st.data .rax := henv_base (r := 0) rfl
  have hwf : env.WFRo := wf1 (B.base P) hoff
  have hm : Match env cellS st.data :=
    match_body (sizes := [32]) (k := [(.rax, .ptr 3 0)]) (by simp [RegionsOk])
      ⟨henv_ptr hb3 rfl, trivial⟩ (B.rspF P) B.sa B.out trivial
  obtain ⟨l0, l8, l16, l28⟩ := cell_loads hb3 hcell
  obtain ⟨-, -, -, -, w240, w244, w0, -, w16⟩ :=
    B.toBody0.segWords (rs := [(reg st.data .rax, 32)]) (ro := [3]) (rt0 := 0)
  obtain ⟨-, -, -, -, n1, n2⟩ := B.toBody0.segWords_lt
  have hev := B.on.held.full.seg.events
  have hle : s1.seg.events.size ≤ h1.x.events.cap.toNat := hev.2.2.2
  have hcap : h1.x.events.cap.toNat < 2 ^ 64 :=
    lt_of_lt_of_eq (LoopEnv.lt_of_wordAt hev.1) (by norm_num)
  -- The conditions, as the model's.
  have hK : inKC.eval env = decide (x.word.c1 = 0 ∧ x.word.c2 = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (env.load 3 16 8) (env.load 3 8 8))
      (BitVec.ofNat 64 0) = _
    rw [l16, l8, k_test]
  have hO : ownC.eval env = c.s.own c.cell := flag_eq0 _ _ hr15
  have hU : unwrC.eval env = decide (x.state = .unwritten) := by
    show CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (UnOp.apply (.zext .W8) .W32 (env.load 3 28 1))
      (UnOp.apply (.zext .W8) .W32 (env.load 3 28 1))) (BitVec.ofNat 64 0) = _
    rw [l28, state_eq0]
  have hL : notLinkC.eval env = !decide (x.state = .linked) := by
    show (!CmpOp.apply .eq .W32 (UnOp.apply (.zext .W8) .W32 (env.load 3 28 1)) (BitVec.ofNat 64 1))
      = _
    rw [l28, state_eq1']
  have hF : fullC.eval env = decide (s1.seg.events.size = h1.x.events.cap.toNat) := by
    show CmpOp.apply .eq .W64 (env.load 1 16 8) (env.load 1 0 8) = _
    rw [w16, w0, LoopEnv.eq_eval (lt_of_le_of_lt hle hcap) hcap]
  have hBN : belowNext.eval env = decide (c.cell < s1.seg.next.1) := by
    show ((!CmpOp.apply .ult .W32 (env.load 1 240 4) (env.regs .rdx)) &&
      !CmpOp.apply .eq .W32 (env.load 1 240 4) (env.regs .rdx)) = _
    rw [w240, below32 n1]
    exact congrArg (fun v ↦ decide (v < _)) hrdx
  have hPN : pastNext.eval env = decide (s1.seg.next.2 ≤ c.cell) := by
    show (!CmpOp.apply .ult .W32 (env.regs .rdx) (env.load 1 244 4)) = _
    rw [w244, past32 n2]
    exact congrArg (fun v ↦ decide (_ ≤ v)) hrdx
  obtain ⟨q0, r12_0, r13_0, rbp_0, rbx_0, rsp3, r14_3, r12_3, mem3, r13_3, rbp_3, rbx_3,
    q1, r12_1, rdi1, r15_1, mem1, r13_1, rbp_1, rbx_1, q2, r12_2, rdx2, r15_2, r13_2, rbp_2,
    rbx_2⟩ := wCell_leaf
  -- `observe`'s end, from a leaf with the limbs in R13, RBP, RBX.
  have fin : ∀ {S' : SState} {st' : MachineState}, Match env S' st'.data →
      S'.reg .r13 = some (.load 3 0 8) → S'.reg .rbp = some (.load 3 8 8) →
      S'.reg .rbx = some (.load 3 16 8) → ∀ {σ2 h2 tb2},
      Body c σ2 h2 (obsS c.s c.cell) tb2 st'.data →
      (st'.pc = Host.addrOf (k + 114) ∧ inKC.eval env = true) ∨
        (st'.pc = Host.addrOf (k + 99) ∧ inKC.eval env = false) →
      Eventually c.E.tr (Goal c) st' := by
    intro S' st' hm' h13 hbp hbx σ2 h2 tb2 B' hend
    refine cont st' ⟨AtObs.of B' obsW_slot ((hm'.regs _ _ h13).trans l0)
      ((hm'.regs _ _ hbp).trans l8) ((hm'.regs _ _ hbx).trans l16), ?_⟩
    rw [obsW_slot]
    rw [hK] at hend
    exact hend.imp (fun h ↦ ⟨h.1, of_decide_eq_true h.2⟩) fun h ↦ ⟨h.1, of_decide_eq_false h.2⟩
  -- The machine kept (`S0`).
  have keep : ∀ {st' : MachineState}, Match env wCell.S0 st'.data → obsS c.s c.cell = s1 →
      (st'.pc = Host.addrOf (k + 114) ∧ inKC.eval env = true) ∨
        (st'.pc = Host.addrOf (k + 99) ∧ inKC.eval env = false) →
      Eventually c.E.tr (Goal c) st' := fun hm' he hend ↦
    fin hm' r13_0 rbp_0 rbx_0 (by
      rw [he]; exact B.quiet P hwf hm' q0 (henv_reg_ptr hm' henv_base1 r12_0)) hend
  -- Given up (`S3`).
  have aband : ∀ {st' : MachineState}, Match env wCell.S3 st'.data →
      obsS c.s c.cell = s1.abandon →
      (st'.pc = Host.addrOf (k + 114) ∧ inKC.eval env = true) ∨
        (st'.pc = Host.addrOf (k + 99) ∧ inKC.eval env = false) →
      Eventually c.E.tr (Goal c) st' := fun hm' he hend ↦
    fin hm' r13_3 rbp_3 rbx_3 (by rw [he]; exact B.abandon P hwf hm' rsp3 r14_3 r12_3 mem3) hend
  -- The event with room (`S2`, at `84`).
  have room : ∀ {st' : MachineState}, Match env wCell.S2 st'.data →
      obsS c.s c.cell = s1.event (.unwritten c.cell) → fullC.eval env = false →
      st'.pc = Host.addrOf (k + 84) → Eventually c.E.tr (Goal c) st' := by
    intro st' hm' he hf hpc'
    rw [hF] at hf
    have hlt : s1.seg.events.size < h1.x.events.cap.toNat := by
      have := of_decide_eq_false hf; omega
    refine Eventually.bindR (push84 hp P ⟨⟨σ1, h1, tb1,
      B.quiet P hwf hm' q2 (henv_reg_ptr hm' henv_base1 r12_2), hlt⟩,
      (hm'.regs _ _ r15_2).trans w16, ?_, (hm'.regs _ _ r13_2).trans l0,
      (hm'.regs _ _ rbp_2).trans l8, (hm'.regs _ _ rbx_2).trans l16, he⟩ hpc') cont
    rw [show reg st'.data .rdx = reg st.data .rdx from hm'.regs _ _ rdx2]
    exact hrdx
  -- The events' `Vec` full (`S1`, at `237`).
  have full : ∀ {st' : MachineState}, Match env wCell.S1 st'.data →
      obsS c.s c.cell = s1.event (.unwritten c.cell) → fullC.eval env = true →
      st'.pc = Host.addrOf (k + 237) → Eventually c.E.tr (Goal c) st' := by
    intro st' hm' he hf hpc'
    rw [hF] at hf
    have hsave := hm'.wordAt_written (o := 28) (n := 4)
      (show env.regions[0]? = some (c.F, 88) from rfl) (by decide) wCell_save (by
        show (UnOp.apply .trunc .W32 (reg st.data .rdx)).toNat < _
        rw [trunc32_mod]; exact lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
    rw [show (Sym.un .trunc .W32 (.reg .rdx)).eval env = UnOp.apply .trunc .W32 (reg st.data .rdx)
      from rfl, trunc32_mod, hrdx] at hsave
    exact grow237 hp P hG (B.quiet P hwf hm' q1 (henv_reg_ptr hm' henv_base1 r12_1)) hsave
      (henv_reg_ptr hm' henv_base1 rdi1) ((hm'.regs _ _ r15_1).trans w16)
      ((hm'.regs _ _ r13_1).trans l0) ((hm'.regs _ _ rbp_1).trans l8)
      ((hm'.regs _ _ rbx_1).trans l16) he (of_decide_eq_true hf) hpc' cont
  have hnr : ∀ {b : Bool}, (b = true → c.cell < s1.seg.next.1 ∨ s1.seg.next.2 ≤ c.cell) →
      b = true → inRange s1.seg.next c.cell = false := fun h hb ↦ by
    rw [inRange_iff]
    rcases h hb with h | h <;> simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] <;> omega
  refine walk_in P.acc.ok hp wCell_run hwf (henv_in1 (B.base P) hoff)
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial⟩ hpc hm
    ⟨fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_,
      fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_,
      fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_,
      fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_,
      fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, trivial⟩
  · -- Unwritten, its own, in `K`.
    obtain ⟨hk, ho, hu, -⟩ := hc
    rw [hO] at ho; rw [hU] at hu
    exact keep hm' (obs_keep (.inr ⟨ho, of_decide_eq_true hu⟩)) (.inl ⟨hpc', hk⟩)
  · obtain ⟨hk, ho, hu, -⟩ := hc
    rw [hO] at ho; rw [hU] at hu
    exact keep hm' (obs_keep (.inr ⟨ho, of_decide_eq_true hu⟩)) (.inr ⟨hpc', hk⟩)
  · -- Unwritten, not its own: the event, the `Vec` full.
    obtain ⟨hf, ho, hu, -⟩ := hc
    rw [hO] at ho; rw [hU] at hu
    exact full hm' (obs_event ho (.inl (of_decide_eq_true hu))) hf hpc'
  · obtain ⟨hf, ho, hu, -⟩ := hc
    rw [hO] at ho; rw [hU] at hu
    exact room hm' (obs_event ho (.inl (of_decide_eq_true hu))) hf hpc'
  · -- Written.
    obtain ⟨hk, hl, hu, -⟩ := hc
    rw [hL] at hl; rw [hU] at hu
    exact keep hm' (obs_keep (.inl (state_written hu hl))) (.inl ⟨hpc', hk⟩)
  · obtain ⟨hk, hl, hu, -⟩ := hc
    rw [hL] at hl; rw [hU] at hu
    exact keep hm' (obs_keep (.inl (state_written hu hl))) (.inr ⟨hpc', hk⟩)
  · -- Linked, its own: given up.
    obtain ⟨hk, ho, hl, -, -⟩ := hc
    rw [hO] at ho; rw [hL] at hl
    have hk' : inKC.eval env = false := by
      have : (!inKC.eval env) = true := hk
      simpa using this
    exact aband hm' (obs_abandon (state_linked hl) (.inl ho)) (.inr ⟨hpc', hk'⟩)
  · obtain ⟨hk, ho, hl, -, -⟩ := hc
    rw [hO] at ho; rw [hL] at hl
    have hk' : inKC.eval env = true := by
      have : (!inKC.eval env) = false := hk
      simpa using this
    exact aband hm' (obs_abandon (state_linked hl) (.inl ho)) (.inl ⟨hpc', hk'⟩)
  · -- Linked, not its own, below `next`: the event.
    obtain ⟨hf, hb, ho, hl, -, -⟩ := hc
    rw [hO] at ho; rw [hL] at hl
    exact full hm' (obs_event ho (.inr ⟨state_linked hl,
      hnr (fun h ↦ .inl (of_decide_eq_true (by rw [← hBN]; exact h))) hb⟩)) hf hpc'
  · obtain ⟨hf, hb, ho, hl, -, -⟩ := hc
    rw [hO] at ho; rw [hL] at hl
    exact room hm' (obs_event ho (.inr ⟨state_linked hl,
      hnr (fun h ↦ .inl (of_decide_eq_true (by rw [← hBN]; exact h))) hb⟩)) hf hpc'
  · -- Linked, not its own, past `next`: the event.
    obtain ⟨hf, hq, -, ho, hl, -, -⟩ := hc
    rw [hO] at ho; rw [hL] at hl
    exact full hm' (obs_event ho (.inr ⟨state_linked hl,
      hnr (fun h ↦ .inr (of_decide_eq_true (by rw [← hPN]; exact h))) hq⟩)) hf hpc'
  · obtain ⟨hf, hq, -, ho, hl, -, -⟩ := hc
    rw [hO] at ho; rw [hL] at hl
    exact room hm' (obs_event ho (.inr ⟨state_linked hl,
      hnr (fun h ↦ .inr (of_decide_eq_true (by rw [← hPN]; exact h))) hq⟩)) hf hpc'
  · -- Linked, not its own, in `next`: given up.
    obtain ⟨hk, hq, hb, ho, hl, -, -⟩ := hc
    rw [hO] at ho; rw [hL] at hl
    have hin : inRange s1.seg.next c.cell = true := by
      rw [hPN] at hq; rw [hBN] at hb
      rw [inRange_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      have := of_decide_eq_false hq; have := of_decide_eq_false hb
      omega
    exact aband hm' (obs_abandon (state_linked hl) (.inr hin)) (.inl ⟨hpc', hk⟩)
  · obtain ⟨hk, hq, hb, ho, hl, -, -⟩ := hc
    rw [hO] at ho; rw [hL] at hl
    have hin : inRange s1.seg.next c.cell = true := by
      rw [hPN] at hq; rw [hBN] at hb
      rw [inRange_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      have := of_decide_eq_false hq; have := of_decide_eq_false hb
      omega
    exact aband hm' (obs_abandon (state_linked hl) (.inr hin)) (.inr ⟨hpc', hk⟩)

end

end ProverX64V3Clmul.Execute.SegWalk.HeapBase
