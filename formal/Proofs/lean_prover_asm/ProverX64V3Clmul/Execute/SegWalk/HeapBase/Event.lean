module

public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Slot
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Slot

/-!
# `heap_base::<Segment>` (x86-64): the cell's state, the event and `observe`'s end

From `60` (`AtCell`, the machine `slot`'s), `observe`'s end: the machine kept, given up on
(`Body.abandon`) or an `Unwritten(cell)` event recorded (`push84`, after `grow_one<Event>` when
the events' `Vec` is full: `grow237`); then `observe`'s end at `114` or `99` (`ObsDone`,
`cell60`).

- `Body0.ofCall_keeps`: a call returned keeps the frame below the pushes, above its return
  address;
- `AtPush`: at the event's push (`84`), the events' `Vec` with room.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.HeapBase

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegWalk.Callee (walk_in call_in)
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment2 (code)
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt not_isNone_of_isSome)
open LeanVM LeanVM.Parameters
open ProverAsm.Model.Execute (Cell CellState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegMem inRange)

@[expose] public section

/-- The machine `slot` of the call's cell gives. -/
abbrev slotS (c : Ctx) : SegMem GPow := (c.s.slot c.cell).2

/-- The cell `slot` of the call's cell gives. -/
abbrev slotC (c : Ctx) : Cell := (c.s.slot c.cell).1

/-- **At the event's push** (`84`): a body state of `slot`'s machine, the events' `Vec` with room,
R15 its length, EDX the cell, R13, RBP, RBX the cell's limbs; `observe` records the event. -/
structure AtPush [Host] (c : Ctx) (st : MachineData) : Prop where
  body : ∃ σ1 h1 tb1, Body c σ1 h1 (slotS c) tb1 st ∧
    (slotS c).seg.events.size < h1.x.events.cap.toNat
  r15 : reg st .r15 = BitVec.ofNat 64 (slotS c).seg.events.size
  rdx : (reg st .rdx).toNat % 2 ^ 32 = c.cell
  r13 : reg st .r13 = (slotC c).word.c0.lane.toBitVec
  rbp : reg st .rbp = (slotC c).word.c1.lane.toBitVec
  rbx : reg st .rbx = (slotC c).word.c2.lane.toBitVec
  ev : obsS c.s c.cell = (slotS c).event (.unwritten c.cell)

end

public section

theorem shl5_ofNat {i : Nat} (hi : 32 * i < 2 ^ 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * i) := by
  simp only [BinOp.apply, ext_W64, shiftCount, shiftMask, low, Width.bits, BitVec.setWidth_eq]
  rw [show ((BitVec.ofNat 64 5).setWidth 8).toNat &&& 63 = 5 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), show (2 : Nat) ^ 5 = 32 from rfl, Nat.mul_comm]

variable [Host] {c : Ctx} {σ1 : RtState} {h1 : SegHdrs} {s1 : SegMem GPow}
  {tb1 : Option GPowHdr} {st : MachineData}

omit [Host] in
/-- `observe`'s word is the cell `slot` gives. -/
theorem obsW_slot : obsW c.s c.cell = (slotC c).word := by
  rw [obsW, obs_fst]

/-- **A step keeps a byte of the call's stack** that it does not write, its writes in the call's
stack. -/
theorem Body0.keepsOut (P : c.Pre) (B : Body0 c σ1 h1 s1 tb1 st) {S1 : Nat} {W : BitVec 64 → Prop}
    {σ2 : RtState} {h2 : SegHdrs} {s2 : SegMem GPow} {tb2 : Option GPowHdr} {st2 : MachineData}
    (hs : SegStep c.rt S1 σ1 c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh tb1 W σ2 h2 s2 tb2 st st2)
    (hW : ∀ p, W p → scratch c.m0 c.S p) {p : BitVec 64} (hp : scratchRet c.m0 c.S p)
    (hnw : ¬ W p) : st2.dmem.get? p = st.dmem.get? p := by
  have hc := B.then P hs hW
  have hnw0 := P.W0_noWrap
  have hoff2 : OffTable tb2 [(c.W0, c.S + 8)] :=
    OffTable.of_step hc hnw0 (by omega) P.W0_mapped (fun q hq ↦ (P.stack0 hq).2.1)
      (fun q hq ↦ (P.stack0 hq).2.2) P.W0_off
  obtain ⟨hm, hno, hbl⟩ := B.stack1 P hp
  have hfoot := B.notFoot P hp
  refine hs.frame.2.2.2.1 p ?_
  rintro (ho | (hsw | hT | hw) | hG | hun)
  · exact hno ho
  · rcases hsw with hin | hin | hin
    · exact hfoot (.inl ⟨_, List.mem_cons_self, hin⟩)
    · exact hbl hin
    · obtain ⟨r, hr, hin'⟩ := ownCells_page B.on.held hin
      exact hfoot (.inl ⟨r, hr, hin'⟩)
  · exact not_tableMem hs.held.table hnw0 hoff2 hp hT
  · exact hnw hw
  · exact hbl hG
  · exact not_isNone_of_isSome hm hun

/-- **A call returned keeps the frame** above its return address (from 72 below the entry's
RSP). -/
theorem Body0.ofCall_keeps (P : c.Pre) (B : Body0 c σ1 h1 s1 tb1 st) {st1 st2 : MachineData}
    {s2 : SegMem GPow} {ret : SegHdrs → MachineData → Prop}
    (hr1 : rspOf st1 = c.R - 80#64) (hk1 : Kept st.dmem st1.dmem)
    (hw1 : SameOutside st.dmem st1.dmem (InRange (c.R - 80#64) 8))
    (hpost : SegCallPost c.rt c.T σ1 c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh tb1 s2 (fun _ ↦ False)
      ret st1 st2) {p : BitVec 64} (hp : scratchRet c.m0 c.S p) (h72 : c.R.toNat - 72 ≤ p.toNat) :
    st2.dmem.get? p = st.dmem.get? p := by
  obtain ⟨σ2, h2, tb2, hsv, hdf2, hs2, hret⟩ := SegStep.of_post hpost
  have hT := P.T80; have hS80 : c.S = c.T + 80 := rfl
  have htop := P.top
  have h80 := P.sub_toNat (o := 80) (by decide)
  have h72' := P.sub_toNat (o := 72) (by decide)
  have hR80 : ∀ q, InRange (c.R - 80#64) 8 q ↔ c.R.toNat - 80 ≤ q.toNat ∧ q.toNat < c.R.toNat - 72 :=
    fun q ↦ by
      rw [ProverX64V3Clmul.Execute.SegWalk.inRange_toNat (by unfold NoWrap; rw [h80]; omega), h80]
      omega
  have hX : ∀ q, InRange (c.R - 80#64) 8 q → scratchRet c.m0 c.S q := fun q hq ↦ by
    rw [hR80] at hq; rw [P.scratchRet_iff]; omega
  have hs1 := B.write P hX hk1 hw1
  have hst1 : ∀ q, scratchRet st (c.T + 8) q → scratchRet c.m0 c.S q := fun q hq ↦ by
    rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff (by rw [B.rsp, h72']; omega)
      (by rw [B.rsp, h72']; omega), B.rsp, h72'] at hq
    rw [P.scratchRet_iff]; omega
  have hs := SegStep.trans B.on.rt.2.2.1 B.on.held.live hs1 hs2 rfl fun q hq _ ↦ B.stack1 P (hst1 q hq)
  refine B.keepsOut P hs (fun q hq ↦ ?_) hp fun hq ↦ ?_
  · rcases hq with hq | hq | hq
    · rw [hR80] at hq; rw [P.scratch_iff]; omega
    · rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (by rw [hr1, h80]; omega), hr1, h80] at hq
      rw [P.scratch_iff]; omega
    · exact hq.elim
  · rcases hq with hq | hq | hq
    · rw [hR80] at hq; omega
    · rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (by rw [hr1, h80]; omega), hr1, h80] at hq
      omega
    · exact hq

end

public section

variable [Host] {k : Nat} {c : Ctx}

/-- **The event's push** (`84`), then `observe`'s end. -/
theorem push84 (hp : Placed code k) (P : c.Pre) {st : MachineState} (A : AtPush c st.data)
    (hpc : st.pc = Host.addrOf (k + 84)) : Eventually c.E.tr (ObsDone k c) st := by
  obtain ⟨⟨σ1, h1, tb1, B, hlt⟩, h15, hrdx, h13, hbp, hbx, hev⟩ := A
  set s1 := slotS c with hs1
  set sz := s1.seg.events.size with hsz
  set a := h1.x.events.ptr + BitVec.ofNat 64 (32 * sz) with ha
  have hcap : h1.x.events.cap ≠ 0 := fun e0 ↦ by rw [e0] at hlt; simp at hlt
  have hb : (h1.x.events.ptr, 32 * h1.x.events.cap.toNat) ∈ h1.blocks := by
    simp only [SegHdrs.blocks, List.append_assoc, List.mem_append]
    left
    simp only [VecHdr.block, hcap, ↓reduceIte, List.mem_singleton]
  have hnwB := B.on.held.disj.1 _ (mem_segRegions hb)
  have hoff : Off c.E c.F c.sa c.out st.data.dmem a 32 :=
    B.off P (r := (h1.x.events.ptr, 32 * h1.x.events.cap.toNat)) (by simp [segRegions, hb])
      (o := 32 * sz) (n := 32) (by show 32 * sz + 32 ≤ 32 * h1.x.events.cap.toNat; omega)
      (by decide) fun _ hq ↦ (B.blockE P hb hq).1
  have h32 : 32 * sz < 2 ^ 64 := by unfold NoWrap at hnwB; omega
  set env := henv c.F c.sa c.out st.data [(a, 32)] [] (fun _ ↦ 0) 0 with henvDef
  have hb3 : env.base 3 = a := henv_base (r := 0) rfl
  have hwf : env.WFRo := wf1 (B.base P) hoff
  obtain ⟨-, -, -, -, -, -, -, w8, -⟩ := B.toBody0.segWords (rs := [(a, 32)]) (ro := []) (rt0 := 0)
  have hm : Match env pushS st.data := by
    refine match_body (ro := []) (sizes := [32]) (k := []) (al := [(evA, 3, 0)])
      (by simp [RegionsOk]) trivial (B.rspF P) B.sa B.out ⟨?_, trivial⟩
    show evA.eval env = env.base 3 + BitVec.ofInt 64 0
    rw [evA, eval_mkAdd64, hb3, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    show env.load 1 8 8 + BinOp.apply .shl .W64 (reg st.data .r15) (BitVec.ofNat 64 5) = _
    rw [w8, h15, shl5_ofNat h32]
  obtain ⟨r_sp, r_14, r_12, r_13, r_bp, r_bx, hmem, wlen, wtag, wcell⟩ := wPush_leaf
  -- After the push: `observe`'s machine, the cell's limbs.
  have after : ∀ st' : MachineState, Match env wPush.S0 st'.data →
      Body c σ1 h1 (obsS c.s c.cell) tb1 st'.data ∧ AtObs c st'.data := by
    intro st' hm'
    have hk := hm'.kept_ro hwf
    have hnwS : NoWrap c.sa segBytes := B.on.held.disj.1 _ List.mem_cons_self
    have hnwa : NoWrap a 32 := hoff.2.1
    have hsame : SameOutside st.data.dmem st'.data.dmem (fun p ↦ InRange (c.sa + 16#64) 8 p ∨
        InRange (h1.x.events.ptr + BitVec.ofNat 64 (32 * s1.seg.events.size)) 32 p) := by
      refine (hm'.sameOutside_ro hwf).mono fun p ⟨w, hw, b, n, hbs, hlo, hhi⟩ ↦ ?_
      rw [hmem] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      have e16 : (c.sa + 16#64).toNat = c.sa.toNat + 16 :=
        toNat_add_of_lt (i := 16) (by unfold NoWrap segBytes at hnwS; omega)
      rcases hw with rfl | rfl | rfl
      · simp only [henvDef, Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, Prod.mk.injEq] at hbs
        obtain ⟨rfl, rfl⟩ := hbs
        left
        rw [ProverX64V3Clmul.Execute.SegWalk.inRange_toNat
          (by unfold NoWrap at *; unfold segBytes at hnwS; rw [e16]; omega), e16]
        simp only at hlo hhi
        omega
      all_goals
        simp only [henvDef, Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, Prod.mk.injEq] at hbs
        obtain ⟨rfl, rfl⟩ := hbs
        right
        rw [ProverX64V3Clmul.Execute.SegWalk.inRange_toNat hnwa]
        simp only at hlo hhi
        omega
    have hlen : WordAt st'.data.dmem (c.sa + 16#64) 8 (sz + 1) := by
      have hv : (Sym.bin .add .W64 (.reg .r15) (.lit 1)).eval env = BitVec.ofNat 64 (sz + 1) := by
        show BinOp.apply .add .W64 (reg st.data .r15) (BitVec.ofNat 64 1) = _
        simp only [BinOp.apply, low_W64, ext_W64, h15]
        rw [BitVec.ofNat_add]
      have := hm'.wordAt_written (o := 16) (n := 8) (show env.regions[1]? = some (c.sa, 272) from rfl)
        (by decide) wlen (by rw [hv, BitVec.toNat_ofNat]; exact Nat.mod_lt _ (by decide))
      rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    have he : EventAt st'.data.dmem a (.unwritten c.cell) := by
      have ht := hm'.wordAt_written (o := 0) (n := 4) (show env.regions[3]? = some (a, 32) from rfl)
        (by decide) wtag (v := .lit 2) (by show (BitVec.ofNat 64 2).toNat < 256 ^ 4; decide)
      have hc := hm'.wordAt_written (o := 4) (n := 4) (show env.regions[3]? = some (a, 32) from rfl)
        (by decide) wcell (by
          show (UnOp.apply .trunc .W32 (reg st.data .rdx)).toNat < _
          rw [trunc32_mod]; exact lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
      rw [BitVec.add_zero] at ht
      rw [show (Sym.un .trunc .W32 (.reg .rdx)).eval env = UnOp.apply .trunc .W32 (reg st.data .rdx)
        from rfl, trunc32_mod, hrdx] at hc
      exact ⟨ht, hc⟩
    have hs := Arith.event_step (W := c.Low) B.on hk hlt hsame hlen he
    have hrsp' : rspOf st'.data = c.R - 72#64 := by
      rw [show rspOf st'.data = st'.data.regs.get64 .rsp from rfl, hm'.regs .rsp _ r_sp]
      show env.base 0 + BitVec.ofInt 64 8 = _
      rw [henv_base0]
      exact (B.rspF P).symm.trans B.rsp
    have B' : Body c σ1 h1 (s1.event (.unwritten c.cell)) tb1 st'.data :=
      ⟨B.next P hs (fun _ h ↦ h) hrsp' (henv_reg_ptr hm' henv_base2 r_14) (hm'.df.trans B.df) rfl,
        henv_reg_ptr hm' henv_base1 r_12⟩
    rw [← hev] at B'
    exact ⟨B', AtObs.of B' obsW_slot ((hm'.regs _ _ r_13).trans h13) ((hm'.regs _ _ r_bp).trans hbp)
      ((hm'.regs _ _ r_bx).trans hbx)⟩
  have hkt : inKR.eval env = decide ((obsW c.s c.cell).c1 = 0 ∧ (obsW c.s c.cell).c2 = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (reg st.data .rbx) (reg st.data .rbp))
      (BitVec.ofNat 64 0) = _
    rw [hbx, hbp, obsW_slot, k_test]
  refine walk_in P.acc.ok hp wPush_run hwf (henv_in (B.base P) (fun e he ↦ by rw [List.mem_singleton.1 he]; exact hoff) fun i hi _ j hj ↦ by
    obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
    exact (B.blockE P hb (inRange_of_off (o := 32 * sz) (k := 32) hnwB
      (by show 32 * sz + 32 ≤ 32 * h1.x.events.cap.toNat; omega) (ProverAsm.Runtime.inRange_at _ hj))).2) ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, trivial⟩
  · have h' : inKR.eval env = true := hc.1
    rw [hkt] at h'
    exact .done _ ⟨(after st' hm').2, .inl ⟨hpc', of_decide_eq_true h'⟩⟩
  · have h' : inKR.eval env = false := hc.1
    rw [hkt] at h'
    exact .done _ ⟨(after st' hm').2, .inr ⟨hpc', of_decide_eq_false h'⟩⟩

end

end ProverX64V3Clmul.Execute.SegWalk.HeapBase
