module

public import ProverX64V3Clmul.Trace.Append.Body.XReads
public import ProverX64V3Clmul.Trace.Append.Body.XWake
public import ProverX64V3Clmul.Trace.Append.Body.XWay
public import ProverX64V3Clmul.Trace.Append.Body.Dispatch
public import Elf.X64.Sym.Cfg.Acc

/-!
# The places of the `XOR` job's bytes at `drain`'s call (x86-64)

`JobBytes` (`Body/Dispatch.lean`, which `Opening.jobOk` turns into `JobOk`) for the job `L = xLayout C hv dp cp`, its bytes `L.J .drow`
(the trampoline's reads `L.Reads .drow` and the rows below `E`) and its written bytes the rows (`XRows`), with the same `L`, `R` and
`W` as `trampoline_in`, `XHead.confinedR` and `XHead.hap`; the runtime's state `σ'` and the scratches' lines `C.lines` of the head's
end (`XHead.way`'s), at the view `md` of `drain`'s call.

- `XHead.readsWhere`, `XHead.rowWhere`, `XHead.jWhere`: a job byte is a frame word (`F + 64` to `F + 152`), or in a block live at `σ'`
  whose bytes were the runtime's, unmapped or in a block of the `RowSet` or the parts at the entry (`XJLoose`): `dst`'s chunks and
  buffer (`XHead.chunkLoose`, `DstOk.fresh`), the tasks' block (`LoopRt.freshT`), the parts' blocks (`Bp`).
- `xLoose_off`: such a byte is none of the pool's or its threads' bytes at the entry (`SharedApart`, `EntryOk.poolBytes_mapped`), in no
  worker's scratch, off the call's stack, the `XOR` vtable's slot and the threads' read-only words.
- `XHead.jobBytes`: `JobBytes` at a view `md` of `drain`'s call whose memory keeps the head's mapped (`Kept`) and whose RSP is
  `F - 8`; the site's `slot`s on the call's stack, its `priv` bytes there and off the frame's words.
- `XHead.jobR`, `XHead.jobW`: `Opening.jobOk`'s `hR`, `hW` for `R c = L.Reads .drow`, `W c = appendW`.
- `XHead.jobOk`: so `JobOk` at an `Opening` (`Opening.jobOk`), for `ClaimRunIn.dispatch`'s `hJ`; the `priv` bytes off the frame's
  words (`hpv`) is its one premise besides the view's `Kept` and RSP.
- `xview_kept`: the view's memory keeps the head's mapped through the window (`XWin`), the wake (`XWoken`) and the call.
- `XHead.invView`: the job's invariant `AppendInv` at the view, from the head's (`XHead.ctx`): the window, the wake and the call
  write the dispatch lock, the guard's slot, the window, the started workers' parker words, the wake's stack and the return slot,
  none a byte the trampoline reads. The parker words are the pool's memory at the entry (`hpark`, XorPool's wake).
- `appendInv_agree`: `ClaimRunIn.dispatch`'s `hInv` from `AppendInv` at the view.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Statement.TranscriptTier
public section

/-- **A byte loose at the entry** `m`: the runtime's, unmapped, or in a block of the `RowSet` or the parts. -/
def XJLoose [Kraken.Labels] (C : CallG) (m : MachineData) (q : BitVec 64) : Prop :=
  C.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions (C.sfBlks ++ C.Bp) q

/-- The rows below `E`, which the claims write. -/
@[expose] def XRows (L : AppendLayout) (q : BitVec 64) : Prop :=
  ∃ i, L.pos 0 ≤ i ∧ i < L.pos L.n ∧ rowReg .drow L.chunkPtr i q

section
variable [Kraken.Labels] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

theorem fresh_loose {q : BitVec 64} (h : C.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions ((C.hc0 .xor).block 24) q) :
    XJLoose C m q := by
  rcases h with h | h | ⟨b, hb, hin⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨b, List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb)), hin⟩)

/-- **A loose byte is none that the pool's code uses** at the entry, in no worker's scratch, off the call's stack, the `XOR`
vtable's slot and the threads' read-only words. -/
theorem xLoose_off (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {q : BitVec 64} (hq : XJLoose C m q) :
    ¬ PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q ∧ ¬ C.Scr q ∧ ¬ scratchRet m (S + 224) q ∧
      ¬ InRange (Tbl.vt .xor + BitVec.ofNat 64 vtableCall) 8 q ∧ ¬ ThreadRo q := by
  have E := h.entry hT .xor
  have hP := h.toAppendCallPre
  have rg : ∀ {b : BitVec 64 × Nat}, b ∈ C.sfBlks ++ C.Bp → b ∈ C.regs := fun hb ↦
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)
  -- What the three kinds of loose byte exclude.
  have kinds : ∀ {X : Prop}, (C.σ.own q → X) → ((m.dmem.get? q).isNone → X) →
      (∀ b ∈ C.sfBlks ++ C.Bp, InRange b.1 b.2 q → X) → X := fun ho hn hb ↦ by
    rcases hq with h1 | h1 | ⟨b, hb', hin⟩
    · exact ho h1
    · exact hn h1
    · exact hb b hb' hin
  refine ⟨fun hp ↦ ?_, fun ⟨hT', i, hi, hs⟩ ↦ ?_, fun hs ↦ ?_, fun hv ↦ ?_, fun ht ↦ ?_⟩
  · have h' := E.shared.2.2.2.1 q hp
    exact kinds h'.2.1 (isSome_not_isNone (E.poolBytes_mapped hT hp))
      fun b hb hin ↦ h'.2.2.2 ⟨b, List.mem_append_right _ (rg hb), hin⟩
  · refine kinds (fun ho ↦ (fresh_off hP (.inl ho)).2 ⟨hT', i, hi, hs⟩)
      (fun hn ↦ (fresh_off hP (.inr (.inl hn))).2 ⟨hT', i, hi, hs⟩) fun b hb hin ↦ ?_
    rcases hs with hs | hs
    · exact (hP.fixed q (.inr ⟨hT', i, hi, hs⟩)).2.2.1 ⟨b, hP.blk_live hb, hin⟩
    · have hp : 0 < (C.lines i).2 := Nat.pos_of_ne_zero fun h0 ↦ by
        simp only [lineBlock, lineBytes, InRange, h0] at hs
        omega
      have hl := (hP.scratch hT' i hi).2.1 hp
      exact inRange_live_apart hP.la hl (hP.blk_live hb) (fun e ↦ hP.linesB hT' i hi (e ▸ hb)) hs hin
  · exact kinds (hP.pre.2.2.2.1 q hs) (isSome_not_isNone (BarFix.mapped hP.pre.1.2.2 hs))
      fun b hb hin ↦ hP.stackLive q hs ⟨b, hP.blk_live hb, hin⟩
  · obtain ⟨h1, h2, -, h4⟩ := E.vt q hv
    exact kinds h2 (isSome_not_isNone h1) fun b hb hin ↦ h4 ⟨b, List.mem_append_right _ (rg hb), hin⟩
  · have h' := E.shared.2.2.2.2.1 hT q ht
    exact kinds h'.2.1 (isSome_not_isNone ((E.shared.2.2.2.2.2 hT).1 q (.inr ht)))
      fun b hb hin ↦ List.not_mem_nil (h'.2.2.2.2 b (rg hb) hin)

/-- **A byte loose at the entry in a block of the `RowSet`** is not the `Pool`'s and not on the call's stack (`xLoose_off`). -/
theorem sfLoose_off (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {q : BitVec 64}
    (hq : C.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions C.sfBlks q) :
    ¬ PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q ∧ ¬ scratchRet m (S + 224) q :=
  have k := xLoose_off h hT (hq.imp_right (Or.imp_right fun ⟨b, hb, hin⟩ ↦ ⟨b, List.mem_append_left _ hb, hin⟩))
  ⟨k.1, k.2.2.1⟩

/-- **`drain`'s stack within the call's**, below the frame's words, at a view with RSP `F - 8`. -/
theorem drain_sub (h : AppendCallPre rt S Sw Sd C m) {md : MachineData} (hrsp : rspOf md = C.F - 8#64) {q : BitVec 64}
    (hq : scratchRet md (Sd + drainFrame) q) : scratchRet m (S + 224) q ∧ ¬ InRange (slot C.F 64) 88 q := by
  have hlo := h.frameLo
  have hhi := h.frameHi
  have hsd := h.sd
  have e2 : rspOf m = C.F + BitVec.ofNat 64 216 := h.rsp
  have e : drainFrame = 128 := rfl
  rw [e] at hsd hq
  unfold scratchRet at hq ⊢
  rw [hrsp] at hq
  rw [e2]
  constructor
  · unfold InRange at *
    bv_omega
  · unfold InRange slot at *
    bv_omega

/-- **`drain`'s stack is off the frame's saved registers**: in the frame's words and the stack below them. -/
theorem drain_low (h : AppendCallPre rt S Sw Sd C m) {md : MachineData} (hrsp : rspOf md = C.F - 8#64) {q : BitVec 64}
    (hq : scratchRet md (Sd + drainFrame) q) : low C.F S q := by
  have hlo := h.frameLo
  have hhi := h.frameHi
  have hsd := h.sd
  have e : drainFrame = 128 := rfl
  rw [e] at hsd hq
  unfold scratchRet at hq
  rw [hrsp] at hq
  unfold low
  unfold InRange at *
  bv_omega

end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}
  {dS dT dJ d2 : DataMem} {σT σ σ' : RtState} {hv hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {md : MachineData}

/-- **Where the trampoline's reads are** at the head's end: the frame's words (`F + 64` to `F + 152`), or a block live at `σ'`
whose bytes are loose at the entry (`XJLoose`). -/
theorem XHead.readsWhere (h : AppendCallPre rt S Sw Sd C m) (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 md)
    {q : BitVec 64} (hq : (xLayout C hv dp cp).Reads .drow q) : InRange (slot C.F 64) 88 q ∨ (InLive σ' q ∧ XJLoose C m q) := by
  have J := r.jobSt h
  have hF : FrameFit S C.F := h.frameFit
  have hla0 : LiveApart C.σ m.dmem := h.pre.2.2.1
  have fr : ∀ {o : Nat}, o + 8 ≤ 152 → 64 ≤ o → InRange (slot C.F o) 8 q → InRange (slot C.F 64) 88 q := fun h1 h2 hq ↦ by
    have := hF.hi
    unfold InRange slot at *
    bv_omega
  -- A parts' block's byte: live at `σ'`, in a block of `Bp`.
  have bp : ∀ {b : BitVec 64 × Nat} {a : BitVec 64} {n : Nat}, b ∈ C.Bp → InBlock b a n → InRange a n q →
      InLive σ' q ∧ XJLoose C m q :=
    fun {b a n} hb hB hin ↦ by
      have hl0 := (h.live b (List.mem_append_right _ hb)).1
      have hin' := inBlock_inRange hB (hla0.2.2 _ hl0).2.1 hin
      exact ⟨(J.parts b hb q hin').2, .inr (.inr ⟨b, List.mem_append_right _ hb, hin'⟩)⟩
  rcases hq with ⟨a, ha, hqa⟩ | ⟨t, ht, hq | hq⟩
  · rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨c, hc, rfl⟩ | ⟨t, ht, ha⟩
    · exact .inl (fr (o := 96) (by omega) (by omega) hqa)
    · exact .inl (fr (o := 136) (by omega) (by omega) hqa)
    · refine .inl (fr (o := 144) (by omega) (by omega) ?_)
      have e : slot C.F 136 + 8#64 = slot C.F 144 := by unfold slot; bv_omega
      rw [← e]; exact hqa
    · refine .inl (fr (o := 64) (by omega) (by omega) ?_)
      have e : slot C.F 56 + 8#64 = slot C.F 64 := by unfold slot; bv_omega
      rw [← e]; exact hqa
    · refine .inl (fr (o := 72) (by omega) (by omega) ?_)
      have e : slot C.F 56 + 16#64 = slot C.F 72 := by unfold slot; bv_omega
      rw [← e]; exact hqa
    · refine .inl (fr (o := 112) (by omega) (by omega) ?_)
      have e : slot C.F 104 + 8#64 = slot C.F 112 := by unfold slot; bv_omega
      rw [← e]; exact hqa
    · refine .inl (fr (o := 120) (by omega) (by omega) ?_)
      have e : slot C.F 104 + 16#64 = slot C.F 120 := by unfold slot; bv_omega
      rw [← e]; exact hqa
    · -- `dst`'s chunk pointers: `dst`'s live block.
      have hc' : c < chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) := hc
      have hl := J.dlive (by omega)
      have hnw := (J.la.2.2 _ hl).2.1
      have h63 := (J.la.2.2 _ hl).2.2.2.1
      unfold NoWrap at hnw
      have hin : InRange dp (8 * chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0)) q :=
        inRange_of_add hqa (by omega) (by omega)
      exact .inr ⟨⟨_, hl, hin⟩, fresh_loose (r.loop.fresh_entry (r.dst.fresh q hin))⟩
    · obtain ⟨p, c, hp, hc, rfl, htk⟩ := (C.Q .xor).task_of_lt ht
      have hidx := (C.Q .xor).idx_lt_count hp hc
      have hcap : hv.cap.toNat ≠ 0 := by have := J.le; omega
      have hcap' : hv.cap ≠ 0 := fun e ↦ hcap (by rw [e]; rfl)
      have hmem : (hv.ptr, 32 * hv.cap.toNat) ∈ hv.block 32 := by
        simp only [VecHdr.block, hcap', ↓reduceIte, List.mem_singleton]
      obtain ⟨hl, -, hnw⟩ := J.tlive _ hmem
      have hlt := J.le
      have h63 := J.cap
      unfold NoWrap at hnw
      have task : ∀ {o : Nat}, o + 8 ≤ 32 → InRange (hv.ptr + BitVec.ofNat 64 (32 * (C.Q .xor).idx p c + o)) 8 q →
          InLive σ' q ∧ XJLoose C m q := fun {o} ho hin ↦ by
        have hin' : InRange hv.ptr (32 * hv.cap.toNat) q := inRange_of_add hin (by omega) (by omega)
        exact ⟨⟨_, hl, hin'⟩, (r.loop.freshT q ⟨_, hmem, hin'⟩).elim .inl fun hn ↦ .inr (.inl hn)⟩
      have te : ∀ {o : Nat}, (xLayout C hv dp cp).te ((C.Q .xor).idx p c) + BitVec.ofNat 64 o =
          hv.ptr + BitVec.ofNat 64 (32 * (C.Q .xor).idx p c + o) := by
        intro o
        show hv.ptr + BitVec.ofNat 64 (32 * (C.Q .xor).idx p c) + BitVec.ofNat 64 o = _
        rw [add_ofNat_add_ofNat]
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inr (task (o := 0) (by omega) (by rw [Nat.add_zero]; exact hqa))
      · exact .inr (task (o := 8) (by omega) (by rw [← te]; exact hqa))
      · exact .inr (task (o := 16) (by omega) (by rw [← te]; exact hqa))
      · exact .inr (task (o := 24) (by omega) (by rw [← te]; exact hqa))
      · obtain ⟨b, hb, hB⟩ := h.vecB .xor p hp c hc
        have hqa' : InRange ((C.Q .xor).vec p c + 8#64) 8 q := by simp only [xLayout, tLayout, htk] at hqa; exact hqa
        exact .inr (bp hb hB (inRange_le hqa' (by omega)))
      · obtain ⟨b, hb, hB⟩ := h.vecB .xor p hp c hc
        have hqa' : InRange ((C.Q .xor).vec p c + 16#64) 8 q := by simp only [xLayout, tLayout, htk] at hqa; exact hqa
        have hB' : InBlock b ((C.Q .xor).vec p c + 8#64) 16 := hB
        unfold InBlock at hB'
        have hnw0 := (hla0.2.2 _ (h.live b (List.mem_append_right _ hb)).1).2.1
        unfold NoWrap at hnw0
        refine .inr (bp hb hB (inRange_of_add (o := 8) (n := 8) (N := 16) ?_ (by omega) (by omega)))
        have e : (C.Q .xor).vec p c + 16#64 = (C.Q .xor).vec p c + 8#64 + BitVec.ofNat 64 8 := by bv_omega
        rw [← e]; exact hqa'
  · obtain ⟨p, c, hp, hc, rfl, htk⟩ := (C.Q .xor).task_of_lt ht
    obtain ⟨b, hb, hB⟩ := h.srcB .xor p hp c hc
    have hq' : InRange (C.src .xor p c) (RowKind.drow.size * C.cl .xor p c) q := by
      simp only [xLayout, tLayout, htk, (C.Q .xor).tlen_idx hp hc] at hq
      exact hq
    exact .inr (bp hb hB hq')
  · obtain ⟨p, c, hp, hc, rfl, htk⟩ := (C.Q .xor).task_of_lt ht
    obtain ⟨b, hb, hB⟩ := h.offsB .xor p hp c hc
    have hq' : InRange (C.op p) (4 * C.ol p) q := by simp only [xLayout, tLayout, htk] at hq; exact hq
    exact .inr (bp hb hB hq')


/-- **Where a row is** at the head's end: in a chunk, a block live at `σ'` whose bytes are loose at the entry. -/
theorem XHead.rowWhere (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 md) {i : Nat}
    (hi : i < (xLayout C hv dp cp).pos (xLayout C hv dp cp).n) {q : BitVec 64} (hq : rowReg .drow cp i q) :
    InLive σ' q ∧ XJLoose C m q := by
  refine ⟨r.rowLive hi hq, ?_⟩
  have hla : LiveApart σ' md.dmem := r.rs.rt.2.1
  have hposn := (C.Q .xor).tpos_idx0 (C.start .xor) _ (Nat.le_refl _)
  have hi' : i < (C.Q .xor).tpos (C.start .xor) ((C.Q .xor).idx (C.Q .xor).P 0) := hi
  have hcN : i / 16384 < chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) := by
    rw [hposn] at hi'
    unfold chunksOf
    omega
  have hl : (cp (i / 16384), RowKind.drow.size * 16384) ∈ σ'.live := by
    rw [r.call.live, show RowKind.drow.size * 16384 = Tbl.xor.cb from rfl]
    exact r.rsz.chunks _ hcN
  have hw := (hla.2.2 _ hl).2.1
  rcases r.chunkLoose hcN (inBlock_inRange (row_inBlock .drow cp i hw) hw hq) with h1 | h1 | ⟨b, hb, hin⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · exact .inr (.inr ⟨b, List.mem_append_left _ hb, hin⟩)

/-- **Where a job byte is** at the head's end: a frame word, or in a block live at `σ'` whose bytes are loose at the entry. -/
theorem XHead.jWhere (h : AppendCallPre rt S Sw Sd C m) (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 md)
    {q : BitVec 64} (hq : (xLayout C hv dp cp).J .drow q) :
    InRange (slot C.F 64) 88 q ∨ (InLive σ' q ∧ XJLoose C m q) := by
  rcases hq with hq | ⟨i, -, hi, hr⟩
  · exact r.readsWhere h hq
  · exact .inr (r.rowWhere hi hr)

/-- The frame's words are on the call's stack. -/
theorem frame_scr' (h : AppendCallPre rt S Sw Sd C m) {q : BitVec 64} (hq : InRange (slot C.F 64) 88 q) :
    scratchRet m (S + 224) q :=
  h.low_scr (slot_range_low h.frameFit (o := 64) (n := 88) (by omega) hq)

/-- **The places of the `XOR` job's bytes at `drain`'s call** (`JobBytes`), at a view `md` of the call that keeps the head's
memory mapped, RSP `F - 8`: with the runtime's state and the scratches' lines at the head's end, the site's `slot`s on the call's
stack, its `priv` bytes there and off the frame's words. -/
theorem XHead.jobBytes (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    {mL : MachineData} (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL) {md : MachineData}
    (hK : Kept mL.dmem md.dmem) (hrsp : rspOf md = C.F - 8#64) {sl pv : BitVec 64 → Prop}
    (hsl : ∀ q, sl q → scratchRet m (S + 224) q)
    (hpv : ∀ q, pv q → scratchRet m (S + 224) q ∧ ¬ InRange (slot C.F 64) 88 q) :
    JobBytes C .xor Sd m σ' C.lines md sl pv ((xLayout C hv dp cp).J .drow) (XRows (xLayout C hv dp cp)) := by
  have hP := h.toAppendCallPre
  have E := h.entry hT .xor
  have J := r.jobSt hP
  have w : PoolWayNew rt C m σ' C.lines mL.dmem :=
    (((EntrySince.of_resize hP r.start r.loop r.rsz).tls hP r.call r.rt2).head hP r.kept r.same r.rs.rt).way h hT
  have hw := fun {q} (hq : (xLayout C hv dp cp).J .drow q) ↦ r.jWhere hP hq
  refine ⟨fun q hq ↦ ?_, fun q hq hs ↦ ?_, fun q hq hp ↦ ?_, fun q hq ↦ ?_, fun q hq hp ↦ ?_, fun q ⟨i, h0, hi, hr⟩ ↦ ?_⟩
  · -- Mapped at the head, kept to the view.
    refine hK q ?_
    rcases hw hq with hf | ⟨⟨b, hb, hin⟩, -⟩
    · exact (J.lowOk q (slot_range_low hP.frameFit (o := 64) (n := 88) (by omega) hf)).1
    · exact BarFix.mapped (J.la.2.2 b hb).1 hin
  · -- Off `drain`'s stack.
    obtain ⟨h1, h2⟩ := drain_sub hP hrsp hs
    rcases hw hq with hf | ⟨-, hl⟩
    · exact h2 hf
    · exact (xLoose_off h hT hl).2.2.1 h1
  · -- None of the pool's bytes at the entry.
    rcases hw hq with hf | ⟨-, hl⟩
    · exact (E.shared.2.2.2.1 q hp).1 (frame_scr' hP hf)
    · exact (xLoose_off h hT hl).1 hp
  · -- Off the runtime's state and the scratches.
    rcases hw hq with hf | ⟨⟨b, hb, hin⟩, hl⟩
    · exact (stack_since E w.since (frame_scr' hP hf)).2
    · obtain ⟨h1, h2⟩ := r.liveW hb hin
      exact ⟨h1, h2, fun i hi hs ↦ (xLoose_off h hT hl).2.1 ⟨hT, i, hi, hs⟩⟩
  · -- Not the site's own.
    obtain ⟨h1, h2⟩ := hpv q hp
    rcases hw hq with hf | ⟨-, hl⟩
    · exact h2 hf
    · exact (xLoose_off h hT hl).2.2.1 h1
  · -- A row: a job byte, off the vtable's slot, the site's slots and the threads' read-only words.
    have hl := (r.rowWhere hi hr).2
    obtain ⟨-, -, h3, h4, h5⟩ := xLoose_off h hT hl
    exact ⟨.inr ⟨i, h0, hi, hr⟩, h4, fun hs ↦ h3 (hsl q hs), h5⟩

/-- `Opening.jobOk`'s `hR`: the trampoline's reads are job bytes. -/
theorem XHead.jobR (T : Nat) :
    ∀ c q, ClaimOf T (xLayout C hv dp cp).n c → (fun _ ↦ (xLayout C hv dp cp).Reads .drow) c q →
      (xLayout C hv dp cp).J .drow q ∨ CallGot q :=
  fun _ _ _ hq ↦ .inl (.inl hq)

/-- `Opening.jobOk`'s `hW`: a claim's rows are rows below `E`. -/
theorem XHead.jobW (h : AppendCallPre rt S Sw Sd C m) (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 md) (T : Nat) :
    ∀ c q, ClaimOf T (xLayout C hv dp cp).n c →
      appendW .drow cp (xLayout C hv dp cp).pos (xLayout C hv dp cp).len (xLayout C hv dp cp).n c q →
      XRows (xLayout C hv dp cp) q := by
  rintro c q - ⟨t, -, -, -, e, he1, -, hen, hr⟩
  exact ⟨e, Nat.le_trans ((r.ctx h).hc.pos_zero_le t) he1, hen, hr⟩

/-- **`JobOk` for the `XOR` job at an opening** (`Opening.jobOk`), with `R c = L.Reads .drow` and `W c = appendW`: at a view
`md` that keeps the head's memory mapped, RSP `F - 8`, the runtime's state and lines the head's; the site's `slot`s and `priv`
bytes on the call's stack (`SiteOn`), the `priv` bytes off the frame's words (`hpv`). -/
theorem XHead.jobOk {data : BitVec 64} {o : MachineState} {out : Int64} {J₀ I stop : MachineState → Prop}
    {sl pv : BitVec 64 → Prop} {mL : MachineData}
    (O : Opening rt S Sd C .xor data (xLayout C hv dp cp).n m σ' C.lines o md sl pv out J₀ I stop)
    (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL)
    (hK : Kept mL.dmem md.dmem) (hrsp : rspOf md = C.F - 8#64) (hpv : ∀ q, pv q → ¬ InRange (slot C.F 64) 88 q)
    (stk : Nat → BitVec 64) (mem : DataMem) :
    JobOk (dispOf rt Sd C.T C.tbs C.off (appendJob .drow data (Tbl.vt .xor) (xLayout C hv dp cp).n) C.cell σ' C.lines 0 md sl pv
      stop stk mem) ((xLayout C hv dp cp).J .drow) (fun _ ↦ (xLayout C hv dp cp).Reads .drow)
      (appendW .drow cp (xLayout C hv dp cp).pos (xLayout C hv dp cp).len (xLayout C hv dp cp).n) :=
  O.jobOk h hT (r.jobBytes h hT hK hrsp (fun q hq ↦ (O.site.slot q (.inl hq)).1)
    fun q hq ↦ ⟨(O.site.slot q (.inr hq)).1, hpv q hq⟩) (XHead.jobR _) (r.jobW h.toAppendCallPre _) stk mem

/-- **The view keeps the head's memory mapped**: through the window, the wake and the call. -/
theorem xview_kept {n Sw' : Nat} {mL' mW md0 md' : MachineData} (x : XWin C n mL' mW) (w : XWoken C Sw' mW md0)
    (hk : Kept md0.dmem md'.dmem) : Kept mL'.dmem md'.dmem :=
  fun q h ↦ hk q (w.woken.1 q (x.kept q h))

/-- **The job's invariant at the view of `drain`'s call**, from the head's (`XHead.ctx`): the window (`XWin`), the wake (`XWoken`)
and the call write the dispatch lock, the guard's slot, the window, the started workers' parker words, the wake's stack and the
return slot at `F - 8`, none a byte the trampoline reads (a frame word at `F + 64` or more, or a loose byte, which is none of
the pool's memory and off the stack), and keep the head's memory mapped. The parker words that the wake writes are the pool's
memory at the entry (`hpark`). -/
theorem XHead.invView (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    {mL : MachineData} (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL) {n : Nat} {mW md0 md : MachineData}
    (x : XWin C n mL mW) (w : XWoken C Sw mW md0) (hk : Kept md0.dmem md.dmem)
    (hs : SameOutside md0.dmem md.dmem (InRange (C.F - 8#64) 8))
    (hpark : ∀ q, Parkers C.wp C.T mW.dmem q → PoolMem C.p C.wp C.T m.dmem q) :
    AppendInv .drow (xLayout C hv dp cp) md.dmem := by
  have hP := h.toAppendCallPre
  have inv0 := (r.ctx hP).inv
  have hK := xview_kept x w hk
  have hlo := hP.frameLo
  have hhi := hP.frameHi
  have hSw := hP.sw
  have hag : ∀ q, (xLayout C hv dp cp).Reads .drow q → md.dmem.get? q = mL.dmem.get? q := by
    intro q hq
    have hwh := r.readsWhere hP hq
    -- Not the pool's memory at the entry.
    have pool : ¬ PoolMem C.p C.wp C.T m.dmem q := fun hp ↦ by
      have hpb : PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q := Or.inl (Or.inl hp)
      rcases hwh with hf | ⟨-, hl⟩
      · exact ((h.entry hT .xor).shared.2.2.2.1 q hpb).1 (frame_scr' hP hf)
      · exact (xLoose_off h hT hl).1 hpb
    -- Not a stack byte below `F + 64`.
    have stk : ∀ {a : BitVec 64} {k : Nat}, a.toNat + k ≤ C.F.toNat + 64 → C.F.toNat - (S + 8) ≤ a.toNat →
        InRange a k q → False := fun {a k} h1 h2 hin ↦ by
      rcases hwh with hf | ⟨-, hl⟩
      · unfold InRange at hf hin
        unfold slot at hf
        bv_omega
      · refine (xLoose_off h hT hl).2.2.1 (hP.scr ?_ ?_) <;> unfold InRange at hin <;> bv_omega
    have hF8 : ¬ InRange (C.F - 8#64) 8 q := stk (by bv_omega) (by bv_omega)
    have hwk : ¬ (Parkers C.wp C.T mW.dmem q ∨ ProverX64V3Clmul.Runtime.WakeLoop.wakeSt C.F Sw q) := by
      rintro (hp | hw)
      · exact pool (hpark q hp)
      · exact stk (a := C.F - 8#64 - BitVec.ofNat 64 Sw) (k := Sw + 8) (by bv_omega) (by bv_omega) hw
    have hwin : ¬ (InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4 q ∨ InRange (slot C.F 24) 8 q ∨ WinW C.p q) := by
      rintro (hl | hg | hw)
      · exact pool ⟨hT, .inl (BarFix.sub hl (show poolDispatchLock + 4 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide))⟩
      · exact stk (a := slot C.F 24) (k := 8) (by unfold slot; bv_omega) (by unfold slot; bv_omega) hg
      · exact pool ⟨hT, .inl (WinW.pool hw).1⟩
    exact (hs q hF8).trans ((w.woken.2 q hwk).trans (x.same q hwin))
  exact ⟨inv0.env.of_agree inv0.srcFit inv0.offsFit hag, fun i h0 hi j hj ↦ hK _ (inv0.mapped i h0 hi j hj),
    fun t ht j hj ↦ hK _ (inv0.srcMapped t ht j hj), inv0.srcFit, inv0.offsFit, inv0.fits, inv0.apart⟩

end

/-- **`ClaimRunIn.dispatch`'s `hInv`** from the job's invariant at the view, for rows of any kind `k`: a memory that agrees with the view on what a claim reads and writes, and maps the job's bytes, holds it. -/
theorem appendInv_agree {k : RowKind} {L : AppendLayout} {d0 : DataMem} (hinv : AppendInv k L d0) {P : Claim → Prop} :
    ∀ c d, P c → (∀ q, L.Reads k q ∨ appendW k L.chunkPtr L.pos L.len L.n c q → d.get? q = d0.get? q) →
      (∀ q, L.J k q → (d.get? q).isSome) → AppendInv k L d := fun _ _ _ hag hJ ↦
  ⟨hinv.env.of_agree hinv.srcFit hinv.offsFit fun p hp ↦ hag p (.inl hp),
    fun i h0 hi _ hj ↦ hJ _ (.inr ⟨i, h0, hi, NativeRustcX64.Sym.Cfg.inRange_base_add hj⟩),
    fun t ht _ hj ↦ hJ _ (.inl (.inr ⟨t, ht, .inl (NativeRustcX64.Sym.Cfg.inRange_base_add hj)⟩)),
    hinv.srcFit, hinv.offsFit, hinv.fits, hinv.apart⟩

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.xLoose_off
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.sfLoose_off
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.drain_sub
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.XHead.readsWhere
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.XHead.jWhere
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.XHead.jobBytes
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.XHead.jobW
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.XHead.jobOk
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.xview_kept
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.XHead.invView
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.appendInv_agree
