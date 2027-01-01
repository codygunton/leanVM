module

public import ProverX64V3Clmul.Ntt.GatheredRun.SrcOutRun
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure, for a source in place: one block of a task

- `group_run`: from a call of `run_layers` to the end of the block (522): the call, the way back, the copy.
- `first_block_run`: the window's first block, in the stage. `other_block_run`: another block, in the scratch.
- `src_block_run`: a block, from its head (528).
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegAlloc

set_option Elab.async false

@[expose] public section

/-- The claim's stack below the frame. -/
def SrcCx.Low {κ : SrcKind} (X : SrcCx κ) (q : BitVec 64) : Prop :=
  InRange (rspOf X.m0 - BitVec.ofNat 64 X.D.S) (X.D.S - 504) q

/-- **After a block**, at its end (522), from the memory `d`: its rows are in the window, and memory changed only there,
in the group at `buf` and on the stack. -/
def BlockEnd [Host] {e : Bool} (X : SrcCx (.copy e)) (k t bl : Nat) (buf : BitVec 64) (d : DataMem) (s : MachineState) : Prop :=
  ∃ d', EndAt X k 522 t bl d' s ∧ SameOutside d d' fun q => InRange buf (8 * X.y.stageLen) q ∨ X.Low q

end

public section

section
variable [Host] {κ : SrcKind} {X : SrcCx κ} {N0 t : Nat}

/-- The stack below the frame is the claim's, and no byte of the frame from 8 on is in it. -/
theorem SrcIn.low {d : DataMem} (T : SrcOk X N0) (H : SrcIn X d) : (∀ q, X.Low q → scratchRet X.m0 X.D.S q) ∧
    ∀ o, 8 ≤ o → o < 520 → ¬ X.Low (fr X.m0 o) := by
  obtain ⟨h0, h560⟩ := H.stack T
  refine ⟨fun q hq => ?_, fun o h8 ho => fr_low h0 (by omega) h8 ho⟩
  have hlt : (q - (rspOf X.m0 - BitVec.ofNat 64 X.D.S)).toNat < X.D.S - 504 := hq
  show (q - (rspOf X.m0 - BitVec.ofNat 64 X.D.S)).toNat < X.D.S + 8
  omega

/-- The bytes that a call pushes are below the frame. -/
theorem SrcIn.push_low {d : DataMem} (T : SrcOk X N0) (H : SrcIn X d) {q : BitVec 64}
    (hq : InRange (fr X.m0 0 - 48#64) 48 q) : X.Low q := by
  obtain ⟨h0, h560⟩ := H.stack T
  have hlt : (q - (fr X.m0 0 - 48#64)).toNat < 48 := hq
  rw [← BarFix.at_off (fr X.m0 0 - 48#64) q]
  exact dn_low h0 h560 hlt

omit [Host] in
/-- The stage's rows survive a change off the stage. -/
theorem SrcStageAt.move {y : GJob κ} {d0 d d' : DataMem} {s : BitVec 64} {b : Nat} {U : BitVec 64 → Prop}
    (h : SrcStageAt y d0 d s b t) (hs : SameOutside d d' U) (hU : ∀ q, InRange s (8 * y.winGroup) q → ¬ U q) :
    SrcStageAt y d0 d' s b t := fun i hi j hj => by
  refine (hs _ (hU _ ?_)).trans (h i hi j hj)
  have h1 : InRange s (2 ^ y.gp.g * (8 * y.gp.numNtts)) (s + BitVec.ofNat 64 (i * (8 * y.gp.numNtts) + j)) :=
    row_group hi hj
  rwa [show 2 ^ y.gp.g * (8 * y.gp.numNtts) = 8 * y.winGroup from Nat.mul_left_comm _ _ _] at h1

/-- **A row of the source is data memory at the dispatch.** -/
theorem SrcOk.src_map [κ.Win] (T : SrcOk X N0) {b i : Nat} (hx : RowIx X.y b t i) (hb : b = X.y.srcBlk b) :
    Mapped X.D.mem (X.y.srcAt (X.y.wrow b t i)) (8 * X.y.gp.numNtts) := fun j hj => by
  rcases hx.src T.site.gpOk T.win.pos T.site.inv.2.2.2 hb with e | ⟨h, -⟩
  · rw [X.y.srcAt_win e, rowAt_add]
    exact (T.site.bytes _ (.inr (ProverAsm.Runtime.inRange_ofLt (row_byte_lt (hx.at' T.site.gpOk).2.2 hj)))).2.1
  · exact (T.site.bytes _ (.inl (h _ (ProverAsm.Runtime.inRange_ofLt hj)))).2.1

/-- The window is data memory at the dispatch. -/
theorem SrcOk.win_map (T : SrcOk X N0) : Mapped X.D.mem X.y.w X.y.winLen := fun _ hi =>
  (T.site.bytes _ (.inr (ProverAsm.Runtime.inRange_ofLt hi))).2.1

omit [Host] in
/-- The number of the words of a task's rows. -/
theorem srcWords_length (y : GJob κ) (d0 : DataMem) (b t : Nat) :
    (y.srcWords d0 b t).length = 2 ^ y.gp.g * y.gp.numNtts := List.length_ofFn

/-- The frame's word of a stage's address or length. -/
theorem SrcAt.word {u : Nat} {st : MachineState} (A : SrcAt X t u st) (o : Nat) (v : BitVec 64)
    (h : (o, v) ∈ winWords X.y X.m0 (cellOf X.D X.c) X.line) : WordAt st.data.dmem (fr X.m0 o) 8 v.toNat :=
  A.loop.words (o, v) h

end

section
variable [Host] {e : Bool} {X : SrcCx (.copy e)} {N0 k t bl : Nat} {st s1 s2 : MachineState}

/-- **From a call of `run_layers` to the end of the block**: the frame at the call is that of the state `s1` at the
block's layers. The group is at `buf`, with its address at `cs.os`, its words at `cp.on` and its lines at `on`. -/
theorem group_run {i back oa on e0 d64 d32 : Nat} {cs : StreamOut} {cp : PlainOut} {buf srcp : BitVec 64} {xs : List K}
    {src : Option (BitVec 64 × List K)} (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (hL : RunLayersWide N0) (T : SrcOk X N0) (hx : ∀ j < 2 ^ X.y.gp.g, RowIx X.y bl t j) (h1 : X.c.start ≤ t)
    (h2 : t < X.c.stop) (A1 : SrcAt X t (bl + 1) s1) (L1 : AtLayersW k i X.y X.m0 (cellOf X.D X.c) X.line X.len t bl s1)
    (C : AtLayersCall k back X.y X.m0 buf srcp (2 ^ X.y.gp.g * X.y.gp.numNtts) bl s1 s2)
    (hbuf : ∀ q, InRange buf (8 * X.y.stageLen) q → InWords (X.γ.tok X.c.worker) q)
    (hbufNw : buf.toNat + 8 * X.y.stageLen ≤ 2 ^ 64) (hxl : xs.length = 2 ^ X.y.gp.g * X.y.gp.numNtts)
    (hxs : KsAt s2.data.dmem buf xs) (hsrc : SrcArg X s2.data buf srcp xs.length src)
    (hin : ∀ i < 2 ^ X.y.gp.g, ∀ l, (src.map fun s => lanesOf X.y.gp.numNtts s.2).getD
      (lanesOf X.y.gp.numNtts xs) i l = if l < X.y.gp.numNtts then
        ProverAsm.Contract.Commit.TransformJobs.winBuf X.D.mem X.y.srcW X.y.gp.numNtts X.y.gp.firstRow
          (X.y.gp.firstRow + X.y.wrow X.y.gp.firstBlock t i) l else 0)
    (hw : BackWalk back oa on e0 d64 d32) (hdv : ProverX64V3Clmul.Ntt.RunClosure0.code[d64]? = some (divDir .W64 .rcx) ∧
      ProverX64V3Clmul.Ntt.RunClosure0.code[d32]? = some (divDir .W32 .rcx)) (Cs : StreamOutCode cs ∧ cs.Win)
    (Cp : PlainOutCode cp ∧ cp.Win) (he : cp.start = e0) (hq : ∀ i ∈ [d64, d32], i + 1 ∈ [cs.q64, cs.q32])
    (hof : ∀ o ∈ [oa, on, cs.os, cp.on, cp.os], 8 ≤ o ∧ o + 8 ≤ 520)
    (woa : X.y.stream = true → WordAt s1.data.dmem (fr X.m0 oa) 8 0)
    (won : WordAt s1.data.dmem (fr X.m0 on) 8 (X.y.stageLen / 8))
    (wcs : WordAt s1.data.dmem (fr X.m0 cs.os) 8 buf.toNat) (wcn : WordAt s1.data.dmem (fr X.m0 cp.on) 8 X.y.stageLen)
    (wcp : WordAt s1.data.dmem (fr X.m0 cp.os) 8 buf.toNat) :
    X.Run (fun s => X.D.stop s ∨ BlockEnd X k t bl buf s1.data.dmem s) s2 := by
  have hR0 : 0 < 2 ^ X.y.gp.g := Nat.two_pow_pos _
  have hsl := (A1.mem.groups T).2.2.2.2.2.1
  have hstage : X.y.stageLen = 2 ^ X.y.gp.g * X.y.gp.numNtts := rfl
  obtain ⟨low, lowF⟩ := A1.mem.low T
  -- a part that changes the group and the stack below the frame keeps the claim's frame
  have keep : ∀ {a b : MachineState}, SrcAt X t (bl + 1) a →
      SameOutside a.data.dmem b.data.dmem (fun q => InRange buf (8 * X.y.stageLen) q ∨ X.Low q) →
      ∀ o, 8 ≤ o → o < 520 → b.data.dmem.get? (fr X.m0 o) = a.data.dmem.get? (fr X.m0 o) :=
    fun {a b} A hs o h8 ho => hs _ fun h => h.elim (fun h => A.mem.off T (.inr (hbuf _ h)) (by
      obtain ⟨h0, h560⟩ := A.mem.stack T
      exact fr_stk h0 (by omega) ho)) (lowF o h8 ho)
  have hU : ∀ q, (InRange buf (8 * X.y.stageLen) q ∨ X.Low q) → InWords (X.γ.tok X.c.worker) q ∨
      scratchRet X.m0 X.D.S q := fun q hq => hq.imp (hbuf q) (low q)
  have h8L : ∀ {o : Nat}, LoopOff o → 8 ≤ o := fun {o} h => by
    unfold LoopOff at h
    omega
  -- at the call
  have hs2 : SameOutside s1.data.dmem s2.data.dmem fun q => InRange buf (8 * X.y.stageLen) q ∨ X.Low q :=
    C.same.mono fun q hq => .inr (A1.mem.push_low T hq)
  have H2 : SrcIn X s2.data.dmem := A1.mem.move T C.kept (hs2.mono fun q hq => .inr (hU q hq))
  refine (srcLayers_run hL T H2 (hx 0 hR0) C.toAtCallW hxl hxs (fun q hq => hbuf q (by rwa [hxl, ← hstage] at hq)) hsrc
    (by rw [← hstage]; exact hsl) hin).bindR fun s3 h3 => ?_
  rcases h3 with h3 | B
  · exact .done _ (.inl h3)
  have hs3 : SameOutside s2.data.dmem s3.data.dmem fun q => InRange buf (8 * X.y.stageLen) q ∨ X.Low q := B.same
  have hs13 : SameOutside s1.data.dmem s3.data.dmem fun q => InRange buf (8 * X.y.stageLen) q ∨ X.Low q := fun q hq =>
    (hs3 q hq).trans (hs2 q hq)
  have hk13 : Kept s1.data.dmem s3.data.dmem := fun q hq => B.kept q (C.kept q hq)
  have frm : ∀ o, 8 ≤ o → o < 520 → s3.data.dmem.get? (fr X.m0 o) = s1.data.dmem.get? (fr X.m0 o) :=
    keep A1 hs13
  have slot3 : ∀ {o v : Nat}, 8 ≤ o ∧ o + 8 ≤ 520 → WordAt s1.data.dmem (fr X.m0 o) 8 v →
      WordAt s3.data.dmem (fr X.m0 o) 8 v := fun ho h => h.of_agree fun j hj => by
    rw [fr_add]
    exact frm _ (by omega) (by omega)
  have H3 : SrcIn X s3.data.dmem := A1.mem.move T hk13 (hs13.mono fun q hq => .inr (hU q hq))
  obtain ⟨h0, h560⟩ := H3.stack T
  have p1 := hof oa (by simp)
  have p2 := hof on (by simp)
  have p3 := hof cs.os (by simp)
  have p4 := hof cp.on (by simp)
  have p5 := hof cp.os (by simp)
  -- the lines of a window with the stream byte
  have hlines : X.y.stream = true → ∃ L, X.y.gp.numNtts = 8 * L ∧ 0 < L ∧ X.y.stageLen / 8 = L * 2 ^ X.y.gp.g :=
    fun hy => by
      refine ⟨X.y.gp.numNtts / 8, ?_, ?_, ?_⟩
      · have := T.win.eight hy
        omega
      · have := T.win.eight hy
        have := T.win.pos
        omega
      · have h8 : X.y.gp.numNtts = 8 * (X.y.gp.numNtts / 8) := by
          have := T.win.eight hy
          omega
        have e : X.y.stageLen = 8 * (X.y.gp.numNtts / 8 * 2 ^ X.y.gp.g) := by
          rw [hstage, Nat.mul_comm (2 ^ X.y.gp.g), ← Nat.mul_assoc 8, ← h8]
        rw [e, Nat.mul_div_cancel_left _ (by decide)]
  -- the way back to the copy
  have hal : X.y.stream = true → WordAt s3.data.dmem (fr X.m0 oa) 8 0 ∧ WordAt s3.data.dmem (fr X.m0 on) 8
      (X.y.gp.numNtts / 8 * 2 ^ X.y.gp.g) ∧ X.y.gp.numNtts = 8 * (X.y.gp.numNtts / 8) ∧ 0 < X.y.gp.numNtts / 8 ∧
      0 < 2 ^ X.y.gp.g ∧ X.y.gp.numNtts / 8 * 2 ^ X.y.gp.g < 2 ^ 61 := fun hy => by
    obtain ⟨L, e1, e2, e3⟩ := hlines hy
    have eL : X.y.gp.numNtts / 8 = L := by omega
    rw [eL, ← e3]
    exact ⟨slot3 p1 (woa hy), slot3 p2 won, e1, e2, hR0, by omega⟩
  refine (toRun (layers_back (n := X.y.gp.numNtts) (L := X.y.gp.numNtts / 8) (R := 2 ^ X.y.gp.g) (I := X.y.gp.step) hk
    hw hdv h0 h560 (fun q hq => H3.stk_map hq) (H3.reads T) (fun q hq => (SrcCx.stk_acc hq).1)
    (fun q hq => (SrcCx.stk_acc hq).2) ((frm 23 (by decide) (by decide)).trans A1.loop.strm)
    (slot3 ⟨by decide, by decide⟩ (A1.loop.words (32, X.y.pass) (by simp [winWords, keptWords])))
    H3.widths.1 hal B.pc B.rsp ((B.regs .rbx rfl).trans C.rbx) ((B.regs .r15 rfl).trans C.r15) B.df)).bindR
    fun s4 ⟨F, f1, f2⟩ => ?_
  -- the block's rows, in the group
  have hk34 : Kept s3.data.dmem s4.data.dmem := fun q hq => by
    rw [F.mem q]
    exact hq
  have hs14 : SameOutside s1.data.dmem s4.data.dmem fun q => InRange buf (8 * X.y.stageLen) q ∨ X.Low q := fun q hq =>
    (F.mem q).trans (hs13 q hq)
  have hk14 : Kept s1.data.dmem s4.data.dmem := fun q hq => hk34 q (hk13 q hq)
  have slot : ∀ {o v : Nat}, 8 ≤ o ∧ o + 8 ≤ 520 → WordAt s1.data.dmem (fr X.m0 o) 8 v →
      WordAt s4.data.dmem (fr X.m0 o) 8 v := fun ho h => (slot3 ho h).of_agree fun j _ => F.mem _
  have O : OutAt X t bl buf s4 :=
    ⟨A1.move T hU hk14 hs14 (fun o ho hl => (F.mem _).trans (frm o (h8L hl) ho)) F.rsp F.df, hx, h1, h2,
      slot ⟨by decide, by decide⟩ L1.first, slot ⟨by decide, by decide⟩ L1.idx, slot ⟨by decide, by decide⟩ L1.cur,
      slot ⟨by decide, by decide⟩ L1.width, slot ⟨by decide, by decide⟩ L1.row, hbuf, hbufNw, fun i hi j hj =>
        (F.mem _).trans (B.rows i hi j hj)⟩
  have G : OutRegs X t bl s4 := ⟨F.rbx, F.r12.trans ((B.regs .r12 rfl).trans (C.r12.trans L1.r12)),
    F.r13.trans ((B.regs .r13 rfl).trans (C.r13.trans L1.r13)),
    F.r14.trans ((B.regs .r14 rfl).trans (C.r14.trans L1.r14)), slot ⟨by decide, by decide⟩ L1.base⟩
  have fin : ∀ s, EndAt X k 522 t bl s4.data.dmem s → X.D.stop s ∨ BlockEnd X k t bl buf s1.data.dmem s := fun s e =>
    .inr ⟨_, e, hs14⟩
  cases hy : X.y.stream with
  | false => exact Eventually.monoR (plain_run hk Cp T O G hy (slot p4 wcn) (slot p5 wcp) (by rw [he]; exact f1 hy)) fin
  | true =>
    obtain ⟨⟨i0, hi0, hpc⟩, r1, r2, r3⟩ := f2 hy
    exact Eventually.monoR (streamed_run hk Cs T O G hy (hal hy).2.2.1 (slot p3 wcs) (hq i0 hi0) hpc r1 r2 r3) fin

/-- **A block of a task**, from its head (528): its rows go to the window. The stage survives for the next block. -/
theorem src_block_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (hL : RunLayersWide N0)
    (T : SrcOk X N0) (h1 : X.c.start ≤ t) (h2 : t < X.c.stop) (hlo : X.y.gp.firstBlock ≤ bl) (hhi : bl < X.top)
    (A : SrcAt X t (bl + 1) st) (W : AtHeadW k X.y X.m0 (cellOf X.D X.c) X.line X.len t (bl + 1) st)
    (hS : SrcStageAt X.y X.D.mem st.data.dmem X.line.1 X.y.gp.firstBlock t) :
    X.Run (fun s => X.D.stop s ∨ ∃ d, EndAt X k 522 t bl d s ∧ (X.y.gp.firstBlock < bl →
      SrcStageAt X.y X.D.mem s.data.dmem X.line.1 X.y.gp.firstBlock t)) st := by
  have hok := T.site.gpOk
  have hn0 := T.win.pos
  obtain ⟨h0, h560⟩ := A.mem.stack T
  have hN : 512 ≤ X.D.S := by omega
  have ht : t < X.y.gp.step := by
    have := T.co.2.1
    rw [T.tasks] at this
    omega
  have hx : ∀ j < 2 ^ X.y.gp.g, RowIx X.y bl t j := fun j hj => ⟨hlo, hhi, ht, hj⟩
  have hbl : bl < 2 ^ 64 := by
    have := ProverX64V3Clmul.Trace.lt_of_wordAt (A.mem.pword 9 120 _ rfl)
    exact Nat.lt_trans hhi this
  have hap : ∀ q, InRange (cellOf X.D X.c) scratchCellBytes q → ¬ InRange (fr X.m0 0) 520 q := fun q hq h =>
    A.mem.cell T hq (.inr (.inr (frame_in h0 hN h)))
  have rd : ∀ q, scratchRet X.m0 X.D.S q → X.Rd q := fun q hq => (SrcCx.stk_acc hq).1
  have wr : ∀ q, scratchRet X.m0 X.D.S q → X.Wr q := fun q hq => (SrcCx.stk_acc hq).2
  -- the head
  refine (toRun (win_block_head (bl := bl) hk h0 hN (fun q hq => A.mem.stk_map hq) hap A.mem.inv (A.mem.reads T) rd wr
    hbl ((hx 0 (Nat.two_pow_pos _)).at' hok).1 W)).bindR fun s1 ⟨hF, L1⟩ => ?_
  have A1 : SrcAt X t (bl + 1) s1 := A.frame T hF L1.task
  obtain ⟨g1, g2, g3, g4, g5, g6, -⟩ := A1.mem.groups T
  obtain ⟨low, lowF⟩ := A1.mem.low T
  have hS1 : SrcStageAt X.y X.D.mem s1.data.dmem X.line.1 X.y.gp.firstBlock t := hS.move hF.same fun q hq h =>
    A.mem.off T (.inr (g1 q hq)) (frame_in h0 hN h)
  have hst1 : ∀ q, scratchRet X.m0 X.D.S q → (s1.data.dmem.get? q).isSome := fun q hq => A1.mem.stk_map hq
  have hstage : X.y.stageLen = 2 ^ X.y.gp.g * X.y.gp.numNtts := rfl
  -- the stage's rows at a call
  have ws : ∀ {s2 : MachineState}, SameOutside s1.data.dmem s2.data.dmem (InRange (fr X.m0 0 - 48#64) 48) →
      SrcStageAt X.y X.D.mem s2.data.dmem X.line.1 X.y.gp.firstBlock t ∧
        KsAt s2.data.dmem X.line.1 (X.y.srcWords X.D.mem X.y.gp.firstBlock t) := by
    intro s2 hs
    have h := hS1.move hs fun q hq h => A1.mem.off T (.inr (g1 q hq)) (low q (A1.mem.push_low T h))
    exact ⟨h, h.words (fun i hi => T.src_map ⟨Nat.le_refl _, Nat.lt_of_le_of_lt hlo hhi, ht, hi⟩ rfl) (by rw [← hstage]; exact g2)⟩
  have off64 : ∀ {a : Nat}, a < 2 ^ 64 → (BitVec.ofNat 64 a).toNat = a := fun h => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  -- the end
  have fin : ∀ {buf : BitVec 64}, (X.y.gp.firstBlock < bl → ∀ q, InRange X.line.1 (8 * X.y.stageLen) q →
      ¬ InRange buf (8 * X.y.stageLen) q) → ∀ s, (X.D.stop s ∨ BlockEnd X k t bl buf s1.data.dmem s) →
      X.D.stop s ∨ ∃ d, EndAt X k 522 t bl d s ∧ (X.y.gp.firstBlock < bl →
        SrcStageAt X.y X.D.mem s.data.dmem X.line.1 X.y.gp.firstBlock t) :=
    fun {buf} hb s h => h.imp_right fun ⟨d', e, hs⟩ =>
    ⟨d', e, fun hlt => (hS1.move hs fun q hq h => h.elim (hb hlt q hq) fun h =>
      A1.mem.off T (.inr (g1 q hq)) (low q h)).move e.same fun q hq h =>
        h.elim (fun h => A1.mem.rows_lines T h (g1 q hq)) (A1.mem.off T (.inr (g1 q hq)))⟩
  by_cases hb : bl = X.y.gp.firstBlock
  · -- the window's first block, in the stage
    rw [ite_eq_left hb] at L1
    refine (toRun (first_layers hk h0 h560 hst1 A1.mem.inv (A1.mem.reads T) rd wr hbl L1)).bindR fun s2 C => ?_
    obtain ⟨hS2, hK⟩ := ws C.same
    refine Eventually.monoR (group_run (xs := X.y.srcWords X.D.mem X.y.gp.firstBlock t) (src := none) hk hL T hx
      h1 h2 A1 L1 C g1 g2
      (srcWords_length _ _ _ _) hK rfl (fun i hi l => srcWords_lanes hi) back_first ⟨code_divO.1, code_divO.2.1⟩
      ⟨code_outS, win_out.1⟩ ⟨code_plainS, win_out.2.2.1⟩ rfl (by decide) (by decide)
      A1.loop.stageAl ?_ (A1.word 56 X.line.1 (by simp [winWords])) ?_
      (A1.word 56 X.line.1 (by simp [winWords]))) (fin fun hlt => absurd hlt (by omega))
    · have h := A1.word 248 (BitVec.ofNat 64 (X.y.stageLen / 8)) (by simp [winWords])
      rwa [off64 (by omega)] at h
    · have h := A1.word 80 (BitVec.ofNat 64 X.y.stageLen) (by simp [winWords])
      rwa [off64 (by omega)] at h
  · -- another block, in the scratch
    rw [ite_eq_right hb] at L1
    have hrest : X.y.scrLen = X.y.stageLen := by
      have : 1 < X.y.gp.held / X.y.gp.B := by
        have h := hhi
        unfold SrcCx.top GJob.nBlocks at h
        omega
      exact ite_eq_left (decide_eq_true this)
    rw [hrest] at g3 g4 g5
    have g4 := g4 (Nat.mul_pos (Nat.two_pow_pos _) hn0)
    refine (toRun (other_layers hk h0 h560 hst1 A1.mem.inv (A1.mem.reads T) rd wr hbl L1)).bindR fun s2 ⟨C, h8⟩ => ?_
    obtain ⟨hS2, hK⟩ := ws C.same
    rw [hrest] at C
    -- the scratch's words, whatever they are
    let xs : List K := List.ofFn (n := 2 ^ X.y.gp.g * X.y.gp.numNtts) fun i =>
      K.ofLane (UInt64.ofNat (wordOf s2.data.dmem (off X.scr (8 * (i.val / X.y.gp.numNtts * X.y.gp.numNtts +
        i.val % X.y.gp.numNtts))) 8))
    have hxl : xs.length = 2 ^ X.y.gp.g * X.y.gp.numNtts := List.length_ofFn
    have hxs : KsAt s2.data.dmem X.scr xs := by
      refine ProverAsm.Commit.X64.Keep.ksAt_ofFn (f := fun r l => K.ofLane (UInt64.ofNat (wordOf s2.data.dmem
        (off X.scr (8 * (r * X.y.gp.numNtts + l))) 8))) (by rw [← hstage]; exact g4) fun r hr l hl m hm => ?_
      have hm8 : m < 8 := by rwa [ProverAsm.Commit.X64.Keep.length_toBytes] at hm
      rw [← getD_at _ 0 hm]
      refine lane_byte (fun j hj => C.kept _ (A1.mem.foot _ (SrcCx.own_wr (.inr (.inl (g3 _ ?_))))).1) hm8
      have hw : r * X.y.gp.numNtts + l < 2 ^ X.y.gp.g * X.y.gp.numNtts := by
        have h := Nat.mul_le_mul_right X.y.gp.numNtts (show r + 1 ≤ 2 ^ X.y.gp.g from hr)
        rw [Nat.succ_mul] at h
        omega
      show InRange X.scr (8 * X.y.stageLen) (X.scr + BitVec.ofNat 64 (8 * (r * X.y.gp.numNtts + l)) + BitVec.ofNat 64 j)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, hstage]
      exact ProverAsm.Runtime.inRange_ofLt (by omega)
    have hzl := srcWords_length X.y X.D.mem X.y.gp.firstBlock t
    have hsa : SrcArg X s2.data X.scr X.line.1 xs.length
        (some (X.line.1, X.y.srcWords X.D.mem X.y.gp.firstBlock t)) := by
      refine ⟨rfl, A1.mem.nonnull, ?_, by rw [hzl, hxl], hK, fun q hq => g1 q ?_, fun q hq => ?_⟩
      · rw [hzl]
        exact h8
      · rwa [hzl] at hq
      · rw [hxl]
        rw [hzl] at hq
        exact g5 q hq
    refine Eventually.monoR (group_run (buf := X.scr) (xs := xs) hk hL T hx h1 h2 A1 L1 C g3 g4 hxl hxs hsa
      (fun i hi l => srcWords_lanes hi) back_other ⟨code_divO.2.2.1, code_divO.2.2.2⟩
      ⟨code_outT, win_out.2.1⟩ ⟨code_plainT, win_out.2.2.2⟩ rfl
      (by decide) (by decide) A1.loop.scrAl ?_ (A1.word 72 X.scr (by simp [winWords, SrcCx.scr])) ?_
      (A1.word 72 X.scr (by simp [winWords, SrcCx.scr]))) (fin fun _ => g5)
    · have h := A1.word 184 (BitVec.ofNat 64 (X.y.scrLen / 8)) (by simp [winWords])
      rwa [hrest, off64 (by omega)] at h
    · have h := A1.word 104 (BitVec.ofNat 64 X.y.scrLen) (by simp [winWords])
      rwa [hrest, off64 (by omega)] at h

end

end

#guard_axioms group_run
#guard_axioms src_block_run

end ProverX64V3Clmul.Ntt.GatheredRun
