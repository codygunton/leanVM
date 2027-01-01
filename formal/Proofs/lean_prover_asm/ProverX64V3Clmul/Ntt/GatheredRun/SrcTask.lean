module

public import ProverX64V3Clmul.Ntt.GatheredRun.SrcCall
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure, for a source in place: a task's rows gathered into the stage

- `SrcAt t u`: in the task `t`, its blocks from `u` on done. `SrcAt.move` and `SrcAt.frame` keep it over changes of the
  claim's lines and stack.
- `gather_task`: from the head of a task (166) to its stage filled (511): the jump through the table, the division of
  the stage's words, and the loop with `memcpy`.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegAlloc
open ProverAsm.Contract.Commit.TransformJobs (gpassWords)

set_option Elab.async false

@[expose] public section

/-- **In the task `t`**, its blocks from `u` on done: the frame's registers and words, the claim's frame, the claim's
bytes of the window. -/
structure SrcAt [Host] {κ : SrcKind} (X : SrcCx κ) (t u : Nat) (st : MachineState) : Prop where
  rsp : rspOf st.data = fr X.m0 8
  df : st.data.df = false
  loop : WLoop X.y X.m0 (cellOf X.D X.c) X.line t st.data.dmem
  mem : SrcIn X st.data.dmem
  win : WinAt X.y X.c X.D.mem st.data.dmem (Past X.y t u)

/-- The number after the window's last block. -/
def SrcCx.top {κ : SrcKind} (X : SrcCx κ) : Nat := X.y.gp.firstBlock + X.y.nBlocks

/-- The offsets of the frame's bytes that `WLoop` states. -/
def LoopOff (o : Nat) : Prop :=
  o = 23 ∨ (32 ≤ o ∧ o < 40) ∨ (56 ≤ o ∧ o < 88) ∨ (104 ≤ o ∧ o < 112) ∨ (152 ≤ o ∧ o < 160) ∨
    (168 ≤ o ∧ o < 264) ∨ 464 ≤ o

end

public section

variable [Host] {κ : SrcKind} {X : SrcCx κ} {N0 k t u : Nat} {st s : MachineState}

/-- The claim's registers and frame, as the parts of the loop take them. -/
theorem SrcAt.task (A : SrcAt X t u st) : InTaskW X.y X.m0 (cellOf X.D X.c) X.line X.len t st :=
  ⟨A.rsp, A.df, A.loop, A.mem.scr⟩

/-- **`SrcAt` survives a change** of the claim's lines and stack that keeps the loop's frame. -/
theorem SrcAt.move (T : SrcOk X N0) (A : SrcAt X t u st) {U : BitVec 64 → Prop}
    (hU : ∀ q, U q → InWords (X.γ.tok X.c.worker) q ∨ scratchRet X.m0 X.D.S q) (hk : Kept st.data.dmem s.data.dmem)
    (hs : SameOutside st.data.dmem s.data.dmem U)
    (hf : ∀ o, o < 520 → LoopOff o → s.data.dmem.get? (fr X.m0 o) = st.data.dmem.get? (fr X.m0 o))
    (hsp : rspOf s.data = fr X.m0 8) (hdf : s.data.df = false) : SrcAt X t u s :=
  ⟨hsp, hdf, A.loop.move hf, A.mem.move T hk (hs.mono fun q hq => .inr (hU q hq)),
    A.win.move fun q hq => hs q fun h => (hU q h).elim (A.mem.rows_lines T hq) (A.mem.off T (.inl hq))⟩

/-- **`SrcAt` survives a part that writes only the frame**, whose end has the loop's frame. -/
theorem SrcAt.frame (T : SrcOk X N0) (A : SrcAt X t u st) (hF : FrameOnly X.m0 st.data.dmem s.data.dmem)
    (hT : InTaskW X.y X.m0 (cellOf X.D X.c) X.line X.len t s) : SrcAt X t u s := by
  obtain ⟨h0, hN⟩ := A.mem.stack T
  have hS : ∀ q, InRange (fr X.m0 0) 520 q → scratchRet X.m0 X.D.S q := fun q hq => frame_in h0 (by omega) hq
  exact ⟨hT.rsp, hT.df, hT.loop, A.mem.move T hF.kept (hF.same.mono fun q hq => .inr (.inr (hS q hq))),
    A.win.move fun q hq => hF.same q fun h => A.mem.off T (.inl hq) (hS q h)⟩

/-! ## The premises of the parts -/

/-- A word of the pass. -/
theorem SrcIn.pword {d : DataMem} (H : SrcIn X d) (i o v : Nat)
    (hi : (gpassWords X.y.gp X.y.src X.y.stream)[i]? = some (o, v)) :
    WordAt d (X.y.pass + BitVec.ofNat 64 o) 8 v := by
  obtain ⟨⟨-, -, -, -, -, hw, -⟩, -⟩ := H.inv
  exact ProverAsm.Bus.X64.wordAt_of_usizeAt (hw (o, v) (List.mem_of_getElem? hi))

/-- **The pass's words of the copies**: a row's words, a piece's words and the words between two pieces. -/
theorem SrcIn.widths [h : κ.Win] {d : DataMem} (H : SrcIn X d) :
    WordAt d (X.y.pass + BitVec.ofNat 64 144) 8 X.y.gp.numNtts ∧
      WordAt d (X.y.pass + BitVec.ofNat 64 176) 8 (if X.y.stream = true then 8 else X.y.gp.numNtts) ∧
      WordAt d (X.y.pass + BitVec.ofNat 64 184) 8 (if X.y.stream = true then 8 else X.y.gp.numNtts) := by
  cases κ with
  | lanes => exact absurd rfl h.ne
  | inPlace => exact ⟨H.pword 12 144 _ rfl, H.pword 16 176 _ rfl, H.pword 17 184 _ rfl⟩
  | replicas => exact ⟨H.pword 12 144 _ rfl, H.pword 16 176 _ rfl, H.pword 17 184 _ rfl⟩

/-- **The regions of the way to the gathering.** -/
theorem SrcIn.stageEnv [κ.Win] {d : DataMem} (T : SrcOk X N0) (H : SrcIn X d) :
    StageEnv d (fr X.m0 0) X.y.pass X.y.win X.y.basep X.Rd X.Wr := by
  obtain ⟨h0, h560⟩ := H.stack T
  have hN : 512 ≤ X.D.S := by omega
  have E := H.reads T
  have hgR : ∀ q, InRange (gotAddr "memcpy") 8 q → X.y.R q := fun q hq => .inr ⟨"memcpy", by decide, hq⟩
  have hF : ∀ i < 520, scratchRet X.m0 X.D.S (fr X.m0 0 + BitVec.ofNat 64 i) := fun i hi =>
    frame_in h0 hN (ProverAsm.Runtime.inRange_ofLt hi)
  exact ⟨⟨fun i hi => H.stk_map (hF i hi), frame_nw h0 hN⟩,
    ⟨E.pass.1, E.pass.2, frame_apart h0 hN (by decide) fun q hq => (E.off q (.inl hq)).1⟩,
    ⟨E.recd.1, E.recd.2, frame_apart h0 hN (by decide) fun q hq => (E.off q (.inr (.inl hq))).1⟩,
    ⟨E.base.1, E.base.2, frame_apart h0 hN (by decide) fun q hq => (E.off q (.inr (.inr (.inl hq)))).1⟩,
    ⟨H.got.1, H.got.2, frame_apart h0 hN (by decide) fun q hq h =>
      (H.shared T (hgR q hq)).2.2 (.inr (.inr h))⟩,
    fun i hi => SrcCx.stk_acc (hF i hi), fun i hi => (E.off _ (.inl (ProverAsm.Runtime.inRange_ofLt hi))).2,
    fun i hi => (E.off _ (.inr (.inl (ProverAsm.Runtime.inRange_ofLt hi)))).2,
    fun i hi => (E.off _ (.inr (.inr (.inl (ProverAsm.Runtime.inRange_ofLt hi))))).2,
    fun i hi => (H.shared T (hgR _ (ProverAsm.Runtime.inRange_ofLt hi))).2.1⟩

/-- **`memcpy`'s stack below the frame**, on the claim's stack. -/
theorem SrcIn.callee {d : DataMem} (T : SrcOk X N0) (H : SrcIn X d) : X.D.rt.budget ≤ (fr X.m0 0).toNat ∧
    (fr X.m0 0).toNat + 520 ≤ 2 ^ 64 ∧
    (∀ q, InRange (fr X.m0 0 - BitVec.ofNat 64 X.D.rt.budget) (X.D.rt.budget + 520) q → scratchRet X.m0 X.D.S q) ∧
    Mapped d (fr X.m0 0 - BitVec.ofNat 64 X.D.rt.budget) (X.D.rt.budget + 520) := by
  obtain ⟨h0, h560⟩ := H.stack T
  have hroom := T.room
  have h01 := h0.1
  have h02 := h0.2.1
  have ez := fr0_toNat h0 (by omega)
  have hb : X.D.rt.budget ≤ (fr X.m0 0).toNat := by omega
  have hin : ∀ q, InRange (fr X.m0 0 - BitVec.ofNat 64 X.D.rt.budget) (X.D.rt.budget + 520) q →
      scratchRet X.m0 X.D.S q := fun q hq =>
    callee_in h0 ez (show X.D.rt.budget + 512 ≤ X.D.S by omega) (below_toNat hb)
      (show X.D.rt.budget + 520 ≤ X.D.rt.budget + 512 + 8 by omega) hq
  exact ⟨hb, by omega, hin, fun i hi => H.stk_map (hin _ (ProverAsm.Runtime.inRange_ofLt hi))⟩

/-- The window does not wrap around. -/
theorem SrcIn.win_nw {d : DataMem} (H : SrcIn X d) : X.y.w.toNat + X.y.winLen ≤ 2 ^ 64 :=
  H.inv.1.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- **A task's row in the window** does not wrap around, is data memory, and is the claim's. -/
theorem SrcIn.row [κ.Win] {d : DataMem} {bl i : Nat} (T : SrcOk X N0) (H : SrcIn X d) (hx : RowIx X.y bl t i)
    (h1 : X.c.start ≤ t) (h2 : t < X.c.stop) : NoWrap (X.y.rowAt (X.y.wrow bl t i)) (8 * X.y.gp.numNtts) ∧
      Mapped d (X.y.rowAt (X.y.wrow bl t i)) (8 * X.y.gp.numNtts) ∧
      ∀ q, InRange (X.y.rowAt (X.y.wrow bl t i)) (8 * X.y.gp.numNtts) q → X.y.W X.c q := by
  have hok := T.site.gpOk
  have hn0 := T.win.pos
  have hW : ∀ q, InRange (X.y.rowAt (X.y.wrow bl t i)) (8 * X.y.gp.numNtts) q → X.y.W X.c q := fun q hq =>
    hx.claim hok h1 h2 hq
  refine ⟨?_, fun j hj => (H.foot _ (.inl (hW _ (ProverAsm.Runtime.inRange_ofLt hj)))).1, hW⟩
  have h := row_byte_lt (y := X.y) (j := 8 * X.y.gp.numNtts - 1) (hx.at' hok).2.2 (by omega)
  have hw := H.win_nw
  unfold NoWrap GJob.rowAt
  rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
  omega

omit [Host] in
/-- The words of a group, by rows of bytes. -/
theorem group_bytes (X : SrcCx κ) : 2 ^ X.y.gp.g * (8 * X.y.gp.numNtts) = 8 * X.y.winGroup := by
  show 2 ^ X.y.gp.g * (8 * X.y.gp.numNtts) = 8 * (2 ^ X.y.gp.g * X.y.gp.numNtts)
  exact Nat.mul_left_comm _ _ _

omit [Host] in
/-- Where the code reads row `i` of the task `t` in the block `b`. -/
theorem srcRow_eq (y : GJob κ) (b t i : Nat) :
    y.w + BitVec.ofNat 64 (y.gp.numNtts * (t + b * y.gp.B - y.gp.firstRow) * 8) +
      BitVec.ofNat 64 (i * (y.gp.step * y.gp.numNtts * 8)) = y.rowAt (y.wrow b t i) := by
  unfold GJob.rowAt GJob.wrow
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_comm b]
  refine congrArg (fun n => y.w + BitVec.ofNat 64 n) ?_
  generalize t + y.gp.B * b - y.gp.firstRow = p
  simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

/-- **Where a gathering works**: from the rows of the block `b`, into the group at `buf`. -/
theorem SrcIn.gatherEnv [κ.Win] {d : DataMem} {b : Nat} {buf : BitVec 64} (T : SrcOk X N0) (H : SrcIn X d)
    (h1 : X.c.start ≤ t) (h2 : t < X.c.stop) (hb : X.y.gp.firstBlock ≤ b) (hb' : b < X.top)
    (g1 : ∀ q, InRange buf (8 * X.y.winGroup) q → InWords (X.γ.tok X.c.worker) q)
    (g2 : buf.toNat + 8 * X.y.winGroup ≤ 2 ^ 64) : GatherEnv d
      (X.y.w + BitVec.ofNat 64 (X.y.gp.numNtts * (t + b * X.y.gp.B - X.y.gp.firstRow) * 8)) buf
      (fr X.m0 0) (2 ^ X.y.gp.g) X.y.gp.numNtts (X.y.gp.step * X.y.gp.numNtts * 8) X.D.rt.budget
      (scratchRet X.m0 X.D.S) X.Rd X.Wr := by
  obtain ⟨c1, c2, c3, c4⟩ := H.callee T
  have ht : t < X.y.gp.step := by
    have := T.co.2.1
    rw [T.tasks] at this
    omega
  have hx : ∀ i < 2 ^ X.y.gp.g, RowIx X.y b t i := fun i hi => ⟨hb, hb', ht, hi⟩
  have hg : ∀ q, InRange buf (2 ^ X.y.gp.g * (8 * X.y.gp.numNtts)) q → InWords (X.γ.tok X.c.worker) q :=
    fun q hq => g1 q (by rwa [group_bytes X] at hq)
  refine ⟨T.win.pos, by rw [group_bytes X]; exact g2, fun i hi =>
    (H.foot _ (SrcCx.own_wr (.inr (.inl (hg _ (ProverAsm.Runtime.inRange_ofLt hi)))))).1,
    fun q hq => ⟨SrcCx.own_wr (.inr (.inl (hg q hq))), H.off T (.inr (hg q hq))⟩, fun i hi => ?_, fun i hi => ?_,
    fun i hi q hq => ?_, c1, c2, fr_al H.pre.2.2.2.2.1, c3, c4, fun q hq => SrcCx.stk_acc hq⟩
  · rw [srcRow_eq]
    exact (H.row T (hx i hi) h1 h2).1
  · rw [srcRow_eq]
    exact (H.row T (hx i hi) h1 h2).2.1
  · rw [srcRow_eq] at hq
    have hW := (H.row T (hx i hi) h1 h2).2.2 q hq
    exact ⟨SrcCx.own_rd (.inl hW), H.off T (.inl hW), fun h => H.rows_lines T hW (hg q h)⟩

/-- The frame's offset `o` is not in the slot at `w`, if it is not one of its eight. -/
theorem SrcIn.slot_off {d : DataMem} (T : SrcOk X N0) (H : SrcIn X d) {o w : Nat} (ho : o < 520) (hw : w + 8 ≤ 520)
    (h : ¬ (w ≤ o ∧ o < w + 8)) : ¬ InRange (fr X.m0 0 + BitVec.ofNat 64 w) 8 (fr X.m0 o) := fun h' => by
  rw [← fr_base X.m0 o] at h'
  exact h ((frame_iff (H.callee T).2.1 ho hw (by decide)).mp h')

/-- A slot of the frame is on the claim's stack. -/
theorem SrcIn.slot_stk {d : DataMem} (T : SrcOk X N0) (H : SrcIn X d) {w : Nat} (hw : w + 8 ≤ 520) {q : BitVec 64}
    (h : InRange (fr X.m0 0 + BitVec.ofNat 64 w) 8 q) : scratchRet X.m0 X.D.S q := by
  obtain ⟨h0, h560⟩ := H.stack T
  exact frame_in h0 (by omega) (inRange_part hw h)

/-! ## The gathering -/

/-- **A task's stage is filled** (511). -/
structure AtFilledW (X : SrcCx .inPlace) (k t : Nat) (s : MachineState) : Prop where
  pc : s.pc = Host.addrOf (k + 511)
  at' : SrcAt X t X.top s
  stage : SrcStageAt X.y X.D.mem s.data.dmem X.line.1 X.y.gp.firstBlock t

/-- **From the head of a task to its stage filled.** -/
theorem gather_task {X : SrcCx .inPlace}
    (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (T : SrcOk X N0)
    (h1 : X.c.start ≤ t) (h2 : t < X.c.stop) (hb : 0 < X.y.nBlocks) (A : SrcAt X t X.top st)
    (hpc : st.pc = Host.addrOf (k + 166)) (h15 : reg st.data .r15 = X.y.pass) (h12 : reg st.data .r12 = X.y.ntt) :
    X.Run (AtFilledW X k t) st := by
  have hok := T.site.gpOk
  have hn0 := T.win.pos
  have hR0 : 0 < 2 ^ X.y.gp.g := Nat.two_pow_pos _
  obtain ⟨h0, h560⟩ := A.mem.stack T
  have hN : 512 ≤ X.D.S := by omega
  have hsl := (A.mem.groups T).2.2.2.2.2.1
  have hst : ∀ q, scratchRet X.m0 X.D.S q → (st.data.dmem.get? q).isSome := fun q hq => A.mem.stk_map hq
  have hx0 : RowIx X.y X.y.gp.firstBlock t 0 := by
    have := T.co.2.1
    rw [T.tasks] at this
    exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right hb, by omega, hR0⟩
  -- the jump through the table
  refine (toRun (task_jump hk (fun h => by cases h) h0 hN hst A.mem.inv (A.mem.reads T)
    ⟨hpc, A.rsp, A.df, h15, h12, A.loop, A.mem.scr⟩ (fun q hq => (SrcCx.stk_acc hq).1)
    fun q hq => (SrcCx.stk_acc hq).2)).bindR fun s1 J => ?_
  have hk1 : Kept st.data.dmem s1.data.dmem := fun q hq => by
    rw [J.mem q]
    exact hq
  have H1 : SrcIn X s1.data.dmem := A.mem.move T hk1 fun q _ => J.mem q
  have E1 := H1.stageEnv T
  have hsp1 : reg s1.data .rsp = fr X.m0 0 + 8#64 := J.rsp.trans (fr_base X.m0 8).symm
  -- the frame's words
  have word : ∀ {o v : Nat}, WordAt st.data.dmem (fr X.m0 o) 8 v →
      WordAt s1.data.dmem (fr X.m0 0 + BitVec.ofNat 64 o) 8 v := fun {o v} h => by
    rw [fr_base]
    exact h.of_agree fun i _ => J.mem _
  have w80 : WordAt st.data.dmem (fr X.m0 80) 8 (X.y.gp.numNtts * 2 ^ X.y.gp.g) := by
    have h : WordAt st.data.dmem (fr X.m0 80) 8 (BitVec.ofNat 64 X.y.stageLen).toNat :=
      A.loop.words (80, BitVec.ofNat 64 X.y.stageLen) (by simp [winWords])
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
    rw [Nat.mul_comm]
    exact h
  have hnR : X.y.gp.numNtts * 2 ^ X.y.gp.g < 2 ^ 64 := ProverX64V3Clmul.Trace.lt_of_wordAt w80
  have hw : WordAt s1.data.dmem X.y.basep 8 X.y.w.toNat := ProverAsm.Bus.X64.wordAt_of_usizeAt H1.inv.1.2.2.2.2.1
  -- the division of the stage's words
  refine (toRun (stage_div hk E1 hn0 (word w80) (H1.pword 6 96 _ rfl) (H1.pword 11 136 _ rfl) hw J.pc hsp1 J.rax J.r15
    J.df)).bindR fun s2 Q => ?_
  have hs2 : ∀ q, InRange (fr X.m0 0 + BitVec.ofNat 64 24) 8 q → scratchRet X.m0 X.D.S q := fun q hq =>
    H1.slot_stk T (by decide) hq
  have H2 : SrcIn X s2.data.dmem := H1.move T Q.kept (Q.same.mono fun q hq => .inr (.inr (hs2 q hq)))
  have keep2 : ∀ {o v : Nat}, o + 8 ≤ 520 → (o + 8 ≤ 24 ∨ 32 ≤ o) → WordAt s1.data.dmem
      (fr X.m0 0 + BitVec.ofNat 64 o) 8 v → WordAt s2.data.dmem (fr X.m0 0 + BitVec.ofNat 64 o) 8 v :=
    fun {o v} ho hd h => h.of_agree fun i hi => by
      rw [fr_base, fr_add]
      exact Q.same _ (H1.slot_off T (by omega) (by decide) (by omega))
  -- the way to the loop
  have hfr : X.y.gp.firstRow ≤ t + X.y.gp.firstBlock * X.y.gp.B := by
    have h := (hx0.at' hok).1
    rwa [Nat.mul_comm X.y.gp.B] at h
  have w56 : WordAt st.data.dmem (fr X.m0 56) 8 X.line.1.toNat := A.loop.words (56, X.line.1) (by simp [winWords])
  refine (toRun (stage_quot (t := t) (fb := X.y.gp.firstBlock * X.y.gp.B) (fr := X.y.gp.firstRow) (sg := X.line.1) hk
    (H2.stageEnv T) hR0 hfr (keep2 (by decide) (.inr (by decide)) (word w56))
    (keep2 (by decide) (.inr (by decide)) (word A.loop.task)) hnR J.rcx J.rdi J.r10 Q)).bindR fun s3 G => ?_
  have hs3 : ∀ q, InRange (fr X.m0 0 + BitVec.ofNat 64 24) 8 q ∨ InRange (fr X.m0 0 + BitVec.ofNat 64 40) 8 q →
      scratchRet X.m0 X.D.S q := fun q hq => hq.elim (H1.slot_stk T (by decide)) (H1.slot_stk T (by decide))
  have A3 : SrcAt X t X.top s3 := by
    refine A.move T (U := fun q => InRange (fr X.m0 0 + BitVec.ofNat 64 24) 8 q ∨
      InRange (fr X.m0 0 + BitVec.ofNat 64 40) 8 q) (fun q hq => .inr (hs3 q hq)) (fun q hq => G.kept q (hk1 q hq))
      (fun q hq => (G.same q hq).trans (J.mem q)) (fun o ho hl => ?_) (G.rsp.trans (fr_base X.m0 8)) G.df
    refine (G.same _ fun h => ?_).trans (J.mem _)
    unfold LoopOff at hl
    exact h.elim (H1.slot_off T ho (by decide) (by omega)) (H1.slot_off T ho (by decide) (by omega))
  -- the rows
  obtain ⟨g1, g2, -, -, -, -⟩ := A3.mem.groups T
  have E := A3.mem.gatherEnv T h1 h2 (Nat.le_refl _) (Nat.lt_add_of_pos_right hb) g1 g2
  refine Eventually.monoR (gather_rows (f := s3.data.dmem) (Nat.le_refl _) hk E G.row G.stride (2 ^ X.y.gp.g - 1) 0 s3
    (by omega) G.pc ⟨G.rsp, ?_, ?_, ?_, G.r12, G.df, fun _ _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ => rfl, fun _ h => h⟩) fun s4 ⟨hpc4, B⟩ => ?_
  · rw [G.r13, Nat.zero_mul]
    exact (BitVec.add_zero _).symm
  · rw [G.r15, Nat.zero_mul]
    exact (BitVec.add_zero _).symm
  · rw [G.rbp, Nat.sub_zero]
  · obtain ⟨-, -, c3, -⟩ := A3.mem.callee T
    refine ⟨hpc4, A3.move T (fun q hq => hq.imp (fun hq => g1 q (by rwa [group_bytes X] at hq))
      fun hq => c3 q (call_in hq)) B.mem.kept B.mem.same (fun o ho hl => ?_) (B.rsp.trans (fr_base X.m0 8)) B.df,
      fun i hi j hj => ?_⟩
    · have h := B.frame o (by unfold LoopOff at hl; omega) ho
      rwa [fr_base] at h
    · refine (B.mem.done i hi j hj).trans ?_
      rw [srcRow_eq]
      exact A3.win.source (Nat.lt_add_of_pos_right hb) hok ⟨hx0.lo, hx0.hi, hx0.task, hi⟩ h1 h2 hj

end

#guard_axioms gather_task

end ProverX64V3Clmul.Ntt.GatheredRun
