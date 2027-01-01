module

public import ProverX64V3Clmul.Ntt.GatheredRun.SrcTask
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure, for a source in the window: a block's rows from its group to the window

- `OutAt`: a block's rows are computed in the group at `buf`, and the frame has the block's words.
- `EndAt`: the block's rows are in the window.
- `copy_streamed`, `copy_plain`: a streamed copy, and a copy with `memcpy`, take the one to the other. `streamed_run`,
  `plain_run`: the copies of a source in place, which end at 522.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegAlloc

set_option Elab.async false

@[expose] public section

/-- **The block's rows are computed** at `buf`, in the claim's lines. The frame has the block's words. -/
structure OutAt [Host] {κ : SrcKind} (X : SrcCx κ) (t bl : Nat) (buf : BitVec 64) (st : MachineState) : Prop where
  at' : SrcAt X t (bl + 1) st
  ix : ∀ i < 2 ^ X.y.gp.g, RowIx X.y bl t i
  lo : X.c.start ≤ t
  hi : t < X.c.stop
  first : WordAt st.data.dmem (fr X.m0 160) 8 X.y.gp.firstBlock
  idx : WordAt st.data.dmem (fr X.m0 88) 8 bl
  cur : WordAt st.data.dmem (fr X.m0 112) 8 bl
  width : WordAt st.data.dmem (fr X.m0 40) 8 X.y.gp.numNtts
  row : WordAt st.data.dmem (fr X.m0 48) 8 X.y.gp.firstRow
  inLines : ∀ q, InRange buf (8 * X.y.winGroup) q → InWords (X.γ.tok X.c.worker) q
  bufNw : buf.toNat + 8 * X.y.winGroup ≤ 2 ^ 64
  rows : GroupOut X.y X.D.mem st.data.dmem buf bl t

/-- **The registers before a copy, for a source in place**: the rows' stride, the table, a block's rows, the block's
place, and the window's address in the frame. -/
structure OutRegs [Host] (X : SrcCx .inPlace) (t bl : Nat) (st : MachineState) : Prop where
  rbx : reg st.data .rbx = BitVec.ofNat 64 (X.y.gp.step * X.y.gp.numNtts)
  r12 : reg st.data .r12 = X.y.ntt
  r13 : reg st.data .r13 = BitVec.ofNat 64 X.y.gp.B
  r14 : reg st.data .r14 = BitVec.ofNat 64 (X.y.placeW bl t)
  base : WordAt st.data.dmem (fr X.m0 24) 8 X.y.w.toNat

/-- **The block's rows are in the window**, at the directive `e`, from the memory `d`. -/
structure EndAt [Host] {κ : SrcKind} (X : SrcCx κ) (k e t bl : Nat) (d : DataMem) (s : MachineState) : Prop where
  pc : s.pc = Host.addrOf (k + e)
  at' : SrcAt X t bl s
  r12 : κ = .inPlace → reg s.data .r12 = X.y.ntt
  first : WordAt s.data.dmem (fr X.m0 160) 8 X.y.gp.firstBlock
  idx : WordAt s.data.dmem (fr X.m0 88) 8 bl
  cur : WordAt s.data.dmem (fr X.m0 112) 8 bl
  same : SameOutside d s.data.dmem fun q => X.y.W X.c q ∨ scratchRet X.m0 X.D.S q

/-- The address of the block's first row in the window. -/
def GJob.outX {κ : SrcKind} (y : GJob κ) (bl t : Nat) : BitVec 64 :=
  y.w + BitVec.ofNat 64 (8 * ((t + y.gp.B * bl - y.gp.firstRow) * y.gp.numNtts))

end

public section

/-- A part of a region does not wrap around. -/
theorem nowrap_part {a : BitVec 64} {A W N : Nat} (h : NoWrap a N) (hA : A + W ≤ N) (hW : 0 < W) :
    NoWrap (a + BitVec.ofNat 64 A) W := by
  unfold NoWrap at h ⊢
  rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
  omega

variable [Host] {κ : SrcKind} {X : SrcCx κ} {N0 k t bl : Nat} {buf : BitVec 64} {st s : MachineState}

/-- **After a copy**: the block's rows in the window are its rows in the group, and nothing else changed but the slots
of a copy and the callee's stack. -/
theorem OutAt.done [κ.Win] {e : Nat} (T : SrcOk X N0) (O : OutAt X t bl buf st) (hpc : s.pc = Host.addrOf (k + e))
    (hsp : reg s.data .rsp = fr X.m0 0 + 8#64) (h12 : κ = .inPlace → reg s.data .r12 = X.y.ntt)
    (hdf : s.data.df = false)
    (hM : Spread st.data.dmem s.data.dmem (X.y.outX bl t) buf (8 * X.y.gp.numNtts) (X.y.gp.step * X.y.gp.numNtts)
      (2 ^ X.y.gp.g) (CopyMem (fr X.m0 0) X.D.rt.budget)) : EndAt X k e t bl st.data.dmem s := by
  have A := O.at'
  have hok := T.site.gpOk
  obtain ⟨c1, c2, c3, c4⟩ := A.mem.callee T
  -- what the copy wrote beside the rows is on the stack
  have hC : ∀ q, CopyMem (fr X.m0 0) X.D.rt.budget q → scratchRet X.m0 X.D.S q := fun q hq => by
    rcases hq with hq | ⟨o, ho, hq⟩
    · exact c3 q (call_in hq)
    · exact A.mem.slot_stk T ((by decide : ∀ o ∈ [24, 40, 48, 96, 120, 128, 136], o + 8 ≤ 520) o ho) hq
  have hrow : ∀ i < 2 ^ X.y.gp.g, outRow (X.y.outX bl t) (X.y.gp.step * X.y.gp.numNtts) i =
      X.y.rowAt (X.y.wrow bl t i) := fun i _ => outRow_eq X.y bl t i
  have hW : ∀ i < 2 ^ X.y.gp.g, ∀ q, InRange (outRow (X.y.outX bl t) (X.y.gp.step * X.y.gp.numNtts) i)
      (8 * X.y.gp.numNtts) q → X.y.W X.c q := fun i hi q hq => by
    rw [hrow i hi] at hq
    exact (A.mem.row T (O.ix i hi) O.lo O.hi).2.2 q hq
  have hsame : SameOutside st.data.dmem s.data.dmem fun q => X.y.W X.c q ∨ scratchRet X.m0 X.D.S q :=
    hM.same.mono fun q hq => hq.imp (fun ⟨i, hi, hq⟩ => hW i hi q hq) (hC q)
  -- a byte of the frame off the slots
  have hf : ∀ o, 8 ≤ o → o < 520 → (∀ w ∈ [24, 40, 48, 96, 120, 128, 136], ¬ (w ≤ o ∧ o < w + 8)) →
      s.data.dmem.get? (fr X.m0 o) = st.data.dmem.get? (fr X.m0 o) := fun o h8 ho hw => by
    refine hM.same _ fun h => ?_
    have hs : scratchRet X.m0 X.D.S (fr X.m0 o) := by
      obtain ⟨h0, h560⟩ := A.mem.stack T
      exact fr_stk h0 (by omega) ho
    rcases h with ⟨i, hi, h⟩ | h | ⟨w, hw', h⟩
    · exact A.mem.off T (.inl (hW i hi _ h)) hs
    · have e := NativeRustcX64.Sym.toNat_add_ofNat (fr X.m0 0) o (by omega)
      have e' := ProverAsm.Commit.X64.toNat_sub_ofNat c1
      rw [← fr_base X.m0 o, NativeRustcX64.Sym.inRange_iff (by omega), e, e'] at h
      omega
    · exact A.mem.slot_off T ho ((by decide : ∀ o ∈ [24, 40, 48, 96, 120, 128, 136], o + 8 ≤ 520) w hw') (hw w hw') h
  have slot : ∀ {o v : Nat}, 8 ≤ o → o + 8 ≤ 520 → (∀ w ∈ [24, 40, 48, 96, 120, 128, 136], w + 8 ≤ o ∨ o + 8 ≤ w) →
      WordAt st.data.dmem (fr X.m0 o) 8 v → WordAt s.data.dmem (fr X.m0 o) 8 v := fun {o v} h8 ho hw h =>
    h.of_agree fun i hi => by
      rw [fr_add]
      refine hf _ (by omega) (by omega) fun w hw' => ?_
      have := hw w hw'
      omega
  have hmem : SrcIn X s.data.dmem := A.mem.move T hM.kept (hsame.mono fun q hq => hq.imp_right .inr)
  refine ⟨hpc, ⟨hsp.trans (fr_base X.m0 8), hdf, A.loop.move fun o ho hl => hf o (by omega) ho fun w hw => ?_, hmem,
    A.win.block hok (fun i hi j hj => ?_) (fun q hq hn => hM.same q fun h => ?_) T.site.winNw
      (O.ix 0 (Nat.two_pow_pos _)).lo (O.ix 0 (Nat.two_pow_pos _)).hi (O.ix 0 (Nat.two_pow_pos _)).task⟩, h12,
    slot (by decide) (by decide) (by decide) O.first, slot (by decide) (by decide) (by decide) O.idx,
    slot (by decide) (by decide) (by decide) O.cur, hsame⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    omega
  · have h := hM.done i hi j hj
    rw [hrow i hi] at h
    rw [h, O.rows i hi j hj]
    exact (eff_row hok T.site.winNw (O.ix i hi) O.lo O.hi hj).symm
  · rcases h with ⟨i, hi, h⟩ | h
    · rw [hrow i hi] at h
      exact hn i hi h
    · exact A.mem.off T (.inl hq) (hC q h)

/-! ## A copy with `memcpy` -/

/-- The accesses and the places of the block's rows. -/
theorem OutAt.spreadEnv [κ.Win] (T : SrcOk X N0) (O : OutAt X t bl buf st) : SpreadEnv st.data.dmem (X.y.outX bl t) buf
    (fr X.m0 0) (2 ^ X.y.gp.g) X.y.gp.numNtts (X.y.gp.step * X.y.gp.numNtts) X.D.rt.budget (scratchRet X.m0 X.D.S)
    X.Rd X.Wr := by
  have A := O.at'
  have hok := T.site.gpOk
  obtain ⟨c1, c2, c3, c4⟩ := A.mem.callee T
  have hrow : ∀ i, outRow (X.y.outX bl t) (X.y.gp.step * X.y.gp.numNtts) i = X.y.rowAt (X.y.wrow bl t i) :=
    outRow_eq X.y bl t
  have hg : ∀ q, InRange buf (2 ^ X.y.gp.g * (8 * X.y.gp.numNtts)) q → InWords (X.γ.tok X.c.worker) q := fun q hq =>
    O.inLines q (by rwa [group_bytes X] at hq)
  have hgR : ∀ q, InRange (gotAddr "memcpy") 8 q → X.y.R q := fun q hq => .inr ⟨"memcpy", by decide, hq⟩
  refine ⟨T.win.pos, by rw [group_bytes X]; exact O.bufNw, fun i hi =>
    (A.mem.foot _ (SrcCx.own_wr (.inr (.inl (hg _ (ProverAsm.Runtime.inRange_ofLt hi)))))).1,
    fun q hq => ⟨SrcCx.own_rd (.inr (.inl (hg q hq))), A.mem.off T (.inr (hg q hq))⟩, fun i hi => ?_, fun i hi => ?_,
    fun i hi q hq => ?_, fun i hi i' hi' hne q hq hq' => ?_, c1, c2, fr_al A.mem.pre.2.2.2.2.1, c3, c4, fun q hq => SrcCx.stk_acc hq,
    A.mem.got.1, A.mem.got.2, fun q hq => ⟨(A.mem.shared T (hgR q hq)).2.1, fun h =>
      (A.mem.shared T (hgR q hq)).2.2 (.inr (.inr h))⟩⟩
  · rw [hrow]
    exact (A.mem.row T (O.ix i hi) O.lo O.hi).1
  · rw [hrow]
    exact (A.mem.row T (O.ix i hi) O.lo O.hi).2.1
  · rw [hrow] at hq
    have hW := (A.mem.row T (O.ix i hi) O.lo O.hi).2.2 q hq
    exact ⟨SrcCx.own_wr (.inl hW), A.mem.off T (.inl hW), fun h => A.mem.rows_lines T hW (hg q h),
      fun h => (A.mem.shared T (hgR q h)).2.2 (.inl hW)⟩
  · rw [hrow] at hq hq'
    have e := rowAt_sep T.site.winNw ((O.ix i' hi').at' hok).2.2 ((O.ix i hi).at' hok).2.2 hq hq'
    have e2 : i' * X.y.gp.step = i * X.y.gp.step := by
      unfold GJob.wrow at e
      omega
    exact hne (Nat.eq_of_mul_eq_mul_right X.y.gp.step_pos e2)

/-- **A copy with `memcpy`**, for a window without the stream byte. `hx` gives the address that the code computes. -/
theorem copy_plain [κ.Win] {c : PlainOut} {v13 : BitVec 64}
    (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (C : PlainOutCode c) (T : SrcOk X N0)
    (O : OutAt X t bl buf st) (hy : X.y.stream = false)
    (hon : WordAt st.data.dmem (fr X.m0 c.on) 8 X.y.winGroup) (hos : WordAt st.data.dmem (fr X.m0 c.os) 8 buf.toNat)
    (hpc : st.pc = Host.addrOf (k + c.start)) (hm0 : Match (envU (fr X.m0 0) X.y.pass st.data) c.st0 st.data)
    (hI : reg st.data c.rI = BitVec.ofNat 64 (X.y.gp.step * X.y.gp.numNtts)) (h13 : reg st.data .r13 = v13)
    (hx : ∀ d : MachineData, (∀ q, d.dmem.get? q = st.data.dmem.get? q) → reg d .r13 = v13 →
      c.dst.eval (envU (fr X.m0 0) X.y.pass d) = X.y.outX bl t)
    (hs : ∀ e ∈ c.saved, WordAt st.data.dmem (fr X.m0 e.2) 8 X.y.ntt.toNat)
    (h12 : κ = .inPlace → ∃ o, (.r12, o) ∈ c.saved) : X.Run (EndAt X k c.done t bl st.data.dmem) st := by
  have A := O.at'
  have E := A.mem.reads T
  have word : ∀ {o v : Nat}, WordAt st.data.dmem (fr X.m0 o) 8 v →
      WordAt st.data.dmem (fr X.m0 0 + BitVec.ofNat 64 o) 8 v := fun h => by
    rw [fr_base]
    exact h
  have hpiece : WordAt st.data.dmem (X.y.pass + BitVec.ofNat 64 176) 8 X.y.gp.numNtts := by
    have h : WordAt st.data.dmem (X.y.pass + BitVec.ofNat 64 176) 8 (if X.y.stream = true then 8 else X.y.gp.numNtts) :=
      A.mem.widths.2.1
    rwa [hy, ite_eq_right Bool.false_ne_true] at h
  have hN : X.y.winGroup = X.y.gp.numNtts * 2 ^ X.y.gp.g := Nat.mul_comm _ _
  have P : PlainPre c st.data.dmem (fr X.m0 0) X.y.pass buf X.y.ntt (2 ^ X.y.gp.g) X.y.gp.numNtts
      (scratchRet X.m0 X.D.S) X.Rd :=
    ⟨E.pass.1, E.pass.2, fun q hq => (E.off q (.inl hq)).symm, A.mem.widths.1, hpiece,
      fun e he => word (hs e he), word (hN ▸ hon), word hos⟩
  refine (plain_out (x := X.y.outX bl t) (Nat.le_refl _) hk C (O.spreadEnv T) P (Nat.two_pow_pos _) hpc hm0 hI h13 A.df
    (word (A.loop.words (32, X.y.pass) (by simp [winWords, keptWords]))) hx).monoR fun s F => ?_
  exact O.done T F.pc F.rsp (fun h => (h12 h).elim fun o ho => F.saved (.r12, o) ho) F.df F.mem

/-! ## A streamed copy -/

omit [Host] in
/-- A line of a group is in its row. -/
theorem line_row {x : BitVec 64} {I L R c : Nat} (hc : c < L * R) : c / L < R ∧ c % L < L ∧
    rowDst x I L c = outRow x I (c / L) + BitVec.ofNat 64 (64 * (c % L)) := by
  have hL : 0 < L := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.zero_mul] at hc
    exact Nat.not_lt_zero _ hc
  refine ⟨Nat.div_lt_of_lt_mul hc, Nat.mod_lt _ hL, ?_⟩
  unfold rowDst outRow
  rw [show 8 * (c % L * 8) = 64 * (c % L) by omega]

/-- **The lines of the block's rows.** -/
theorem OutAt.lines [κ.Win] (T : SrcOk X N0) (O : OutAt X t bl buf st) (hy : X.y.stream = true) {L : Nat}
    (hL : X.y.gp.numNtts = 8 * L) : Lines st.data.dmem (rowDst (X.y.outX bl t) (X.y.gp.step * X.y.gp.numNtts) L) buf
      X.y.pass (L * 2 ^ X.y.gp.g) 8 (InRange (fr X.m0 0) 520) X.Rd X.Wr := by
  have A := O.at'
  have F := O.spreadEnv T
  have E := A.mem.reads T
  obtain ⟨h0, h560⟩ := A.mem.stack T
  have hpR : ∀ q, InRange X.y.pass 193 q → X.y.R q := fun q hq => .inl ⟨_, X.y.pass_reads, hq⟩
  have hs : 64 * (L * 2 ^ X.y.gp.g) = 8 * X.y.winGroup := by
    show _ = 8 * (2 ^ X.y.gp.g * X.y.gp.numNtts)
    rw [hL, Nat.mul_left_comm (2 ^ X.y.gp.g) 8 L, Nat.mul_comm L]
    omega
  -- a line is in its row
  have hin : ∀ c < L * 2 ^ X.y.gp.g, ∀ q, InRange (rowDst (X.y.outX bl t) (X.y.gp.step * X.y.gp.numNtts) L c) 64 q →
      InRange (outRow (X.y.outX bl t) (X.y.gp.step * X.y.gp.numNtts) (c / L)) (8 * X.y.gp.numNtts) q :=
    fun c hc q hq => by
      obtain ⟨-, l2, l3⟩ := line_row (x := X.y.outX bl t) (I := X.y.gp.step * X.y.gp.numNtts) hc
      rw [l3] at hq
      exact inRange_part (by omega) hq
  have hrow : ∀ c < L * 2 ^ X.y.gp.g, c / L < 2 ^ X.y.gp.g := fun c hc =>
    (line_row (x := X.y.outX bl t) (I := 0) hc).1
  have hFr : ∀ q, InRange (fr X.m0 0) 520 q → scratchRet X.m0 X.D.S q := fun q hq => frame_in h0 (by omega) hq
  have hW : ∀ c < L * 2 ^ X.y.gp.g, ∀ q, InRange (rowDst (X.y.outX bl t) (X.y.gp.step * X.y.gp.numNtts) L c) 64 q →
      X.y.W X.c q := fun c hc q hq => by
    have h := hin c hc q hq
    rw [show outRow (X.y.outX bl t) (X.y.gp.step * X.y.gp.numNtts) (c / L) = _ from outRow_eq X.y bl t (c / L)] at h
    exact (A.mem.row T (O.ix _ (hrow c hc)) O.lo O.hi).2.2 q h
  have hstride : WordAt st.data.dmem (X.y.pass + BitVec.ofNat 64 184) 8 8 := by
    have h : WordAt st.data.dmem (X.y.pass + BitVec.ofNat 64 184) 8 (if X.y.stream = true then 8 else X.y.gp.numNtts) :=
      A.mem.widths.2.2
    rwa [ite_eq_left hy] at h
  refine ⟨fun c hc => ?_, fun c hc j hj => (A.mem.foot _ (.inl (hW c hc _
    (ProverAsm.Runtime.inRange_ofLt hj)))).1, fun c hc c' hc' hne q hq hq' => ?_, by rw [hs]; exact O.bufNw,
    fun j hj => (A.mem.foot _ (SrcCx.own_wr (.inr (.inl (O.inLines _ (ProverAsm.Runtime.inRange_ofLt (by omega))))))).1,
    E.pass.2, E.pass.1, fun c hc q hq => ⟨fun h => A.mem.rows_lines T (hW c hc q hq) (O.inLines q (by rwa [← hs])),
      fun h => (A.mem.shared T (hpR q h)).2.2 (.inl (hW c hc q hq)), fun h => A.mem.off T (.inl (hW c hc q hq))
        (hFr q h)⟩, hstride, fun c hc q hq => ⟨SrcCx.own_rd (.inl (hW c hc q hq)), SrcCx.own_wr (.inl (hW c hc q hq))⟩,
    fun q hq => ?_⟩
  · obtain ⟨l1, l2, l3⟩ := line_row (x := X.y.outX bl t) (I := X.y.gp.step * X.y.gp.numNtts) hc
    rw [l3]
    exact nowrap_part (F.dnw _ l1) (by omega) (by decide)
  · -- two lines share no byte
    obtain ⟨l1, l2, l3⟩ := line_row (x := X.y.outX bl t) (I := X.y.gp.step * X.y.gp.numNtts) hc
    obtain ⟨l1', l2', l3'⟩ := line_row (x := X.y.outX bl t) (I := X.y.gp.step * X.y.gp.numNtts) hc'
    have hi : c' / L = c / L := by
      refine Decidable.byContradiction fun h => ?_
      exact F.sep _ l1 _ l1' h q (hin c' hc' q hq) (hin c hc q hq')
    rw [l3', hi] at hq
    rw [l3] at hq'
    have hnw := F.dnw _ l1
    unfold NoWrap at hnw
    have e1 := NativeRustcX64.Sym.toNat_add_ofNat (outRow (X.y.outX bl t) (X.y.gp.step * X.y.gp.numNtts) (c / L))
      (64 * (c % L)) (by omega)
    have e2 := NativeRustcX64.Sym.toNat_add_ofNat (outRow (X.y.outX bl t) (X.y.gp.step * X.y.gp.numNtts) (c / L))
      (64 * (c' % L)) (by omega)
    have r1 := inRange_to e2 hq (by omega)
    have r2 := inRange_to e1 hq' (by omega)
    have hm : c' % L = c % L := by omega
    refine hne ?_
    rw [← Nat.div_add_mod c' L, ← Nat.div_add_mod c L, hi, hm]
  · rcases hq with hq | hq | hq
    · exact SrcCx.own_rd (.inr (.inl (O.inLines q (by rwa [← hs]))))
    · exact .inl (hpR q hq)
    · exact (SrcCx.stk_acc (hFr q hq)).1

/-- **A streamed copy**, from the end of its division. `hx` gives the address that the code computes. -/
theorem copy_streamed [κ.Win] {c : StreamOut} {L i0 : Nat}
    (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (C : StreamOutCode c) (T : SrcOk X N0)
    (O : OutAt X t bl buf st) (hy : X.y.stream = true) (hL : X.y.gp.numNtts = 8 * L)
    (hos : WordAt st.data.dmem (fr X.m0 c.os) 8 buf.toNat) (hi0 : i0 ∈ [c.q64, c.q32])
    (hpc : st.pc = Host.addrOf (k + i0)) (hsi : reg st.data .rsi = BitVec.ofNat 64 (L * 2 ^ X.y.gp.g))
    (hdx : reg st.data .rdx = 0#64) (hcx : reg st.data .rcx = BitVec.ofNat 64 L)
    (hI : reg st.data c.rI = BitVec.ofNat 64 (X.y.gp.step * X.y.gp.numNtts))
    (hx : c.dest.eval (envR (fr X.m0 0) st.data) = X.y.outX bl t)
    (h12 : κ = .inPlace → c.rK = .r12 ∧ reg st.data .r12 = X.y.ntt) :
    X.Run (EndAt X k c.done t bl st.data.dmem) st := by
  have A := O.at'
  have E := O.lines T hy hL
  have hL0 : 0 < L := by
    have := T.win.pos
    omega
  have hwal := T.win.align hy
  obtain ⟨h0, h560⟩ := A.mem.stack T
  have word : ∀ {o v : Nat}, WordAt st.data.dmem (fr X.m0 o) 8 v →
      WordAt st.data.dmem (fr X.m0 0 + BitVec.ofNat 64 o) 8 v := fun h => by
    rw [fr_base]
    exact h
  have hal : ∀ c < L * 2 ^ X.y.gp.g,
      (rowDst (X.y.outX bl t) (X.y.gp.step * X.y.gp.numNtts) L c).toNat % 32 = 0 := fun c _ => by
    unfold rowDst GJob.outX
    have e1 : (t + X.y.gp.B * bl - X.y.gp.firstRow) * X.y.gp.numNtts =
        8 * ((t + X.y.gp.B * bl - X.y.gp.firstRow) * L) := by rw [hL, Nat.mul_left_comm]
    have e2 : c / L * (X.y.gp.step * X.y.gp.numNtts) = 8 * (c / L * (X.y.gp.step * L)) := by
      rw [hL, Nat.mul_left_comm X.y.gp.step, Nat.mul_left_comm (c / L)]
    rw [e1, e2, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega
  refine (toRun (stream_out (v12 := reg st.data c.rK) hk C hi0 E hal (frame_nw h0 (by omega))
    (fun i hi => A.mem.stk_map (frame_in h0 (by omega) (ProverAsm.Runtime.inRange_ofLt hi)))
    (word (A.loop.words (32, X.y.pass) (by simp [winWords, keptWords]))) hx (word hos) hL0 (Nat.two_pow_pos _) hpc
    (A.rsp.trans (fr_base X.m0 8).symm) hsi hdx hcx hI rfl A.df)).monoR fun s F => ?_
  refine O.done T F.pc F.rsp (fun h => ?_) F.df
    ⟨fun i hi j hj => ?_, fun q hq => F.mem.same q fun ⟨c, hc, h⟩ => hq (.inl ?_), F.mem.kept⟩
  · obtain ⟨e1, e2⟩ := h12 h
    have h := F.rK
    rw [e1] at h
    exact h.trans e2
  · have hq : j / 64 < L := by omega
    have hc : L * i + j / 64 < L * 2 ^ X.y.gp.g := by
      have := Nat.mul_le_mul_left L (show i + 1 ≤ 2 ^ X.y.gp.g from hi)
      rw [Nat.mul_succ] at this
      omega
    have h := F.mem.done (L * i + j / 64) hc (j % 64) (Nat.mod_lt _ (by decide))
    rw [show rowDst (X.y.outX bl t) _ L (L * i + j / 64) = _ from
      rowDst_row (X.y.outX bl t) (X.y.gp.step * X.y.gp.numNtts) i hq,
      BitVec.add_assoc (X.y.outX bl t + _), ← BitVec.ofNat_add, show 8 * (j / 64 * 8) + j % 64 = j by omega] at h
    refine h.trans ?_
    have e : i * (8 * X.y.gp.numNtts) = 64 * (L * i) := by
      rw [hL, ← Nat.mul_assoc 8 8 L, Nat.mul_left_comm, Nat.mul_comm i]
    rw [show 64 * (L * i + j / 64) + j % 64 = i * (8 * X.y.gp.numNtts) + j by omega]
  · obtain ⟨l1, l2, l3⟩ := line_row (x := X.y.outX bl t) (I := X.y.gp.step * X.y.gp.numNtts) hc
    refine ⟨c / L, l1, ?_⟩
    have h : InRange (rowDst (X.y.outX bl t) (X.y.gp.step * X.y.gp.numNtts) L c) 64 q := h
    rw [l3] at h
    exact inRange_part (by omega) h

/-! ## The copies for a source in place -/

section
variable {X : SrcCx .inPlace}

/-- **A copy with `memcpy`**, from a group in place. -/
theorem plain_run {c : PlainOut} (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (C : PlainOutCode c ∧ c.Win) (T : SrcOk X N0) (O : OutAt X t bl buf st) (G : OutRegs X t bl st)
    (hy : X.y.stream = false) (hon : WordAt st.data.dmem (fr X.m0 c.on) 8 X.y.winGroup)
    (hos : WordAt st.data.dmem (fr X.m0 c.os) 8 buf.toNat) (hpc : st.pc = Host.addrOf (k + c.start)) :
    X.Run (EndAt X k 522 t bl st.data.dmem) st := by
  obtain ⟨C, c1, c2, c3, c4, c5⟩ := C
  have A := O.at'
  have word : ∀ {o v : Nat}, WordAt st.data.dmem (fr X.m0 o) 8 v →
      WordAt st.data.dmem (fr X.m0 0 + BitVec.ofNat 64 o) 8 v := fun h => by
    rw [fr_base]
    exact h
  rw [← c1]
  refine copy_plain hk C T O hy hon hos hpc ?_ (by rw [c2]; exact G.rbx) G.r13 (fun d hd h13 => ?_) (fun e he => ?_)
    fun _ => ⟨168, by rw [c3]; exact List.mem_singleton_self _⟩
  · rw [c5]
    exact envU_match (word (A.loop.words (32, X.y.pass) (by simp [winWords, keptWords]))) (fun _ => rfl)
      (A.rsp.trans (fr_base X.m0 8).symm)
  · rw [c4]
    exact dstP_eval (word G.base) (word O.width) (word O.row) (word A.loop.task) (word O.idx)
      ((O.ix 0 (Nat.two_pow_pos _)).at' T.site.gpOk).1 hd h13
  · rw [c3, List.mem_singleton] at he
    subst he
    exact A.loop.words (168, X.y.ntt) (by simp [winWords, keptWords])

/-- **A streamed copy**, from a group in place. -/
theorem streamed_run {c : StreamOut} {L i0 : Nat} (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (C : StreamOutCode c ∧ c.Win) (T : SrcOk X N0) (O : OutAt X t bl buf st) (G : OutRegs X t bl st)
    (hy : X.y.stream = true) (hL : X.y.gp.numNtts = 8 * L) (hos : WordAt st.data.dmem (fr X.m0 c.os) 8 buf.toNat)
    (hi0 : i0 ∈ [c.q64, c.q32]) (hpc : st.pc = Host.addrOf (k + i0))
    (hsi : reg st.data .rsi = BitVec.ofNat 64 (L * 2 ^ X.y.gp.g)) (hdx : reg st.data .rdx = 0#64)
    (hcx : reg st.data .rcx = BitVec.ofNat 64 L) : X.Run (EndAt X k 522 t bl st.data.dmem) st := by
  obtain ⟨C, c1, c2, c3, c4⟩ := C
  rw [← c1]
  refine copy_streamed hk C T O hy hL hos hi0 hpc hsi hdx hcx (by rw [c2]; exact G.rbx) ?_ fun _ => ⟨c3, G.r12⟩
  rw [c4]
  show BinOp.apply .add .W64 ((envR (fr X.m0 0) st.data).load 0 24 8) (BinOp.apply .mul .W64 (reg st.data .r14)
    (BitVec.ofNat 64 8)) = _
  rw [ProverX64V3Clmul.Trace.add_apply, envR_load (by rw [fr_base]; exact G.base),
    ProverX64V3Clmul.Trace.ofNat_toNat', G.r14, mul_apply, Nat.mul_comm]
  rfl

end

end

#guard_axioms plain_run
#guard_axioms streamed_run

end ProverX64V3Clmul.Ntt.GatheredRun
