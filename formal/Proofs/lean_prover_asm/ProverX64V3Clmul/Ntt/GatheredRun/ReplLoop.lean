module

public import ProverX64V3Clmul.Ntt.GatheredRun.ReplCall
public import ProverX64V3Clmul.Ntt.GatheredRun.SrcJob
import all ProverX64V3Clmul.Ntt.GatheredRun.ReplWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.StreamWalks
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s job, for a source in the window: the replicas' tasks, and each source's dispatch

- `repl_block_run`: a block, from its head (196) to its end (189).
- `repl_task_run`: a task, from its head (166) to its end (160).
- `task_runs`: the tasks of each source in the window. `dispatch_win`: a dispatch of the job, from the premise
  `RunLayersWide` and the facts of the site (`SrcSite`).
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc

set_option Elab.async false

public section

section
variable [Host] {X : SrcCx .replicas} {N0 k t bl : Nat} {st : MachineState}

/-- **The registers before a copy**: the window's address, the rows' stride, the pass, and a block's rows in the
frame. -/
structure OutRegsR (X : SrcCx .replicas) (st : MachineState) : Prop where
  r13 : reg st.data .r13 = X.y.w
  r14 : reg st.data .r14 = BitVec.ofNat 64 (X.y.gp.step * X.y.gp.numNtts)
  r15 : reg st.data .r15 = X.y.pass
  rows : WordAt st.data.dmem (fr X.m0 24) 8 X.y.gp.B

/-- **The copy with `memcpy`.** -/
theorem repl_plain_run {buf : BitVec 64} (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (T : SrcOk X N0) (O : OutAt X t bl buf st) (G : OutRegsR X st) (hy : X.y.stream = false)
    (hon : WordAt st.data.dmem (fr X.m0 104) 8 X.y.winGroup) (hos : WordAt st.data.dmem (fr X.m0 72) 8 buf.toNat)
    (hpc : st.pc = Host.addrOf (k + 305)) : X.Run (EndAt X k 189 t bl st.data.dmem) st := by
  have A := O.at'
  have hf := ((O.ix 0 (Nat.two_pow_pos _)).at' T.site.gpOk).1
  refine copy_plain (c := plainR) hk code_plainR T O hy hon hos hpc ?_ G.r14 G.r13 (fun d hd h13 => ?_)
    (fun e he => absurd he List.not_mem_nil) fun h => by cases h
  · refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨A.rsp.trans (fr_base X.m0 8).symm, ?_, trivial⟩ trivial trivial
      trivial
    show reg st.data .r15 = X.y.pass + BitVec.ofInt 64 0
    rw [G.r15, ProverX64V3Clmul.Trace.add_ofInt_zero]
  · have load : ∀ {o v : Nat}, WordAt st.data.dmem (fr X.m0 o) 8 v →
        (envU (fr X.m0 0) X.y.pass d).load 0 o 8 = BitVec.ofNat 64 v := fun h => (envU_load hd).1 (by
      rw [fr_base]
      exact h)
    show BinOp.apply .add .W64 (reg d .r13) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64
      ((envU (fr X.m0 0) X.y.pass d).load 0 40 8) (BinOp.apply .sub .W64 (BinOp.apply .add .W64
        ((envU (fr X.m0 0) X.y.pass d).load 0 64 8) (BinOp.apply .mul .W64
          ((envU (fr X.m0 0) X.y.pass d).load 0 24 8) ((envU (fr X.m0 0) X.y.pass d).load 0 88 8)))
            ((envU (fr X.m0 0) X.y.pass d).load 0 48 8))) (BitVec.ofNat 64 8)) = _
    rw [load O.width, load A.loop.task, load G.rows, load O.idx, load O.row, h13, mul_apply,
      ProverX64V3Clmul.Trace.add_apply (BitVec.ofNat 64 t), ← BitVec.ofNat_add,
      ProverX64V3Clmul.Ntt.GatheredRun.sub_ofNat hf, mul_apply, mul_apply, ProverX64V3Clmul.Trace.add_apply,
      Nat.mul_comm X.y.gp.numNtts, Nat.mul_comm _ 8]
    rfl

/-- **The streamed copy.** -/
theorem repl_streamed_run {buf : BitVec 64} {L i0 : Nat}
    (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (T : SrcOk X N0) (O : OutAt X t bl buf st)
    (G : OutRegsR X st) (hy : X.y.stream = true) (hL : X.y.gp.numNtts = 8 * L)
    (hos : WordAt st.data.dmem (fr X.m0 72) 8 buf.toNat) (hi0 : i0 ∈ [299, 347]) (hpc : st.pc = Host.addrOf (k + i0))
    (hsi : reg st.data .rsi = BitVec.ofNat 64 (L * 2 ^ X.y.gp.g)) (hdx : reg st.data .rdx = 0#64)
    (hcx : reg st.data .rcx = BitVec.ofNat 64 L) : X.Run (EndAt X k 189 t bl st.data.dmem) st := by
  have A := O.at'
  have hf := ((O.ix 0 (Nat.two_pow_pos _)).at' T.site.gpOk).1
  refine copy_streamed (c := outR) hk code_outR T O hy hL hos hi0 hpc hsi hdx hcx G.r14 ?_ fun h => by cases h
  have load : ∀ {o v : Nat}, WordAt st.data.dmem (fr X.m0 o) 8 v →
      (envR (fr X.m0 0) st.data).load 0 o 8 = BitVec.ofNat 64 v := fun h => envR_load (by
    rw [fr_base]
    exact h)
  show BinOp.apply .add .W64 (reg st.data .r13) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64
    (BinOp.apply .sub .W64 (BinOp.apply .add .W64 ((envR (fr X.m0 0) st.data).load 0 64 8) (BinOp.apply .mul .W64
      ((envR (fr X.m0 0) st.data).load 0 24 8) ((envR (fr X.m0 0) st.data).load 0 112 8)))
        ((envR (fr X.m0 0) st.data).load 0 48 8)) ((envR (fr X.m0 0) st.data).load 0 40 8)) (BitVec.ofNat 64 8)) = _
  rw [load O.width, load A.loop.task, load G.rows, load O.cur, load O.row, G.r13, mul_apply,
    ProverX64V3Clmul.Trace.add_apply (BitVec.ofNat 64 t), ← BitVec.ofNat_add,
    ProverX64V3Clmul.Ntt.GatheredRun.sub_ofNat hf, mul_apply, mul_apply, ProverX64V3Clmul.Trace.add_apply,
    Nat.mul_comm _ 8]
  rfl

/-- **From the gathered rows to the end of the block.** -/
theorem repl_group_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (hL : RunLayersWide N0)
    (T : SrcOk X N0) (hx : ∀ j < 2 ^ X.y.gp.g, RowIx X.y bl t j) (h1 : X.c.start ≤ t) (h2 : t < X.c.stop)
    (hbl : bl + 1 < 2 ^ 64) (B : AtCallR X k t bl st) :
    X.Run (fun s => X.D.stop s ∨ ∃ d, EndAt X k 189 t bl d s) st := by
  have hok := T.site.gpOk
  have A := B.at'
  have hR0 : 0 < 2 ^ X.y.gp.g := Nat.two_pow_pos _
  have hw0 : 0 < X.y.winGroup := Nat.mul_pos hR0 T.win.pos
  obtain ⟨-, -, g3, g4, -, -, g7⟩ := A.mem.groups T
  have g4 : X.scr.toNat + 8 * X.y.winGroup ≤ 2 ^ 64 := g4 hw0
  have g7 : X.y.winGroup < 2 ^ 61 := g7
  obtain ⟨h0, h560⟩ := A.mem.stack T
  obtain ⟨low, lowF⟩ := A.mem.low T
  refine (repl_layers hk T hbl B).bindR fun s1 C => ?_
  -- the call's memory
  have p112 : ∀ q, InRange (fr X.m0 112) 8 q → scratchRet X.m0 X.D.S q := fun q hq =>
    A.mem.slot_stk T (show 112 + 8 ≤ 520 by decide) (by rwa [fr_base])
  have hs1 : SameOutside st.data.dmem s1.data.dmem fun q => InWords (X.γ.tok X.c.worker) q ∨
      scratchRet X.m0 X.D.S q := C.same.mono fun q hq =>
    .inr (hq.elim (fun h => low q (A.mem.push_low T h)) (p112 q))
  have f1 : ∀ o, 8 ≤ o → o < 520 → (o < 112 ∨ 120 ≤ o) →
      s1.data.dmem.get? (fr X.m0 o) = st.data.dmem.get? (fr X.m0 o) := fun o h8 ho ho' => C.same _ fun h =>
    h.elim (fun h => lowF o h8 ho (A.mem.push_low T h)) fun h =>
      A.mem.slot_off T ho (show 112 + 8 ≤ 520 by decide) (by omega) (by rwa [fr_base])
  have H1 : SrcIn X s1.data.dmem := A.mem.move T C.kept (hs1.mono fun q hq => .inr hq)
  have hS1 : SrcStageAt X.y X.D.mem s1.data.dmem X.scr bl t := B.stage.move C.same fun q hq h =>
    A.mem.off T (.inr (g3 q hq)) (h.elim (fun h => low q (A.mem.push_low T h)) (p112 q))
  have ht : t < X.y.gp.step := (hx 0 hR0).task
  have hxl := srcWords_length X.y X.D.mem bl t
  have hxs := hS1.words hok T.win_map (hx 0 hR0).lo (hx 0 hR0).hi ht g4
  refine (srcLayers_run (xs := X.y.srcWords X.D.mem bl t) (src := none) hL T H1 (hx 0 hR0) C.toAtCallW hxl hxs
    (fun q hq => g3 q (by rwa [hxl] at hq)) rfl g7 fun i hi l => srcWords_lanes hi).bindR fun s2 h => ?_
  rcases h with h | R
  · exact .done _ (.inl h)
  have hs2 : SameOutside st.data.dmem s2.data.dmem fun q => InWords (X.γ.tok X.c.worker) q ∨
      scratchRet X.m0 X.D.S q := fun q hq => (R.same q fun h => hq (h.imp (g3 q) (low q))).trans (hs1 q hq)
  have hk2 : Kept st.data.dmem s2.data.dmem := fun q hq => R.kept q (C.kept q hq)
  have f2 : ∀ o, 8 ≤ o → o < 520 → s2.data.dmem.get? (fr X.m0 o) = s1.data.dmem.get? (fr X.m0 o) :=
    fun o h8 ho => R.same _ fun h => h.elim (fun h => A.mem.off T (.inr (g3 _ h)) (fr_stk h0 (by omega) ho))
      (lowF o h8 ho)
  have H2 : SrcIn X s2.data.dmem := A.mem.move T hk2 (hs2.mono fun q hq => .inr hq)
  -- the lines of a window with the stream byte
  have hlines : X.y.stream = true → X.y.gp.numNtts = 8 * (X.y.gp.numNtts / 8) ∧ 0 < X.y.gp.numNtts / 8 ∧
      X.y.winGroup / 8 = X.y.gp.numNtts / 8 * 2 ^ X.y.gp.g := fun hy => by
    have h8 := T.win.eight hy
    have hn := T.win.pos
    have e8 : X.y.gp.numNtts = 8 * (X.y.gp.numNtts / 8) := by omega
    refine ⟨e8, by omega, ?_⟩
    have e : X.y.winGroup = 8 * (X.y.gp.numNtts / 8 * 2 ^ X.y.gp.g) := by
      show 2 ^ X.y.gp.g * X.y.gp.numNtts = _
      rw [Nat.mul_comm (2 ^ X.y.gp.g), ← Nat.mul_assoc 8, ← e8]
    rw [e, Nat.mul_div_cancel_left _ (by decide)]
  have slot2 : ∀ {o v : Nat}, 8 ≤ o ∧ o + 8 ≤ 520 → (o + 8 ≤ 112 ∨ 120 ≤ o) → WordAt st.data.dmem (fr X.m0 o) 8 v →
      WordAt s2.data.dmem (fr X.m0 o) 8 v := fun ho ho' h => h.of_agree fun j hj => by
    rw [fr_add]
    exact (f2 _ (by omega) (by omega)).trans (f1 _ (by omega) (by omega) (by omega))
  have hal : X.y.stream = true → WordAt s2.data.dmem (fr X.m0 192) 8 0 ∧ WordAt s2.data.dmem (fr X.m0 184) 8
      (X.y.gp.numNtts / 8 * 2 ^ X.y.gp.g) ∧ X.y.gp.numNtts = 8 * (X.y.gp.numNtts / 8) ∧ 0 < X.y.gp.numNtts / 8 ∧
      0 < 2 ^ X.y.gp.g ∧ X.y.gp.numNtts / 8 * 2 ^ X.y.gp.g < 2 ^ 61 := fun hy => by
    obtain ⟨e1, e2, e3⟩ := hlines hy
    have h : WordAt st.data.dmem (fr X.m0 184) 8 (BitVec.ofNat 64 (X.y.winGroup / 8)).toNat :=
      A.word 184 (BitVec.ofNat 64 (X.y.scrLen / 8)) (by simp [winWords])
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), e3] at h
    exact ⟨slot2 (by decide) (.inr (by decide)) (A.loop.scrAl hy), slot2 (by decide) (.inr (by decide)) h, e1, e2, hR0,
      by omega⟩
  refine (repl_back (n := X.y.gp.numNtts) (L := X.y.gp.numNtts / 8) (R := 2 ^ X.y.gp.g) (I := X.y.gp.step) hk T H2
    ((f2 23 (by decide) (by decide)).trans ((f1 23 (by decide) (by decide) (.inl (by decide))).trans A.loop.strm))
    H2.widths.1 hal R.pc R.rsp ((R.regs .r14 rfl).trans (C.r14.trans B.r14))
    ((R.regs .rbx rfl).trans (C.rbx.trans B.rbx)) ((R.regs .r15 rfl).trans C.r15) R.df).bindR fun s3 ⟨F, p1, p2⟩ => ?_
  have hk3 : Kept st.data.dmem s3.data.dmem := fun q hq => by
    rw [F.mem q]
    exact hk2 q hq
  have slot : ∀ {o v : Nat}, 8 ≤ o ∧ o + 8 ≤ 520 → (o + 8 ≤ 112 ∨ 120 ≤ o) → WordAt st.data.dmem (fr X.m0 o) 8 v →
      WordAt s3.data.dmem (fr X.m0 o) 8 v := fun ho ho' h => (slot2 ho ho' h).of_agree fun j _ => F.mem _
  have hcur : WordAt s3.data.dmem (fr X.m0 112) 8 bl := C.cur.of_agree fun j hj => by
    rw [fr_add]
    exact (F.mem _).trans (f2 _ (by omega) (by omega))
  have O : OutAt X t bl X.scr s3 := by
    refine ⟨A.move T (fun q hq => hq) hk3 (fun q hq => (F.mem q).trans (hs2 q hq)) (fun o ho hl => ?_) F.rsp F.df, hx,
      h1, h2, slot (by decide) (.inr (by decide)) B.words.first, slot (by decide) (.inl (by decide)) B.words.idx, hcur,
      slot (by decide) (.inl (by decide)) B.words.width, slot (by decide) (.inl (by decide)) B.words.row, g3, g4,
      fun i hi j hj => (F.mem _).trans (R.rows i hi j hj)⟩
    unfold LoopOff at hl
    exact (F.mem _).trans ((f2 o (by omega) ho).trans (f1 o (by omega) ho (by omega)))
  have G : OutRegsR X s3 := ⟨F.r13.trans ((R.regs .r13 rfl).trans (C.r13.trans B.r13)),
    F.r14.trans (by rw [Nat.mul_comm]), F.r15.trans ((R.regs .r15 rfl).trans C.r15),
    slot (by decide) (.inl (by decide)) B.words.rows⟩
  have w72 : WordAt s3.data.dmem (fr X.m0 72) 8 X.scr.toNat :=
    slot (by decide) (.inl (by decide)) (A.word 72 X.scr (by simp [winWords, SrcCx.scr]))
  have w104 : WordAt s3.data.dmem (fr X.m0 104) 8 X.y.winGroup := by
    have h := A.scr_word T
    rw [Nat.mul_comm] at h
    exact slot (by decide) (.inl (by decide)) h
  cases hy : X.y.stream with
  | false => exact Eventually.monoR (repl_plain_run hk T O G hy w104 w72 (p1 hy)) fun s e => .inr ⟨_, e⟩
  | true =>
    obtain ⟨⟨i0, hi0, hpc⟩, r1, r2, r3⟩ := p2 hy
    refine Eventually.monoR (repl_streamed_run hk T O G hy (hlines hy).1 w72 (i0 := i0 + 1) ?_ hpc r1 r2 r3)
      fun s e => .inr ⟨_, e⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi0 ⊢
    omega

/-- **A block of a task**, from its head (196) to its end (189). -/
theorem repl_block_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (hL : RunLayersWide N0)
    (T : SrcOk X N0) (h1 : X.c.start ≤ t) (h2 : t < X.c.stop) (hlo : X.y.gp.firstBlock ≤ bl) (hhi : bl < X.top)
    (B : AtBlockR X k t (bl + 1) st) : X.Run (fun s => X.D.stop s ∨ ∃ d, EndAt X k 189 t bl d s) st := by
  have ht : t < X.y.gp.step := by
    have := T.co.2.1
    rw [T.tasks] at this
    omega
  have hx : ∀ j < 2 ^ X.y.gp.g, RowIx X.y bl t j := fun j hj => ⟨hlo, hhi, ht, hj⟩
  have hbl : bl + 1 < 2 ^ 64 := ProverX64V3Clmul.Trace.lt_of_wordAt B.cur
  have hf := ((hx 0 (Nat.two_pow_pos _)).at' T.site.gpOk).1
  rw [Nat.mul_comm X.y.gp.B] at hf
  refine (repl_div hk T B).bindR fun s1 ⟨i, hi, hpc1, D⟩ => ?_
  refine (repl_go hi hk T (by omega) hf hpc1 D).bindR fun s2 G => ?_
  refine (repl_gather hk T h1 h2 hlo hhi G).bindR fun s3 C => ?_
  exact repl_group_run hk hL T hx h1 h2 hbl C

/-- **The blocks of a task**, from its block `fb + n` down to the window's first one. -/
theorem repl_blocks_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (hL : RunLayersWide N0)
    (T : SrcOk X N0) (h1 : X.c.start ≤ t) (h2 : t < X.c.stop) : ∀ (n : Nat) (st : MachineState),
      X.y.gp.firstBlock + n < X.top → AtBlockR X k t (X.y.gp.firstBlock + n + 1) st →
      X.Run (fun s => X.D.stop s ∨ AtBorder X k 160 t X.y.gp.firstBlock s) st := by
  intro n
  induction n with
  | zero =>
    intro st hn B
    refine (repl_block_run hk hL T h1 h2 (Nat.le_refl _) hn B).bindR fun s h => ?_
    rcases h with h | ⟨d, E⟩
    · exact .done _ (.inl h)
    · exact Eventually.monoR (repl_next hk T E) fun s' h => .inr (h.2 rfl)
  | succ n ih =>
    intro st hn B
    refine (repl_block_run hk hL T h1 h2 (Nat.le_add_right _ _) hn B).bindR fun s h => ?_
    rcases h with h | ⟨d, E⟩
    · exact .done _ (.inl h)
    · exact (repl_next hk T E).bindR fun s' h => ih s' (by omega) (h.1 (by omega))

/-- **A task**, from its head (166) to its end (160), for replicas. -/
theorem repl_task_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (hL : RunLayersWide N0)
    (T : SrcOk X N0) : TaskRun X k := by
  intro t st h1 h2 B
  have A := B.at'
  have hb : 0 < X.y.nBlocks :=
    Nat.div_pos (Nat.le_of_dvd T.held T.site.gpOk.held) (block_pos (gp := X.y.gp))
  obtain ⟨h0, h560⟩ := A.mem.stack T
  refine (toRun (task_jump hk (fun h => by cases h) h0 (by omega) (fun q hq => A.mem.stk_map hq) A.mem.inv
    (A.mem.reads T) ⟨B.pc, A.rsp, A.df, B.r15, rfl, A.loop, A.mem.scr⟩ (fun q hq => (SrcCx.stk_acc hq).1)
    fun q hq => (SrcCx.stk_acc hq).2)).bindR fun s1 J => ?_
  have hF : FrameOnly X.m0 st.data.dmem s1.data.dmem := ⟨fun q hq => by
    rw [J.mem q]
    exact hq, fun q _ => J.mem q⟩
  have A1 : SrcAt X t X.top s1 := A.frame T hF (A.task.move hF (A.mem.cell_frame T) J.rsp J.df
    (A.loop.move fun o _ _ => J.mem _))
  refine (repl_start hk T hb J.pc A1 J.r15).bindR fun s2 C => ?_
  have e : X.top = X.y.gp.firstBlock + (X.y.nBlocks - 1) + 1 := by
    unfold SrcCx.top
    omega
  rw [e] at C
  exact repl_blocks_run hk hL T h1 h2 (X.y.nBlocks - 1) s2 (by omega) C

end

/-! ## Each source in the window -/

/-- **The tasks run**, for each source in the window. -/
theorem task_runs [Host] {κ : SrcKind} [h : κ.Win] {N0 k : Nat}
    (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (hL : RunLayersWide N0) (X : SrcCx κ)
    (T : SrcOk X N0) : TaskRun X k := by
  cases κ with
  | lanes => exact absurd rfl h.ne
  | inPlace => exact src_task_run hk hL T
  | replicas => exact repl_task_run hk hL T

section
variable [Host] {rt : Runtime} {S T off : Nat} {tbs : Nat → BitVec 64} {job : Job} {cell wp : BitVec 64} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64}
  {J₀ I stop : MachineState → Prop} {k ka kf kr N0 : Nat} {κ : SrcKind} [κ.Win] {y : GJob κ}

/-- **A dispatch of the job of a pass on the window**, from its opening to the end of the site's wait. -/
theorem dispatch_win (hd : DrainSpecMachine rt S cell off)
    (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop)
    (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (hL : RunLayersWide N0)
    (hgp : y.gp.Ok) (hg : y.gp.g ≤ 18) (hfit : y.need ≤ 2 ^ 58) (hroom : rt.budget + 640 ≤ S)
    (hn : y.winLen ≤ 2 ^ 64) (hm : Mapped m.dmem y.w y.winLen)
    (hstop : ∀ st, ClaimStop (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) st → stop st)
    (hS : ∀ stk mem, ProverAsm.Runtime.Placed S T stk σ m mem →
      SrcSite (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) y N0) :
    Eventually (step1 Host.exe) (fun st => stop st ∨ st.pc = out ∧ I st ∧
      (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T job 0 y.eff (CellsLate σ wp T tbs off) rt σ tbs off lines m
        { m with dmem := st.data.dmem } σ' lines') ∧ Woken T wp σ.thr m.dmem st.data.dmem) o :=
  dispatch_src hd hA hk hkr hka hkf (fun short => @task_runs (Host.because short) _ _ _ _ hk hL) hgp hg hfit hroom hn hm hstop hS

end

end

#guard_axioms repl_block_run
#guard_axioms task_runs
#guard_axioms dispatch_win

end ProverX64V3Clmul.Ntt.GatheredRun
