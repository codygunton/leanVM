module

public import ProverX64V3Clmul.Ntt.GatheredRun.ReplGather
public import ProverX64V3Clmul.Ntt.GatheredRun.SrcLoop
import all ProverX64V3Clmul.Ntt.GatheredRun.ReplWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.SrcOutWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.SrcWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.BlockWalks
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure, for replicas: a block's rows gathered into the scratch

- `AtBlockR`: at a block's head (196). `repl_start`: from the jump through the table (178) to the window's last block.
  `repl_next`: from a block's end (189) to the block before it, or to the end of the task (160).
- `AtRowsR`: at the first row to gather (245). `repl_head`: from a block's head to it.
- `AtCallR`: at the way to `run_layers` (262), the block's rows in the scratch. `repl_gather`: the loop over the rows.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegAlloc

set_option Elab.async false

@[expose] public section

/-- **At a block's head** (196): the blocks from `u` on are done. -/
structure AtBlockR [Host] (X : SrcCx .replicas) (k t u : Nat) (s : MachineState) : Prop where
  pc : s.pc = Host.addrOf (k + 196)
  at' : SrcAt X t u s
  r15 : reg s.data .r15 = X.y.pass
  rcx : reg s.data .rcx = BitVec.ofNat 64 (u - 1)
  first : WordAt s.data.dmem (fr X.m0 160) 8 X.y.gp.firstBlock
  cur : WordAt s.data.dmem (fr X.m0 112) 8 u

/-- **The frame's words in a block**: a block's rows, a row's words, the window's first row, the block. -/
structure BlockWordsR [Kraken.Labels] (X : SrcCx .replicas) (bl : Nat) (d : DataMem) : Prop where
  rows : WordAt d (fr X.m0 24) 8 X.y.gp.B
  width : WordAt d (fr X.m0 40) 8 X.y.gp.numNtts
  row : WordAt d (fr X.m0 48) 8 X.y.gp.firstRow
  idx : WordAt d (fr X.m0 88) 8 bl
  first : WordAt d (fr X.m0 160) 8 X.y.gp.firstBlock
  cur : WordAt d (fr X.m0 112) 8 (bl + 1)

/-- **After the head's division** of the scratch's words by a row's words. -/
structure AtDivR [Host] (X : SrcCx .replicas) (t bl : Nat) (s : MachineState) : Prop where
  at' : SrcAt X t (bl + 1) s
  rcx : reg s.data .rcx = BitVec.ofNat 64 bl
  rdx : reg s.data .rdx = 0#64
  r12 : reg s.data .r12 = BitVec.ofNat 64 (X.y.gp.numNtts * 2 ^ X.y.gp.g)
  r13 : reg s.data .r13 = X.y.w
  r14 : reg s.data .r14 = BitVec.ofNat 64 X.y.gp.numNtts
  rbx : reg s.data .rbx = BitVec.ofNat 64 X.y.gp.step
  rows : WordAt s.data.dmem (fr X.m0 24) 8 X.y.gp.B
  width : WordAt s.data.dmem (fr X.m0 40) 8 X.y.gp.numNtts
  row : WordAt s.data.dmem (fr X.m0 48) 8 X.y.gp.firstRow
  first : WordAt s.data.dmem (fr X.m0 160) 8 X.y.gp.firstBlock
  cur : WordAt s.data.dmem (fr X.m0 112) 8 (bl + 1)

/-- The address of the task's first row in the block, as `GatherEnv` has it. -/
def GJob.rowsX {κ : SrcKind} (y : GJob κ) (bl t : Nat) : BitVec 64 :=
  y.w + BitVec.ofNat 64 (y.gp.numNtts * (t + bl * y.gp.B - y.gp.firstRow) * 8)

/-- **At the first row to gather** (245). -/
structure AtRowsR [Host] (X : SrcCx .replicas) (k t bl : Nat) (s : MachineState) : Prop where
  pc : s.pc = Host.addrOf (k + 245)
  at' : SrcAt X t (bl + 1) s
  words : BlockWordsR X bl s.data.dmem
  r12 : reg s.data .r12 = BitVec.ofNat 64 (X.y.gp.numNtts * 2 ^ X.y.gp.g)
  r13 : reg s.data .r13 = X.scr
  r14 : reg s.data .r14 = BitVec.ofNat 64 X.y.gp.numNtts
  r15 : reg s.data .r15 = X.y.rowsX bl t
  rbx : reg s.data .rbx = BitVec.ofNat 64 (X.y.gp.step * X.y.gp.numNtts * 8)

/-- **The block's rows are in the scratch** (262). -/
structure AtCallR [Host] (X : SrcCx .replicas) (k t bl : Nat) (s : MachineState) : Prop where
  pc : s.pc = Host.addrOf (k + 262)
  at' : SrcAt X t (bl + 1) s
  words : BlockWordsR X bl s.data.dmem
  r13 : reg s.data .r13 = X.y.w
  r14 : reg s.data .r14 = BitVec.ofNat 64 X.y.gp.numNtts
  r15 : reg s.data .r15 = X.y.pass
  rbx : reg s.data .rbx = BitVec.ofNat 64 X.y.gp.step
  stage : SrcStageAt X.y X.D.mem s.data.dmem X.scr bl t

/-- The environment after a call of `memcpy`: the frame, the pass, the word with the window's address. -/
def envBR {κ : SrcKind} (y : GJob κ) (m0 d : MachineData) : Env :=
  { Env.ofMachine d [(fr m0 0, 520), (y.pass, 193), (y.basep, 8)] with roRegions := [1, 2] }

end

public section

variable [Host] {X : SrcCx .replicas} {N0 k t u bl : Nat} {st s : MachineState}

/-! ## From block to block -/

/-- **From the jump through the table to the window's last block.** -/
theorem repl_start (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (T : SrcOk X N0)
    (hB : 0 < X.y.nBlocks) (hpc : st.pc = Host.addrOf (k + 178)) (A : SrcAt X t X.top st)
    (h15 : reg st.data .r15 = X.y.pass) : X.Run (AtBlockR X k t X.top) st := by
  obtain ⟨S0, S1, hw, hs, hr⟩ := wRStart_run
  simp only [regsOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨r1, r2, r3⟩ := hr
  obtain ⟨i1, i2⟩ := A.mem.inv.wblocks
  have l1 := ProverX64V3Clmul.Trace.lt_of_wordAt i1
  have l2 := ProverX64V3Clmul.Trace.lt_of_wordAt i2
  have hb0 : (envHW X.y X.m0 st.data).regions[0]? = some (fr X.m0 0, 520) := rfl
  obtain ⟨hR, hW⟩ := A.mem.envHW_acc (m := st.data) T
  have v1 : (envHW X.y X.m0 st.data).load 1 112 8 = BitVec.ofNat 64 X.y.gp.firstBlock :=
    ProverX64V3Clmul.Trace.eval_load i1
  have v2 : (envHW X.y X.m0 st.data).load 1 120 8 = BitVec.ofNat 64 X.top := ProverX64V3Clmul.Trace.eval_load i2
  refine toRun (walk_thenAcc hk hw (A.mem.envHW_wf T) ⟨trivial, trivial, trivial⟩ hR hW hpc (A.envHW_match h15)
    ⟨?_, ?_, trivial⟩)
  · -- the window has a block
    rintro s ⟨-, hcs, -⟩
    exfalso
    have h : (!((low .W64 ((envHW X.y X.m0 st.data).load 1 112 8)).ult
      (low .W64 ((envHW X.y X.m0 st.data).load 1 120 8)))) = true := hcs.1
    rw [low_W64, low_W64, v1, v2, Bool.not_eq_true'] at h
    have h1 : ¬ (BitVec.ofNat 64 X.y.gp.firstBlock).toNat < (BitVec.ofNat 64 X.top).toNat := of_decide_eq_false h
    have l2 : X.top < 2 ^ 64 := l2
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt l1, Nat.mod_eq_of_lt l2] at h1
    unfold SrcCx.top at h1
    omega
  · rintro s ⟨hm, -, hpc'⟩
    have hm : Match (envHW X.y X.m0 st.data) S1 s.data := hm
    have hF : FrameOnly X.m0 st.data.dmem s.data.dmem := frame_only hm (A.mem.envHW_wf T) hb0 hs
    have hL : WLoop X.y X.m0 (cellOf X.D X.c) X.line t s.data.dmem := A.loop.move fun o ho ho' =>
      frame_kept hm hb0 hs ho (by
        simp only [List.map_cons, List.map_nil, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
        rintro ab (rfl | rfl) <;> simp only <;> omega)
    refine .done _ ⟨hpc', A.frame T hF (A.task.move hF (A.mem.cell_frame T) ((hm.regs .rsp _ r1).trans
      (fr_add X.m0 0 8)) (hm.df.trans A.df) hL), (hm.regs .r15 _ r2).trans (ProverX64V3Clmul.Trace.add_ofInt_zero _),
      (hm.regs .rcx _ r3).trans ?_, ?_, ?_⟩
    · show BinOp.apply .add .W64 ((envHW X.y X.m0 st.data).load 1 120 8) (BitVec.ofNat 64 18446744073709551615) = _
      rw [v2]
      exact dec_add (Nat.lt_of_lt_of_le hB (Nat.le_add_left _ _)) l2
    · have h := frame_word hm hb0 hs List.mem_cons_self (by decide) v1
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt l1] at h
    · have h := frame_word hm hb0 hs (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) v2
      have l2 : X.top < 2 ^ 64 := l2
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt l2] at h

/-- **From the end of the block `bl`**: the head of the block before it, or the end of the task (160) after the
window's first block. -/
theorem repl_next {d : DataMem} (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (T : SrcOk X N0)
    (E : EndAt X k 189 t bl d st) : X.Run (fun s => (X.y.gp.firstBlock < bl → AtBlockR X k t bl s) ∧
      (bl = X.y.gp.firstBlock → AtBorder X k 160 t bl s)) st := by
  obtain ⟨S1, hw, hs, hr⟩ := wRNext_run
  simp only [regsOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨r1, r2, r3⟩ := hr
  have A := E.at'
  obtain ⟨h0, h560⟩ := A.mem.stack T
  have hN : 512 ≤ X.D.S := by omega
  have l1 := ProverX64V3Clmul.Trace.lt_of_wordAt E.first
  have l2 := ProverX64V3Clmul.Trace.lt_of_wordAt E.cur
  have hb0 : (envV X.y X.m0 st.data).regions[0]? = some (fr X.m0 0, 520) := rfl
  have hwf := envV_wf h0 hN (fun q hq => A.mem.stk_map hq) (A.mem.reads T)
  obtain ⟨hR, hW⟩ := envV_acc (Wr := X.Wr) h0 hN (A.mem.reads T) (fun q hq => (SrcCx.stk_acc hq).1)
    fun q hq => (SrcCx.stk_acc hq).2
  have v1 : (envV X.y X.m0 st.data).load 0 160 8 = BitVec.ofNat 64 X.y.gp.firstBlock :=
    frame_load (m0 := X.m0) hb0 E.first
  have v2 : (envV X.y X.m0 st.data).load 0 112 8 = BitVec.ofNat 64 bl := frame_load (m0 := X.m0) hb0 E.cur
  have hcond : cOutW.eval (envV X.y X.m0 st.data) = !decide (X.y.gp.firstBlock < bl) := by
    show (!((low .W64 ((envV X.y X.m0 st.data).load 0 160 8)).ult
      (low .W64 ((envV X.y X.m0 st.data).load 0 112 8)))) = _
    rw [low_W64, low_W64, v1, v2]
    show (!decide ((BitVec.ofNat 64 X.y.gp.firstBlock).toNat < (BitVec.ofNat 64 bl).toNat)) = _
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt l1, Nat.mod_eq_of_lt l2]
  -- what both ends share
  have fin : ∀ s : MachineState, Match (envV X.y X.m0 st.data) S1 s.data → SrcAt X t bl s ∧
      reg s.data .r15 = X.y.pass ∧ (X.y.gp.firstBlock < bl → reg s.data .rcx = BitVec.ofNat 64 (bl - 1)) ∧
      WordAt s.data.dmem (fr X.m0 160) 8 X.y.gp.firstBlock ∧ WordAt s.data.dmem (fr X.m0 112) 8 bl := fun s hm => by
    have hd : ∀ q, s.data.dmem.get? q = st.data.dmem.get? q := fun q =>
      ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf hs fun r hr => absurd hr List.not_mem_nil
    have hF : FrameOnly X.m0 st.data.dmem s.data.dmem := ⟨hm.kept_ro hwf, fun q _ => hd q⟩
    refine ⟨A.frame T hF (A.task.move hF (A.mem.cell_frame T) ((hm.regs .rsp _ r1).trans (fr_add X.m0 0 8))
      (hm.df.trans A.df) (A.loop.move fun o _ _ => hd _)), (hm.regs .r15 _ r2).trans ((frame_load (m0 := X.m0) hb0
        (A.loop.words (32, X.y.pass) (by simp [winWords, keptWords]))).trans (ProverX64V3Clmul.Trace.ofNat_toNat' _)),
      fun hu => (hm.regs .rcx _ r3).trans ?_, E.first.of_agree fun i _ => hd _, E.cur.of_agree fun i _ => hd _⟩
    show BinOp.apply .sub .W64 ((envV X.y X.m0 st.data).load 0 88 8) (BitVec.ofNat 64 1) = _
    rw [frame_load (m0 := X.m0) hb0 E.idx]
    exact ProverX64V3Clmul.Ntt.GatheredRun.sub_ofNat (by omega)
  refine toRun (walk_thenAcc hk hw hwf ⟨trivial, trivial, trivial⟩ hR hW E.pc (envV_match A.task) ⟨?_, ?_, trivial⟩)
  · rintro s ⟨hm, hcs, hpc'⟩
    obtain ⟨f1, f2, -, -, -⟩ := fin s hm
    have h : (!decide (X.y.gp.firstBlock < bl)) = true := hcond.symm.trans hcs.1
    rw [Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact .done _ ⟨fun h' => absurd h' h, fun _ => ⟨hpc', f1, f2, fun h => absurd rfl h⟩⟩
  · rintro s ⟨hm, hcs, hpc'⟩
    obtain ⟨f1, f2, f3, f4, f5⟩ := fin s hm
    have h : (!decide (X.y.gp.firstBlock < bl)) = false := hcond.symm.trans hcs.1
    rw [Bool.not_eq_false', decide_eq_true_eq] at h
    exact .done _ ⟨fun _ => ⟨hpc', f1, f2, f3 h, f4, f5⟩, fun h' => absurd h (by omega)⟩

/-! ## The head of a block -/

/-- The scratch's words in the frame, `n` words a row. -/
theorem SrcAt.scr_word (T : SrcOk X N0) (A : SrcAt X t u st) :
    WordAt st.data.dmem (fr X.m0 104) 8 (X.y.gp.numNtts * 2 ^ X.y.gp.g) := by
  have h : WordAt st.data.dmem (fr X.m0 104) 8 (BitVec.ofNat 64 X.y.scrLen).toNat :=
    A.loop.words (104, BitVec.ofNat 64 X.y.scrLen) (by simp [winWords])
  have hlt := (A.mem.groups T).2.2.2.2.2.2
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
  rw [Nat.mul_comm]
  exact h

/-- **From a block's head past its division**: the directives after it are 219 and 229. -/
theorem repl_div (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (T : SrcOk X N0)
    (B : AtBlockR X k t (bl + 1) st) :
    X.Run (fun s => ∃ i ∈ [218, 228], s.pc = Host.addrOf (k + (i + 1)) ∧ AtDivR X t bl s) st := by
  obtain ⟨S0, S1, S2, hw, ⟨z1, r1⟩, z2, r2⟩ := wRHead_run
  simp only [headRegsR, regsOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq] at r1 r2
  have A := B.at'
  have hn0 := T.win.pos
  obtain ⟨-, i2, -, i4, i5⟩ := A.mem.inv.wtask
  have i6 : WordAt st.data.dmem (X.y.pass + BitVec.ofNat 64 96) 8 X.y.gp.numNtts := A.mem.pword 6 96 _ rfl
  have i7 : WordAt st.data.dmem (X.y.pass + BitVec.ofNat 64 136) 8 X.y.gp.step := A.mem.pword 11 136 _ rfl
  have ib : WordAt st.data.dmem X.y.basep 8 X.y.w.toNat :=
    ProverAsm.Bus.X64.wordAt_of_usizeAt A.mem.inv.1.2.2.2.2.1
  have hsc := A.scr_word T
  have hnR := ProverX64V3Clmul.Trace.lt_of_wordAt hsc
  have hn := ProverX64V3Clmul.Trace.lt_of_wordAt i6
  have hb0 : (envHW X.y X.m0 st.data).regions[0]? = some (fr X.m0 0, 520) := rfl
  have hwf := A.mem.envHW_wf (m := st.data) T
  obtain ⟨hR, hW⟩ := A.mem.envHW_acc (m := st.data) T
  have vn : rowS.eval (envHW X.y X.m0 st.data) = BitVec.ofNat 64 X.y.gp.numNtts :=
    ProverX64V3Clmul.Trace.eval_load i6
  have vs : (envHW X.y X.m0 st.data).load 0 104 8 = BitVec.ofNat 64 (X.y.gp.numNtts * 2 ^ X.y.gp.g) :=
    frame_load (m0 := X.m0) hb0 hsc
  have vw : (envHW X.y X.m0 st.data).load 3 0 8 = X.y.w := (ProverX64V3Clmul.Trace.eval_load (by
    show WordAt st.data.dmem (X.y.basep + BitVec.ofNat 64 0) 8 X.y.w.toNat
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact ib)).trans (ProverX64V3Clmul.Trace.ofNat_toNat' _)
  have t1 : cNoRowW.eval (envHW X.y X.m0 st.data) = false := cZeroO_eval vn hn0 hn
  have t2 := cThinO_eval (x := .load 0 104 8) vs vn hnR hn
  -- from a division on
  have go : ∀ {w' : Width} {i : Nat} {S' : SState} {ax : Sym} {s1 : MachineState}, (w' = .W32 ∨ w' = .W64) →
      i ∈ [218, 228] → ProverX64V3Clmul.Ntt.RunClosure0.code[i]? = some (divDir w' .r14) →
      X.y.gp.numNtts * 2 ^ X.y.gp.g < 2 ^ w'.bits → X.y.gp.numNtts < 2 ^ w'.bits →
      Match (envHW X.y X.m0 st.data) S' s1.data → slotsOk 520 [] headSlotsR S' = true →
      (S'.reg .rsp = some (.ptr 0 8) ∧ S'.reg .rax = some ax ∧ S'.reg .rdx = some (.lit 0) ∧
        S'.reg .rcx = some (.reg .rcx) ∧ S'.reg .r14 = some rowS ∧ S'.reg .r13 = some (.load 3 0 8) ∧
        S'.reg .rbx = some (.load 1 136 8) ∧ S'.reg .r12 = some (.load 0 104 8)) →
      ax.eval (envHW X.y X.m0 st.data) = BitVec.ofNat 64 (X.y.gp.numNtts * 2 ^ X.y.gp.g) →
      s1.pc = Host.addrOf (k + i) → Eventually (step1Acc X.Rd X.Wr Host.exe) (fun s => ∃ i ∈ [218, 228],
        s.pc = Host.addrOf (k + (i + 1)) ∧ AtDivR X t bl s) s1 := by
    intro w' i S' ax s1 hw' hi hc h1 h2 hm hs ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ hax hpc1
    have hF1 : FrameOnly X.m0 st.data.dmem s1.data.dmem := frame_only hm hwf hb0 hs
    refine (div_reg hk hw' hc hn0 h1 h2 hpc1 ((hm.regs .rax _ g2).trans hax) (hm.regs .rdx _ g3)
      ((hm.regs .r14 _ g5).trans vn)).monoR fun s2 ⟨hpc2, _, hdx, hkeep, hdf2, hd⟩ => ?_
    have hF : FrameOnly X.m0 st.data.dmem s2.data.dmem := ⟨fun q hq => by
      rw [hd q]
      exact hF1.kept q hq, fun q hq => (hd q).trans (hF1.same q hq)⟩
    have hkp : ∀ o, o < 520 → ((o < 24 ∨ 32 ≤ o) ∧ (o < 40 ∨ 56 ≤ o)) →
        s2.data.dmem.get? (fr X.m0 o) = st.data.dmem.get? (fr X.m0 o) := fun o ho ho' =>
      (hd _).trans (frame_kept hm hb0 hs ho (by
        simp only [headSlotsR, List.map_cons, List.map_nil, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
        rintro ab (rfl | rfl | rfl) <;> simp only <;> omega))
    have wr : ∀ (o v : Nat) (e : Sym), (o, e) ∈ headSlotsR → o + 8 ≤ 520 → v < 2 ^ 64 →
        e.eval (envHW X.y X.m0 st.data) = BitVec.ofNat 64 v → WordAt s2.data.dmem (fr X.m0 o) 8 v :=
      fun o v e hmem ho hv he => by
        have h := frame_word hm hb0 hs hmem ho he
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at h
        exact h.of_agree fun j _ => hd _
    have keep : ∀ {o v : Nat}, o + 8 ≤ 520 → 56 ≤ o → WordAt st.data.dmem (fr X.m0 o) 8 v →
        WordAt s2.data.dmem (fr X.m0 o) 8 v := fun {o v} ho h56 h => h.of_agree fun j hj => by
      rw [fr_add]
      exact hkp _ (by omega) (by omega)
    refine ⟨i, hi, hpc2, A.frame T hF (A.task.move hF (A.mem.cell_frame T)
      ((hkeep _ (by decide) (by decide)).trans ((hm.regs .rsp _ g1).trans (fr_add X.m0 0 8)))
      (hdf2.trans (hm.df.trans A.df)) (A.loop.move fun o ho ho' => hkp o ho (by omega))),
      (hkeep _ (by decide) (by decide)).trans ((hm.regs .rcx _ g4).trans B.rcx), ?_,
      (hkeep _ (by decide) (by decide)).trans ((hm.regs .r12 _ g8).trans vs),
      (hkeep _ (by decide) (by decide)).trans ((hm.regs .r13 _ g6).trans vw),
      (hkeep _ (by decide) (by decide)).trans ((hm.regs .r14 _ g5).trans vn),
      (hkeep _ (by decide) (by decide)).trans ((hm.regs .rbx _ g7).trans (ProverX64V3Clmul.Trace.eval_load i7)),
      wr 24 _ (.load 1 128 8) (by simp [headSlotsR]) (by decide) (ProverX64V3Clmul.Trace.lt_of_wordAt i2)
        (ProverX64V3Clmul.Trace.eval_load i2),
      wr 40 _ (.load 2 16 8) (by simp [headSlotsR]) (by decide) hn (ProverX64V3Clmul.Trace.eval_load i4),
      wr 48 _ (.load 2 24 8) (by simp [headSlotsR]) (by decide) (ProverX64V3Clmul.Trace.lt_of_wordAt i5)
        (ProverX64V3Clmul.Trace.eval_load i5), keep (by decide) (by decide) B.first,
      keep (by decide) (by decide) B.cur⟩
    rw [hdx, Nat.mul_mod_right]
  refine toRun (walk_thenAcc hk hw hwf ⟨trivial, trivial, trivial, trivial⟩ hR hW B.pc (A.envHW_match B.r15)
    ⟨?_, ?_, ?_, trivial⟩)
  · rintro s1 ⟨-, hcs, -⟩
    exact absurd (t1.symm.trans hcs.1) Bool.false_ne_true
  · rintro s1 ⟨hm, hcs, hpc1⟩
    obtain ⟨l1, l2⟩ := of_decide_eq_true (t2.symm.trans hcs.1)
    refine go (.inl rfl) (by simp) code_divR.2.1 l1 l2 hm z1 r1 ?_ hpc1
    show UnOp.apply .trunc .W32 ((envHW X.y X.m0 st.data).load 0 104 8) = _
    rw [vs]
    exact ProverAsm.Commit.X64.Absorb.trunc32_apply l1
  · rintro s1 ⟨hm, -, hpc1⟩
    exact go (.inr rfl) (by simp) code_divR.1 hnR hn hm z2 r2 vs hpc1

/-- **From the division to the first row.** -/
theorem repl_go {i : Nat} (hi : i ∈ [218, 228]) (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (T : SrcOk X N0) (hbl : bl < 2 ^ 64) (hf : X.y.gp.firstRow ≤ t + bl * X.y.gp.B)
    (hpc : st.pc = Host.addrOf (k + (i + 1))) (B : AtDivR X t bl st) : X.Run (AtRowsR X k t bl) st := by
  have A := B.at'
  obtain ⟨h0, h560⟩ := A.mem.stack T
  have hN : 512 ≤ X.D.S := by omega
  have hn0 := T.win.pos
  have hR0 : 0 < 2 ^ X.y.gp.g := Nat.two_pow_pos _
  have hnR := ProverX64V3Clmul.Trace.lt_of_wordAt (A.scr_word T)
  have hn1 : X.y.gp.numNtts * 1 ≤ X.y.gp.numNtts * 2 ^ X.y.gp.g := Nat.mul_le_mul_left _ hR0
  have hb0 : (envV X.y X.m0 st.data).regions[0]? = some (fr X.m0 0, 520) := rfl
  have hwf := envV_wf h0 hN (fun q hq => A.mem.stk_map hq) (A.mem.reads T)
  obtain ⟨hR, hW⟩ := envV_acc (Wr := X.Wr) h0 hN (A.mem.reads T) (fun q hq => (SrcCx.stk_acc hq).1)
    fun q hq => (SrcCx.stk_acc hq).2
  have load : ∀ {o v : Nat}, WordAt st.data.dmem (fr X.m0 o) 8 v → (envV X.y X.m0 st.data).load 0 o 8 =
      BitVec.ofNat 64 v := fun h => frame_load (m0 := X.m0) hb0 h
  have hleft : leftR.eval (envV X.y X.m0 st.data) = BitVec.ofNat 64 (X.y.gp.numNtts * 2 ^ X.y.gp.g) := by
    show BinOp.apply .sub .W64 (reg st.data .r12) (reg st.data .rdx) = _
    rw [B.r12, B.rdx]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact BitVec.sub_zero _
  have t64 : (cAtMostO (.reg .r14) leftR).eval (envV X.y X.m0 st.data) = true :=
    (le_test (m := X.y.gp.numNtts) (n := 2 ^ X.y.gp.g) hn0 (by omega) hnR B.r14 hleft).mpr hR0
  have t32 : (cAboveO .r14 leftR).eval (envV X.y X.m0 st.data) = false := cAboveO_eval B.r14 hleft hn0 hR0 hnR
  -- the leaf
  have fin : ∀ (S : SState) (s : MachineState), Match (envV X.y X.m0 st.data) S s.data →
      slotsOk 520 [] [(88, .reg .rcx)] S = true → regsOk goRegsR S = true → s.pc = Host.addrOf (k + 245) →
      AtRowsR X k t bl s := fun S s hm hs hr hpc' => by
    simp only [goRegsR, regsOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hr
    have hF : FrameOnly X.m0 st.data.dmem s.data.dmem := frame_only hm hwf hb0 hs
    have hkp : ∀ o, o < 520 → (o < 88 ∨ 96 ≤ o) → s.data.dmem.get? (fr X.m0 o) = st.data.dmem.get? (fr X.m0 o) :=
      fun o ho ho' => frame_kept hm hb0 hs ho (by
        simp only [List.map_cons, List.map_nil, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
        rintro ab rfl
        simp only
        omega)
    have keep : ∀ {o v : Nat}, o + 8 ≤ 520 → (o + 8 ≤ 88 ∨ 96 ≤ o) → WordAt st.data.dmem (fr X.m0 o) 8 v →
        WordAt s.data.dmem (fr X.m0 o) 8 v := fun {o v} ho h56 h => h.of_agree fun j hj => by
      rw [fr_add]
      exact hkp _ (by omega) (by omega)
    refine ⟨hpc', A.frame T hF (A.task.move hF (A.mem.cell_frame T) ((hm.regs .rsp _ g1).trans (fr_add X.m0 0 8))
      (hm.df.trans A.df) (A.loop.move fun o ho ho' => hkp o ho (by omega))),
      ⟨keep (by decide) (.inl (by decide)) B.rows, keep (by decide) (.inl (by decide)) B.width,
        keep (by decide) (.inl (by decide)) B.row, ?_, keep (by decide) (.inr (by decide)) B.first,
        keep (by decide) (.inr (by decide)) B.cur⟩, (hm.regs .r12 _ g2).trans hleft, (hm.regs .r13 _ g4).trans ?_,
      (hm.regs .r14 _ g3).trans B.r14, (hm.regs .r15 _ g5).trans ?_, (hm.regs .rbx _ g6).trans ?_⟩
    · have h := frame_word hm hb0 hs List.mem_cons_self (by decide) (v := BitVec.ofNat 64 bl) B.rcx
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbl] at h
    · exact (load (A.loop.words (72, X.scr) (by simp [winWords, SrcCx.scr]))).trans
        (ProverX64V3Clmul.Trace.ofNat_toNat' _)
    · show BinOp.apply .add .W64 (reg st.data .r13) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64
        (BinOp.apply .sub .W64 (BinOp.apply .add .W64 ((envV X.y X.m0 st.data).load 0 64 8)
          (BinOp.apply .mul .W64 ((envV X.y X.m0 st.data).load 0 24 8) (reg st.data .rcx)))
            ((envV X.y X.m0 st.data).load 0 48 8)) ((envV X.y X.m0 st.data).load 0 40 8)) (BitVec.ofNat 64 8)) = _
      have hf' : X.y.gp.firstRow ≤ t + X.y.gp.B * bl := by rwa [Nat.mul_comm X.y.gp.B]
      rw [load A.loop.task, load B.rows, load B.row, load B.width, B.rcx, B.r13, mul_apply,
        ProverX64V3Clmul.Trace.add_apply (BitVec.ofNat 64 t), ← BitVec.ofNat_add,
        ProverX64V3Clmul.Ntt.GatheredRun.sub_ofNat hf', mul_apply, mul_apply, ProverX64V3Clmul.Trace.add_apply]
      unfold GJob.rowsX
      rw [Nat.mul_comm X.y.gp.B bl, Nat.mul_comm (t + bl * X.y.gp.B - X.y.gp.firstRow)]
    · show BinOp.apply .shl .W64 (BinOp.apply .mul .W64 (reg st.data .rbx) (reg st.data .r14)) (BitVec.ofNat 64 3) = _
      rw [B.rbx, B.r14, mul_apply, shl3_apply]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · obtain ⟨S0, S1, hw, hs, hr⟩ := wRGo64_run
    refine toRun (walk_thenAcc hk hw hwf ⟨trivial, trivial, trivial⟩ hR hW hpc (envV_match A.task) ⟨?_, ?_, trivial⟩)
    · rintro s ⟨hm, -, hpc'⟩
      exact .done _ (fin S0 s hm hs hr hpc')
    · rintro s ⟨-, hcs, -⟩
      exact absurd (hcs.1.symm.trans t64) Bool.false_ne_true
  · obtain ⟨S0, S1, hw, hs, hr⟩ := wRGo32_run
    refine toRun (walk_thenAcc hk hw hwf ⟨trivial, trivial, trivial⟩ hR hW hpc (envV_match A.task) ⟨?_, ?_, trivial⟩)
    · rintro s ⟨-, hcs, -⟩
      exact absurd (t32.symm.trans hcs.1) Bool.false_ne_true
    · rintro s ⟨hm, -, hpc'⟩
      exact .done _ (fin S1 s hm hs hr hpc')

/-! ## The rows -/

/-- **From the return of the call for row `i`**: to the next row, or to the way to `run_layers`. Memory does not
change. -/
theorem repl_row_back {i : Nat} (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (T : SrcOk X N0)
    {d0 : DataMem} {x s0 : BitVec 64} {I S : Nat} (hi : i < 2 ^ X.y.gp.g) (A : SrcAt X t u st)
    (hpc : st.pc = Host.addrOf (k + 253)) (B : RRet d0 x s0 (fr X.m0 0) (2 ^ X.y.gp.g) X.y.gp.numNtts I S i st.data) :
    X.Run (fun s => (∀ q, s.data.dmem.get? q = st.data.dmem.get? q) ∧ reg s.data .rsp = fr X.m0 0 + 8#64 ∧
      s.data.df = false ∧ (i + 1 < 2 ^ X.y.gp.g → s.pc = Host.addrOf (k + 245) ∧
        RRow d0 x s0 (fr X.m0 0) (2 ^ X.y.gp.g) X.y.gp.numNtts I S (i + 1) s.data) ∧
      (i + 1 = 2 ^ X.y.gp.g → s.pc = Host.addrOf (k + 262) ∧ reg s.data .r13 = X.y.w ∧ reg s.data .r15 = X.y.pass ∧
        reg s.data .r14 = BitVec.ofNat 64 X.y.gp.numNtts ∧ reg s.data .rbx = BitVec.ofNat 64 X.y.gp.step)) st := by
  obtain ⟨S0, S1, hw, ⟨z0, r0⟩, z1, r1⟩ := wRRowBack_run
  simp only [regsOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at r0 r1
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := r0
  obtain ⟨e1, e2, e3, e4, e5⟩ := r1
  obtain ⟨h0, h560⟩ := A.mem.stack T
  have hN : 512 ≤ X.D.S := by omega
  have hn0 := T.win.pos
  have E := A.mem.reads T
  have hfs : ∀ q, InRange (fr X.m0 0) 520 q → scratchRet X.m0 X.D.S q := fun q hq => frame_in h0 hN hq
  have hb0 : (envBR X.y X.m0 st.data).regions[0]? = some (fr X.m0 0, 520) := rfl
  have hwf : (envBR X.y X.m0 st.data).WFRo := by
    refine Env.wf_of_ro ⟨⟨fun i hi => A.mem.stk_map (hfs _ (ProverAsm.Runtime.inRange_ofLt hi)), frame_nw h0 hN⟩,
      E.pass, E.base, trivial⟩ fun r r' x x' n n' hr hne h1 h2 => ?_
    have h3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have h4 : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr : r ∉ [1, 2] := hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain rfl : r = 0 := by omega
    cases h1
    rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl
    · cases h2
      exact frame_apart h0 hN (by decide) fun q hq => (E.off q (.inl hq)).1
    · cases h2
      exact frame_apart h0 hN (by decide) fun q hq => (E.off q (.inr (.inr (.inl hq)))).1
  have word : ∀ w ∈ winWords X.y X.m0 (cellOf X.D X.c) X.line, (envBR X.y X.m0 st.data).load 0 w.1 8 = w.2 :=
    fun w hw => (frame_load (m0 := X.m0) hb0 (A.loop.words w hw)).trans (ProverX64V3Clmul.Trace.ofNat_toNat' _)
  have hm0 : Match (envBR X.y X.m0 st.data) sBackR st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨B.rsp, trivial⟩ trivial trivial ⟨?_, ?_, trivial⟩
    · show (envBR X.y X.m0 st.data).load 0 32 8 = X.y.pass + BitVec.ofInt 64 0
      rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
      exact word (32, X.y.pass) (by simp [winWords, keptWords])
    · show (envBR X.y X.m0 st.data).load 0 200 8 = X.y.basep + BitVec.ofInt 64 0
      rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
      exact word (200, X.y.basep) (by simp [winWords, keptWords])
  have hnR := ProverX64V3Clmul.Trace.lt_of_wordAt (A.scr_word T)
  have hle : X.y.gp.numNtts * (2 ^ X.y.gp.g - (i + 1)) ≤ X.y.gp.numNtts * 2 ^ X.y.gp.g :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hn1 : X.y.gp.numNtts * 1 ≤ X.y.gp.numNtts * 2 ^ X.y.gp.g := Nat.mul_le_mul_left _ (Nat.two_pow_pos _)
  have hcond : (cAtMostO (.reg .r14) (.reg .r12)).eval (envBR X.y X.m0 st.data) = true ↔ i + 1 < 2 ^ X.y.gp.g := by
    have e : (cAtMostO (.reg .r14) (.reg .r12)).eval (envBR X.y X.m0 st.data) = ((low .W64 (reg st.data .r14)).ult
      (low .W64 (reg st.data .r12)) || low .W64 (reg st.data .r14) == low .W64 (reg st.data .r12)) := rfl
    rw [e, le_test (m := X.y.gp.numNtts) (n := 2 ^ X.y.gp.g - (i + 1)) hn0 (by omega) (by omega) B.r14 B.r12]
    omega
  have hd : ∀ {S : SState} {s : MachineState}, Match (envBR X.y X.m0 st.data) S s.data →
      ProverX64V3Clmul.Trace.writesIn [] S = true → ∀ q, s.data.dmem.get? q = st.data.dmem.get? q :=
    fun hm hz q => ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf hz fun r hr => absurd hr List.not_mem_nil
  refine toRun (walk_thenAcc hk hw hwf ⟨trivial, trivial, trivial⟩ (fun r a n hb j hj => ?_)
    (fun r a n hb hr j hj => ?_) hpc hm0 ⟨?_, ?_, trivial⟩)
  · rcases r with _ | _ | _ | r
    · cases hb
      exact (SrcCx.stk_acc (hfs _ (ProverAsm.Runtime.inRange_ofLt hj))).1
    · cases hb
      exact (E.off _ (.inl (ProverAsm.Runtime.inRange_ofLt hj))).2
    · cases hb
      exact (E.off _ (.inr (.inr (.inl (ProverAsm.Runtime.inRange_ofLt hj))))).2
    · simp [envBR, Env.ofMachine] at hb
  · have hr : r ∉ [1, 2] := hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rcases r with _ | r
    · cases hb
      exact (SrcCx.stk_acc (hfs _ (ProverAsm.Runtime.inRange_ofLt hj))).2
    · have h3 : r + 1 < 3 := (List.getElem?_eq_some_iff.mp hb).1
      omega
  · rintro s ⟨hm, hcs, hpc'⟩
    have hm : Match (envBR X.y X.m0 st.data) S0 s.data := hm
    have hlt := hcond.mp hcs.1
    have hds := hd hm z0
    refine .done _ ⟨hds, hm.regs .rsp _ g1, hm.df.trans B.df, fun _ => ⟨hpc', hm.regs .rsp _ g1,
      (hm.regs .r12 _ g4).trans B.r12, (hm.regs .r13 _ g3).trans ?_, (hm.regs .r14 _ g5).trans B.r14,
      (hm.regs .r15 _ g2).trans ?_, (hm.regs .rbx _ g6).trans B.rbx, hm.df.trans B.df,
      fun i' hi' j hj => (hds _).trans (B.mem.done i' hi' j hj), fun q hq => (hds q).trans (B.mem.same q hq),
      fun q hq => by
        rw [hds q]
        exact B.mem.kept q hq⟩, fun h => absurd hlt (by omega)⟩
    · show BinOp.apply .add .W64 (reg st.data .rbp) (reg st.data .r13) = _
      rw [ProverX64V3Clmul.Trace.add_apply, B.rbp, B.r13, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add,
        show i * (8 * X.y.gp.numNtts) + 8 * X.y.gp.numNtts = (i + 1) * (8 * X.y.gp.numNtts) from
          (Nat.succ_mul _ _).symm]
    · show BinOp.apply .add .W64 (reg st.data .rbx) (reg st.data .r15) = _
      rw [ProverX64V3Clmul.Trace.add_apply, B.rbx, B.r15, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add,
        show i * I + I = (i + 1) * I from (Nat.succ_mul i I).symm]
  · rintro s ⟨hm, hcs, hpc'⟩
    have hm : Match (envBR X.y X.m0 st.data) S1 s.data := hm
    have hcs' : (cAtMostO (.reg .r14) (.reg .r12)).eval (envBR X.y X.m0 st.data) = false := hcs.1
    have ib : WordAt st.data.dmem X.y.basep 8 X.y.w.toNat :=
      ProverAsm.Bus.X64.wordAt_of_usizeAt A.mem.inv.1.2.2.2.2.1
    refine .done _ ⟨hd hm z1, hm.regs .rsp _ e1, hm.df.trans B.df,
      fun h => absurd (hcs'.symm.trans (hcond.mpr h)) Bool.false_ne_true, fun _ => ⟨hpc', (hm.regs .r13 _ e2).trans ?_,
        (hm.regs .r15 _ e3).trans (word (32, X.y.pass) (by simp [winWords, keptWords])),
        (hm.regs .r14 _ e4).trans (ProverX64V3Clmul.Trace.eval_load (A.mem.pword 6 96 _ rfl)),
        (hm.regs .rbx _ e5).trans (ProverX64V3Clmul.Trace.eval_load (A.mem.pword 11 136 _ rfl))⟩⟩
    refine (ProverX64V3Clmul.Trace.eval_load (v := X.y.w.toNat) ?_).trans (ProverX64V3Clmul.Trace.ofNat_toNat' _)
    show WordAt st.data.dmem (X.y.basep + BitVec.ofNat 64 0) 8 X.y.w.toNat
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact ib

/-- **The rows of a block, gathered**: from the first row (245) to the way to `run_layers` (262). -/
theorem repl_gather (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (T : SrcOk X N0)
    (h1 : X.c.start ≤ t) (h2 : t < X.c.stop) (hlo : X.y.gp.firstBlock ≤ bl) (hhi : bl < X.top)
    (B : AtRowsR X k t bl st) : X.Run (AtCallR X k t bl) st := by
  have hok := T.site.gpOk
  have A := B.at'
  have ht : t < X.y.gp.step := by
    have := T.co.2.1
    rw [T.tasks] at this
    omega
  obtain ⟨-, -, g3, g4, -, -, -⟩ := A.mem.groups T
  have hw0 : 0 < X.y.winGroup := Nat.mul_pos (Nat.two_pow_pos _) T.win.pos
  have E := A.mem.gatherEnv (buf := X.scr) T h1 h2 hlo hhi rfl g3 (g4 hw0)
  obtain ⟨c1, c2, c3, c4⟩ := A.mem.callee T
  have hgR : ∀ q, InRange (gotAddr "memcpy") 8 q → X.y.R q := fun q hq => .inr ⟨"memcpy", by decide, hq⟩
  have hbuf : ∀ q, InRange X.scr (2 ^ X.y.gp.g * (8 * X.y.gp.numNtts)) q → InWords (X.γ.tok X.c.worker) q :=
    fun q hq => g3 q (by rwa [group_bytes X] at hq)
  have hgo : ∀ q, InRange (gotAddr "memcpy") 8 q → X.Rd q ∧ ¬ scratchRet X.m0 X.D.S q ∧
      ¬ InRange X.scr (2 ^ X.y.gp.g * (8 * X.y.gp.numNtts)) q := fun q hq => by
    have h := A.mem.shared T (hgR q hq)
    exact ⟨h.2.1, fun h' => h.2.2 (.inr (.inr h')), fun h' => h.2.2 (.inr (.inl (hbuf q h')))⟩
  -- a memory with some rows gathered
  have keep : ∀ {i : Nat} {d : DataMem}, i ≤ 2 ^ X.y.gp.g → Filled st.data.dmem d (X.y.rowsX bl t) X.scr (fr X.m0 0)
      (8 * X.y.gp.numNtts) (X.y.gp.step * X.y.gp.numNtts * 8) X.D.rt.budget i →
      SameOutside st.data.dmem d (fun q => InWords (X.γ.tok X.c.worker) q ∨ scratchRet X.m0 X.D.S q) ∧
        ∀ o, 8 ≤ o → o < 520 → d.get? (fr X.m0 o) = st.data.dmem.get? (fr X.m0 o) := fun {i d} hi F => by
    have hle : i * (8 * X.y.gp.numNtts) ≤ 2 ^ X.y.gp.g * (8 * X.y.gp.numNtts) := Nat.mul_le_mul_right _ hi
    refine ⟨F.same.mono fun q hq => hq.imp (fun h => hbuf q (Nat.lt_of_lt_of_le h hle)) fun h => c3 q (call_in h),
      fun o h8 ho => F.same _ fun h => ?_⟩
    rcases h with h | h
    · obtain ⟨h0, h560⟩ := A.mem.stack T
      exact A.mem.off T (.inr (hbuf _ (Nat.lt_of_lt_of_le h hle))) (fr_stk h0 (by omega) ho)
    · have e := NativeRustcX64.Sym.toNat_add_ofNat (fr X.m0 0) o (by omega)
      have e' := ProverAsm.Commit.X64.toNat_sub_ofNat c1
      rw [← fr_base X.m0 o, NativeRustcX64.Sym.inRange_iff (by omega), e, e'] at h
      omega
  have at'' : ∀ {i : Nat} {s : MachineState}, i ≤ 2 ^ X.y.gp.g → Filled st.data.dmem s.data.dmem (X.y.rowsX bl t) X.scr
      (fr X.m0 0) (8 * X.y.gp.numNtts) (X.y.gp.step * X.y.gp.numNtts * 8) X.D.rt.budget i →
      reg s.data .rsp = fr X.m0 0 + 8#64 → s.data.df = false → SrcAt X t (bl + 1) s := fun {i s} hi F hsp hdf => by
    obtain ⟨k1, k2⟩ := keep hi F
    refine A.move T (fun q hq => hq) F.kept k1 (fun o ho hl => k2 o ?_ ho) (hsp.trans (fr_base X.m0 8)) hdf
    unfold LoopOff at hl
    omega
  -- the loop
  have loop : ∀ (r i : Nat) (s : MachineState), i + (r + 1) = 2 ^ X.y.gp.g → s.pc = Host.addrOf (k + 245) →
      RRow st.data.dmem (X.y.rowsX bl t) X.scr (fr X.m0 0) (2 ^ X.y.gp.g) X.y.gp.numNtts
        (X.y.gp.step * X.y.gp.numNtts * 8) X.D.rt.budget i s.data → X.Run (AtCallR X k t bl) s := by
    intro r
    induction r with
    | zero =>
      intro i s hr hpc C
      refine (repl_row (Nat.le_refl _) hk E A.mem.got.1 A.mem.got.2 hgo (by omega) hpc C).bindR
        fun s1 ⟨hpc1, C1⟩ => ?_
      have A1 := at'' (by omega) C1.mem C1.rsp C1.df
      refine Eventually.monoR (repl_row_back hk T (by omega) A1 hpc1 C1) fun s2 ⟨hd, hsp, hdf, _, h⟩ => ?_
      obtain ⟨p1, p2, p3, p4, p5⟩ := h (by omega)
      have F := C1.mem
      rw [show i + 1 = 2 ^ X.y.gp.g by omega] at F
      have F2 : Filled st.data.dmem s2.data.dmem (X.y.rowsX bl t) X.scr (fr X.m0 0) (8 * X.y.gp.numNtts)
          (X.y.gp.step * X.y.gp.numNtts * 8) X.D.rt.budget (2 ^ X.y.gp.g) :=
        ⟨fun i' hi' j hj => (hd _).trans (F.done i' hi' j hj), fun q hq => (hd q).trans (F.same q hq), fun q hq => by
          rw [hd q]
          exact F.kept q hq⟩
      have k2 := (keep (Nat.le_refl _) F2).2
      have slot : ∀ {o v : Nat}, 8 ≤ o → o + 8 ≤ 520 → WordAt st.data.dmem (fr X.m0 o) 8 v →
          WordAt s2.data.dmem (fr X.m0 o) 8 v := fun {o v} h8 ho h => h.of_agree fun j hj => by
        rw [fr_add]
        exact k2 _ (by omega) (by omega)
      refine ⟨p1, at'' (Nat.le_refl _) F2 hsp hdf, ⟨slot (by decide) (by decide) B.words.rows,
        slot (by decide) (by decide) B.words.width, slot (by decide) (by decide) B.words.row,
        slot (by decide) (by decide) B.words.idx, slot (by decide) (by decide) B.words.first,
        slot (by decide) (by decide) B.words.cur⟩, p2, p4, p3, p5, fun i' hi' j hj => ?_⟩
      refine (F2.done i' hi' j hj).trans ?_
      refine (congrArg (fun a => st.data.dmem.get? (a + BitVec.ofNat 64 j)) (srcRow_eq X.y bl t i')).trans ?_
      exact A.source T (Nat.lt_succ_self bl) ⟨hlo, hhi, ht, hi'⟩ rfl h1 h2 hj
    | succ r ih =>
      intro i s hr hpc C
      refine (repl_row (Nat.le_refl _) hk E A.mem.got.1 A.mem.got.2 hgo (by omega) hpc C).bindR
        fun s1 ⟨hpc1, C1⟩ => ?_
      have A1 := at'' (by omega) C1.mem C1.rsp C1.df
      refine (repl_row_back hk T (by omega) A1 hpc1 C1).bindR fun s2 ⟨_, _, _, h, _⟩ => ?_
      obtain ⟨p1, C2⟩ := h (by omega)
      exact ih (i + 1) s2 (by omega) p1 C2
  have hR0 : 0 < 2 ^ X.y.gp.g := Nat.two_pow_pos _
  refine loop (2 ^ X.y.gp.g - 1) 0 st (by omega) B.pc ⟨A.rsp.trans (fr_base X.m0 8).symm, B.r12, ?_, B.r14, ?_, B.rbx,
    A.df, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, fun _ h => h⟩
  · rw [B.r13, Nat.zero_mul]
    exact (BitVec.add_zero _).symm
  · rw [B.r15, Nat.zero_mul]
    exact (BitVec.add_zero _).symm

end

#guard_axioms repl_start
#guard_axioms repl_next
#guard_axioms repl_div
#guard_axioms repl_go
#guard_axioms repl_gather

end ProverX64V3Clmul.Ntt.GatheredRun
