module

public import ProverX64V3Clmul.Ntt.GatheredRun.BlockLoop
public import ProverAsm.Runtime.X64.CallRule
import all ProverX64V3Clmul.Ntt.GatheredRun.BlockWalks
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure: one block, and the loops from their head to their end

- `block_head`: from a block's head (982) to its layers (1002 or 1159).
- `other_run`: a block that is not the window's first: `LayersCall`, then the write-back from the scratch.
- `stage_run`: the window's first block: `StageLayers`, then the write-back from the stage.
- `loop_run`: the loops over lane groups, tasks and blocks, given `LoopCalls`.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc

set_option Elab.async false

public section

/-! ## The frame from 48 bytes below -/

section
variable {m0 : MachineData} {N : Nat}

theorem dn_add (m0 : MachineData) (o : Nat) : fr m0 0 - 48#64 + BitVec.ofNat 64 (48 + o) = fr m0 o := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel, fr_base]

theorem dn_toNat (h0 : StackOk m0 N) (hN : 560 ≤ N) : (fr m0 0 - 48#64).toNat = (rspOf m0).toNat - 560 := by
  have ez := fr_toNat h0 (by omega) (o := 0) (by decide)
  have h1 := h0.1
  rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), ez]
  omega

theorem dn_in (h0 : StackOk m0 N) (hN : 560 ≤ N) {q : BitVec 64} (hq : InRange (fr m0 0 - 48#64) 568 q) :
    scratchRet m0 N q := by
  have e := dn_toNat h0 hN
  obtain ⟨h1, h2, -⟩ := h0
  have e0 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := N) h1
  replace hq := inRange_to e hq (by omega)
  unfold scratchRet
  refine inRange_of e0 ?_ (by omega)
  omega

/-- The bytes that the code pushes are below the frame. -/
theorem dn_low (h0 : StackOk m0 N) (hN : 560 ≤ N) {o : Nat} (ho : o < 48) :
    InRange (rspOf m0 - BitVec.ofNat 64 N) (N - 504) (fr m0 0 - 48#64 + BitVec.ofNat 64 o) := by
  have e := dn_toNat h0 hN
  obtain ⟨h1, h2, -⟩ := h0
  have e0 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := N) h1
  refine inRange_of e0 ?_ (by omega)
  rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by rw [e]; omega), e]
  omega

end

namespace LoopCx

section
variable [Host] {X : LoopCx} {k N : Nat} {st : MachineState}

/-- A task and a group of lanes of the claim, with a block of the window. -/
theorem Turn.ix (T : X.Turn N) {bl x t : Nat} (h2 : x < X.c.stop) (ht : t < X.y.gp.numNtts / 8)
    (h3 : X.y.gp.firstBlock ≤ bl) (h4 : bl < X.y.gp.firstBlock + X.y.gp.held / X.y.gp.B) : BlockIx X.y bl x t := by
  have h5 := T.co.2.1
  rw [T.tasks] at h5
  exact ⟨h3, h4, by omega, by omega⟩

/-- The place of a block is a word. -/
theorem Turn.place_lt (T : X.Turn N) {bl x t : Nat} (hx : BlockIx X.y bl x t) :
    X.y.place bl x t < 2 ^ 64 ∧ 64 * t < 2 ^ 64 := by
  have hp : 0 < X.y.rows := Nat.two_pow_pos _
  have h := hx.word_lt T.site.gpOk (c := 0) (by omega)
  have hn := T.site.winNw
  have e : X.y.slot bl x 0 = X.y.first bl x := by
    unfold GJob.slot
    rw [Nat.zero_mod, Nat.zero_div, Nat.zero_mul, Nat.add_zero]
  rw [e] at h
  unfold GJob.place
  omega

/-- **From a block's head to its layers.** -/
theorem block_head (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (T : X.Turn N) {m x t : Nat}
    (h2 : x < X.c.stop) (ht : t < X.y.gp.numNtts / 8) (O : X.AtBlock k m x t st) :
    X.Run (fun s => X.D.stop s ∨ ((X.y.gp.firstBlock < m - 1 ∧ X.AtHead k 1159 (m - 1) x t s) ∨
      (m - 1 = X.y.gp.firstBlock ∧ X.AtHead k 1002 (m - 1) x t s))) st := by
  obtain ⟨S, hw, ok, hr⟩ := wHead_run
  have A := O.at'
  have hlo := O.lo
  have hhi := O.hi
  obtain ⟨-, -, -, -, b5, -⟩ := T.small A.mem
  have hx : BlockIx X.y (m - 1) x t := T.ix h2 ht (by omega) (by omega)
  have hbd := (hx.bounds T.site.gpOk).1
  -- the values
  have e14 : (Sym.reg .r14).eval (envB X.m0 X.y st.data 0) = BitVec.ofNat 64 m := O.r14
  have ebl : blkS.eval (envB X.m0 X.y st.data 0) = BitVec.ofNat 64 (m - 1) := sub_ev e14 (n := 1) rfl (by omega)
  have e112 := load_pass (X := X) (d := st.data) (ret := 0) A.mem 8 (o := 112) (v := X.y.gp.firstBlock) rfl
  have e128 := load_pass (X := X) (d := st.data) (ret := 0) A.mem 10 (o := 128) (v := X.y.gp.B) rfl
  obtain ⟨w16, w24, wb⟩ := load_win (X := X) (d := st.data) (ret := 0) A.mem
  have e248 : (envB X.m0 X.y st.data 0).load 0 248 8 = BitVec.ofNat 64 (8 * t) :=
    load_word (A.words (248, BitVec.ofNat 64 (8 * t)) (by simp [octW]))
  have e88 : (envB X.m0 X.y st.data 0).load 0 88 8 = BitVec.ofNat 64 (8 * x) :=
    load_word (A.words (88, BitVec.ofNat 64 (8 * x)) (by simp [taskW]))
  have epl : placeS.eval (envB X.m0 X.y st.data 0) = BitVec.ofNat 64 (X.y.place (m - 1) x t) := by
    have hle : X.y.gp.firstRow ≤ 8 * x + X.y.gp.B * (m - 1) := by
      rw [Nat.mul_comm X.y.gp.B]
      omega
    have s248 : (Sym.load 0 248 8).eval (envB X.m0 X.y st.data 0) = _ := e248
    have s88 : (Sym.load 0 88 8).eval (envB X.m0 X.y st.data 0) = _ := e88
    have s128 : (Sym.load 1 128 8).eval (envB X.m0 X.y st.data 0) = _ := e128
    have s24 : (Sym.load 2 24 8).eval (envB X.m0 X.y st.data 0) = _ := w24
    have s16 : (Sym.load 2 16 8).eval (envB X.m0 X.y st.data 0) = _ := w16
    refine (add_ev s248 (mul_ev (sub_ev (add_ev s88 (mul_ev s128 ebl)) s24 hle) s16)).trans ?_
    refine congrArg (BitVec.ofNat 64) ?_
    unfold GJob.place GJob.first
    rw [Nat.mul_comm X.y.gp.B, Nat.add_comm (8 * x), Nat.add_comm (8 * t)]
  have hc : (SBool.cmp .eq .W64 blkS (.load 1 112 8)).eval (envB X.m0 X.y st.data 0) = true ↔
      m - 1 = X.y.gp.firstBlock := eq_ev ebl e112 (by omega) (by omega)
  -- a leaf
  have fin : ∀ (i : Nat) (s : MachineState), s.pc = Host.addrOf (k + i) →
      Match (envB X.m0 X.y st.data 0) S s.data → X.AtHead k i (m - 1) x t s := fun i s hpc hm => by
    obtain ⟨h15, hdf, H, hsm, hd, hkeep⟩ := A.leaf T hm ok rfl (by decide)
    refine ⟨⟨hpc, ⟨leaf_rsp hm (o := 8) (of_decide_eq_true (List.all_eq_true.mp hr _ List.mem_cons_self)), h15, hdf⟩,
      H, (hkeep _ (fun _ h => h) rfl).append fun w hw' => ?_, ?_⟩, (leaf_reg hm hr 1 rfl).trans O.r12,
      (leaf_reg hm hr 2 rfl).trans wb, (leaf_reg hm hr 3 rfl).trans ebl,
      T.group A.mem (by decide) hsm (fun _ _ h => h) O.group, hx⟩
    · simp only [placeW, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl | rfl | rfl
      · exact leaf_word hm ok 0 rfl (by decide) e128
      · exact leaf_word hm ok 1 rfl (by decide) w24
      · exact leaf_word hm ok 2 rfl (by decide) w16
      · exact leaf_word hm ok 3 rfl (by decide) epl
      · exact leaf_word hm ok 4 rfl (by decide) ebl
    · rw [show m - 1 + 1 = m by omega]
      exact hd
  refine toRun (walk_thenAcc (env := envB X.m0 X.y st.data 0) hk hw (T.wf A.mem) ⟨trivial, trivial, trivial⟩
    (T.rd A.mem) (T.wr A.mem) A.pc (A.regs.mat A.mem) ⟨fun s hs => .done _ (.inr (.inl ⟨?_, fin _ s hs.2.2 hs.1⟩)),
      fun s hs => .done _ (.inr (.inr ⟨?_, fin _ s hs.2.2 hs.1⟩)), trivial⟩)
  · have h0 : (!(SBool.cmp .eq .W64 blkS (.load 1 112 8)).eval (envB X.m0 X.y st.data 0)) = true := hs.2.1.1
    have hne : m - 1 ≠ X.y.gp.firstBlock := fun h => by
      rw [hc.mpr h] at h0
      exact Bool.false_ne_true h0
    omega
  · have h0 : (!(SBool.cmp .eq .W64 blkS (.load 1 112 8)).eval (envB X.m0 X.y st.data 0)) = false := hs.2.1.1
    rw [Bool.not_eq_false'] at h0
    exact hc.mp h0

/-- The words that a write-back reads. -/
theorem Turn.out (T : X.Turn N) {e : DataMem} (H : X.In e) {bl x t : Nat} (hx : BlockIx X.y bl x t)
    (W : Words X.m0 (octW t ++ taskW x ++ blockW X.y bl ++ placeW X.y bl x t) e) : AtOut X.y X.m0 bl x t e := by
  obtain ⟨b1, b2, b3, b4, b5, -⟩ := T.small H
  obtain ⟨c1, c2⟩ := T.place_lt hx
  have h1 := hx.task
  have h2 := hx.hi
  exact ⟨W.nat (by simp [placeW]) b2, W.nat (by simp [taskW]) (by omega), W.nat (by simp [blockW]) (by omega),
    W.nat (by simp [placeW]) b4, W.nat (by simp [placeW]) b1, W.nat (by simp [octW]) c2, W.nat (by simp [placeW]) c1⟩

/-- **After a write-back** of block `bl` from its group at `s`. -/
theorem Turn.mid (T : X.Turn N) {e : DataMem} (H : X.In e) {bl x t : Nat} (hx : BlockIx X.y bl x t)
    (h1 : X.c.start ≤ x) (h2 : x < X.c.stop)
    (W : Words X.m0 (octW t ++ taskW x ++ blockW X.y bl ++ placeW X.y bl x t) e)
    (hd : Done X.y X.c e (From (bl + 1) x t)) {s : BitVec 64} (hG : GroupAt e s X.y.rows (X.y.blockG bl x t))
    (hS : X.y.gp.firstBlock < bl → GroupAt e X.line.1 X.y.rows (X.y.msgG x t))
    (B : BlockOut k e (X.y.dst bl x t) s X.y.pass (fr X.m0 8) X.y.rows (CopyMem (fr X.m0 0) X.D.rt.budget) st) :
    X.AtMid k bl x t st := by
  have hok := T.site.gpOk
  -- the bytes changed
  have hV : ∀ q, CopyMem (fr X.m0 0) X.D.rt.budget q →
      X.Soft (fun q => ∃ c < 8 * X.y.rows, InRange (X.y.dst bl x t c) 64 q) [24, 40, 48, 96, 120, 128, 136] q :=
    fun q hq => (copy_soft T.grow H.loop hq).imp_left False.elim
  have hs : SameOutside e st.data.dmem
      (X.Soft (fun q => ∃ c < 8 * X.y.rows, InRange (X.y.dst bl x t c) 64 q) [24, 40, 48, 96, 120, 128, 136]) :=
    fun q hq => B.mem.same q fun h' => hq (h'.elim .inl (hV q))
  have hU : ∀ q, (∃ c < 8 * X.y.rows, InRange (X.y.dst bl x t c) 64 q) →
      X.y.W X.c q ∨ InWords (X.γ.tok X.c.worker) q := fun q ⟨c, hc, hq⟩ => .inl (line_W hok hx hc h1 h2 hq)
  have hw : ∀ w ∈ octW t ++ taskW x ++ blockW X.y bl ++ [(112, BitVec.ofNat 64 bl)],
      w ∈ octW t ++ taskW x ++ blockW X.y bl ++ placeW X.y bl x t := fun w hw => by
    rcases List.mem_append.mp hw with h | h
    · exact List.mem_append_left _ h
    · rw [List.mem_singleton.mp h]
      exact List.mem_append_right _ (by simp [placeW])
  refine ⟨⟨B.pc, ⟨B.rsp, B.r15, B.df⟩, H.soft T.site T.grow T.co hU (by decide) B.mem.kept hs,
    T.words H (by decide) hs hU rfl (W.sub hw), ?_⟩, fun h => ?_, hx⟩
  · refine (hd.step hok T.site.winNw hx hG B.mem fun q hq hc => ?_).mono fun bl' x' t' _ _ _ hp => ?_
    · rcases (copy_soft T.grow H.loop hc).stk (T.stack H).1 (T.stack H).2 (by decide) with h' | h'
      · exact h'
      · exact H.loop.off T.site T.co (.inl hq) h'
    · rcases hp with hp | ⟨h3, h4⟩
      · exact .inl (.inl hp)
      · rcases Nat.eq_or_lt_of_le h3 with h | h
        · exact .inr ⟨h.symm, h4⟩
        · exact .inl (.inr ⟨h, h4⟩)
  · refine T.group H (by decide) hs (fun q hq ⟨c, hc, hq'⟩ => ?_) (hS h)
    exact T.rows_lines H (line_W hok hx hc h1 h2 hq') (lines_words H.loop.tok (H.loop.groups.1.1 q hq))

/-- The scratch is off the stage. -/
theorem Turn.scr_off (T : X.Turn N) {e : DataMem} (H : X.In e) (hr : X.y.rest = X.y.group) {q : BitVec 64}
    (hq : X.grp X.line.1 q) : ¬ X.grp X.scr q := fun h' => by
  obtain ⟨-, g2, g3, -, -⟩ := GJob.group_bounds T.grow.small
  have hen := H.loop.enough
  have hsp := X.y.need_split
  have hle : X.len ≤ X.line.2 := H.loop.scr.2.2.2.1.2
  have hnw : X.line.1.toNat + 64 * X.line.2 ≤ 2 ^ 64 := H.loop.scr.2.2.2.2.2.2.1
  have hgr : X.y.group = X.y.rows * 64 := rfl
  have e1 : X.scr.toNat = X.line.1.toNat + 8 * X.y.group := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  unfold grp at hq h'
  rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hq
  replace h' := inRange_to e1 h' (by omega)
  omega

/-- **At the call of `run_layers`**, its arguments: from 1159. -/
structure AtCall [Host] (X : LoopCx) (k bl x t : Nat) (st s : MachineState) : Prop where
  pc : s.pc = Kraken.Labels.label! layersL
  ret : retOf s.data = Host.addrOf (k + 1178)
  rsp : rspOf s.data = fr X.m0 0 - 48#64
  df : s.data.df = false
  r15 : reg s.data .r15 = X.y.pass
  r13 : reg s.data .r13 = X.y.w
  rbx : reg s.data .rbx = BitVec.ofNat 64 X.y.gp.numNtts
  rbp : reg s.data .rbp = BitVec.ofNat 64 X.y.gp.step
  rdi : reg s.data .rdi = X.y.ntt
  rsi : reg s.data .rsi = X.scr
  rdx : reg s.data .rdx = BitVec.ofNat 64 X.y.rest
  rcx : reg s.data .rcx = X.line.1
  r8 : reg s.data .r8 = BitVec.ofNat 64 X.y.group
  r9 : reg s.data .r9 = BitVec.ofNat 64 (X.y.gp.layer + X.y.gp.g)
  args : ∀ w ∈ [(8, 64), (16, X.y.gp.layer), (24, X.y.gp.layer), (32, bl), (40, 0)],
    WordAt s.data.dmem (fr X.m0 0 - 48#64 + BitVec.ofNat 64 w.1) 8 w.2
  kept : Kept st.data.dmem s.data.dmem
  same : SameOutside st.data.dmem s.data.dmem (X.Soft (fun _ => False) [])
  ix : BlockIx X.y bl x t

/-- The claim's stack has the frame and the 48 bytes below. -/
theorem Turn.deep (T : X.Turn N) {e : DataMem} (H : X.In e) : StackOk X.m0 X.D.S ∧ 560 ≤ X.D.S := by
  have := T.grow.room
  exact ⟨(T.stack H).1, by omega⟩

/-- The environment before the call is well formed. -/
theorem Turn.wfO (T : X.Turn N) {d : MachineData} {ret : BitVec 64} (H : X.In d.dmem) :
    (envO X.m0 X.y d ret).WFRo := by
  obtain ⟨h0, hN⟩ := T.deep H
  have e := dn_toNat h0 hN
  have h1 := h0.1
  have h2 := h0.2.1
  refine Env.wf_of_ro ⟨⟨fun i hi => (H.loop.foot _ (.inr (.inl (dn_in h0 hN
      (ProverAsm.Runtime.inRange_ofLt hi))))).1, ?_⟩, ⟨fun i hi =>
      (T.shared H (X.pass_R (ProverAsm.Runtime.inRange_ofLt hi))).1, T.site.passNw⟩, trivial⟩
    fun r r' x x' m m' hr hne g1 g2 => ?_
  · unfold NoWrap
    rw [e]
    omega
  · have h3 : r < 2 := (List.getElem?_eq_some_iff.mp g1).1
    have h3' : r' < 2 := (List.getElem?_eq_some_iff.mp g2).1
    rcases (show r = 1 ∨ (r = 0 ∧ r' = 1) by omega) with rfl | ⟨rfl, rfl⟩
    · exact absurd List.mem_cons_self hr
    · cases g1
      cases g2
      exact ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun i hi hin =>
        (T.shared H (X.pass_R (ProverAsm.Runtime.inRange_ofLt hi))).2 (dn_in h0 hN hin)

/-- A word of the frame, as the code reads it before the call. -/
theorem load_dn {d : MachineData} {ret : BitVec 64} {o : Nat} {v : BitVec 64}
    (h : WordAt d.dmem (fr X.m0 o) 8 v.toNat) : (envO X.m0 X.y d ret).load 0 (48 + o) 8 = v := by
  have e : (envO X.m0 X.y d ret).load 0 (48 + o) 8 = BitVec.ofNat 64 v.toNat :=
    ProverX64V3Clmul.Trace.eval_load (by
      show WordAt d.dmem (fr X.m0 0 - 48#64 + BitVec.ofNat 64 (48 + o)) 8 v.toNat
      rw [dn_add]
      exact h)
  rw [e]
  exact ProverX64V3Clmul.Trace.ofNat_toNat' _

/-- A word of the pass, as the code reads it before the call. -/
theorem load_passO {d : MachineData} {ret : BitVec 64} (H : X.In d.dmem) (i : Nat) {o v : Nat}
    (hi : (ProverAsm.Contract.Commit.TransformJobs.gpassWords X.y.gp X.y.src X.y.stream)[i]? = some (o, v)) :
    (envO X.m0 X.y d ret).load 1 o 8 = BitVec.ofNat 64 v :=
  ProverX64V3Clmul.Trace.eval_load (H.loop.inv.word i o v hi)

/-- What the pushes before the call change. -/
theorem other_mem (T : X.Turn N) {d m : MachineData} {ret : BitVec 64} (H : X.In d.dmem) {S : SState}
    (hm : Match (envO X.m0 X.y d ret) S m) (ok : otherOk S = true) : Kept d.dmem m.dmem ∧
      SameOutside d.dmem m.dmem (X.Soft (fun _ => False) []) := by
  obtain ⟨h0, hN⟩ := T.deep H
  simp only [otherOk, Bool.and_eq_true] at ok
  obtain ⟨⟨-, gw⟩, gm⟩ := ok
  have hb0 : (envO X.m0 X.y d ret).regions[0]? = some (fr X.m0 0 - 48#64, 568) := rfl
  refine ⟨hm.kept_ro (T.wfO H), fun q hq => ?_⟩
  by_cases hin : InRange (fr X.m0 0 - 48#64) 568 q
  · rw [← BarFix.at_off (fr X.m0 0 - 48#64) q] at hq ⊢
    refine keep_byte hm hb0 gm hin fun ab hab h' => hq ?_
    obtain rfl := List.mem_singleton.mp hab
    exact .inr (.inl (dn_low h0 hN h'.2))
  · refine ProverX64V3Clmul.Trace.get?_of_unwritten hm (T.wfO H) gw fun r hr x n hb hin' => ?_
    obtain rfl := List.mem_singleton.mp hr
    rw [hb0] at hb
    cases hb
    exact hin hin'

/-- The arguments on the stack. -/
theorem other_args {d m : MachineData} {ret : BitVec 64} (H : X.In d.dmem) {S : SState}
    (hm : Match (envO X.m0 X.y d ret) S m) (ok : otherOk S = true) {bl : Nat} (hbl : bl < 2 ^ 64)
    (h14 : reg d .r14 = BitVec.ofNat 64 bl) :
    ∀ w ∈ [(8, 64), (16, X.y.gp.layer), (24, X.y.gp.layer), (32, bl), (40, 0)],
      WordAt m.dmem (fr X.m0 0 - 48#64 + BitVec.ofNat 64 w.1) 8 w.2 := by
  simp only [otherOk, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨-, ga⟩, -⟩, -⟩ := ok
  have hb0 : (envO X.m0 X.y d ret).regions[0]? = some (fr X.m0 0 - 48#64, 568) := rfl
  have hl : X.y.gp.layer < 2 ^ 64 := ProverX64V3Clmul.Trace.lt_of_wordAt (H.loop.inv.word 4 80 _ rfl)
  have arg : ∀ {o v : Nat} {e : Sym}, (o, e) ∈ ([(8, .load 1 144 8), (16, .load 1 80 8), (24, .load 1 80 8),
      (32, .reg .r14), (40, .lit 0)] : List (Nat × Sym)) → o + 8 ≤ 568 →
      e.eval (envO X.m0 X.y d ret) = BitVec.ofNat 64 v → v < 2 ^ 64 →
      WordAt m.dmem (fr X.m0 0 - 48#64 + BitVec.ofNat 64 o) 8 v := fun {o v e} hi ho he hv => by
    have h := wrote_word hm hb0 ho (List.all_eq_true.mp ga (o, e) hi) he
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at h
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact arg (e := .load 1 144 8) (by simp) (by decide) (load_passO H 12 rfl) (by decide)
  · exact arg (o := 16) (e := .load 1 80 8) (by simp) (by decide) (load_passO H 4 rfl) hl
  · exact arg (o := 24) (e := .load 1 80 8) (by simp) (by decide) (load_passO H 4 rfl) hl
  · exact arg (o := 32) (e := .reg .r14) (by simp) (by decide) h14 hbl
  · exact arg (e := .lit 0) (by simp) (by decide) rfl (by decide)

/-- **To the call of `run_layers`**, for a block that is not the window's first. -/
theorem other_call (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (T : X.Turn N) {bl x t : Nat}
    (O : X.AtHead k 1159 bl x t st) : X.Run (fun s => X.AtCall k bl x t st s) st := by
  obtain ⟨S, hw, ok⟩ := wOther_run
  have A := O.at'
  obtain ⟨h0, hN⟩ := T.deep A.mem
  obtain ⟨-, -, -, -, b5, -⟩ := T.small A.mem
  have hhi := O.ix.hi
  have hm0 : Match (envO X.m0 X.y st.data (Host.addrOf (k + 1178)).toBitVec) sOther st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · show reg st.data .rsp = fr X.m0 0 - 48#64 + BitVec.ofInt 64 56
      rw [show reg st.data .rsp = _ from A.regs.rsp]
      exact (dn_add X.m0 8).symm
    · show reg st.data .r15 = X.y.pass + BitVec.ofInt 64 0
      rw [A.regs.r15, ProverX64V3Clmul.Trace.add_ofInt_zero]
  refine toRun (walk_thenAcc hk hw (T.wfO A.mem) ⟨rfl, trivial⟩ (fun r a n hb i hi => ?_)
    (fun r a n hb hr i hi => ?_) A.pc hm0 ⟨fun s hs => .done _ ?_, trivial⟩)
  · rcases r with _ | _ | r
    · cases hb
      exact .inr (.inr (.inr (.inl (dn_in h0 hN (ProverAsm.Runtime.inRange_ofLt hi)))))
    · cases hb
      exact .inl (X.pass_R (ProverAsm.Runtime.inRange_ofLt hi))
    · simp [envO, Env.ofMachine] at hb
  · rcases r with _ | _ | r
    · cases hb
      exact .inr (.inl (dn_in h0 hN (ProverAsm.Runtime.inRange_ofLt hi)))
    · exact absurd List.mem_cons_self hr
    · simp [envO, Env.ofMachine] at hb
  · have hm : Match (envO X.m0 X.y st.data (Host.addrOf (k + 1178)).toBitVec) S s.data := hs.1
    obtain ⟨hkp, hsm⟩ := other_mem T A.mem hm ok
    have hargs := other_args A.mem hm ok (by omega) O.r14
    have hw' : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ loopWords X.y X.m0 (cellOf X.D X.c) X.line →
        (envO X.m0 X.y st.data (Host.addrOf (k + 1178)).toBitVec).load 0 (48 + o) 8 = v := fun h =>
      load_dn (A.mem.loop.loop.words (_, _) h)
    simp only [otherOk, Bool.and_eq_true] at ok
    have gr := ok.1.1.1
    refine ⟨hs.2.2.1, hs.2.2.2, ?_, hm.df.trans A.regs.df, ?_, (leaf_reg hm gr 2 rfl).trans O.r13,
      (leaf_reg hm gr 3 rfl).trans (load_passO A.mem 6 rfl), (leaf_reg hm gr 4 rfl).trans (load_passO A.mem 11 rfl),
      (leaf_reg hm gr 5 rfl).trans O.r12, (leaf_reg hm gr 6 rfl).trans (hw' (o := 72) (by simp [loopWords, scr])),
      (leaf_reg hm gr 7 rfl).trans (hw' (o := 104) (by simp [loopWords])),
      (leaf_reg hm gr 8 rfl).trans (hw' (o := 56) (by simp [loopWords])),
      (leaf_reg hm gr 9 rfl).trans (hw' (o := 80) (by simp [loopWords])),
      (leaf_reg hm gr 10 rfl).trans (add_ev (a := .load 1 80 8) (b := .load 1 88 8)
        (load_passO A.mem 4 rfl) (load_passO A.mem 5 rfl)), hargs, hkp, hsm, O.ix⟩
    · exact (leaf_reg hm gr 0 rfl).trans (ProverX64V3Clmul.Trace.add_ofInt_zero _)
    · exact (leaf_reg hm gr 1 rfl).trans (ProverX64V3Clmul.Trace.add_ofInt_zero _)

/-- **From the return of `run_layers` to the write-back** (1180): RSP is the frame's, RBP the row's stride in words. -/
theorem back_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (hpc : st.pc = Host.addrOf (k + 1178)) (hsp : rspOf st.data = fr X.m0 0 - 48#64 + 8#64) {a b : Nat}
    (hbp : reg st.data .rbp = BitVec.ofNat 64 a) (hbx : reg st.data .rbx = BitVec.ofNat 64 b) :
    X.Run (fun s => s.pc = Host.addrOf (k + 1180) ∧ rspOf s.data = fr X.m0 8 ∧
      reg s.data .rbp = BitVec.ofNat 64 (a * b) ∧ reg s.data .r15 = reg st.data .r15 ∧
      reg s.data .r13 = reg st.data .r13 ∧ s.data.df = st.data.df ∧
      ∀ q, s.data.dmem.get? q = st.data.dmem.get? q) st := by
  obtain ⟨S, hw, ok⟩ := wBack_run
  have hm0 : Match (envZ st.data) (initRo [] []) st.data := match_ofMachine_ro trivial trivial trivial trivial trivial
  refine toRun (walk_thenAcc hk hw (wfZ _) ⟨trivial, trivial⟩ (fun r a n hb i hi => ?_) (fun r a n hb hr i hi => ?_)
    hpc hm0 ⟨fun s hs => .done _ ?_, trivial⟩)
  · simp [envZ, Env.ofMachine] at hb
  · simp [envZ, Env.ofMachine] at hb
  · have hm : Match (envZ st.data) S s.data := hs.1
    simp only [backOkL, Bool.and_eq_true] at ok
    obtain ⟨gr, gw⟩ := ok
    refine ⟨hs.2.2, ?_, (leaf_reg hm gr 3 rfl).trans (mul_ev hbp hbx), leaf_reg hm gr 1 rfl, leaf_reg hm gr 2 rfl,
      hm.df, fun q => ProverX64V3Clmul.Trace.get?_of_unwritten hm (wfZ _) gw fun r hr => absurd hr List.not_mem_nil⟩
    refine (leaf_reg hm gr 0 rfl).trans ?_
    show BinOp.apply .add .W64 (BitVec.ofNat 64 48) (rspOf st.data) = _
    rw [ProverX64V3Clmul.Trace.add_apply, hsp, BitVec.add_comm, BitVec.add_assoc,
      show (8#64 : BitVec 64) + BitVec.ofNat 64 48 = BitVec.ofNat 64 (48 + 8) by decide]
    exact dn_add X.m0 8

/-- **A block that is not the window's first**: its layers to the scratch, and the write-back from there. -/
theorem other_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (hO : LayersCall k N)
    (T : X.Turn N) {bl x t : Nat} (h1 : X.c.start ≤ x) (h2 : x < X.c.stop) (hb : X.y.gp.firstBlock < bl)
    (O : X.AtHead k 1159 bl x t st) : X.Run (fun s => X.D.stop s ∨ X.AtMid k bl x t s) st := by
  have A := O.at'
  have hx := O.ix
  have hr : X.y.rest = X.y.group := by
    have := hx.hi
    unfold GJob.rest
    exact ite_eq_left (decide_eq_true (by omega))
  refine (other_call hk T O).bindR fun s C => ?_
  -- the memory at the call
  have H1 : X.In s.data.dmem := A.mem.soft T.site T.grow T.co (fun _ h => h.elim) rfl C.kept C.same
  have G1 := T.group A.mem rfl C.same (fun _ _ h => h) O.group
  have W1 := T.words A.mem rfl C.same (fun _ h => h.elim) rfl A.words
  have D1 := T.done A.mem rfl C.same (fun _ _ h => h) A.done
  refine andThen (hO X bl x t s T H1 hx h1 h2 hb G1 C.pc C.ret C.rsp C.df C.rdi C.rsi (by rw [C.rdx, hr]) C.rcx C.r8
    C.r9 C.args) fun s2 ⟨B, G2⟩ => ?_
  -- the memory at the return
  have hU : ∀ q, X.grp X.scr q → X.y.W X.c q ∨ InWords (X.γ.tok X.c.worker) q := fun q hq => T.scratch H1 hr hq
  have H2 : X.In s2.data.dmem := H1.soft T.site T.grow T.co hU rfl B.kept B.same
  have GS := T.group H1 rfl B.same (fun q hq => T.scr_off H1 hr hq) G1
  have W2 := T.words H1 rfl B.same hU rfl W1
  have D2 := T.done H1 rfl B.same (fun q hq hq' => T.rows_lines H1 hq
    (lines_words H1.loop.tok ((H1.loop.groups.2 hr).1 q hq'))) D1
  refine (back_run hk B.pc (by rw [B.rsp, C.rsp]) ((B.regs .rbp rfl).trans C.rbp)
    ((B.regs .rbx rfl).trans C.rbx)).bindR fun s3 ⟨hpc, hsp, hbp, h15, h13, hdf, hmem⟩ => ?_
  have hk3 : Kept s2.data.dmem s3.data.dmem := fun q hq => by
    rw [hmem q]
    exact hq
  have hs3 : SameOutside s2.data.dmem s3.data.dmem (X.Soft (fun _ => False) []) := fun q _ => hmem q
  have H3 : X.In s3.data.dmem := H2.soft T.site T.grow T.co (fun _ h => h.elim) rfl hk3 hs3
  have W3 := T.words H2 rfl hs3 (fun _ h => h.elim) rfl W2
  refine Eventually.monoR (scratch_out hk T.site T.grow T.lane T.co H3.loop hx h1 h2 (T.out H3 hx W3) hr hpc hsp
    (h15.trans ((B.regs .r15 rfl).trans C.r15)) (hdf.trans B.df) (h13.trans ((B.regs .r13 rfl).trans C.r13)) hbp)
    fun s4 E => .inr ?_
  exact T.mid H3 hx h1 h2 W3 (T.done H2 rfl hs3 (fun _ _ h => h) D2) (fun c hc j hj => (hmem _).trans (G2 c hc j hj))
    (fun _ => T.group H2 rfl hs3 (fun _ _ h => h) GS) E

/-- **The window's first block**: its layers in the stage, and the write-back from there. -/
theorem stage_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (hS : StageLayers k N)
    (T : X.Turn N) {x t : Nat} (h1 : X.c.start ≤ x) (h2 : x < X.c.stop)
    (O : X.AtHead k 1002 X.y.gp.firstBlock x t st) :
    X.Run (fun s => X.D.stop s ∨ X.AtMid k X.y.gp.firstBlock x t s) st := by
  have A := O.at'
  refine andThen (hS X x t st T A.mem O.ix h1 h2 O.group A.pc A.regs O.r12 O.r13 O.r14)
    fun s ⟨hpc, R, hkp, hsm, hw, hI, hG⟩ => ?_
  have hU : ∀ q, X.grp X.line.1 q → X.y.W X.c q ∨ InWords (X.γ.tok X.c.worker) q := fun q hq => T.stage A.mem hq
  have H1 : X.In s.data.dmem := A.mem.soft T.site T.grow T.co hU (by decide) hkp hsm
  have W1 := T.words A.mem (by decide) hsm hU rfl A.words
  have D1 := T.done A.mem (by decide) hsm (fun q hq hq' => T.rows_lines A.mem hq
    (lines_words A.mem.loop.tok (A.mem.loop.groups.1.1 q hq'))) A.done
  refine Eventually.monoR (stage_out hk T.site T.grow T.lane T.co H1.loop O.ix h1 h2 (T.out H1 O.ix W1) hpc R.rsp R.r15
    R.df hw hI) fun s' E => .inr ?_
  exact T.mid H1 O.ix h1 h2 W1 D1 hG (fun h => absurd h (Nat.lt_irrefl _)) E

/-- **One block.** -/
theorem block_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (hO : LayersCall k N)
    (hS : StageLayers k N) (T : X.Turn N) {m x t : Nat} (h1 : X.c.start ≤ x) (h2 : x < X.c.stop)
    (ht : t < X.y.gp.numNtts / 8) (O : X.AtBlock k m x t st) :
    X.Run (fun s => X.D.stop s ∨ X.AtMid k (m - 1) x t s) st := by
  refine andThen (block_head hk T h2 ht O) fun s h => ?_
  rcases h with ⟨hb, O'⟩ | ⟨hb, O'⟩
  · exact other_run hk hO T h1 h2 hb O'
  · rw [hb] at O' ⊢
    exact stage_run hk hS T h1 h2 O'

/-- **One block, and the step after it.** -/
theorem turn_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (hO : LayersCall k N)
    (hS : StageLayers k N) (T : X.Turn N) {m x t : Nat} (h1 : X.c.start ≤ x) (h2 : x < X.c.stop)
    (ht : t < X.y.gp.numNtts / 8) (O : X.AtBlock k m x t st) :
    X.Run (fun s => X.D.stop s ∨ ((m - 1 = X.y.gp.firstBlock ∧ X.AtNext k x t s) ∨
      (X.y.gp.firstBlock < m - 1 ∧ X.AtBlock k (m - 1) x t s))) st :=
  andThen (block_run hk hO hS T h1 h2 ht O) fun _ M => step_run hk T M

/-- **The blocks of a task**, the last one first. -/
theorem blocks_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (hO : LayersCall k N)
    (hS : StageLayers k N) (T : X.Turn N) {x t : Nat} (h1 : X.c.start ≤ x) (h2 : x < X.c.stop)
    (ht : t < X.y.gp.numNtts / 8) : ∀ (n m : Nat) (st : MachineState), m = X.y.gp.firstBlock + n + 1 →
      X.AtBlock k m x t st → X.Run (fun s => X.D.stop s ∨ X.AtNext k x t s) st
  | 0, m, _, hm, O => andThen (turn_run hk hO hS T h1 h2 ht O) fun _ h =>
    h.elim (fun h => .done _ (.inr h.2)) fun h => absurd h.1 (by omega)
  | n + 1, m, _, hm, O => andThen (turn_run hk hO hS T h1 h2 ht O) fun s h =>
    h.elim (fun h => .done _ (.inr h.2)) fun h => blocks_run hk hO hS T h1 h2 ht n (m - 1) s (by omega) h.2

/-- **A task**: its group from `fill`, then its blocks. -/
theorem one_task (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (hF : FillCall k N)
    (hO : LayersCall k N) (hS : StageLayers k N) (T : X.Turn N) {x t : Nat} (h1 : X.c.start ≤ x) (h2 : x < X.c.stop)
    (ht : t < X.y.gp.numNtts / 8) (O : X.AtTask k x t st) : X.Run (fun s => X.D.stop s ∨ X.AtNext k x t s) st :=
  andThen (fill_run hk hF T h1 h2 (by omega) O) fun _ F => andThen (first_run hk T F) fun s h => by
    rcases h with h | B
    · exact .done _ (.inr h)
    · have := B.lo
      exact blocks_run hk hO hS T h1 h2 ht (X.y.gp.held / X.y.gp.B - 1) _ s (by omega) B

/-- **A task, and the step after it.** -/
theorem task_step (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (hF : FillCall k N)
    (hO : LayersCall k N) (hS : StageLayers k N) (T : X.Turn N) {x t : Nat} (h1 : X.c.start ≤ x) (h2 : x < X.c.stop)
    (ht : t < X.y.gp.numNtts / 8) (O : X.AtTask k x t st) :
    X.Run (fun s => X.D.stop s ∨ ((x + 1 = X.c.stop ∧ X.AtTurn k t s) ∨
      (x + 1 < X.c.stop ∧ X.AtTask k (x + 1) t s))) st :=
  andThen (one_task hk hF hO hS T h1 h2 ht O) fun _ M => next_run hk T h1 h2 ht M

/-- **The claim's tasks**, for one group of lanes. -/
theorem tasks_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (hF : FillCall k N)
    (hO : LayersCall k N) (hS : StageLayers k N) (T : X.Turn N) {t : Nat} (ht : t < X.y.gp.numNtts / 8) :
    ∀ (n x : Nat) (st : MachineState), x + n + 1 = X.c.stop → X.c.start ≤ x → X.AtTask k x t st →
      X.Run (fun s => X.D.stop s ∨ X.AtTurn k t s) st
  | 0, x, _, hn, h1, O => andThen (task_step hk hF hO hS T h1 (by omega) ht O) fun _ h =>
    h.elim (fun h => .done _ (.inr h.2)) fun h => absurd h.1 (by omega)
  | n + 1, x, _, hn, h1, O => andThen (task_step hk hF hO hS T h1 (by omega) ht O) fun s h =>
    h.elim (fun h => .done _ (.inr h.2)) fun h => tasks_run hk hF hO hS T ht n (x + 1) s (by omega) (by omega) h.2

/-- **A group of eight lanes.** -/
theorem oct_step (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (hF : FillCall k N)
    (hO : LayersCall k N) (hS : StageLayers k N) (T : X.Turn N) {t : Nat} (ht : t < X.y.gp.numNtts / 8)
    (O : X.AtOct k t st) : X.Run (fun s => X.D.stop s ∨ X.AtTurn k t s) st := by
  have h := T.co.1
  exact andThen (oct_run hk T O) fun s M =>
    tasks_run hk hF hO hS T ht (X.c.stop - X.c.start - 1) X.c.start s (by omega) (Nat.le_refl _) M

/-- **The groups of eight lanes.** -/
theorem octs_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (hF : FillCall k N)
    (hO : LayersCall k N) (hS : StageLayers k N) (T : X.Turn N) :
    ∀ (n t : Nat) (st : MachineState), t + n + 1 = X.y.gp.numNtts / 8 → X.AtOct k t st →
      X.Run (fun s => X.D.stop s ∨ X.At k 1516 [] (Before 0 (X.y.gp.numNtts / 8)) s) st
  | 0, t, _, hn, O => andThen (oct_step hk hF hO hS T (by omega) O) fun _ h =>
    h.elim (fun h => absurd h.1 (by omega)) fun h => .done _ (.inr (h.1 ▸ h.2))
  | n + 1, t, _, hn, O => andThen (oct_step hk hF hO hS T (by omega) O) fun s h =>
    h.elim (fun h => octs_run hk hF hO hS T n (t + 1) s (by omega) h.2) fun h => .done _ (.inr (h.1 ▸ h.2))

end

end LoopCx

/-- **The loops of a claim**, from their head (941) to their end (1516), given `LoopCalls`. -/
theorem loop_run [Host] {k N : Nat} (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (hC : LoopCalls k N) {D : Disp} {y : GJob} {c : Claim}
    {m0 : MachineData} {γ : Ghost} {line : BitVec 64 × Nat} {len : Nat} {st : MachineState} (h : Site D y)
    (hG : GrowOk D y) (hL : LaneOk y)
    (htk : D.job.tasks = y.gp.step / 8) (hN : D.rt.budget + N ≤ D.S) (hstop : ∀ st, AtStop st → D.stop st)
    (hco : ClaimOf D.T D.job.tasks c) (S : Still D y c m0 st.data.dmem) (hen : y.need ≤ 8 * len)
    (O : AtOctet k y m0 (cellOf D c) line len 0 st) (ht : γ.tok c.worker = lineTok line)
    (hg : GhostOk D.rt D.T γ st.data.dmem) (hpl : Solid D γ st.data.dmem)
    (hh : ∀ q, InWords (γ.tok c.worker) q → RtMem D.σ D.T D.lines D.mem q) :
    Eventually (RunStepIn Host.exe D.rt.loose (jRd D True (fun _ => y.R) y.W c m0 γ) (jWr D True y.W c m0 γ))
      (fun s => D.stop s ∨ AtDone k D y c m0 γ line st.data.dmem s) st := by
  have T : LoopCx.Turn ⟨D, y, c, m0, γ, line, len, st.data.dmem⟩ N := ⟨h, hG, hL, htk, hN, hstop, hco⟩
  have H : LoopCx.In ⟨D, y, c, m0, γ, line, len, st.data.dmem⟩ st.data.dmem :=
    ⟨InLoop.start h hG hco S hen O.loop O.scr ht hg hpl hh, fun _ hq => hq, fun _ _ => rfl⟩
  have h8 := hL.eight
  have hp := hL.pos
  have O' : LoopCx.AtOct ⟨D, y, c, m0, γ, line, len, st.data.dmem⟩ k 0 st := by
    refine ⟨⟨O.pc, ⟨O.rsp, O.r15, O.df⟩, H, fun w hw => ?_, fun bl x t _ _ _ hp => ?_⟩, O.r12, O.rax⟩
    · obtain rfl := List.mem_singleton.mp hw
      exact O.byte
    · rcases hp with hp | ⟨-, hp⟩
      · exact absurd hp (Nat.not_lt_zero _)
      · exact absurd hp (Nat.not_lt_zero _)
  refine Eventually.monoR (LoopCx.octs_run hk hC.fill hC.layers hC.stage T (y.gp.numNtts / 8 - 1) 0 st
    (show 0 + (y.gp.numNtts / 8 - 1) + 1 = y.gp.numNtts / 8 by omega) O') fun s hs => hs.imp_right fun B => ?_
  refine ⟨B.pc, B.regs.rsp, B.regs.df, B.mem.loop.loop.frame, ⟨len, B.mem.loop.scr⟩, B.mem.kept, B.mem.same,
    fun q hq => ?_⟩
  refine Done.rows (B.done.mono fun bl x t hx _ _ _ => .inl ?_) h.gpOk h.winNw h8 hp hL.step D.m.dmem hq
  have hlane : 8 * t + 8 ≤ y.gp.numNtts := hx.lane
  show t < y.gp.numNtts / 8
  omega

end

#guard_axioms loop_run

end ProverX64V3Clmul.Ntt.GatheredRun
