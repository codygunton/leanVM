module

public import ProverX64V3Clmul.Ntt.GatheredRun.SweepCalls
import all ProverX64V3Clmul.Ntt.GatheredRun.BlockWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.SweepWalks
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure: the layers of the window's first block (1002 to 1206)

`stage_layers` proves `StageLayers` from the contracts of the three leaves. Its parts:

- `AtSweep L`: at the head of the loop over the sweeps (1029), before layer `L`. `start_run` comes to it from 1002.
- `AtBlk r L b`: at the head of the loop over a sweep's blocks, with `b` blocks done. `sweep_head` comes to it.
- `blk_run`: a block. It goes to the next block, to the next sweep, or to the write-back (`Out`).
- `blks_run` and `sweeps_run`: the two loops.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Model.Ntt
open ProverAsm.Runtime hiding Buf
open ProverX64V3Clmul.Runtime

set_option Elab.async false

@[expose] public section

/-- The head of the loop over the blocks of a sweep of `r` layers, and the return of its call. -/
def headR : Nat → Nat
  | 3 => 1083
  | 2 => 1116
  | _ => 1150
def retR : Nat → Nat
  | 3 => 1088
  | 2 => 1121
  | _ => 1155

/-- The captures, as the walk writes them. -/
def tblCapS : Nat → List (Nat × Sym)
  | 3 => cap3
  | 2 => cap2
  | _ => cap1

namespace LoopCx

/-- **At the head of the loop over the sweeps** (1029), before layer `L`. -/
structure AtSweep [Host] (X : LoopCx) (k L x t : Nat) (e0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1029)
  rsp : rspOf st.data = fr X.m0 8
  ins : X.InS (X.runW L) (X.y.stageG x t L) e0 st.data
  r12 : reg st.data .r12 = X.y.ntt
  r14 : reg st.data .r14 = BitVec.ofNat 64 (X.y.gp.layer + X.y.gp.g)
  rbp : reg st.data .rbp = BitVec.ofNat 64 X.y.gp.layer
  rax : reg st.data .rax = BitVec.ofNat 64 L
  lo : X.y.gp.layer ≤ L
  hi : L < X.y.gp.layer + X.y.gp.g

/-- **In a sweep of `r` layers from `L`** at directive `i`, with `b` blocks done, `rb` in RBX. -/
structure AtBlk [Host] (X : LoopCx) (k i r L b rb x t : Nat) (e0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  rsp : rspOf st.data = fr X.m0 8
  ins : X.InS (X.blockW' L r) (X.y.sweepG x t L b) e0 st.data
  r12 : reg st.data .r12 = X.y.ntt
  r13 : reg st.data .r13 = BitVec.ofNat 64 (2 ^ (L - X.y.gp.layer))
  r14 : reg st.data .r14 = BitVec.ofNat 64 (X.y.gp.layer + X.y.gp.g)
  rbp : reg st.data .rbp = BitVec.ofNat 64 X.y.gp.layer
  rbx : reg st.data .rbx = BitVec.ofNat 64 rb
  num : X.Sweep r L rb

/-- **At the write-back** (1207): the layers are done, and the row's stride in words is in the frame. -/
structure Out [Host] (X : LoopCx) (k x t : Nat) (e0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1207)
  rsp : rspOf st.data = fr X.m0 8
  ins : X.InS [(176, X.y.w), (24, BitVec.ofNat 64 (X.y.gp.step * X.y.gp.numNtts))]
    (X.y.stageG x t (X.y.gp.layer + X.y.gp.g)) e0 st.data

end LoopCx

end

public section

/-! ## Leaves -/

/-- A register of a leaf. -/
theorem regs_get {rs : List (Reg64 × Sym)} {S : SState} (ok : regsOk rs S = true) (n : Nat) {r : Reg64} {e : Sym}
    (hi : rs[n]? = some (r, e)) : S.reg r = some e :=
  of_decide_eq_true (List.all_eq_true.mp ok (r, e) (List.mem_of_getElem? hi))

/-- Words, from the values that a leaf wrote. -/
theorem words_of [Kraken.Labels] {env : Env} {m0 : MachineData} {d : DataMem} {vs : List (Nat × Sym)}
    {ws : List (Nat × BitVec 64)} (h : List.Forall₂ (fun v w => v.1 = w.1 ∧ v.2.eval env = w.2) vs ws) :
    (∀ v ∈ vs, WordAt d (fr m0 v.1) 8 (v.2.eval env).toNat) → Words m0 ws d := by
  induction h with
  | nil => exact fun _ w hw => absurd hw List.not_mem_nil
  | cons hab _ ih =>
    intro hv w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · have h' := hv _ List.mem_cons_self
      rwa [hab.1, hab.2] at h'
    · exact ih (fun v h' => hv v (List.mem_cons_of_mem _ h')) w hw

/-- A group with the same words. -/
theorem GroupAt.congr {d : DataMem} {s : BitVec 64} {R : Nat} {G G' : Nat → Nat → K} (h : GroupAt d s R G)
    (e : ∀ i < R, ∀ j < 64, G i j = G' i j) : GroupAt d s R G' := fun c hc j hj => by
  rw [h c hc j hj]
  unfold groupByte
  rw [e (c / 8) (by omega) (8 * (c % 8) + j / 8) (by omega)]

/-- A test that is negated. -/
theorem not_ev [Kraken.Labels] {env : Env} {c : SBool} : (SBool.not c).eval env = true ↔ ¬ c.eval env = true := by
  show (!c.eval env) = true ↔ _
  cases c.eval env <;> decide

/-- A pointer to the frame. -/
theorem ptr_ev [Kraken.Labels] {m0 : MachineData} {y : GJob} {d : MachineData} {ret : BitVec 64} (o : Nat) :
    (Sym.ptr 0 (o : Int)).eval (envB m0 y d ret) = fr m0 o := by
  show fr m0 0 + BitVec.ofInt 64 (o : Int) = _
  rw [BitVec.ofInt_natCast, fr_base]

/-- The next layer. -/
theorem nextL_ev [Kraken.Labels] {env : Env} {r L : Nat} (h : (Sym.load 0 144 8).eval env = BitVec.ofNat 64 L) :
    (nextL r).eval env = BitVec.ofNat 64 (L + r) := by
  unfold nextL
  split
  next h1 =>
    subst h1
    exact add_ev h rfl
  next => exact (add_ev (a := .lit r) (m := r) rfl h).trans (by rw [Nat.add_comm])

namespace LoopCx

section
variable [Host] {X : LoopCx} {k N : Nat} {st : MachineState} {e0 : DataMem}

/-- **A leaf of a walk in the layers**: the state in the layers, with the words that the leaf wrote. -/
theorem InS.leaf (T : X.Turn N) {ws ws' vw : List (Nat × BitVec 64)} {G : Nat → Nat → K} (Q : X.InS ws G e0 st.data)
    {ret : BitVec 64} {S : SState} {m : MachineData} {vs : List (Nat × Sym)}
    (hm : Match (envB X.m0 X.y st.data ret) S m) (ok : loopOk vs S = true) (hf : freeOk (vs.map Prod.fst) = true)
    (hsub : (vs.map Prod.fst).all (fun o => stageOs.contains o) = true)
    (hv : List.Forall₂ (fun v w => v.1 = w.1 ∧ v.2.eval (envB X.m0 X.y st.data ret) = w.2) vs vw)
    (hw : ∀ w ∈ ws', w ∈ ws) (ho : (ws'.map Prod.fst).all (offOk (vs.map Prod.fst)) = true) :
    X.InS (ws' ++ vw) G e0 m := by
  have H := Q.mem
  obtain ⟨h0, hN⟩ := T.stack H
  obtain ⟨h15, hdf, hk, hs⟩ := leaf_soft h0 hN (T.wf H) hm ok
  refine ⟨h15, hdf.trans Q.df, H.soft T.site T.grow T.co (fun _ h => h.elim) hf hk hs,
    (T.words H hf hs (fun _ h => h.elim) ho (Q.words.sub hw)).append (words_of hv fun v hv' => ?_),
    fun q hq => hk q (Q.kept q hq), fun q hq => (hs q fun h => hq ?_).trans (Q.same q hq),
    T.group H hf hs (fun _ _ h => h) Q.group⟩
  · obtain ⟨n, hn⟩ := List.getElem?_of_mem hv'
    have hle := (free_le hf v.1 (List.mem_map_of_mem hv')).2
    exact leaf_word hm ok n (o := v.1) (e := v.2) hn (Nat.le_trans hle (by decide)) rfl
  · rcases h with h | h | ⟨o, ho', h⟩
    · exact h.elim
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨o, List.contains_iff_mem.mp (List.all_eq_true.mp hsub o ho'), h⟩)

omit [Host] in
/-- Fewer words. -/
theorem InS.sub [Kraken.Labels] {ws ws' : List (Nat × BitVec 64)} {G : Nat → Nat → K} {m : MachineData}
    (Q : X.InS ws G e0 m) (h : ∀ w ∈ ws', w ∈ ws) : X.InS ws' G e0 m :=
  ⟨Q.r15, Q.df, Q.mem, Q.words.sub h, Q.kept, Q.same, Q.group⟩

omit [Host] in
/-- Another form of the group. -/
theorem InS.group' [Kraken.Labels] {ws : List (Nat × BitVec 64)} {G G' : Nat → Nat → K} {m : MachineData}
    (Q : X.InS ws G e0 m) (h : ∀ i < X.y.rows, ∀ j < 64, G i j = G' i j) : X.InS ws G' e0 m :=
  ⟨Q.r15, Q.df, Q.mem, Q.words, Q.kept, Q.same, Q.group.congr h⟩

/-- The state in the layers is the loops'. -/
theorem InS.regs {ws : List (Nat × BitVec 64)} {G : Nat → Nat → K} (Q : X.InS ws G e0 st.data)
    (hsp : rspOf st.data = fr X.m0 8) : X.Regs st.data := ⟨hsp, Q.r15, Q.df⟩

/-- The numbers of the pass. -/
theorem Turn.small' (T : X.Turn N) : X.y.gp.layer + X.y.gp.g ≤ 63 ∧ X.y.gp.g ≤ 18 :=
  ⟨Nat.le_trans T.site.gpOk.layer_g T.lane.dim, T.grow.small⟩

/-- The first block is a block of its layer. -/
theorem first_lt (T : X.Turn N) {x t : Nat} (hx : BlockIx X.y X.y.gp.firstBlock x t) :
    X.y.gp.firstBlock < 2 ^ X.y.gp.layer := by
  have hok := T.site.gpOk
  have hB : 0 < X.y.gp.B := Nat.two_pow_pos _
  have hbd := (hx.bounds hok).2
  have hdom := T.lane.dom
  have e : 2 ^ X.y.gp.D = 2 ^ X.y.gp.layer * X.y.gp.B := by
    show 2 ^ X.y.gp.D = 2 ^ X.y.gp.layer * 2 ^ (X.y.gp.D - X.y.gp.layer)
    rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_trans (Nat.le_add_right _ _) hok.layer_g)]
  rw [e] at hdom
  exact Nat.lt_of_mul_lt_mul_right (a := X.y.gp.B) (by omega)

/-- The row's stride in words is a word: the window has a block. -/
theorem stride_lt (T : X.Turn N) {d : DataMem} (H : X.In d) {x t : Nat} (hx : BlockIx X.y X.y.gp.firstBlock x t) :
    X.y.gp.step * X.y.gp.numNtts < 2 ^ 64 := by
  have hok := T.site.gpOk
  have hbd := hx.bounds hok
  have hw := H.loop.inv.win_nw
  have h1 : X.y.gp.step ≤ X.y.gp.held := by
    have e : X.y.gp.B = X.y.rows * X.y.gp.step := X.y.gp.B_eq hok.layer_g
    have h2 : X.y.gp.step ≤ X.y.rows * X.y.gp.step := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    omega
  have h2 : X.y.gp.step * X.y.gp.numNtts ≤ X.y.gp.held * X.y.gp.numNtts := Nat.mul_le_mul_right _ h1
  have h3 : 0 < X.y.gp.step * X.y.gp.numNtts := Nat.mul_pos (Nat.two_pow_pos _) T.lane.pos
  unfold GJob.winLen at hw
  omega

omit [Host] in
/-- The words of a sweep are words of the frame. -/
theorem words_off {r L o : Nat} (hr : r = 1 ∨ r = 2 ∨ r = 3) (ho : o ∈ (X.blockW' L r).map Prod.fst) :
    offOk [] o = true := by
  have key : ((X.blockW' L r).map Prod.fst).all (offOk []) = true := by
    rcases hr with rfl | rfl | rfl <;> rfl
  exact List.all_eq_true.mp key o ho

/-! ## From 1002 to the sweeps -/

/-- What the head writes. -/
theorem start_vals {d : MachineData} (H : X.In d.dmem) (h13 : reg d .r13 = X.y.w)
    (h14 : reg d .r14 = BitVec.ofNat 64 X.y.gp.firstBlock) {i : Sym} {v : BitVec 64}
    (hi : i.eval (envB X.m0 X.y d 0) = v) :
    List.Forall₂ (fun a w => a.1 = w.1 ∧ a.2.eval (envB X.m0 X.y d 0) = w.2) (startWs i)
      [(144, BitVec.ofNat 64 X.y.gp.layer), (176, X.y.w), (96, BitVec.ofNat 64 X.y.gp.numNtts), (24, v), (344, 0#64),
        (232, BitVec.ofNat 64 64), (448, BitVec.ofNat 64 X.y.gp.firstBlock)] :=
  .cons ⟨rfl, load_pass H 4 rfl⟩ (.cons ⟨rfl, h13⟩ (.cons ⟨rfl, load_pass H 6 rfl⟩ (.cons ⟨rfl, hi⟩
    (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, load_pass H 12 rfl⟩ (.cons ⟨rfl, h14⟩ .nil))))))

/-- **From 1002 to the first sweep**, or to the write-back if there is no layer. -/
theorem start_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (T : X.Turn N) {x t : Nat}
    (H : X.In st.data.dmem) (hG : GroupAt st.data.dmem X.line.1 X.y.rows (X.y.msgG x t))
    (hpc : st.pc = Host.addrOf (k + 1002)) (R : X.Regs st.data) (h12 : reg st.data .r12 = X.y.ntt)
    (h13 : reg st.data .r13 = X.y.w) (h14 : reg st.data .r14 = BitVec.ofNat 64 X.y.gp.firstBlock) :
    X.Run (fun s => X.D.stop s ∨ (X.Out k x t st.data.dmem s ∨ X.AtSweep k X.y.gp.layer x t st.data.dmem s)) st := by
  obtain ⟨S0, S1, hw, ⟨ok0, hr0⟩, ok1, hr1⟩ := wS_run
  obtain ⟨b1, -⟩ := T.small'
  have e4 := load_pass (X := X) (d := st.data) (ret := 0) H 4 (o := 80) (v := X.y.gp.layer) rfl
  have e5 := load_pass (X := X) (d := st.data) (ret := 0) H 5 (o := 88) (v := X.y.gp.g) rfl
  have eE : endS.eval (envB X.m0 X.y st.data 0) = BitVec.ofNat 64 (X.y.gp.layer + X.y.gp.g) := add_ev e4 e5
  have hc : cNoLayer.eval (envB X.m0 X.y st.data 0) = true ↔ X.y.gp.layer + X.y.gp.g ≤ X.y.gp.layer :=
    lt_ev e4 eE (by omega) (by omega)
  have Q : X.InS [] (X.y.stageG x t X.y.gp.layer) st.data.dmem st.data :=
    ⟨R.r15, R.df, H, fun w h => absurd h List.not_mem_nil, fun _ h => h, fun _ _ => rfl,
      hG.congr fun i _ j hj => (stageG_first hj).symm⟩
  refine toRun (walk_thenAcc (env := envB X.m0 X.y st.data 0) hk hw (T.wf H) ⟨trivial, trivial, trivial⟩
    (T.rd H) (T.wr H) hpc (R.mat H) ⟨fun s hs => .done _ (.inr (.inl ?_)), fun s hs => .done _ (.inr (.inr ?_)),
      trivial⟩)
  · have hm : Match (envB X.m0 X.y st.data 0) S0 s.data := hs.1
    have hle := hc.mp hs.2.1.1
    have P := Q.leaf T hm ok0 rfl (by decide) (start_vals H h13 h14 (mul_ev (a := .load 1 136 8)
      (b := .load 1 96 8) (load_pass H 11 rfl) (load_pass H 6 rfl))) (ws' := []) (fun _ h => h) rfl
    refine ⟨hs.2.2, leaf_rsp hm (o := 8) (regs_get hr0 0 rfl), (P.sub fun w hw' => ?_).group' fun i _ j _ => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl <;> simp
    · rw [show X.y.gp.layer + X.y.gp.g = X.y.gp.layer by omega]
  · have hm : Match (envB X.m0 X.y st.data 0) S1 s.data := hs.1
    have hlt : ¬ X.y.gp.layer + X.y.gp.g ≤ X.y.gp.layer := fun h => by
      have e := hc.mpr h
      rw [show cNoLayer.eval (envB X.m0 X.y st.data 0) = false from hs.2.1.1] at e
      exact Bool.false_ne_true e
    have P := Q.leaf T hm ok1 rfl (by decide) (start_vals H h13 h14 (load_pass H 11 rfl)) (ws' := []) (fun _ h => h)
      rfl
    refine ⟨hs.2.2, leaf_rsp hm (o := 8) (regs_get hr1 0 rfl), P.sub fun w hw' => ?_, (leaf_reg hm hr1 1 rfl).trans h12,
      (leaf_reg hm hr1 2 rfl).trans eE, (leaf_reg hm hr1 3 rfl).trans e4, (leaf_reg hm hr1 4 rfl).trans e4,
      Nat.le_refl _, by omega⟩
    simp only [runW, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-! ## The head of a sweep -/

/-- **The words of a sweep and its captures**, as the head writes them. -/
theorem sweep_vals {r L : Nat} {d : MachineData} (H : X.In d.dmem) (W : Words X.m0 (X.runW L) d.dmem)
    (h12 : reg d .r12 = X.y.ntt) (hlo : X.y.gp.layer ≤ L) (hL : L < 64)
    (hbp : reg d .rbp = BitVec.ofNat 64 X.y.gp.layer)
    (hax : reg d .rax = BitVec.ofNat 64 L)
    (hleft : leftS'.eval (envB X.m0 X.y d 0) = BitVec.ofNat 64 (X.y.left L)) (hn : X.y.left L < 58) (hr1 : 1 ≤ r)
    (hr3 : r ≤ 3) (hrl : r ≤ X.y.left L) :
    List.Forall₂ (fun a w => a.1 = w.1 ∧ a.2.eval (envB X.m0 X.y d 0) = w.2) (sweepWs r ++ tblCapS r)
      (X.sweepW L r ++ X.capW r) := by
  have e232 : (envB X.m0 X.y d 0).load 0 232 8 = BitVec.ofNat 64 64 :=
    load_word (W (232, BitVec.ofNat 64 64) (by simp [runW]))
  have e56 : (envB X.m0 X.y d 0).load 0 56 8 = X.line.1 := load_loop H (by simp [loopWords])
  have e80 : (envB X.m0 X.y d 0).load 0 80 8 = BitVec.ofNat 64 X.y.group := load_loop H (by simp [loopWords])
  have h264 : (Sym.bin .shl .W64 (.load 0 232 8) leftS').eval (envB X.m0 X.y d 0) =
      BitVec.ofNat 64 (2 ^ X.y.left L * 64) := by
    show BinOp.apply .shl .W64 ((envB X.m0 X.y d 0).load 0 232 8) (leftS'.eval (envB X.m0 X.y d 0)) = _
    rw [e232, hleft]
    exact width_eval hn
  have h208 : (Sym.bin .shr .W64 (.bin .shl .W64 (.lit 1) leftS') (.lit r)).eval (envB X.m0 X.y d 0) =
      BitVec.ofNat 64 (2 ^ (X.y.left L - r)) := by
    show BinOp.apply .shr .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (leftS'.eval (envB X.m0 X.y d 0)))
      (BitVec.ofNat 64 r) = _
    rw [hleft]
    exact slab_eval (by omega) hrl (by omega)
  have hcap : List.Forall₂ (fun a w => a.1 = w.1 ∧ a.2.eval (envB X.m0 X.y d 0) = w.2) (tblCapS r) (X.capW r) := by
    rcases (show r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl
    · exact .cons ⟨rfl, h12⟩ (.cons ⟨rfl, ptr_ev 144⟩ (.cons ⟨rfl, ptr_ev 360⟩ (.cons ⟨rfl, ptr_ev 264⟩
        (.cons ⟨rfl, ptr_ev 344⟩ (.cons ⟨rfl, e56⟩ (.cons ⟨rfl, e80⟩ (.cons ⟨rfl, ptr_ev 208⟩
          (.cons ⟨rfl, ptr_ev 232⟩ .nil))))))))
    · exact .cons ⟨rfl, ptr_ev 360⟩ (.cons ⟨rfl, h12⟩ (.cons ⟨rfl, ptr_ev 144⟩ (.cons ⟨rfl, ptr_ev 264⟩
        (.cons ⟨rfl, e56⟩ (.cons ⟨rfl, e80⟩ (.cons ⟨rfl, ptr_ev 344⟩ (.cons ⟨rfl, ptr_ev 208⟩
          (.cons ⟨rfl, ptr_ev 232⟩ .nil))))))))
    · exact .cons ⟨rfl, h12⟩ (.cons ⟨rfl, ptr_ev 144⟩ (.cons ⟨rfl, ptr_ev 360⟩ (.cons ⟨rfl, ptr_ev 264⟩
        (.cons ⟨rfl, e56⟩ (.cons ⟨rfl, e80⟩ (.cons ⟨rfl, ptr_ev 344⟩ (.cons ⟨rfl, ptr_ev 208⟩
          (.cons ⟨rfl, ptr_ev 232⟩ .nil))))))))
  exact .cons ⟨rfl, blocks_eval hax hbp hlo hL⟩ (.cons ⟨rfl, h264⟩ (.cons ⟨rfl, ptr_ev 448⟩ (.cons ⟨rfl, ptr_ev 456⟩
    (.cons ⟨rfl, h208⟩ hcap))))

/-- **From the head of a sweep to its first block.** -/
theorem sweep_head (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (T : X.Turn N) {L x t : Nat}
    (hx : BlockIx X.y X.y.gp.firstBlock x t) (O : X.AtSweep k L x t e0 st) :
    X.Run (fun s => X.AtBlk k (headR (X.y.radix L)) (X.y.radix L) L 0 0 x t e0 s) st := by
  obtain ⟨S2, S1, S3, hw, ⟨ok2, hr2⟩, ⟨ok1, hr1⟩, ok3, hr3⟩ := wL_run
  obtain ⟨b1, b2⟩ := T.small'
  have hlo := O.lo
  have hhi := O.hi
  have H := O.ins.mem
  have hle : X.y.left L ≤ 18 := by
    unfold GJob.left
    omega
  have hleft : leftS'.eval (envB X.m0 X.y st.data 0) = BitVec.ofNat 64 (X.y.left L) :=
    left_eval O.r14 O.rax (Nat.le_of_lt hhi)
  have hrad : radS.eval (envB X.m0 X.y st.data 0) = BitVec.ofNat 64 (X.y.radix L) := radS_eval hleft (by omega)
  obtain ⟨r1, r2, r3⟩ := radix_le hhi
  have hc2 : cTwo.eval (envB X.m0 X.y st.data 0) = true ↔ X.y.radix L = 2 :=
    eq_ev hrad (b := .lit 2) (n := 2) rfl (by omega) (by decide)
  have hc3 : cNot3.eval (envB X.m0 X.y st.data 0) = true ↔ ¬ X.y.radix L = 3 :=
    not_ev.trans (not_congr (eq_ev hrad (b := .lit 3) (n := 3) rfl (by omega) (by decide)))
  -- a leaf, for the number of the sweep's layers
  have fin : ∀ (r : Nat) (S : SState) (s : MachineState), X.y.radix L = r → Match (envB X.m0 X.y st.data 0) S s.data →
      loopOk (sweepWs r ++ tblCapS r) S = true → regsOk ((.r13, blocksS) :: sweepRs (.lit 0)) S = true →
      freeOk ((sweepWs r ++ tblCapS r).map Prod.fst) = true →
      ((sweepWs r ++ tblCapS r).map Prod.fst).all (fun o => stageOs.contains o) = true →
      ((X.runW L).map Prod.fst).all (offOk ((sweepWs r ++ tblCapS r).map Prod.fst)) = true →
      s.pc = Host.addrOf (k + headR r) → X.AtBlk k (headR r) r L 0 0 x t e0 s :=
    fun r S s er hm ok hr f1 f2 f3 hpc => by
    have P := O.ins.leaf T hm ok f1 f2 (sweep_vals H O.ins.words O.r12 hlo (by omega) O.rbp O.rax hleft (by omega)
      (by omega) (by omega) (by omega)) (fun _ h => h) f3
    refine ⟨hpc, leaf_rsp hm (o := 8) (regs_get hr 1 rfl), ?_, (leaf_reg hm hr 2 rfl).trans O.r12,
      (leaf_reg hm hr 0 rfl).trans (blocks_eval O.rax O.rbp hlo (by omega)), (leaf_reg hm hr 3 rfl).trans O.r14,
      (leaf_reg hm hr 4 rfl).trans O.rbp, leaf_reg hm hr 5 rfl, ⟨hlo, hhi, er, Nat.two_pow_pos _, first_lt T hx⟩⟩
    rw [sweepG_zero]
    exact P.sub fun w hw' => by rwa [blockW', List.append_assoc] at hw'
  refine toRun (walk_thenAcc (env := envB X.m0 X.y st.data 0) hk hw (T.wf H) ⟨trivial, trivial, trivial, trivial⟩
    (T.rd H) (T.wr H) O.pc ((O.ins.regs O.rsp).mat H) ⟨fun s hs => .done _ ?_, fun s hs => .done _ ?_,
      fun s hs => .done _ ?_, trivial⟩)
  · have er := hc2.mp hs.2.1.1
    rw [er]
    exact fin 2 S2 s er hs.1 ok2 hr2 (by decide) (by decide) rfl hs.2.2
  · have h3 := hc3.mp hs.2.1.1
    have h2 : ¬ X.y.radix L = 2 := fun h => by
      have e := hc2.mpr h
      rw [show cTwo.eval (envB X.m0 X.y st.data 0) = false from hs.2.1.2.1] at e
      exact Bool.false_ne_true e
    have er : X.y.radix L = 1 := by omega
    rw [er]
    exact fin 1 S1 s er hs.1 ok1 hr1 (by decide) (by decide) rfl hs.2.2
  · have h3 : X.y.radix L = 3 := Decidable.byContradiction fun h => by
      have e := hc3.mpr h
      rw [show cNot3.eval (envB X.m0 X.y st.data 0) = false from hs.2.1.1] at e
      exact Bool.false_ne_true e
    rw [h3]
    exact fin 3 S3 s h3 hs.1 ok3 hr3 (by decide) (by decide) rfl hs.2.2

/-! ## A block -/

omit [Host] in
/-- The walk to a leaf's call, for each number of layers. -/
theorem call_walk {r : Nat} (hr : r = 1 ∨ r = 2 ∨ r = 3) : ∃ S,
    run ProverX64V3Clmul.Ntt.RunClosure0.code jtL cutsL (headR r) sLoop = some [⟨[], S, .call (leafL r) (retR r)⟩] ∧
      loopOk [] S = true ∧
      regsOk [(.rsp, .ptr 0 0), (.r12, .reg .r12), (.r14, .reg .r14), (.rbp, .reg .rbp), (.rbx, .reg .rbx),
        (.r13, .reg .r13), (.rdi, .ptr 0 272), (.rsi, .reg .rbx)] S = true := by
  rcases hr with rfl | rfl | rfl
  · exact wC1_run
  · exact wC2_run
  · exact wC3_run

omit [Host] in
/-- The walk from a leaf's return, for each number of layers. -/
theorem back_walk {r : Nat} (hr : r = 1 ∨ r = 2 ∨ r = 3) : ∃ S0 S1 S2,
    run ProverX64V3Clmul.Ntt.RunClosure0.code jtL cutsL (retR r) sLoop =
      some [⟨[(cMore, true)], S0, .at (headR r)⟩, ⟨[(cEnd r, true), (cMore, false)], S1, .at 1207⟩,
        ⟨[(cEnd r, false), (cMore, false)], S2, .at 1029⟩] ∧ sweepBackOk r S0 S1 S2 = true := by
  rcases hr with rfl | rfl | rfl
  · exact wR1_run
  · exact wR2_run
  · exact wR3_run

/-- **The call for a block**, back at its return: one block more is done. -/
theorem blk_call (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (T : X.Turn N) {r L b x t : Nat}
    (hB : BlockCall r N) (hr : r = 1 ∨ r = 2 ∨ r = 3) (hx : BlockIx X.y X.y.gp.firstBlock x t)
    (O : X.AtBlk k (headR r) r L b b x t e0 st) :
    X.Run (fun s => X.D.stop s ∨ X.AtBlk k (retR r) r L (b + 1) b x t e0 s) st := by
  obtain ⟨S, hw, ok, hr'⟩ := call_walk hr
  have H := O.ins.mem
  refine Eventually.bindR (toRun (walk_thenAcc (env := envB X.m0 X.y st.data (Host.addrOf (k + retR r)).toBitVec) hk hw
    (T.wf H) ⟨rfl, trivial⟩ (T.rd H) (T.wr H) O.pc ((O.ins.regs O.rsp).mat H) ⟨fun s hs => .done s hs, trivial⟩))
    fun s hs => ?_
  have hm : Match (envB X.m0 X.y st.data (Host.addrOf (k + retR r)).toBitVec) S s.data := hs.1
  have P := O.ins.leaf T hm ok rfl rfl .nil (fun _ h => h) (List.all_eq_true.mpr fun _ ho => words_off hr ho)
  rw [List.append_nil] at P
  have hsp : rspOf s.data = fr X.m0 0 := leaf_rsp hm (o := 0) (regs_get hr' 0 rfl)
  refine Eventually.monoR (hB X L b x t e0 s T hx O.num P hs.2.2.1 hsp ((leaf_reg hm hr' 6 rfl).trans (ptr_ev 272))
    ((leaf_reg hm hr' 7 rfl).trans O.rbx)) fun s' h => h.imp_right fun ⟨p1, p2, p3, p4⟩ => ?_
  refine ⟨p1.trans hs.2.2.2, ?_, p3, (p4 .r12 rfl).trans ((leaf_reg hm hr' 1 rfl).trans O.r12),
    (p4 .r13 rfl).trans ((leaf_reg hm hr' 5 rfl).trans O.r13),
    (p4 .r14 rfl).trans ((leaf_reg hm hr' 2 rfl).trans O.r14),
    (p4 .rbp rfl).trans ((leaf_reg hm hr' 3 rfl).trans O.rbp),
    (p4 .rbx rfl).trans ((leaf_reg hm hr' 4 rfl).trans O.rbx),
    O.num⟩
  rw [p2, hsp]
  exact fr_add X.m0 0 8

/-- **After a block**: the next block, the next sweep, or the write-back. -/
theorem blk_next (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (T : X.Turn N) {r L b x t : Nat}
    (hr : r = 1 ∨ r = 2 ∨ r = 3) (O : X.AtBlk k (retR r) r L (b + 1) b x t e0 st) :
    X.Run (fun s => X.D.stop s ∨
      ((b + 1 < 2 ^ (L - X.y.gp.layer) ∧ X.AtBlk k (headR r) r L (b + 1) (b + 1) x t e0 s) ∨
        (X.Out k x t e0 s ∨ X.AtSweep k (L + r) x t e0 s))) st := by
  obtain ⟨S0, S1, S2, hw, ok⟩ := back_walk hr
  simp only [sweepBackOk, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨ok0, hr0⟩, ok1, hr1⟩, ok2, hr2⟩ := ok
  obtain ⟨b1, b2⟩ := T.small'
  have F := O.num
  have H := O.ins.mem
  obtain ⟨-, n2, -, n4, -⟩ := F.nums T
  have hb := F.blk
  have hlo := F.lo
  have hhi := F.hi
  have hrl : L + r ≤ X.y.gp.layer + X.y.gp.g := by
    have := F.rle
    unfold GJob.left at this
    omega
  have ew : ∀ w ∈ X.runW L, w ∈ X.blockW' L r := fun w h => List.mem_append_left _ (List.mem_append_left _ h)
  have e144 : (envB X.m0 X.y st.data 0).load 0 144 8 = BitVec.ofNat 64 L :=
    load_word (O.ins.words (144, BitVec.ofNat 64 L) (ew _ (by simp [runW])))
  have e24 : (envB X.m0 X.y st.data 0).load 0 24 8 = BitVec.ofNat 64 X.y.gp.step :=
    load_word (O.ins.words (24, BitVec.ofNat 64 X.y.gp.step) (ew _ (by simp [runW])))
  have e96 : (envB X.m0 X.y st.data 0).load 0 96 8 = BitVec.ofNat 64 X.y.gp.numNtts :=
    load_word (O.ins.words (96, BitVec.ofNat 64 X.y.gp.numNtts) (ew _ (by simp [runW])))
  have eb : nextB.eval (envB X.m0 X.y st.data 0) = BitVec.ofNat 64 (b + 1) := add_ev (a := .reg .rbx) O.rbx rfl
  have eL : (nextL r).eval (envB X.m0 X.y st.data 0) = BitVec.ofNat 64 (L + r) := nextL_ev e144
  have hm' : cMore.eval (envB X.m0 X.y st.data 0) = true ↔ ¬ 2 ^ (L - X.y.gp.layer) = b + 1 :=
    not_ev.trans (not_congr (eq_ev (env := envB X.m0 X.y st.data 0) (a := .reg .r13) O.r13 eb n2 (by omega)))
  have he : (cEnd r).eval (envB X.m0 X.y st.data 0) = true ↔ X.y.gp.layer + X.y.gp.g ≤ L + r :=
    lt_ev eL (b := .reg .r14) O.r14 (by omega) (by omega)
  -- the group after the last block
  have hlast : cMore.eval (envB X.m0 X.y st.data 0) = false → ∀ i < X.y.rows, ∀ j < 64,
      X.y.sweepG x t L (b + 1) i j = X.y.stageG x t (L + r) i j := fun hc i hi j _ => by
    have e : 2 ^ (L - X.y.gp.layer) = b + 1 := Decidable.byContradiction fun h => by
      rw [hm'.mpr h] at hc
      exact Bool.false_ne_true hc.symm
    rw [← e, sweepG_all hlo (Nat.le_of_lt hhi) hi, F.rad]
  have hbase : ∀ w ∈ (X.runW L).take 5, w ∈ X.blockW' L r := fun w h => ew w (List.mem_of_mem_take h)
  refine toRun (walk_thenAcc (env := envB X.m0 X.y st.data 0) hk hw (T.wf H) ⟨trivial, trivial, trivial, trivial⟩
    (T.rd H) (T.wr H) O.pc ((O.ins.regs O.rsp).mat H) ⟨fun s hs => .done _ (.inr (.inl ?_)),
      fun s hs => .done _ (.inr (.inr (.inl ?_))), fun s hs => .done _ (.inr (.inr (.inr ?_))), trivial⟩)
  · have hm : Match (envB X.m0 X.y st.data 0) S0 s.data := hs.1
    have hne := hm'.mp hs.2.1.1
    have hlt : b + 1 < 2 ^ (L - X.y.gp.layer) := Nat.lt_of_le_of_ne hb fun h => hne h.symm
    have P := O.ins.leaf T hm ok0 rfl rfl .nil (fun _ h => h) (List.all_eq_true.mpr fun _ ho => words_off hr ho)
    rw [List.append_nil] at P
    exact ⟨hlt, hs.2.2, leaf_rsp hm (o := 8) (regs_get hr0 1 rfl), P, (leaf_reg hm hr0 2 rfl).trans O.r12,
      (leaf_reg hm hr0 0 rfl).trans O.r13, (leaf_reg hm hr0 3 rfl).trans O.r14, (leaf_reg hm hr0 4 rfl).trans O.rbp,
      (leaf_reg hm hr0 5 rfl).trans eb, ⟨hlo, hhi, F.rad, hlt, F.dom⟩⟩
  · have hm : Match (envB X.m0 X.y st.data 0) S1 s.data := hs.1
    have hE : L + r = X.y.gp.layer + X.y.gp.g := Nat.le_antisymm hrl (he.mp hs.2.1.1)
    have P := O.ins.leaf T hm ok1 rfl rfl (.cons ⟨rfl, eL⟩ (.cons ⟨rfl, rfl⟩
      (.cons ⟨rfl, mul_ev (a := .load 0 24 8) (b := .load 0 96 8) e24 e96⟩ .nil)))
      (vw := [(144, BitVec.ofNat 64 (L + r)), (344, 0#64), (24, BitVec.ofNat 64 (X.y.gp.step * X.y.gp.numNtts))])
      (ws' := [(176, X.y.w)]) (fun w h => ew w (by
        rw [List.mem_singleton.mp h]
        simp [runW])) rfl
    refine ⟨hs.2.2, leaf_rsp hm (o := 8) (regs_get hr1 0 rfl), (P.sub fun w hw' => ?_).group' fun i hi j hj => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl <;> simp
    · rw [hlast hs.2.1.2.1 i hi j hj, hE]
  · have hm : Match (envB X.m0 X.y st.data 0) S2 s.data := hs.1
    have hlt : L + r < X.y.gp.layer + X.y.gp.g := Nat.lt_of_not_le fun h => by
      have e := he.mpr h
      rw [show (cEnd r).eval (envB X.m0 X.y st.data 0) = false from hs.2.1.1] at e
      exact Bool.false_ne_true e
    have P := O.ins.leaf T hm ok2 rfl rfl (.cons ⟨rfl, eL⟩ (.cons ⟨rfl, rfl⟩ .nil))
      (vw := [(144, BitVec.ofNat 64 (L + r)), (344, 0#64)]) hbase rfl
    exact ⟨hs.2.2, leaf_rsp hm (o := 8) (regs_get hr2 0 rfl), P.group' (hlast hs.2.1.2.1),
      (leaf_reg hm hr2 1 rfl).trans O.r12, (leaf_reg hm hr2 2 rfl).trans O.r14, (leaf_reg hm hr2 3 rfl).trans O.rbp,
      (leaf_reg hm hr2 4 rfl).trans eL, Nat.le_trans hlo (Nat.le_add_right _ _), hlt⟩

/-! ## The loops -/

/-- **The blocks of a sweep**, from block `b`. -/
theorem blks_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (T : X.Turn N) {r L x t : Nat}
    (hB : BlockCall r N) (hr : r = 1 ∨ r = 2 ∨ r = 3) (hx : BlockIx X.y X.y.gp.firstBlock x t) :
    ∀ (n b : Nat) (st : MachineState), 2 ^ (L - X.y.gp.layer) ≤ b + n → X.AtBlk k (headR r) r L b b x t e0 st →
      X.Run (fun s => X.D.stop s ∨ (X.Out k x t e0 s ∨ X.AtSweep k (L + r) x t e0 s)) st
  | 0, _, _, hn, O => absurd O.num.blk (Nat.not_lt.mpr hn)
  | n + 1, b, _, hn, O => andThen (blk_call hk T hB hr hx O) fun _ O1 => andThen (blk_next hk T hr O1) fun s h =>
    h.elim (fun h => blks_run hk T hB hr hx n (b + 1) s (by omega) h.2) fun h => .done _ (.inr h)

/-- **The sweeps**, from layer `L`. -/
theorem sweeps_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (T : X.Turn N) {x t : Nat}
    (hB : ∀ r, r = 1 ∨ r = 2 ∨ r = 3 → BlockCall r N) (hx : BlockIx X.y X.y.gp.firstBlock x t) :
    ∀ (n L : Nat) (st : MachineState), X.y.gp.layer + X.y.gp.g ≤ L + n → X.AtSweep k L x t e0 st →
      X.Run (fun s => X.D.stop s ∨ X.Out k x t e0 s) st
  | 0, _, _, hn, O => absurd O.hi (Nat.not_lt.mpr hn)
  | n + 1, L, _, hn, O => by
    obtain ⟨r1, -, r3⟩ := radix_le O.hi
    have hr : X.y.radix L = 1 ∨ X.y.radix L = 2 ∨ X.y.radix L = 3 := by omega
    refine (sweep_head hk T hx O).bindR fun s1 O1 => ?_
    refine andThen (blks_run hk T (hB _ hr) hr hx (2 ^ (L - X.y.gp.layer)) 0 s1 (by omega) O1) fun s h => ?_
    rcases h with h | h
    · exact .done _ (.inr h)
    · exact sweeps_run hk T hB hx n (L + X.y.radix L) s (by omega) h

/-- **The layers of the window's first block**, from the contracts of the three leaves. -/
theorem stage_layers {N0 : Nat} (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (h3 : OctIn N0)
    (h2 : QuadIn N0) (h1 : LoneIn N0) (hN : N0 + 512 ≤ N) : StageLayers k N := by
  intro X x t st T H hx _ _ hG hpc R h12 h13 h14
  have hB : ∀ r, r = 1 ∨ r = 2 ∨ r = 3 → BlockCall r N := fun r hr => by
    rcases hr with rfl | rfl | rfl
    · exact lone_call h1 hN
    · exact quad_call h2 hN
    · exact oct_call h3 hN
  have hfin : ∀ s, X.Out k x t st.data.dmem s → s.pc = Host.addrOf (k + 1207) ∧ X.Regs s.data ∧
      Kept st.data.dmem s.data.dmem ∧ SameOutside st.data.dmem s.data.dmem (X.Soft (X.grp X.line.1) stageOs) ∧
      WordAt s.data.dmem (fr X.m0 176) 8 X.y.w.toNat ∧
      WordAt s.data.dmem (fr X.m0 24) 8 (X.y.gp.step * X.y.gp.numNtts) ∧
      GroupAt s.data.dmem X.line.1 X.y.rows (X.y.blockG X.y.gp.firstBlock x t) := fun s O => by
    have Q := O.ins
    have w24 : WordAt s.data.dmem (fr X.m0 24) 8 (X.y.gp.step * X.y.gp.numNtts) :=
      Q.words.nat (List.mem_cons_of_mem _ List.mem_cons_self) (stride_lt T H hx)
    exact ⟨O.pc, Q.regs O.rsp, Q.kept, Q.same, Q.words (176, X.y.w) List.mem_cons_self, w24,
      Q.group.congr fun i hi j hj => stageG_last T.site.gpOk hx hi hj⟩
  refine andThen (start_run hk T H hG hpc R h12 h13 h14) fun s h => ?_
  rcases h with h | h
  · exact .done _ (.inr (hfin s h))
  · exact Eventually.monoR (sweeps_run hk T hB hx X.y.gp.g X.y.gp.layer s (Nat.le_refl _) h) fun s' h' =>
      h'.imp_right (hfin s')

end

end LoopCx

end

#guard_axioms LoopCx.stage_layers

end ProverX64V3Clmul.Ntt.GatheredRun
