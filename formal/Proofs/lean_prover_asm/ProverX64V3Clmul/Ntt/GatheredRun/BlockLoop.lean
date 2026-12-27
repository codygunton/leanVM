module

public import ProverX64V3Clmul.Ntt.GatheredRun.BlockCalls
import all ProverX64V3Clmul.Ntt.GatheredRun.BlockWalks
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure: its loops over lane groups, tasks and blocks

The states at the heads of the loops, and the runs between them. Each state has the frame's words that its loop needs,
and the blocks that are written (`Done`).

- `oct_run`: from a group of eight lanes (941) to its first task (956).
- `fill_run`: a task's group in the stage, from `FillCall`. `first_run`: then the first of its blocks (982).
- `block_run`: a block, from its head to its write-back's end (976), from `LayersCall` or `StageLayers`.
- `step_run`: the next block, or the end of the task (951). `next_run`: the next task, the next group, or the end.
- `loop_run`: the loops, from their head to their end (1516), with the claim's rows written.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc

set_option Elab.async false

@[expose] public section

/-- The frame's words for the lanes from `8 t`. -/
def octW (t : Nat) : List (Nat × BitVec 64) :=
  [(240, BitVec.ofNat 64 (64 * t)), (248, BitVec.ofNat 64 (8 * t)), (384, BitVec.ofNat 64 (t + 1)),
    (400, BitVec.ofNat 64 t)]

/-- The frame's words for task `x`. -/
def taskW (x : Nat) : List (Nat × BitVec 64) := [(88, BitVec.ofNat 64 (8 * x)), (408, BitVec.ofNat 64 x)]

/-- The frame's words for block `bl`: the window's first block, and the block. -/
def blockW (y : GJob) (bl : Nat) : List (Nat × BitVec 64) :=
  [(256, BitVec.ofNat 64 y.gp.firstBlock), (160, BitVec.ofNat 64 bl)]

/-- The words that the head of block `bl` writes. -/
def placeW (y : GJob) (bl x t : Nat) : List (Nat × BitVec 64) :=
  [(48, BitVec.ofNat 64 y.gp.B), (184, BitVec.ofNat 64 y.gp.firstRow), (192, BitVec.ofNat 64 y.gp.numNtts),
    (40, BitVec.ofNat 64 (y.place bl x t)), (112, BitVec.ofNat 64 bl)]

/-- The tasks before task `x` of the lanes from `8 t`. -/
def Before (x t : Nat) (_ x' t' : Nat) : Prop := t' < t ∨ (t' = t ∧ x' < x)

/-- These, and the task's blocks from `m` on. -/
def From (m x t : Nat) (bl' x' t' : Nat) : Prop := Before x t bl' x' t' ∨ (m ≤ bl' ∧ x' = x ∧ t' = t)

namespace LoopCx

/-- At directive `i`, in the loops: the registers, the memory, and the blocks written. -/
structure At [Host] (X : LoopCx) (k i : Nat) (ws : List (Nat × BitVec 64)) (P : Nat → Nat → Nat → Prop)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  regs : X.Regs st.data
  mem : X.In st.data.dmem
  words : Words X.m0 ws st.data.dmem
  done : Done X.y X.c st.data.dmem P

/-- **At the head of a group of eight lanes** (941). -/
structure AtOct [Host] (X : LoopCx) (k t : Nat) (st : MachineState) : Prop where
  at' : X.At k 941 [(240, BitVec.ofNat 64 (64 * t))] (Before 0 t) st
  r12 : reg st.data .r12 = X.y.ntt
  rax : reg st.data .rax = BitVec.ofNat 64 t

/-- **At the head of task `x`** (956). -/
structure AtTask [Host] (X : LoopCx) (k x t : Nat) (st : MachineState) : Prop where
  at' : X.At k 956 (octW t) (Before x t) st
  r12 : reg st.data .r12 = X.y.ntt
  rax : reg st.data .rax = BitVec.ofNat 64 x

/-- **After `fill`** (967): the task's group is in the stage. -/
structure AtFilled [Host] (X : LoopCx) (k x t : Nat) (st : MachineState) : Prop where
  at' : X.At k 967 (octW t ++ taskW x) (Before x t) st
  r12 : reg st.data .r12 = X.y.ntt
  group : GroupAt st.data.dmem X.line.1 X.y.rows (X.y.msgG x t)

/-- **At the head of the block before `m`** (982). -/
structure AtBlock [Host] (X : LoopCx) (k m x t : Nat) (st : MachineState) : Prop where
  at' : X.At k 982 (octW t ++ taskW x ++ blockW X.y (m - 1)) (From m x t) st
  r12 : reg st.data .r12 = X.y.ntt
  r14 : reg st.data .r14 = BitVec.ofNat 64 m
  group : GroupAt st.data.dmem X.line.1 X.y.rows (X.y.msgG x t)
  lo : X.y.gp.firstBlock < m
  hi : m ≤ X.y.gp.firstBlock + X.y.gp.held / X.y.gp.B

/-- **After the head of block `bl`**, at its layers: 1002 for the window's first block, 1159 for the others. -/
structure AtHead [Host] (X : LoopCx) (k i bl x t : Nat) (st : MachineState) : Prop where
  at' : X.At k i (octW t ++ taskW x ++ blockW X.y bl ++ placeW X.y bl x t) (From (bl + 1) x t) st
  r12 : reg st.data .r12 = X.y.ntt
  r13 : reg st.data .r13 = X.y.w
  r14 : reg st.data .r14 = BitVec.ofNat 64 bl
  group : GroupAt st.data.dmem X.line.1 X.y.rows (X.y.msgG x t)
  ix : BlockIx X.y bl x t

/-- **After block `bl`** (976): it is written, and the task's group is in the stage if there is a block left. -/
structure AtMid [Host] (X : LoopCx) (k bl x t : Nat) (st : MachineState) : Prop where
  at' : X.At k 976 (octW t ++ taskW x ++ blockW X.y bl ++ [(112, BitVec.ofNat 64 bl)]) (From bl x t) st
  group : X.y.gp.firstBlock < bl → GroupAt st.data.dmem X.line.1 X.y.rows (X.y.msgG x t)
  ix : BlockIx X.y bl x t

/-- **At the end of task `x`** (951). -/
structure AtNext [Host] (X : LoopCx) (k x t : Nat) (st : MachineState) : Prop where
  at' : X.At k 951 (octW t ++ taskW x) (Before (x + 1) t) st
  r12 : reg st.data .r12 = X.y.ntt

/-- **After the last task of a group of lanes**: at the next group, or at the loops' end. -/
def AtTurn [Host] (X : LoopCx) (k t : Nat) (st : MachineState) : Prop :=
  (t + 1 < X.y.gp.numNtts / 8 ∧ X.AtOct k (t + 1) st) ∨
    (t + 1 = X.y.gp.numNtts / 8 ∧ X.At k 1516 [] (Before 0 (t + 1)) st)

end LoopCx

end

public section

namespace LoopCx

section
variable [Host] {X : LoopCx} {k N : Nat} {st : MachineState}

/-- A part of the loops, or a stop, then the next part. -/
theorem andThen {P Q : MachineState → Prop} (h : X.Run (fun s => X.D.stop s ∨ P s) st)
    (g : ∀ s, P s → X.Run (fun s' => X.D.stop s' ∨ Q s') s) : X.Run (fun s => X.D.stop s ∨ Q s) st :=
  h.bindR fun s hs => hs.elim (fun hs => .done _ (.inl hs)) (g s)

/-- **A walk of the loops**, from a state that `At` describes: each leaf, with its memory and the words kept. -/
theorem At.leaf {i : Nat} {ws : List (Nat × BitVec 64)} {P : Nat → Nat → Nat → Prop} (T : X.Turn N)
    (A : X.At k i ws P st) {ret : BitVec 64} {S : SState} {s : MachineState} {vs : List (Nat × Sym)} {os : List Nat}
    (hm : Match (envB X.m0 X.y st.data ret) S s.data) (ok : loopOk vs S = true) (hos : vs.map Prod.fst = os)
    (hf : freeOk os = true) : reg s.data .r15 = X.y.pass ∧ s.data.df = false ∧ X.In s.data.dmem ∧
      SameOutside st.data.dmem s.data.dmem (X.Soft (fun _ => False) os) ∧ Done X.y X.c s.data.dmem P ∧
      ∀ ws' : List (Nat × BitVec 64), (∀ w ∈ ws', w ∈ ws) → (ws'.map Prod.fst).all (offOk os) = true →
        Words X.m0 ws' s.data.dmem := by
  subst hos
  obtain ⟨h0, hN⟩ := T.stack A.mem
  obtain ⟨h15, hdf, hk, hs⟩ := leaf_soft h0 hN (T.wf A.mem) hm ok
  exact ⟨h15, hdf.trans A.regs.df, A.mem.soft T.site T.grow T.co (fun _ h => h.elim) hf hk hs, hs,
    T.done A.mem hf hs (fun _ _ h => h) A.done, fun ws' h1 h2 =>
      T.words A.mem hf hs (fun _ h => h.elim) h2 (A.words.sub h1)⟩

/-- RSP at a leaf, by the frame's offset. -/
theorem leaf_rsp {S : SState} {d m : MachineData} {ret : BitVec 64} (hm : Match (envB X.m0 X.y d ret) S m) {o : Nat}
    (h : S.reg .rsp = some (.ptr 0 (o : Int))) : rspOf m = fr X.m0 o := by
  have e : reg m .rsp = fr X.m0 0 + BitVec.ofInt 64 (o : Int) := hm.regs .rsp _ h
  rw [show rspOf m = reg m .rsp from rfl, e, BitVec.ofInt_natCast, fr_base]

/-- The pass's numbers are words. -/
theorem Turn.small (_T : X.Turn N) {e : DataMem} (H : X.In e) : X.y.gp.numNtts < 2 ^ 64 ∧ X.y.gp.B < 2 ^ 64 ∧
    X.y.gp.step < 2 ^ 64 ∧ X.y.gp.firstRow < 2 ^ 64 ∧ X.y.gp.firstBlock + X.y.gp.held / X.y.gp.B < 2 ^ 64 ∧
    X.c.stop < 2 ^ 64 := by
  have h := H.loop.inv
  refine ⟨ProverX64V3Clmul.Trace.lt_of_wordAt (h.word 6 96 _ rfl), ProverX64V3Clmul.Trace.lt_of_wordAt
    (h.word 10 128 _ rfl), ProverX64V3Clmul.Trace.lt_of_wordAt (h.word 11 136 _ rfl), ?_,
    ProverX64V3Clmul.Trace.lt_of_wordAt (h.word 9 120 _ rfl), ?_⟩
  · obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, w4, -⟩, -⟩ := h
    exact w4.1
  · rw [← H.loop.pre.2.2.1]
    exact (reg X.m0 .rdx).isLt

/-- **From a group of eight lanes to its first task.** -/
theorem oct_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (T : X.Turn N) {t : Nat}
    (O : X.AtOct k t st) : X.Run (fun s => X.D.stop s ∨ X.AtTask k X.c.start t s) st := by
  obtain ⟨S, hw, ok, hr⟩ := wOct_run
  have A := O.at'
  refine toRun (walk_thenAcc (env := envB X.m0 X.y st.data 0) hk hw (T.wf A.mem) ⟨trivial, trivial⟩ (T.rd A.mem)
    (T.wr A.mem) A.pc (A.regs.mat A.mem) ⟨fun s hs => .done _ (.inr ?_), trivial⟩)
  have hm : Match (envB X.m0 X.y st.data 0) S s.data := hs.1
  obtain ⟨h15, hdf, H, -, hd, hkeep⟩ := A.leaf T hm ok rfl (by decide)
  have eax : (Sym.reg .rax).eval (envB X.m0 X.y st.data 0) = BitVec.ofNat 64 t := O.rax
  have est : reg X.m0 .rsi = BitVec.ofNat 64 X.c.start := by
    rw [← A.mem.loop.pre.2.1]
    exact (ProverX64V3Clmul.Trace.ofNat_toNat' _).symm
  refine ⟨⟨hs.2.2, ⟨leaf_rsp hm (o := 8) (of_decide_eq_true (List.all_eq_true.mp hr _ List.mem_cons_self)), h15,
    hdf⟩, H, fun w hw' => ?_, hd.mono fun bl x' t' _ h1 _ hp => ?_⟩, (leaf_reg hm hr 1 rfl).trans O.r12, ?_⟩
  · simp only [octW, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl
    · exact hkeep [(240, BitVec.ofNat 64 (64 * t))] (fun _ h => h) rfl _ List.mem_cons_self
    · exact leaf_word hm ok 2 rfl (by decide) ((mul_ev eax rfl).trans (by rw [Nat.mul_comm]))
    · exact leaf_word hm ok 0 rfl (by decide) (add_ev eax rfl)
    · exact leaf_word hm ok 1 rfl (by decide) eax
  · rcases hp with hp | ⟨rfl, hp⟩
    · exact .inl hp
    · exact absurd h1 (by omega)
  · refine (leaf_reg hm hr 2 rfl).trans ?_
    rw [← est]
    exact load_loop A.mem (by simp [loopWords, bodyWords, proWords])

/-- **A task's group in the stage**, from the call of `fill`. -/
theorem fill_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (hF : FillCall k N) (T : X.Turn N)
    {x t : Nat} (h1 : X.c.start ≤ x) (h2 : x < X.c.stop) (ht : 8 * t + 8 ≤ X.y.gp.numNtts) (O : X.AtTask k x t st) :
    X.Run (fun s => X.D.stop s ∨ X.AtFilled k x t s) st := by
  obtain ⟨S, hw, ok, hr⟩ := wTask_run
  have A := O.at'
  refine Eventually.bindR (toRun (walk_thenAcc (env := envB X.m0 X.y st.data (Host.addrOf (k + 967)).toBitVec) hk hw
    (T.wf A.mem) ⟨rfl, trivial⟩ (T.rd A.mem) (T.wr A.mem) A.pc (A.regs.mat A.mem)
    ⟨fun s hs => .done s hs, trivial⟩)) fun s hs => ?_
  have hm : Match (envB X.m0 X.y st.data (Host.addrOf (k + 967)).toBitVec) S s.data := hs.1
  obtain ⟨h15, hdf, H, -, hd, hkeep⟩ := A.leaf T hm ok rfl (by decide)
  have eax : (Sym.reg .rax).eval (envB X.m0 X.y st.data (Host.addrOf (k + 967)).toBitVec) = BitVec.ofNat 64 x := O.rax
  have ere : residS.eval (envB X.m0 X.y st.data (Host.addrOf (k + 967)).toBitVec) = BitVec.ofNat 64 (8 * x) :=
    mul_ev (load_pass A.mem 13 rfl) eax
  have hsp : rspOf s.data = fr X.m0 0 :=
    leaf_rsp hm (o := 0) (of_decide_eq_true (List.all_eq_true.mp hr _ List.mem_cons_self))
  have h12 : reg s.data .r12 = X.y.ntt := (leaf_reg hm hr 1 rfl).trans O.r12
  have hws : Words X.m0 (octW t ++ taskW x) s.data.dmem := by
    refine (hkeep (octW t) (fun _ h => h) rfl).append fun w hw' => ?_
    simp only [taskW, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · exact leaf_word hm ok 1 rfl (by decide) ere
    · exact leaf_word hm ok 0 rfl (by decide) eax
  refine Eventually.monoR (hF X x t s T H h1 h2 ht hs.2.2.1 hs.2.2.2 hsp hdf
    ((leaf_reg hm hr 2 rfl).trans (load_loop A.mem (by simp [loopWords])))
    ((leaf_reg hm hr 3 rfl).trans (load_loop A.mem (by simp [loopWords])))
    ((leaf_reg hm hr 4 rfl).trans (load_loop A.mem (by simp [loopWords]))) ((leaf_reg hm hr 5 rfl).trans ere)
    ((leaf_reg hm hr 6 rfl).trans (load_word (A.words (400, BitVec.ofNat 64 t) (by simp [octW])))))
    fun s' h => h.imp_right fun ⟨B, hG⟩ => ?_
  have hU : ∀ q, X.grp X.line.1 q → X.y.W X.c q ∨ InWords (X.γ.tok X.c.worker) q := fun q hq => T.stage H hq
  refine ⟨⟨B.pc, ⟨?_, (B.regs .r15 rfl).trans h15, B.df⟩, H.soft T.site T.grow T.co hU rfl B.kept B.same,
    T.words H rfl B.same hU rfl hws, T.done H rfl B.same (fun q hq h' => T.rows_lines H hq ?_) hd⟩,
    (B.regs .r12 rfl).trans h12, hG⟩
  · rw [B.rsp, hsp]
    exact fr_add X.m0 0 8
  · exact lines_words H.loop.tok (H.loop.groups.1.1 q h')

/-- **From the task's group to its last block**, or to the end of the task if the window has no block. -/
theorem first_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (T : X.Turn N) {x t : Nat}
    (O : X.AtFilled k x t st) : X.Run (fun s => X.D.stop s ∨ (X.AtNext k x t s ∨
      X.AtBlock k (X.y.gp.firstBlock + X.y.gp.held / X.y.gp.B) x t s)) st := by
  obtain ⟨S0, S1, hw, ⟨ok0, hr0⟩, ok1, hr1⟩ := wFill_run
  have A := O.at'
  obtain ⟨-, -, -, -, b5, -⟩ := T.small A.mem
  have e112 := load_pass (X := X) (d := st.data) (ret := 0) A.mem 8 (o := 112) (v := X.y.gp.firstBlock) rfl
  have e120 := load_pass (X := X) (d := st.data) (ret := 0) A.mem 9 (o := 120)
    (v := X.y.gp.firstBlock + X.y.gp.held / X.y.gp.B) rfl
  have hc : cNoLeft.eval (envB X.m0 X.y st.data 0) = true ↔
      X.y.gp.firstBlock + X.y.gp.held / X.y.gp.B ≤ X.y.gp.firstBlock := lt_ev e112 e120
        (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) b5) b5
  refine toRun (walk_thenAcc (env := envB X.m0 X.y st.data 0) hk hw (T.wf A.mem) ⟨trivial, trivial, trivial⟩
    (T.rd A.mem) (T.wr A.mem) A.pc (A.regs.mat A.mem) ⟨fun s hs => .done _ (.inr (.inl ?_)),
      fun s hs => .done _ (.inr (.inr ?_)), trivial⟩)
  · have hm : Match (envB X.m0 X.y st.data 0) S0 s.data := hs.1
    obtain ⟨h15, hdf, H, -, hd, hkeep⟩ := A.leaf T hm ok0 rfl (by decide)
    have hle := hc.mp hs.2.1.1
    refine ⟨⟨hs.2.2, ⟨leaf_rsp hm (o := 8) (of_decide_eq_true (List.all_eq_true.mp hr0 _ List.mem_cons_self)), h15,
      hdf⟩, H, hkeep _ (fun _ h => h) rfl, hd.mono fun bl x' t' hx _ _ _ => ?_⟩, (leaf_reg hm hr0 1 rfl).trans O.r12⟩
    have := hx.lo
    have := hx.hi
    omega
  · have hm : Match (envB X.m0 X.y st.data 0) S1 s.data := hs.1
    obtain ⟨h15, hdf, H, hsm, hd, hkeep⟩ := A.leaf T hm ok1 rfl (by decide)
    have hlt : ¬ X.y.gp.firstBlock + X.y.gp.held / X.y.gp.B ≤ X.y.gp.firstBlock := fun h => by
      have e := hc.mpr h
      rw [show cNoLeft.eval (envB X.m0 X.y st.data 0) = false from hs.2.1.1] at e
      exact Bool.false_ne_true e
    refine ⟨⟨hs.2.2, ⟨leaf_rsp hm (o := 8) (of_decide_eq_true (List.all_eq_true.mp hr1 _ List.mem_cons_self)), h15,
      hdf⟩, H, (hkeep _ (fun _ h => h) rfl).append fun w hw' => ?_, hd.mono fun bl x' t' hx _ _ hp => ?_⟩,
      (leaf_reg hm hr1 1 rfl).trans O.r12, (leaf_reg hm hr1 2 rfl).trans e120,
      T.group A.mem (by decide) hsm (fun _ _ h => h) O.group, by omega, Nat.le_refl _⟩
    · simp only [blockW, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl
      · exact leaf_word hm ok1 0 rfl (by decide) e112
      · refine leaf_word hm ok1 1 rfl (by decide) ?_
        refine (add_ev (a := .load 1 120 8) (b := .lit 18446744073709551615) e120 rfl).trans ?_
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
    · rcases hp with hp | ⟨hp, -, -⟩
      · exact hp
      · have := hx.hi
        omega

/-- **From the end of a block to the one before it**, or to the end of the task. -/
theorem step_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (T : X.Turn N) {bl x t : Nat}
    (O : X.AtMid k bl x t st) : X.Run (fun s => X.D.stop s ∨ ((bl = X.y.gp.firstBlock ∧ X.AtNext k x t s) ∨
      (X.y.gp.firstBlock < bl ∧ X.AtBlock k bl x t s))) st := by
  obtain ⟨S, hw, ok, hr⟩ := wStep_run
  have A := O.at'
  obtain ⟨-, -, -, -, b5, -⟩ := T.small A.mem
  have hlo := O.ix.lo
  have hhi := O.ix.hi
  have e256 : (envB X.m0 X.y st.data 0).load 0 256 8 = BitVec.ofNat 64 X.y.gp.firstBlock :=
    load_word (A.words (256, BitVec.ofNat 64 X.y.gp.firstBlock) (by simp [blockW]))
  have e112 : (envB X.m0 X.y st.data 0).load 0 112 8 = BitVec.ofNat 64 bl :=
    load_word (A.words (112, BitVec.ofNat 64 bl) (by simp))
  have e160 : (envB X.m0 X.y st.data 0).load 0 160 8 = BitVec.ofNat 64 bl :=
    load_word (A.words (160, BitVec.ofNat 64 bl) (by simp [blockW]))
  have e168 : (envB X.m0 X.y st.data 0).load 0 168 8 = X.y.ntt := load_loop A.mem (by simp [loopWords, bodyWords])
  have hc : cOut.eval (envB X.m0 X.y st.data 0) = true ↔ bl ≤ X.y.gp.firstBlock :=
    lt_ev e256 e112 (by omega) (by omega)
  have sub1 : ∀ w ∈ octW t ++ taskW x, w ∈ octW t ++ taskW x ++ blockW X.y bl ++ [(112, BitVec.ofNat 64 bl)] :=
    fun w h => List.mem_append_left _ (List.mem_append_left _ h)
  refine toRun (walk_thenAcc (env := envB X.m0 X.y st.data 0) hk hw (T.wf A.mem) ⟨trivial, trivial, trivial⟩
    (T.rd A.mem) (T.wr A.mem) A.pc (A.regs.mat A.mem) ⟨fun s hs => .done _ (.inr (.inl ?_)),
      fun s hs => .done _ (.inr (.inr ?_)), trivial⟩)
  · have hm : Match (envB X.m0 X.y st.data 0) S s.data := hs.1
    obtain ⟨h15, hdf, H, -, hd, hkeep⟩ := A.leaf T hm ok rfl (by decide)
    have hle := hc.mp hs.2.1.1
    refine ⟨by omega, ⟨hs.2.2, ⟨leaf_rsp hm (o := 8)
      (of_decide_eq_true (List.all_eq_true.mp hr _ List.mem_cons_self)), h15, hdf⟩, H, hkeep _ sub1 rfl,
      hd.mono fun bl' x' t' hx _ _ hp => ?_⟩, (leaf_reg hm hr 1 rfl).trans e168⟩
    have := hx.lo
    rcases hp with hp | ⟨rfl, hp⟩
    · exact .inl (.inl hp)
    · rcases Nat.lt_or_ge x' x with h | h
      · exact .inl (.inr ⟨rfl, h⟩)
      · exact .inr ⟨by omega, by omega, rfl⟩
  · have hm : Match (envB X.m0 X.y st.data 0) S s.data := hs.1
    obtain ⟨h15, hdf, H, hsm, hd, hkeep⟩ := A.leaf T hm ok rfl (by decide)
    have hlt : ¬ bl ≤ X.y.gp.firstBlock := fun h => by
      have e := hc.mpr h
      rw [show cOut.eval (envB X.m0 X.y st.data 0) = false from hs.2.1.1] at e
      exact Bool.false_ne_true e
    have hws : Words X.m0 (octW t ++ taskW x ++ [(256, BitVec.ofNat 64 X.y.gp.firstBlock)]) s.data.dmem :=
      hkeep _ (fun w hw' => by
        rcases List.mem_append.mp hw' with h | h
        · exact sub1 w h
        · rw [List.mem_singleton.mp h]
          simp [blockW]) rfl
    refine ⟨by omega, ⟨hs.2.2, ⟨leaf_rsp hm (o := 8)
      (of_decide_eq_true (List.all_eq_true.mp hr _ List.mem_cons_self)), h15, hdf⟩, H, fun w hw' => ?_, hd⟩,
      (leaf_reg hm hr 1 rfl).trans e168, (leaf_reg hm hr 2 rfl).trans e112,
      T.group A.mem (by decide) hsm (fun _ _ h => h) (O.group (by omega)), by omega, by omega⟩
    rcases List.mem_append.mp hw' with h | h
    · exact hws w (List.mem_append_left _ h)
    · simp only [blockW, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact hws _ (List.mem_append_right _ List.mem_cons_self)
      · exact leaf_word hm ok 0 rfl (by decide) (sub_ev e160 (n := 1) rfl (by omega))

/-- **From the end of a task to the next one**, to the next group of lanes, or to the loops' end. -/
theorem next_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (T : X.Turn N) {x t : Nat}
    (h1 : X.c.start ≤ x) (h2 : x < X.c.stop) (ht : t < X.y.gp.numNtts / 8) (O : X.AtNext k x t st) :
    X.Run (fun s => X.D.stop s ∨ ((x + 1 = X.c.stop ∧ X.AtTurn k t s) ∨ (x + 1 < X.c.stop ∧ X.AtTask k (x + 1) t s)))
      st := by
  obtain ⟨S0, S1, S2, hw, ⟨ok0, hr0⟩, ⟨ok1, hr1⟩, ok2, hr2⟩ := wNext_run
  have A := O.at'
  obtain ⟨b1, -, -, -, -, b6⟩ := T.small A.mem
  have e408 : (envB X.m0 X.y st.data 0).load 0 408 8 = BitVec.ofNat 64 x :=
    load_word (A.words (408, BitVec.ofNat 64 x) (by simp [taskW]))
  have e240 : (envB X.m0 X.y st.data 0).load 0 240 8 = BitVec.ofNat 64 (64 * t) :=
    load_word (A.words (240, BitVec.ofNat 64 (64 * t)) (by simp [octW]))
  have e384 : (envB X.m0 X.y st.data 0).load 0 384 8 = BitVec.ofNat 64 (t + 1) :=
    load_word (A.words (384, BitVec.ofNat 64 (t + 1)) (by simp [octW]))
  have e376 : (envB X.m0 X.y st.data 0).load 0 376 8 = BitVec.ofNat 64 (X.y.gp.numNtts / 8) :=
    load_loop A.mem (by simp [loopWords])
  have e216 : (envB X.m0 X.y st.data 0).load 0 216 8 = BitVec.ofNat 64 X.c.stop := by
    refine (load_loop (v := reg X.m0 .rdx) A.mem (by simp [loopWords, bodyWords, proWords])).trans ?_
    rw [← A.mem.loop.pre.2.2.1]
    exact (ProverX64V3Clmul.Trace.ofNat_toNat' _).symm
  have enx : nextS.eval (envB X.m0 X.y st.data 0) = BitVec.ofNat 64 (x + 1) := add_ev e408 rfl
  have hc1 : cStop.eval (envB X.m0 X.y st.data 0) = true ↔ x + 1 = X.c.stop := eq_ev enx e216 (by omega) b6
  have hc2 : cLast.eval (envB X.m0 X.y st.data 0) = true ↔ t + 1 = X.y.gp.numNtts / 8 :=
    eq_ev e384 e376 (by omega) (by omega)
  have eby : (Sym.bin .add .W64 (.lit 64) (.load 0 240 8)).eval (envB X.m0 X.y st.data 0) =
      BitVec.ofNat 64 (64 * (t + 1)) := (add_ev (a := .lit 64) (b := .load 0 240 8) (m := 64) rfl e240).trans
        (by rw [Nat.mul_succ, Nat.add_comm])
  refine toRun (walk_thenAcc (env := envB X.m0 X.y st.data 0) hk hw (T.wf A.mem) ⟨trivial, trivial, trivial, trivial⟩
    (T.rd A.mem) (T.wr A.mem) A.pc (A.regs.mat A.mem) ⟨fun s hs => .done _ (.inr (.inl ?_)),
      fun s hs => .done _ (.inr (.inl ?_)), fun s hs => .done _ (.inr (.inr ?_)), trivial⟩)
  · -- the loops' end
    have hm : Match (envB X.m0 X.y st.data 0) S0 s.data := hs.1
    obtain ⟨h15, hdf, H, -, hd, -⟩ := A.leaf T hm ok0 rfl (by decide)
    have q1 := hc1.mp hs.2.1.2.1
    have q2 := hc2.mp hs.2.1.1
    refine ⟨q1, .inr ⟨q2, hs.2.2, ⟨leaf_rsp hm (o := 8)
      (of_decide_eq_true (List.all_eq_true.mp hr0 _ List.mem_cons_self)), h15, hdf⟩, H,
      fun _ h => absurd h List.not_mem_nil, hd.mono fun bl x' t' _ _ h3 hp => ?_⟩⟩
    rcases hp with hp | ⟨-, hp⟩
    · rcases Nat.lt_or_ge t' t with h | h
      · exact .inl h
      · exact .inr ⟨by omega, by omega⟩
    · exact absurd hp (Nat.not_lt_zero _)
  · -- the next group of lanes
    have hm : Match (envB X.m0 X.y st.data 0) S1 s.data := hs.1
    obtain ⟨h15, hdf, H, -, hd, -⟩ := A.leaf T hm ok1 rfl (by decide)
    have q1 := hc1.mp hs.2.1.2.1
    have q2 : t + 1 ≠ X.y.gp.numNtts / 8 := fun h => by
      have e := hc2.mpr h
      rw [show cLast.eval (envB X.m0 X.y st.data 0) = false from hs.2.1.1] at e
      exact Bool.false_ne_true e
    refine ⟨q1, .inl ⟨by omega, ⟨hs.2.2, ⟨leaf_rsp hm (o := 8)
      (of_decide_eq_true (List.all_eq_true.mp hr1 _ List.mem_cons_self)), h15, hdf⟩, H, fun w hw' => ?_,
      hd.mono fun bl x' t' _ _ h3 hp => ?_⟩, (leaf_reg hm hr1 1 rfl).trans O.r12, (leaf_reg hm hr1 2 rfl).trans e384⟩⟩
    · obtain rfl := List.mem_singleton.mp hw'
      exact leaf_word hm ok1 0 rfl (by decide) eby
    · rcases hp with hp | ⟨-, hp⟩
      · rcases Nat.lt_or_ge t' t with h | h
        · exact .inl h
        · exact .inr ⟨by omega, by omega⟩
      · exact absurd hp (Nat.not_lt_zero _)
  · -- the next task
    have hm : Match (envB X.m0 X.y st.data 0) S2 s.data := hs.1
    obtain ⟨h15, hdf, H, -, hd, hkeep⟩ := A.leaf T hm ok2 rfl (by decide)
    have q1 : x + 1 ≠ X.c.stop := fun h => by
      have e := hc1.mpr h
      rw [show cStop.eval (envB X.m0 X.y st.data 0) = false from hs.2.1.1] at e
      exact Bool.false_ne_true e
    exact ⟨by omega, ⟨hs.2.2, ⟨leaf_rsp hm (o := 8)
      (of_decide_eq_true (List.all_eq_true.mp hr2 _ List.mem_cons_self)), h15, hdf⟩, H,
      hkeep _ (fun w h => List.mem_append_left _ h) rfl, hd⟩, (leaf_reg hm hr2 1 rfl).trans O.r12,
      (leaf_reg hm hr2 2 rfl).trans enx⟩

end

end LoopCx

end

end ProverX64V3Clmul.Ntt.GatheredRun
