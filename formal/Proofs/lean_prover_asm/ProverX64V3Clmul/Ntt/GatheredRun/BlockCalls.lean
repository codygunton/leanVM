module

public import ProverX64V3Clmul.Ntt.GatheredRun.BlockMem
public import ProverX64V3Clmul.Ntt.GatheredRun.BlockWalks
public import ProverAsm.Runtime.X64.CallRule
import all ProverX64V3Clmul.Ntt.GatheredRun.StreamWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.BlockWalks
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure: its loops' states, and the calls that they make

`LoopCx` names what is fixed in a claim's loop. `LoopCx.Turn` is what the loop needs of its site.

The loops take three premises (`LoopCalls`), each on the claim's footprint, at a state that the loop reaches.
`NumPlaced.loopCalls` proves them for the placed code:

- `FillCall`: the call of `Stage::fill`, for one task and eight lanes. It writes the message's rows in the stage.
- `LayersCall`: the call of `run_layers` for a block that is not the window's first, from the stage to the scratch.
- `StageLayers`: the code from 1002 to 1207, which runs the layers of the window's first block in the stage.

`leaf_soft`, `leaf_word`, `leaf_reg` give a walk's leaf as memory changed, words written, and registers.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc

set_option Elab.async false

@[expose] public section

/-- **What is fixed in a claim's loop**: the dispatch, the job, the claim, its entry, the ghost state, the scratch's
lines and their length, the memory at the loop's head. -/
structure LoopCx where
  D : Disp
  y : GJob
  c : Claim
  m0 : MachineData
  γ : Ghost
  line : BitVec 64 × Nat
  len : Nat
  d0 : DataMem

namespace LoopCx

/-- The scratch's address: after the stage. -/
def scr (X : LoopCx) : BitVec 64 := X.line.1 + BitVec.ofNat 64 (8 * X.y.group)

/-- **What the loop needs of its site**, with `N` bytes of stack above the runtime's budget. -/
structure Turn [Host] (X : LoopCx) (N : Nat) : Prop where
  site : Site X.D X.y
  grow : GrowOk X.D X.y
  lane : LaneOk X.y
  tasks : X.D.job.tasks = X.y.gp.step / 8
  room : X.D.rt.budget + N ≤ X.D.S
  stop : ∀ st, AtStop st → X.D.stop st
  co : ClaimOf X.D.T X.D.job.tasks X.c

/-- In the loop, at the memory `d`. -/
abbrev In [Kraken.Labels] (X : LoopCx) (d : DataMem) : Prop := Here X.D X.y X.c X.m0 X.γ X.line X.len X.d0 d

/-- A run within the claim's footprint. -/
abbrev Run [Host] (X : LoopCx) (P : MachineState → Prop) (st : MachineState) : Prop :=
  Eventually (RunStepIn Host.exe X.D.rt.loose (jRd X.D True (fun _ => X.y.R) X.y.W X.c X.m0 X.γ)
    (jWr X.D True X.y.W X.c X.m0 X.γ)) P st

/-- The bytes that a part of the loop changes. -/
abbrev Soft (X : LoopCx) (U : BitVec 64 → Prop) (os : List Nat) : BitVec 64 → Prop :=
  GatheredRun.Soft X.m0 X.D.S U os

/-- The registers that the loop keeps at its heads. -/
structure Regs (X : LoopCx) (m : MachineData) : Prop where
  rsp : rspOf m = fr X.m0 8
  r15 : reg m .r15 = X.y.pass
  df : m.df = false

/-- **After a call**, back at directive `i`: RSP popped, the callee-saved registers kept, memory changed in `U` and on
the stack below the frame. -/
structure Back [Host] (X : LoopCx) (k i : Nat) (U : BitVec 64 → Prop) (st s : MachineState) : Prop where
  pc : s.pc = Host.addrOf (k + i)
  rsp : rspOf s.data = rspOf st.data + 8#64
  df : s.data.df = false
  regs : ∀ r, calleeSaved r = true → reg s.data r = reg st.data r
  kept : Kept st.data.dmem s.data.dmem
  same : SameOutside st.data.dmem s.data.dmem (X.Soft U [])

/-- The bytes of a group at `s`. -/
def grp (X : LoopCx) (s q : BitVec 64) : Prop := InRange s (64 * (8 * X.y.rows)) q

end LoopCx

/-- **The call of `Stage::fill`** in the closure at `k`, for task `x` and the lanes from `8 t`: the stage's record at
RDI, the stage and its length, the first residue, the group of eight lanes. -/
def FillCall [Host] (k N : Nat) : Prop :=
  ∀ (X : LoopCx) (x t : Nat) (st : MachineState), X.Turn N → X.In st.data.dmem → X.c.start ≤ x → x < X.c.stop →
    8 * t + 8 ≤ X.y.gp.numNtts → st.pc = Kraken.Labels.label! fillL → retOf st.data = Host.addrOf (k + 967) →
    rspOf st.data = fr X.m0 0 → st.data.df = false → reg st.data .rdi = X.y.pass + 32#64 →
    reg st.data .rsi = X.line.1 → reg st.data .rdx = BitVec.ofNat 64 X.y.group →
    reg st.data .rcx = BitVec.ofNat 64 (8 * x) → reg st.data .r8 = BitVec.ofNat 64 t →
    X.Run (fun s => X.D.stop s ∨ X.Back k 967 (X.grp X.line.1) st s ∧
      GroupAt s.data.dmem X.line.1 X.y.rows (X.y.msgG x t)) st

/-- **The call of `run_layers`** in the closure at `k`, for a block that is not the window's first: the table, the
scratch, the stage as the source, the last layer, and on the stack the row's 64 words, the first layer twice, the block,
and no list of live rows. -/
def LayersCall [Host] (k N : Nat) : Prop :=
  ∀ (X : LoopCx) (bl x t : Nat) (st : MachineState), X.Turn N → X.In st.data.dmem → BlockIx X.y bl x t →
    X.c.start ≤ x → x < X.c.stop → X.y.gp.firstBlock < bl → GroupAt st.data.dmem X.line.1 X.y.rows (X.y.msgG x t) →
    st.pc = Kraken.Labels.label! layersL → retOf st.data = Host.addrOf (k + 1178) →
    rspOf st.data = fr X.m0 0 - 48#64 → st.data.df = false → reg st.data .rdi = X.y.ntt → reg st.data .rsi = X.scr →
    reg st.data .rdx = BitVec.ofNat 64 X.y.group → reg st.data .rcx = X.line.1 →
    reg st.data .r8 = BitVec.ofNat 64 X.y.group → reg st.data .r9 = BitVec.ofNat 64 (X.y.gp.layer + X.y.gp.g) →
    (∀ w ∈ [(8, 64), (16, X.y.gp.layer), (24, X.y.gp.layer), (32, bl), (40, 0)],
      WordAt st.data.dmem (fr X.m0 0 - 48#64 + BitVec.ofNat 64 w.1) 8 w.2) →
    X.Run (fun s => X.D.stop s ∨ X.Back k 1178 (X.grp X.scr) st s ∧
      GroupAt s.data.dmem X.scr X.y.rows (X.y.blockG bl x t)) st

/-- The frame's slots that the layers of the first block use. -/
def stageOs : List Nat := [24, 96, 144, 176, 208, 232, 264, 272, 280, 288, 296, 304, 312, 320, 328, 336, 344, 360, 368,
  448, 456]

/-- **The layers of the window's first block**, in the stage: from 1002 to the write-back at 1207. -/
def StageLayers [Host] (k N : Nat) : Prop :=
  ∀ (X : LoopCx) (x t : Nat) (st : MachineState), X.Turn N → X.In st.data.dmem →
    BlockIx X.y X.y.gp.firstBlock x t → X.c.start ≤ x → x < X.c.stop →
    GroupAt st.data.dmem X.line.1 X.y.rows (X.y.msgG x t) → st.pc = Host.addrOf (k + 1002) → X.Regs st.data →
    reg st.data .r12 = X.y.ntt → reg st.data .r13 = X.y.w → reg st.data .r14 = BitVec.ofNat 64 X.y.gp.firstBlock →
    X.Run (fun s => X.D.stop s ∨ s.pc = Host.addrOf (k + 1207) ∧ X.Regs s.data ∧ Kept st.data.dmem s.data.dmem ∧
      SameOutside st.data.dmem s.data.dmem (X.Soft (X.grp X.line.1) stageOs) ∧
      WordAt s.data.dmem (fr X.m0 176) 8 X.y.w.toNat ∧
      WordAt s.data.dmem (fr X.m0 24) 8 (X.y.gp.step * X.y.gp.numNtts) ∧
      GroupAt s.data.dmem X.line.1 X.y.rows (X.y.blockG X.y.gp.firstBlock x t)) st

/-- **What is left of the closure's code**, placed at `k`: its calls of `Stage::fill` and `run_layers`, and the layers
of the window's first block, with `N` bytes of stack above the runtime's budget. -/
structure LoopCalls [Host] (k N : Nat) : Prop where
  fill : FillCall k N
  layers : LayersCall k N
  stage : StageLayers k N

/-- The environment in the loops: the frame, the pass, the window's record, the word with the window's address. -/
def envB (m0 : MachineData) (y : GJob) (d : MachineData) (ret : BitVec 64) : Env :=
  { Env.ofMachine d [(fr m0 0, 520), (y.pass, 193), (y.win, 40), (y.basep, 8)] (ret := ret) with
    roRegions := [1, 2, 3] }

/-- The environment before the call of `run_layers`: the frame from 48 bytes below, and the pass. -/
def envO (m0 : MachineData) (y : GJob) (d : MachineData) (ret : BitVec 64) : Env :=
  { Env.ofMachine d [(fr m0 0 - 48#64, 568), (y.pass, 193)] (ret := ret) with roRegions := [1] }

end

public section

/-! ## Values -/

section
variable [Kraken.Labels] {env : Env} {a b : Sym} {m n : Nat}

theorem add_ev (ha : a.eval env = BitVec.ofNat 64 m) (hb : b.eval env = BitVec.ofNat 64 n) :
    (Sym.bin .add .W64 a b).eval env = BitVec.ofNat 64 (m + n) := by
  show BinOp.apply .add .W64 (a.eval env) (b.eval env) = _
  rw [ha, hb, ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add]

theorem mul_ev (ha : a.eval env = BitVec.ofNat 64 m) (hb : b.eval env = BitVec.ofNat 64 n) :
    (Sym.bin .mul .W64 a b).eval env = BitVec.ofNat 64 (m * n) := by
  show BinOp.apply .mul .W64 (a.eval env) (b.eval env) = _
  rw [ha, hb]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_mul]

theorem sub_ev (ha : a.eval env = BitVec.ofNat 64 m) (hb : b.eval env = BitVec.ofNat 64 n) (h : n ≤ m) :
    (Sym.bin .sub .W64 a b).eval env = BitVec.ofNat 64 (m - n) := by
  show BinOp.apply .sub .W64 (a.eval env) (b.eval env) = _
  rw [ha, hb]
  simp only [BinOp.apply, low_W64, ext_W64]
  change BitVec.ofNat 64 m - BitVec.ofNat 64 n = _
  rw [show BitVec.ofNat 64 m = BitVec.ofNat 64 (m - n) + BitVec.ofNat 64 n by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel h], BitVec.add_sub_cancel]

theorem lt_ev (ha : a.eval env = BitVec.ofNat 64 m) (hb : b.eval env = BitVec.ofNat 64 n) (hm : m < 2 ^ 64)
    (hn : n < 2 ^ 64) : (SBool.not (.cmp .ult .W64 a b)).eval env = true ↔ n ≤ m := by
  show (!((low .W64 (a.eval env)).ult (low .W64 (b.eval env)))) = true ↔ _
  rw [low_W64, low_W64, ha, hb, Bool.not_eq_true']
  show decide ((BitVec.ofNat 64 m).toNat < (BitVec.ofNat 64 n).toNat) = false ↔ _
  rw [decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn,
    Nat.not_lt]

theorem eq_ev (ha : a.eval env = BitVec.ofNat 64 m) (hb : b.eval env = BitVec.ofNat 64 n) (hm : m < 2 ^ 64)
    (hn : n < 2 ^ 64) : (SBool.cmp .eq .W64 a b).eval env = true ↔ m = n := by
  show (low .W64 (a.eval env) == low .W64 (b.eval env)) = true ↔ _
  rw [low_W64, low_W64, ha, hb, beq_iff_eq]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have e := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn] at e

end

/-! ## A leaf in the loop -/

section
variable [Kraken.Labels] {m0 : MachineData} {y : GJob} {d m : MachineData} {ret : BitVec 64} {S : SState} {N : Nat}
  {ws : List (Nat × Sym)}

/-- A register at a leaf. -/
theorem leaf_reg {env : Env} (hm : Match env S m) {rs : List (Reg64 × Sym)} (ok : regsOk rs S = true) (n : Nat)
    {r : Reg64} {e : Sym} (hi : rs[n]? = some (r, e)) : reg m r = e.eval env :=
  hm.regs r e (of_decide_eq_true (List.all_eq_true.mp ok (r, e) (List.mem_of_getElem? hi)))

/-- A word that a leaf wrote. -/
theorem leaf_word (hm : Match (envB m0 y d ret) S m) (ok : loopOk ws S = true) (n : Nat) {o : Nat} {e : Sym}
    (hi : ws[n]? = some (o, e)) (ho : o + 8 ≤ 520) {v : BitVec 64} (he : e.eval (envB m0 y d ret) = v) :
    WordAt m.dmem (fr m0 o) 8 v.toNat := by
  simp only [loopOk, Bool.and_eq_true] at ok
  have hb0 : (envB m0 y d ret).regions[0]? = some (fr m0 0, 520) := rfl
  rw [← fr_base]
  exact wrote_word hm hb0 ho (List.all_eq_true.mp ok.1.1.2 (o, e) (List.mem_of_getElem? hi)) he

/-- **What a leaf changes**: its slots, and the return address of a call. -/
theorem leaf_soft (h0 : StackOk m0 N) (hN : 512 ≤ N) (hwf : (envB m0 y d ret).WFRo)
    (hm : Match (envB m0 y d ret) S m) (ok : loopOk ws S = true) : reg m .r15 = y.pass ∧ m.df = d.df ∧
      Kept d.dmem m.dmem ∧ SameOutside d.dmem m.dmem (Soft m0 N (fun _ => False) (ws.map Prod.fst)) := by
  simp only [loopOk, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨g15, -⟩, gw⟩, gm⟩ := ok
  have hb0 : (envB m0 y d ret).regions[0]? = some (fr m0 0, 520) := rfl
  refine ⟨(hm.regs .r15 _ (of_decide_eq_true g15)).trans (ProverX64V3Clmul.Trace.add_ofInt_zero _), hm.df,
    hm.kept_ro hwf, fun q hq => ?_⟩
  by_cases hin : InRange (fr m0 0) 520 q
  · rw [← BarFix.at_off (fr m0 0) q] at hq ⊢
    have hlt : (q - fr m0 0).toNat < 520 := hin
    refine keep_byte hm hb0 gm hlt fun ab hab h' => hq ?_
    rw [fr_base]
    rcases List.mem_cons.mp hab with rfl | hab
    · refine .inr (.inl ?_)
      have e := fr_toNat h0 hN hlt
      have e0 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := N) h0.1
      have h1 := h0.1
      have h2 := h0.2.1
      have h8 : (q - fr m0 0).toNat < 8 := h'.2
      refine inRange_of e0 ?_ (by omega)
      omega
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hab
      refine .inr (.inr ⟨w.1, List.mem_map_of_mem (f := Prod.fst) hw, ?_⟩)
      have h1 : w.1 ≤ (q - fr m0 0).toNat := h'.1
      have h2 : (q - fr m0 0).toNat < w.1 + 8 := h'.2
      have ew : fr m0 (q - fr m0 0).toNat = fr m0 w.1 + BitVec.ofNat 64 ((q - fr m0 0).toNat - w.1) := by
        rw [fr_add, Nat.add_sub_cancel' h1]
      rw [ew]
      exact ProverAsm.Runtime.inRange_ofLt (by omega)
  · refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf gw fun r hr x n hb hin' => ?_
    obtain rfl := List.mem_singleton.mp hr
    rw [hb0] at hb
    cases hb
    exact hin hin'

end

/-! ## What the loop reads -/

namespace LoopCx

section
variable [Host] {X : LoopCx} {k N : Nat} {d : MachineData} {ret : BitVec 64}

/-- The claim's stack has the frame. -/
theorem Turn.stack (T : X.Turn N) {e : DataMem} (H : X.In e) : StackOk X.m0 X.D.S ∧ 512 ≤ X.D.S := H.loop.stack T.grow

/-- A byte that every claim reads is data memory, off the claim's stack. -/
theorem Turn.shared (T : X.Turn N) {e : DataMem} (H : X.In e) {q : BitVec 64} (hq : X.y.R q) :
    (e.get? q).isSome ∧ ¬ scratchRet X.m0 X.D.S q := by
  have u := T.site.use (c := X.c) (.inl hq)
  refine ⟨?_, fun hs => u.1 (LocalJob.scratch_local H.loop.stk T.co hs)⟩
  rw [H.loop.read q hq]
  exact u.2.1

theorem pass_R (X : LoopCx) {q : BitVec 64} (hq : InRange X.y.pass 193 q) : X.y.R q :=
  .inl ⟨(X.y.pass, 193), by simp [GJob.reads], hq⟩

theorem win_R (X : LoopCx) {q : BitVec 64} (hq : InRange X.y.win 40 q) : X.y.R q :=
  .inl ⟨(X.y.win, ProverAsm.Statement.Commit.windowBytes), by simp [GJob.reads], hq⟩

theorem base_R (X : LoopCx) {q : BitVec 64} (hq : InRange X.y.basep 8 q) : X.y.R q :=
  .inl ⟨(X.y.basep, 8), by simp [GJob.reads], hq⟩

/-- The environment in the loops is well formed. -/
theorem Turn.wf (T : X.Turn N) (H : X.In d.dmem) : (envB X.m0 X.y d ret).WFRo := by
  obtain ⟨h0, hN⟩ := T.stack H
  have hmap : ∀ {a : BitVec 64} {n : Nat}, (∀ q, InRange a n q → X.y.R q) → Mapped d.dmem a n := fun ha i hi =>
    (T.shared H (ha _ (ProverAsm.Runtime.inRange_ofLt hi))).1
  have hap : ∀ {a : BitVec 64} {n : Nat}, 0 < n → (∀ q, InRange a n q → X.y.R q) → Apart (fr X.m0 0) 520 a n :=
    fun hn ha => ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) hn fun i hi hin =>
      (T.shared H (ha _ (ProverAsm.Runtime.inRange_ofLt hi))).2 (frame_in h0 hN hin)
  refine Env.wf_of_ro ⟨⟨fun i hi => (H.loop.foot _ (.inr (.inl (frame_in h0 hN
      (ProverAsm.Runtime.inRange_ofLt hi))))).1, frame_nw h0 hN⟩, ⟨hmap fun _ => X.pass_R, T.site.passNw⟩,
    ⟨hmap fun _ => X.win_R, T.lane.winRec⟩, ⟨hmap fun _ => X.base_R, T.lane.base⟩, trivial⟩
    fun r r' x x' m m' hr hne g1 g2 => ?_
  have h3 : r < 4 := (List.getElem?_eq_some_iff.mp g1).1
  have h3' : r' < 4 := (List.getElem?_eq_some_iff.mp g2).1
  obtain rfl : r = 0 := by
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd (by simp [envB]) hr
    · exact absurd (by simp [envB]) hr
    · exact absurd (by simp [envB]) hr
  cases g1
  rcases (show r' = 1 ∨ r' = 2 ∨ r' = 3 by omega) with rfl | rfl | rfl
  · cases g2
    exact hap (by decide) fun _ => X.pass_R
  · cases g2
    exact hap (by decide) fun _ => X.win_R
  · cases g2
    exact hap (by decide) fun _ => X.base_R

/-- The loops' reads are the claim's. -/
theorem Turn.rd (T : X.Turn N) (H : X.In d.dmem) : ∀ (r : Nat) (x : BitVec 64) (n : Nat),
    (envB X.m0 X.y d ret).regions[r]? = some (x, n) → ∀ i < n,
      jRd X.D True (fun _ => X.y.R) X.y.W X.c X.m0 X.γ (x + BitVec.ofNat 64 i) := fun r x n hb i hi => by
  obtain ⟨h0, hN⟩ := T.stack H
  rcases r with _ | _ | _ | _ | r
  · cases hb
    exact .inr (.inr (.inr (.inl (frame_in h0 hN (ProverAsm.Runtime.inRange_ofLt hi)))))
  · cases hb
    exact .inl (X.pass_R (ProverAsm.Runtime.inRange_ofLt hi))
  · cases hb
    exact .inl (X.win_R (ProverAsm.Runtime.inRange_ofLt hi))
  · cases hb
    exact .inl (X.base_R (ProverAsm.Runtime.inRange_ofLt hi))
  · simp [envB, Env.ofMachine] at hb

/-- The loops' writes are on the claim's stack. -/
theorem Turn.wr (T : X.Turn N) (H : X.In d.dmem) : ∀ (r : Nat) (x : BitVec 64) (n : Nat),
    (envB X.m0 X.y d ret).regions[r]? = some (x, n) → r ∉ (envB X.m0 X.y d ret).roRegions → ∀ i < n,
      jWr X.D True X.y.W X.c X.m0 X.γ (x + BitVec.ofNat 64 i) := fun r x n hb hr i hi => by
  obtain ⟨h0, hN⟩ := T.stack H
  rcases r with _ | _ | _ | _ | r
  · cases hb
    exact .inr (.inl (frame_in h0 hN (ProverAsm.Runtime.inRange_ofLt hi)))
  · exact absurd (by simp [envB]) hr
  · exact absurd (by simp [envB]) hr
  · exact absurd (by simp [envB]) hr
  · simp [envB, Env.ofMachine] at hb

/-- A word of the frame, as the walks read it. -/
theorem load_word {o : Nat} {v : BitVec 64} (h : WordAt d.dmem (fr X.m0 o) 8 v.toNat) :
    (envB X.m0 X.y d ret).load 0 o 8 = v := by
  have e : (envB X.m0 X.y d ret).load 0 o 8 = BitVec.ofNat 64 v.toNat :=
    ProverX64V3Clmul.Trace.eval_load (by
      show WordAt d.dmem (fr X.m0 0 + BitVec.ofNat 64 o) 8 v.toNat
      rw [fr_base]
      exact h)
  rw [e]
  exact ProverX64V3Clmul.Trace.ofNat_toNat' _

/-- A word that no turn of the loop changes. -/
theorem load_loop (H : X.In d.dmem) {o : Nat} {v : BitVec 64}
    (hw : (o, v) ∈ loopWords X.y X.m0 (cellOf X.D X.c) X.line) :
    (envB X.m0 X.y d ret).load 0 o 8 = v := load_word (H.loop.loop.words (o, v) hw)

/-- A word of the pass. -/
theorem load_pass (H : X.In d.dmem) (i : Nat) {o v : Nat} (hi : (ProverAsm.Contract.Commit.TransformJobs.gpassWords
    X.y.gp X.y.src X.y.stream)[i]? = some (o, v)) : (envB X.m0 X.y d ret).load 1 o 8 = BitVec.ofNat 64 v :=
  ProverX64V3Clmul.Trace.eval_load (H.loop.inv.word i o v hi)

/-- The window's record, and the word with the window's address. -/
theorem load_win (H : X.In d.dmem) : (envB X.m0 X.y d ret).load 2 16 8 = BitVec.ofNat 64 X.y.gp.numNtts ∧
    (envB X.m0 X.y d ret).load 2 24 8 = BitVec.ofNat 64 X.y.gp.firstRow ∧
    (envB X.m0 X.y d ret).load 3 0 8 = X.y.w := by
  obtain ⟨⟨-, -, -, -, hb, -, -, -, -, w3, w4, -⟩, -⟩ := H.loop.inv
  refine ⟨ProverX64V3Clmul.Trace.eval_load (ProverAsm.Bus.X64.wordAt_of_usizeAt w3),
    ProverX64V3Clmul.Trace.eval_load (ProverAsm.Bus.X64.wordAt_of_usizeAt w4), ?_⟩
  have e : (envB X.m0 X.y d ret).load 3 0 8 = BitVec.ofNat 64 X.y.w.toNat :=
    ProverX64V3Clmul.Trace.eval_load (by
      show WordAt d.dmem (X.y.basep + BitVec.ofNat 64 0) 8 X.y.w.toNat
      rw [ProverX64V3Clmul.Trace.add_ofNat_zero]
      exact ProverAsm.Bus.X64.wordAt_of_usizeAt hb)
  rw [e]
  exact ProverX64V3Clmul.Trace.ofNat_toNat' _

/-- The state in the loops describes the machine. -/
theorem Regs.mat (R : X.Regs d) (H : X.In d.dmem) : Match (envB X.m0 X.y d ret) sLoop d := by
  refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial ⟨?_, ?_, trivial⟩
  · show reg d .rsp = fr X.m0 0 + BitVec.ofInt 64 8
    rw [show reg d .rsp = _ from R.rsp]
    exact (fr_add X.m0 0 8).symm
  · show reg d .r15 = X.y.pass + BitVec.ofInt 64 0
    rw [R.r15, ProverX64V3Clmul.Trace.add_ofInt_zero]
  · show (envB X.m0 X.y d ret).load 0 224 8 = X.y.win + BitVec.ofInt 64 0
    rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
    exact load_loop H (by simp [loopWords, bodyWords, proWords])
  · show (envB X.m0 X.y d ret).load 0 200 8 = X.y.basep + BitVec.ofInt 64 0
    rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
    exact load_loop H (by simp [loopWords, bodyWords, proWords])

/-! ## A part of the loop -/

/-- The stage is in the worker's lines, and so is the scratch if the window has more than one block. -/
theorem Turn.stage (_T : X.Turn N) {e : DataMem} (H : X.In e) {q : BitVec 64} (hq : X.grp X.line.1 q) :
    X.y.W X.c q ∨ InWords (X.γ.tok X.c.worker) q := .inr (lines_words H.loop.tok (H.loop.groups.1.1 q hq))

theorem Turn.scratch (_T : X.Turn N) {e : DataMem} (H : X.In e) (hr : X.y.rest = X.y.group) {q : BitVec 64}
    (hq : X.grp X.scr q) : X.y.W X.c q ∨ InWords (X.γ.tok X.c.worker) q :=
  .inr (lines_words H.loop.tok ((H.loop.groups.2 hr).1 q hq))

/-- **The claim's bytes off `U` survive a soft change.** -/
theorem Turn.off (T : X.Turn N) {e e' : DataMem} (H : X.In e) {U : BitVec 64 → Prop} {os : List Nat}
    (hf : freeOk os = true) (hs : SameOutside e e' (X.Soft U os)) {q : BitVec 64}
    (hq : X.y.W X.c q ∨ InWords (X.γ.tok X.c.worker) q) (hU : ¬ U q) : e'.get? q = e.get? q := by
  obtain ⟨h0, hN⟩ := T.stack H
  refine hs q fun h' => ?_
  rcases h'.stk h0 hN (fun o ho => Nat.le_trans (free_le hf o ho).2 (by decide)) with h' | h'
  · exact hU h'
  · exact H.loop.off T.site T.co hq h'

/-- The rows written survive a change that is off the claim's rows. -/
theorem Turn.done (T : X.Turn N) {e e' : DataMem} (H : X.In e) {U : BitVec 64 → Prop} {os : List Nat}
    (hf : freeOk os = true) (hs : SameOutside e e' (X.Soft U os)) (hU : ∀ q, X.y.W X.c q → ¬ U q)
    {P : Nat → Nat → Nat → Prop} (h : Done X.y X.c e P) : Done X.y X.c e' P :=
  h.keep T.site.gpOk fun q hq => T.off H hf hs (.inl hq) (hU q hq)

/-- The group in the stage survives a change that is off the stage. -/
theorem Turn.group (T : X.Turn N) {e e' : DataMem} (H : X.In e) {U : BitVec 64 → Prop} {os : List Nat}
    (hf : freeOk os = true) (hs : SameOutside e e' (X.Soft U os)) (hU : ∀ q, X.grp X.line.1 q → ¬ U q)
    {G : Nat → Nat → LeanVM.Parameters.K} (h : GroupAt e X.line.1 X.y.rows G) :
    GroupAt e' X.line.1 X.y.rows G := fun c hc j hj => by
  have hq : X.grp X.line.1 (X.line.1 + BitVec.ofNat 64 (64 * c + j)) := ProverAsm.Runtime.inRange_ofLt (by omega)
  exact (T.off H hf hs (T.stage H hq) (hU _ hq)).trans (h c hc j hj)

/-- The words off the slots survive. -/
theorem Turn.words (T : X.Turn N) {e e' : DataMem} (H : X.In e) {U : BitVec 64 → Prop} {os : List Nat}
    (hf : freeOk os = true) (hs : SameOutside e e' (X.Soft U os))
    (hU : ∀ q, U q → X.y.W X.c q ∨ InWords (X.γ.tok X.c.worker) q) {ws : List (Nat × BitVec 64)}
    (ho : (ws.map Prod.fst).all (offOk os) = true) (h : Words X.m0 ws e) : Words X.m0 ws e' := by
  obtain ⟨h0, hN⟩ := T.stack H
  exact h.soft h0 hN hs (fun q hq => H.loop.off T.site T.co (hU q hq))
    (fun o ho => Nat.le_trans (free_le hf o ho).2 (by decide)) ho

/-- The claim's rows and the worker's lines are apart. -/
theorem Turn.rows_lines (T : X.Turn N) {e : DataMem} (H : X.In e) {q : BitVec 64} (hq : X.y.W X.c q) :
    ¬ InWords (X.γ.tok X.c.worker) q := fun h' => (T.site.use (.inr hq)).2.2.1 (H.loop.rt q h')

end

end LoopCx

end

end ProverX64V3Clmul.Ntt.GatheredRun
