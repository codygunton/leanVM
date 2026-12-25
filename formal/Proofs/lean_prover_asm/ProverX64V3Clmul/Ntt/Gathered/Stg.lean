module

public import ProverX64V3Clmul.Ntt.Gathered.Unst
public import ProverX64V3Clmul.Ntt.Fill.Contract

/-!
# `GatheredPass::run`'s task closure: the staged pass's steps

The steps between the inner segments (`Iface.Inner`) of a staged pass: an octet's head (`c941`), a task's with the
stage's fill (`c956`, `c967`), a block's `run_layers` (`c982`), the drains' heads (`c1178`, `c1203`), the latches
(`c976`, `c951`, `c935`). `Ok.stagedRun`: from the first octet to the passes' end, by induction on the octet, the task
and the block.
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open LeanVM.Parameters ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt (RtIn)
open ProverX64V3Clmul.Ntt.Deep (RunLayersSpecD)
open ProverX64V3Clmul.Ntt.Fill (FillSpec FillPre FillPost FillArgs StageAt fillWord fillStack fillLabel)
open ProverX64V3Clmul.Ntt.HandOver (inRange_base inRange_add' inRange_one ofNat_toNat')
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne)

set_option Elab.async false

/-- A number as a 64-bit word. -/
local notation "w64 " n:max => BitVec.ofNat 64 n

@[expose] public section

/-- An octet's ghosts. -/
def kO (i : Nat) : Bool := decide (i < 39) || [70, 71, 72, 77].contains i
/-- A task's ghosts. -/
def kT (i : Nat) : Bool := kO i || [74, 75].contains i
/-- A block's ghosts. -/
def kC (i : Nat) : Bool := kT i || [41, 42].contains i

end

public section

/-- Ghosts none of which the edge sets. -/
theorem gOf_off [Kraken.Labels] {σ : List (Nat × Sym)} {p : Nat → Bool} (h : σ.all (fun q ↦ !p q.1) = true) {env : Env}
    {i : Nat} (hi : p i = true) : gOf σ env i = env.vars i := by
  refine gOf_none (List.lookup_eq_none_iff.mpr fun q hq ↦ ?_)
  have hq' := List.all_eq_true.mp h q hq
  have hne : i ≠ q.1 := fun e ↦ by rw [← e, hi] at hq'; cases hq'
  simpa using hne

/-! ## `Stage::fill`'s words -/

/-- A word's little-endian bytes, as `Stage::fill`'s contract reads them. -/
theorem wordAt_iff {d : DataMem} {a : BitVec 64} {w : UInt64} :
    KeccakF.WordAt d a w.toBitVec ↔ BytesAt d a (LeanVM.Protocol.KeccakHash.wordBytes w) := by
  rw [NativeRustcProverX64.Transcript.wordBytes_toBitVec]
  exact Iff.rfl

theorem wordAt_usize {d : DataMem} {a : BitVec 64} {v : Nat} (h : UsizeAt d a v) : KeccakF.WordAt d a (w64 v) :=
  (wordAt_iff (w := v.toUInt64)).mpr h.2

namespace GCtx

variable {x : GCtx}

section
variable [Kraken.Labels]

theorem AtO.congr {o : Nat} {l : BitVec 64 × Nat} {g g' : Nat → BitVec 64} (h : x.AtO o l g)
    (he : ∀ i, kO i = true → g' i = g i) : x.AtO o l g' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hlt : ∀ i < 39, g' i = g i := fun i hi ↦ he i (by simp [kO, hi])
  exact ⟨h1.congr fun i hi ↦ hlt i (by omega), h2.congr fun i hi ↦ hlt i (by omega), h3.congr hlt, h4, h5,
    by rwa [he _ (by decide)], by rwa [he _ (by decide)], by rwa [he _ (by decide)], by rwa [he _ (by decide)]⟩

theorem AtT.congr {o q : Nat} {l : BitVec 64 × Nat} {g g' : Nat → BitVec 64} (h : x.AtT o q l g)
    (he : ∀ i, kT i = true → g' i = g i) : x.AtT o q l g' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1.congr fun i hi ↦ he i (by simp [kT, hi]), h2, h3, by rwa [he _ (by decide)], by rwa [he _ (by decide)]⟩

theorem AtC.congr {o q b : Nat} {l : BitVec 64 × Nat} {g g' : Nat → BitVec 64} (h : x.AtC o q b l g)
    (he : ∀ i, kC i = true → g' i = g i) : x.AtC o q b l g' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1.congr fun i hi ↦ he i (by simp [kC, hi]), h2, h3, by rwa [he _ (by decide)], by rwa [he _ (by decide)]⟩

end

/-- The words of a staged group. -/
theorem stg (hs : x.src.staged = true) : x.width = 64 ∧ x.group = 2 ^ x.gp.g * 64 ∧ x.stageLen = x.group ∧
    (1 < x.nB → x.scratchLen = x.group) := by
  have hw : x.width = 64 := by unfold GArgs.width; rw [hs]; rfl
  refine ⟨hw, by unfold GArgs.group; rw [hw], ?_, fun h ↦ ?_⟩
  · unfold GArgs.stageLen GArgs.usesStage; rw [hs]; rfl
  · unfold GArgs.scratchLen; rw [decide_eq_true h, Bool.or_true]; rfl

/-- With no layer to run, what the pass leaves is its source. -/
theorem LG_zero (h : x.gp.g = 0) : x.LG = x.G0 := by
  unfold LG gatheredG
  rw [h]
  rfl

variable [Host] (hx : x.Ok) {k : Nat} (hp : Placed RunClosure0.code k)
include hx

/-- **A walk that writes the frame keeps the lines.** -/
theorem Ok.lines_walk {D : Nat → Nat → Prop} {l : BitVec 64 × Nat} {len f : Nat} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH A P g st) (hAr : A.rs = rsG) (hg : x.Gh g) (hrun : x.RunG D l len f st.data)
    {S : SState} {d : MachineData} (hm : Match (A.envAt k g st.data) S d) (hw : writesWithin S [(0, 0, 560)] = true) :
    ∀ p, InRange (lineBlock l).1 (lineBlock l).2 p → d.dmem.get? p = st.data.dmem.get? p := fun p hp' ↦
  hm.sameOutside_within hA.wf hw p fun h ↦
    hx.stack_rtMem (hx.scratch_ret (hx.lim_stack hAr hg (by decide) h)) (hx.line_rt hrun.rtIn hp').1

omit [Host] hx in
/-- A walk that ends at an edge writes the frame only. -/
theorem edge_wi {σ : List (Nat × Sym)} {A B : Cut2} {i : Nat} {S : SState} (h : Gathered.edgeB σ A B i S = true) :
    writesWithin S [(0, 0, 560)] = true := by
  unfold Gathered.edgeB at h
  rw [Bool.and_eq_true] at h
  exact wi_edge h.1

/-- A staged group in the lines moves to memory that agrees on them. -/
theorem Ok.grpS_move {D : Nat → Nat → Prop} {l : BitVec 64 × Nat} {len f : Nat} {d : MachineData} {d' : DataMem}
    (hrun : x.RunG D l len f d) (hs : x.src.staged = true) {o' : Nat} (hle : o' + x.group ≤ 8 * len)
    (hag : ∀ p, InRange (lineBlock l).1 (lineBlock l).2 p → d'.get? p = d.dmem.get? p)
    {F : ProverAsm.Model.Ntt.Buf} {b q o : Nat} (hG : x.GrpS F b q o (Commit.off l.1 (8 * o')) d.dmem) :
    x.GrpS F b q o (Commit.off l.1 (8 * o')) d' :=
  grpS_iff.mpr ((grpS_iff.mp hG).of_agree fun i hi ↦ hag _
    ((hx.seg hrun.rtIn hx.group_pos hle).2.2.2.2 i (by rw [(stg hs).2.1]; exact hi)))

/-- The stage's words are in the lines, below `2^63` bytes. -/
theorem Ok.stage_lt {D : Nat → Nat → Prop} {l : BitVec 64 × Nat} {len f : Nat} {d : MachineData}
    (hrun : x.RunG D l len f d) (hle : x.group ≤ 8 * len) : 8 * x.group < 2 ^ 63 := by
  have hg0 := hx.group_pos
  obtain ⟨σ, hrt, hF, -, hR, -⟩ := hrun.rtIn
  have hlen : len ≤ l.2 := hF.2.2.2.1.2
  have hl := (hR.1 x.scr.w hx.T_pos).1
  rw [ProverX64V3Clmul.Ntt.ScrCtx.linesW_self] at hl
  have : 64 * l.2 < 2 ^ 63 := (hrt.2.1.2.2 _ (hl (by omega))).2.2.2.1
  omega

include hp

/-- **An octet's head** (`c941`): to its first task. -/
theorem Ok.s941 {o : Nat} {l : BitVec 64 × Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH c941 (x.P941 o l) g st) :
    Eventually (step1 Host.exe) (AtK k x c956 (x.P956 o x.c.start l)) st := by
  obtain ⟨⟨hg, hGv, hch, hs, g71⟩, ho, g70, g72, len, hrun, hlen⟩ := hA.p
  obtain ⟨-, e4, hlt, -⟩ := hx.lohi hA.fixed
  refine At2.walk hp hA w941 ⟨trivial, trivial⟩ ⟨fun s ⟨hm, _, hpc⟩ ↦ .done _ (hx.edgeB hA hg hrun hm hpc w941_e
    fun hgo hr ↦ ⟨⟨hgo, hGv.congr fun i hi ↦ gOf_lt (n := 73) (by decide) (by omega),
      hch.congr fun i hi ↦ gOf_lt (n := 73) (by decide) (by omega), hs, ho,
      (gOf_lt (n := 73) (by decide) (by decide)).trans g71, (gOf_lt (n := 73) (by decide) (by decide)).trans g72,
      (gOf_lt (n := 73) (by decide) (by decide)).trans g70, ?_⟩, le_rfl, hlt, e4, len, hr, hlen⟩), trivial⟩
  show BinOp.apply .add .W64 (g 70) (w64 1) = _
  rw [g70, add_n]

/-- **An octet's end** (`c935`): to the next octet, or the passes' end. -/
theorem Ok.s935 {o : Nat} {l : BitVec 64 × Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH c935 (x.P935 o l) g st) :
    Eventually (step1 Host.exe) (fun s ↦ AtK k x c941 (x.P941 (o + 1) l) s ∨ AtK k x c1516 x.P1516 s) st := by
  obtain ⟨hO, len, hrun, hlen⟩ := hA.p
  obtain ⟨hg, hGv, hch, hs, ho, g71, g72, g70, g77⟩ := id hO
  have hn64 := (hx.ld (k := k) (c := c935) rfl hg hrun).n64
  have hc : (SBool.cmp .eq .W64 (.var 77) (.var 71)).eval (c935.envAt k g st.data) = decide (o + 1 = x.n / 8) := by
    show CmpOp.apply .eq .W64 (g 77) (g 71) = _
    rw [g77, g71, eq_n (by omega) (by omega)]
  refine At2.walk hp hA w935 ⟨trivial, trivial, trivial⟩ ⟨fun s ⟨hm, h, hpc⟩ ↦ .done _ (.inr ?_),
    fun s ⟨hm, h, hpc⟩ ↦ .done _ (.inl ?_), trivial⟩
  · have he := of_decide_eq_true (hc.symm.trans h.1)
    exact hx.edgeB hA hg hrun hm hpc w935_x fun hgo hr ↦ ⟨hgo, hGv.2.2.2.2.2, l, hx.DS_end hs he ⟨len, hr, hlen⟩⟩
  · have he := of_decide_eq_false (hc.symm.trans h.1)
    refine hx.edgeB hA hg hrun hm hpc w935_e fun hgo hr ↦ ⟨⟨hgo,
      hGv.congr fun i hi ↦ gOf_lt (n := 39) (by decide) (by omega),
      hch.congr fun i hi ↦ gOf_lt (n := 39) (by decide) (by omega), hs, (gOf_none rfl).trans g71⟩, by omega, g77, ?_,
      len, hr, hlen⟩
    show BinOp.apply .add .W64 (w64 64) (g 72) = _
    rw [g72, add_n]
    congr 1
    omega

/-- **A task's end** (`c951`): to the octet's next task, or the octet's end. -/
theorem Ok.s951 {o q : Nat} {l : BitVec 64 × Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH c951 (x.P951 o q l) g st) :
    Eventually (step1 Host.exe) (fun s ↦ AtK k x c956 (x.P956 o (q + 1) l) s ∨
      AtK k x c935 (x.P935 o l) s) st := by
  obtain ⟨hT, len, hrun, hlen⟩ := hA.p
  obtain ⟨hO, hq0, hq1, g74, g75⟩ := id hT
  obtain ⟨e3, -, -, h64⟩ := hx.lohi hA.fixed
  have e : BinOp.apply .add .W64 (g 74) (w64 1) = w64 (q + 1) := by rw [g74, add_n]
  have hc : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 74) (.lit 1)) (.var 3)).eval (c951.envAt k g st.data) =
      decide (q + 1 = x.c.stop) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 74) (w64 1)) (g 3) = _
    rw [e, e3, eq_n (by omega) h64]
  refine At2.walk hp hA w951 ⟨trivial, trivial, trivial⟩ ⟨fun s ⟨hm, h, hpc⟩ ↦ .done _ (.inr ?_),
    fun s ⟨hm, h, hpc⟩ ↦ .done _ (.inl ?_), trivial⟩
  · have he := of_decide_eq_true (hc.symm.trans h.1)
    exact hx.edgeB hA hO.1 hrun hm hpc w951_x fun hgo hr ↦ ⟨hO.congr fun _ _ ↦ rfl, hx.DS_octet he ⟨len, hr, hlen⟩⟩
  · have he := of_decide_eq_false (hc.symm.trans h.1)
    exact hx.edgeB hA hO.1 hrun hm hpc w951_e fun hgo hr ↦ ⟨hO.congr fun i hi ↦ gOf_off (p := kO) (by decide) hi,
      by omega, by omega, e, hx.DS_task ⟨len, hr, hlen⟩⟩

/-- **A block's end** (`c976`): to the task's next block, or the task's end. -/
theorem Ok.s976 {o q b : Nat} {l : BitVec 64 × Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH c976 (x.P976 o q b l) g st) :
    Eventually (step1 Host.exe) (fun s ↦ (x.gp.firstBlock < b ∧ AtK k x c982 (x.P982 o q (b - 1) l) s) ∨
      AtK k x c951 (x.P951 o q l) s) st := by
  obtain ⟨hC, hS, g43, len, hrun, hlen⟩ := hA.p
  obtain ⟨hT, hb0, hb1, g41, g42⟩ := id hC
  obtain ⟨hg, hGv, -, hs, -⟩ := id hT.1
  have h64 := hx.blk64 (Nat.le_of_lt hb1)
  have hc : (SBool.not (.cmp .ult .W64 (.var 42) (.var 43))).eval (c976.envAt k g st.data) =
      !decide (x.gp.firstBlock < b) := by
    show (!CmpOp.apply .ult .W64 (g 42) (g 43)) = _
    rw [g42, g43, ult_n (by omega) h64]
  refine At2.walk hp hA w976 ⟨trivial, trivial, trivial⟩ ⟨fun s ⟨hm, h, hpc⟩ ↦ .done _ (.inr ?_),
    fun s ⟨hm, h, hpc⟩ ↦ .done _ (.inl ?_), trivial⟩
  · have he : ¬ x.gp.firstBlock < b := by simpa using hc.symm.trans h.1
    obtain rfl : b = x.gp.firstBlock := by omega
    exact hx.edgeB hA hg hrun hm hpc w976_x fun hgo hr ↦ ⟨hT.congr fun _ _ ↦ rfl, len, hr, hlen⟩
  · have he : x.gp.firstBlock < b := by simpa using hc.symm.trans h.1
    have hg32 : g 32 = Commit.off l.1 (8 * 0) := hGv.2.2.2.1.trans (off_zero _).symm
    refine ⟨he, hx.edgeB hA hg hrun hm hpc w976_e fun hgo hr ↦ ?_⟩
    unfold P982
    rw [show b - 1 + 1 = b by omega]
    refine ⟨⟨hT.congr fun i hi ↦ gOf_off (p := kT) (by decide) hi, by omega, by omega, ?_, (gOf_none rfl).trans g42⟩,
      (gOf_none rfl).trans g43, ⟨len, hr, hlen⟩, ?_⟩
    · show BinOp.apply .sub .W64 (g 41) (w64 1) = _
      rw [g41, sub_n (by omega)]
    · have := hS he
      rw [hg32] at this
      rw [show gOf σnext (c976.envAt k g st.data) 32 = Commit.off l.1 (8 * 0) from hg32]
      exact hx.grpS_move hrun hs (by have := (stg hs).2.2.1; omega) (hx.lines_walk hA rfl hg hrun hm (edge_wi w976_e))
        this

/-- **After the fill** (`c967`): to the last block. -/
theorem Ok.s967 {o q : Nat} {l : BitVec 64 × Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH c967 (x.P967 o q l) g st) :
    Eventually (step1 Host.exe) (AtK k x c982 (x.P982 o q (x.hiB - 1) l)) st := by
  obtain ⟨hT, ⟨len, hrun, hlen⟩, hG⟩ := hA.p
  obtain ⟨hg, hGv, -, hs, -⟩ := id hT.1
  have W := lds (hx.ld (k := k) (c := c967) rfl hg hrun)
  obtain ⟨g1, g2, g3, h1, h2⟩ := hx.blk_ghosts W
  have hg32 : g 32 = Commit.off l.1 (8 * 0) := hGv.2.2.2.1.trans (off_zero _).symm
  refine At2.walk hp hA w967 ⟨trivial, trivial, trivial⟩ ⟨fun s ⟨_, hc, _⟩ ↦ nope (hx.blk_test W) hc.1,
    fun s ⟨hm, hc, hpc⟩ ↦ .done _ (hx.edgeB hA hg hrun hm hpc w967_e fun hgo hr ↦
      ⟨⟨hT.congr fun i hi ↦ gOf_off (p := kT) (by decide) hi, h1, h2, g1, g2⟩, g3, ?_, ?_⟩), trivial⟩
  · rw [Nat.sub_add_cancel (by omega)]
    exact ⟨len, hr, hlen⟩
  · rw [hg32] at hG
    rw [show gOf σblk (c967.envAt k g st.data) 32 = Commit.off l.1 (8 * 0) from hg32]
    exact hx.grpS_move hrun hs (by have := (stg hs).2.2.1; omega) (hx.lines_walk hA rfl hg hrun hm (edge_wi w967_e)) hG

/-! ## `Stage::fill` -/

omit [Host] hx hp in
/-- The staged source. -/
theorem lanes_of (hs : x.src.staged = true) : ∃ m ln nL, x.src = .lanes m ln nL := by
  cases h : x.src with
  | lanes m ln nL => exact ⟨m, ln, nL, rfl⟩
  | replicas => rw [h] at hs; cases hs
  | inPlace => rw [h] at hs; cases hs

omit hp in
/-- A batch's residues are below the step. -/
theorem Ok.q_lt (hs : x.src.staged = true) {q : Nat} (hq : q < x.c.stop) : 8 * q + 8 ≤ x.gp.step := by
  have h := hx.stop_le
  rw [hs] at h
  simp only [↓reduceIte] at h
  omega

omit hp in
/-- **The lanes' buffer** at a row of any block is the message's word. -/
theorem Ok.G0_lanes {m : BitVec 64} {ln nL : Nat} (h : x.src = .lanes m ln nL) (b : Nat)
    {r i : Nat} (hr : r < x.gp.step)
    (hi : i < 2 ^ x.gp.g) (j : Nat) :
    x.G0 (x.rowU b r i) j = laneWord x.msg nL x.gp.B x.n (r + i * x.gp.step) j := by
  unfold G0 GArgs.srcM
  rw [h]
  show laneWord x.msg nL x.gp.B x.n (x.rowU b r i % x.gp.B) j = _
  rw [(x.gp.group_row hx.gpOk.layer_g b r i hr hi).2.2.1]

omit [Host] hx hp in
/-- The words `Stage::fill` writes for the pass's `Stage` are the message's lanes. -/
theorem fill_word {m : BitVec 64} {ln nL t0 o i j : Nat} :
    fillWord ⟨m, ln, nL, x.gp.logStep, x.gp.B, x.n⟩ (fun w ↦ (x.msg.getD w 0).lane.toBitVec) t0 o i j =
      (laneWord x.msg nL x.gp.B x.n (t0 + j / 8 + i * x.gp.step) (8 * o + j % 8)).lane.toBitVec := by
  unfold fillWord laneWord
  show (if 8 * o + j % 8 < x.n - nL then _ else _) = _
  split <;> rfl

omit hp in
/-- **`Stage::fill`'s precondition** at the call from the claim, on octet `o` of the batch `q`. -/
theorem Ok.fill_pre {D : Nat → Nat → Prop} {l : BitVec 64 × Nat} {len : Nat} {d : MachineData}
    (h : x.RunG D l len busy d) (hle : x.group ≤ 8 * len) (hs : x.src.staged = true) {m : BitVec 64} {ln nL : Nat}
    (hsrc : x.src = .lanes m ln nL) {o q : Nat} (ho : o < x.n / 8) (hq : q < x.c.stop) (hSc : fillStack ≤ x.Sc)
    (hrsp : rspOf d = rspOf x.m0 - w64 512) (hrdi : reg d .rdi = x.pass + 32#64)
    (hrsi : reg d .rsi = Commit.off l.1 (8 * 0)) (hrdx : reg d .rdx = w64 x.group) (hrcx : reg d .rcx = w64 (8 * q))
    (hr8 : reg d .r8 = w64 o) :
    FillPre ⟨m, ln, nL, x.gp.logStep, x.gp.B, x.n⟩ (fun w ↦ (x.msg.getD w 0).lane.toBitVec) d := by
  replace hSc : 184 ≤ x.Sc := hSc
  have hsc := hx.sc; have hg0 := hx.group_pos; have hgl := hx.group_le; have hll := hx.len_le
  have hS : 184 + 512 ≤ x.S := by omega
  have hlt63 := hx.stage_lt h hle
  obtain ⟨hw, hgr, -⟩ := stg hs
  obtain ⟨hso, e1, hstk, -⟩ := hx.fr_pre h hrsp (show fillStack + 512 ≤ x.S from hS)
  obtain ⟨⟨-, -, -, -, -, hws, -⟩, -, -, -, hmsg⟩ := hx.runG_inv h
  have hmsg' : KsAt d.dmem m x.msg.toList ∧ x.msg.size = ln := by
    have := hmsg; simp only [hsrc] at this; exact this
  obtain ⟨hks, hsz⟩ := hmsg'
  have hlanes := hx.geo.lanes
  simp only [hsrc] at hlanes
  obtain ⟨-, hnL, hnLn, hnB⟩ := hlanes
  have hB := hx.B_eq
  have hBp : 0 < x.gp.B := B_pos
  have hlnw : m.toNat + 8 * ln ≤ 2 ^ 64 := by
    have := hks.1; rw [Array.length_toList, hsz] at this; exact this
  have hpn : x.pass.toNat + 193 ≤ 2 ^ 64 := hx.rsI_nw (r := (x.pass, 193)) (by
    simp [GArgs.rsI, ProverX64V3Clmul.Ntt.Transform.gaInvR])
  have hpt : (x.pass + 32#64).toNat = x.pass.toNat + 32 := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  have eg : (reg d .rdx).toNat = x.group := by rw [hrdx, toNat_n (by omega)]
  have hq8 := hx.q_lt hs hq
  have hrow : x.group / 64 = 2 ^ x.gp.g := by rw [hgr]; exact Nat.mul_div_cancel _ (by decide)
  obtain ⟨ha, hanw, -, -, hin⟩ := hx.seg h.rtIn hg0 (o := 0) (by omega)
  -- a word of `Stage`
  have fld : ∀ o v, (32 + o, v) ∈ gpassWords x.gp x.src x.stream →
      KeccakF.WordAt d.dmem (x.pass + 32#64 + w64 o) (w64 v) ∧ v < 2 ^ 64 := fun o v hv ↦ by
    have := hws _ hv
    refine ⟨?_, this.1⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact wordAt_usize this
  have f0 := fld 0 m.toNat (by rw [hsrc]; simp [gpassWords])
  have f8 := fld 8 ln (by rw [hsrc]; simp [gpassWords])
  have f16 := fld 16 nL (by rw [hsrc]; simp [gpassWords])
  have f24 := fld 24 x.gp.logStep (by simp [gpassWords])
  have f32 := fld 32 x.gp.B (by simp [gpassWords])
  have f40 := fld 40 x.n (by simp [gpassWords])
  rw [ofNat_toNat', show x.pass + 32#64 + w64 0 = x.pass + 32#64 from BitVec.add_zero _] at f0
  -- a byte of the stack is none of the job's, nor of the lines
  have offJ : ∀ {r : BitVec 64 × Nat} {o' m' : Nat}, r ∈ x.rsI → 0 < m' → o' + m' ≤ r.2 →
      Apart (stackBelow d fillStack) (fillStack + 8) (r.1 + w64 o') m' := fun {r o' m'} hr hm' hle' ↦
    apart_of_ne (by decide) hm' fun i hi j hj e ↦ hx.rsI_stack (p := r.1 + w64 o' + w64 j)
      ⟨r, hr, by rw [NativeRustcX64.Sym.addr_add]; exact inRange_add' (by omega)⟩
      (e ▸ hstk _ (inRange_add' hi))
  have hmem : (m, 8 * ln) ∈ x.rsI := by simp [GArgs.rsI, ProverX64V3Clmul.Ntt.Transform.gaInvR, hsrc]
  have hmp : 0 < 8 * (nL * x.gp.B) := by have := Nat.mul_pos hnL hBp; omega
  have hln : ∀ i < 8 * x.group, RtMem x.σ0 x.T x.lines x.m0.dmem (Commit.off l.1 (8 * 0) + w64 i) := fun i hi ↦
    (hx.line_rt h.rtIn (hin i hi)).1
  unfold FillPre
  simp only [eg, hrdi, hrsi, hrcx, hr8, toNat_n (show 8 * q < 2 ^ 64 by
      have := hx.dom64; have := hx.B_le; have := Nat.le_mul_of_pos_left x.gp.step (Nat.two_pow_pos x.gp.g); omega),
    toNat_n (show o < 2 ^ 64 by have := f40.2; omega)]
  refine ⟨hso, ⟨f0.1, f8.1, f16.1, f24.1, f32.1, f40.1, f8.2, f16.2, f24.2, f32.2, f40.2⟩, fun w hw' ↦ ?_,
    ⟨by rw [hrow, hgr, Nat.mul_comm], ?_, hnLn, ?_, fun _ ↦ ?_, hnB⟩, fun i hi ↦ (hx.line_rt h.rtIn (hin i hi)).2.1,
    hlt63,
    by unfold NoWrap; omega, by unfold NoWrap; show m.toNat + 8 * (nL * x.gp.B) ≤ _; omega, by unfold NoWrap; omega, ?_,
    ?_, ?_, ?_⟩
  · have hw'' : w < nL * x.gp.B := hw'
    have := ProverAsm.Commit.X64.Twiddle.KsAt.word hks (i := w) (by rw [Array.length_toList]; omega)
    rw [show x.msg.toList.getD w 0 = x.msg.getD w 0 by simp [List.getD_eq_getElem?_getD]] at this
    exact wordAt_iff.mpr this
  · show 8 * o + 8 ≤ x.n
    omega
  · show x.gp.logStep < 64
    have := hx.geo.dim.2
    unfold ProverAsm.Model.Ntt.Gathered.logStep
    omega
  · show 8 * q + (x.group / 64 - 1) * x.gp.step + 8 ≤ x.gp.B
    rw [hrow, hB]
    obtain ⟨c, hc⟩ : ∃ c, 2 ^ x.gp.g = c + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (Nat.two_pow_pos _)).symm⟩
    rw [hc, Nat.add_sub_cancel, Nat.add_mul c 1, Nat.one_mul]
    omega
  · exact offJ (r := (x.pass, 193)) (o' := 32) (m' := 48)
      (by simp [GArgs.rsI, ProverX64V3Clmul.Ntt.Transform.gaInvR]) (by decide) (show 32 + 48 ≤ 193 by decide)
  · have := offJ (o' := 0) hmem hmp (by show 0 + 8 * (nL * x.gp.B) ≤ 8 * ln; omega)
    rwa [show (m, 8 * ln).1 + w64 0 = m from BitVec.add_zero _] at this
  · exact apart_of_ne (by decide) (by omega) fun i hi j hj e ↦
      hx.stack_rtMem (hstk _ (inRange_add' hi)) (e ▸ hln j hj)
  · refine apart_of_ne hmp (by omega) fun i hi j hj e ↦ hx.rsI_rtMem ⟨_, hmem, ?_⟩ (e ▸ hln j hj)
    have hi' : i < 8 * (nL * x.gp.B) := hi
    exact inRange_add' (by show i < 8 * ln; omega)

/-- **A staged task's head** (`c956`): the stage filled with the message's lanes. -/
theorem Ok.s956 (hfill : FillSpec) (hSc : fillStack ≤ x.Sc) {o q : Nat} {l : BitVec 64 × Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 fsz x.Out NoH c956 (x.P956 o q l) g st) :
    Eventually (step1 Host.exe) (fun s ↦ AtK k x c967 (x.P967 o q l) s ∨ AtStop s) st := by
  obtain ⟨hO, hq0, hq1, g74, len, hrun, hlen⟩ := hA.p
  obtain ⟨hg, hGv, -, hs, ho, -, -, g70, -⟩ := id hO
  obtain ⟨m, ln, nL, hsrc⟩ := lanes_of hs
  obtain ⟨hw, hgr, hsl, -⟩ := stg hs
  have hle : x.group ≤ 8 * len := by omega
  have hS : 184 + 512 ≤ x.S := by have h1 : 184 ≤ x.Sc := hSc; have := hx.sc; omega
  have hq8 := hx.q_lt hs hq1
  have W := lds (hx.ld (k := k) (c := c956) rfl hg hrun)
  have e75 : BinOp.apply .mul .W64 ((c956.envAt k g st.data).load 4 152 8) (g 74) = w64 (8 * q) := by
    rw [W.l152, hs, g74]; exact mul_n 8 q
  have hg32 : g 32 = Commit.off l.1 (8 * 0) := hGv.2.2.2.1.trans (off_zero _).symm
  have harg := w956_a
  simp only [Bool.and_eq_true, beq_iff_eq] at harg
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := harg
  refine At2.walk hp hA w956 ⟨rfl, trivial⟩ ⟨fun s ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hrsp : rspOf s.data = rspOf x.m0 - w64 512 := (hm.regs .rsp _ h1).trans (by
    show (c956.envAt k g st.data).base 0 + BitVec.ofInt 64 48 = _
    rw [base_rsG (k := k) (c := c956) rfl hg st.data (r := 0) rfl]
    show rspOf x.m0 - 560#64 + BitVec.ofInt 64 48 = _
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl)
  have r2 : reg s.data .rdi = x.pass + 32#64 := (hm.regs .rdi _ h2).trans (by
    show BinOp.apply .add .W64 (g 20) (w64 32) = _
    rw [add_w, hg.2.2.2.2.1])
  have r3 : reg s.data .rsi = Commit.off l.1 (8 * 0) := (hm.regs .rsi _ h3).trans hg32
  have r4 : reg s.data .rdx = w64 x.group := (hm.regs .rdx _ h4).trans (by rw [← hsl]; exact hGv.2.2.1)
  have r5 : reg s.data .rcx = w64 (8 * q) := (hm.regs .rcx _ h5).trans e75
  have r6 : reg s.data .r8 = w64 o := (hm.regs .r8 _ h6).trans g70
  have hdom := hx.dom64; have hBl := hx.B_le
  have hsB := Nat.le_mul_of_pos_left x.gp.step (Nat.two_pow_pos x.gp.g)
  rw [← hx.B_eq] at hsB
  have hgl := hx.group_le; have hll := hx.len_le; have hg0 := hx.group_pos
  have eg : (reg s.data .rdx).toNat = x.group := by rw [r4, toNat_n (by omega)]
  have ecx : (reg s.data .rcx).toNat = 8 * q := by rw [r5, toNat_n (by omega)]
  have e8 : (reg s.data .r8).toNat = o := by
    rw [r6, toNat_n (by have := (hx.ld (k := k) (c := c956) rfl hg hrun).n64; omega)]
  refine hx.calleeB (D' := x.DS o q x.hiB) hA hg hrun hm hpc w956_c (n := 512) (Sm := fillStack) (le_refl _) hS hrsp
    (Pc := FillPre ⟨m, ln, nL, x.gp.logStep, x.gp.B, x.n⟩ (fun w ↦ (x.msg.getD w 0).lane.toBitVec))
    (Qc := FillPost ⟨m, ln, nL, x.gp.logStep, x.gp.B, x.n⟩ (fun w ↦ (x.msg.getD w 0).lane.toBitVec))
    (fun m' hm' ↦ (hfill _ _ m' hm').mono fun _ h ↦ .inl h)
    (fun hrun1 ↦ hx.fill_pre hrun1 hle hs hsrc ho hq1 hSc hrsp r2 r3 r4 r5 r6)
    (T := fun p ↦ InRange (Commit.off l.1 (8 * 0)) (8 * x.group) p) (fun p hp' ↦ ?_) fun d hq hrun1 ↦ ?_
  · obtain ⟨e, hi⟩ := inRange_base hp'
    rw [← e]
    exact .inl ((hx.seg hrun.rtIn hg0 (o := 0) (by omega)).2.2.2.2 _ hi)
  · obtain ⟨hwords, hso, hsv, hdf⟩ := hq
    simp only [eg, r3, ecx, e8] at hwords hso
    refine ⟨hso, hsv, hdf.trans hrun1.df, fun hW ↦ hW.of_agree fun p hp' ↦ hso p fun h ↦ ?_, fun hgo hr2 ↦
      ⟨⟨hO.congr fun i hi ↦ gOf_off (p := kO) (by decide) hi, hq0, hq1, (gOf_none rfl).trans g74, e75⟩,
        ⟨len, hr2, hlen⟩, ?_⟩⟩
    · rcases h with h | h
      · obtain ⟨e, hi⟩ := inRange_base h
        rw [← e] at hp'
        exact hx.line_win hrun.rtIn ((hx.seg hrun.rtIn hg0 (o := 0) (by omega)).2.2.2.2 _ hi) hp'
      · exact hx.win_stack hp' (hx.scratch_ret (hx.callee_stk hrsp hS h).1)
    · intro i hi j hj
      rw [show gOf σ956 (c956.envAt k g st.data) 32 = Commit.off l.1 (8 * 0) from hg32,
        hx.G0_lanes hsrc _ (show 8 * q + j / 8 < x.gp.step by omega) hi]
      have := hwords i (by rw [hgr, Nat.mul_div_cancel _ (by decide)]; exact hi) j hj
      rw [fill_word, wordAt_iff] at this
      rw [Nat.mul_comm i 64]
      exact this

/-! ## A block's `run_layers` -/

/-- **A staged block's head** (`c982`): another block transformed from the stage into the scratch, or the first one's
`run_layers`, inlined, at its first layer or, with none, at its end. -/
theorem Ok.s982 (hrl : RunLayersSpecD x.Sr) {o q b : Nat} {l : BitVec 64 × Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 fsz x.Out NoH c982 (x.P982 o q b l) g st) :
    Eventually (step1 Host.exe) (fun s ↦ (AtK k x c1178 (x.P1178 o q b l) s ∨ (b = x.gp.firstBlock ∧
      (AtK k x c1029 (x.P1029 o q l) s ∨ AtK k x c1203 (x.P1203 o q l) s))) ∨ AtStop s) st := by
  obtain ⟨hC, g43, ⟨len, hrun, hlen⟩, hG⟩ := hA.p
  obtain ⟨hT, hb0, hb1, g41, g42⟩ := id hC
  obtain ⟨hO, hq0, hq1, g74, g75⟩ := id hT
  obtain ⟨hg, hGv, -, hs, ho, -, -, g70, -⟩ := id hO
  obtain ⟨m, ln, nL, hsrc⟩ := lanes_of hs
  obtain ⟨hw, hgr, hsl, hcl⟩ := stg hs
  have L := hx.ld (k := k) (c := c982) rfl hg hrun
  have W := lds L
  have h64 := hx.blk64 (Nat.le_of_lt hb1); have hq8 := hx.q_lt hs hq1; have hg0 := hx.group_pos
  have hf64 := hx.blk64 (b := x.gp.firstBlock) (by omega)
  have hlay := hx.gpOk.layer_g; have hdim := hx.geo.dim.2
  have hrs : ∀ j, 8 * q + j / 8 % 8 < x.gp.step := fun j ↦ by omega
  have hg32 : g 32 = Commit.off l.1 (8 * 0) := hGv.2.2.2.1.trans (off_zero _).symm
  have e43 : BinOp.apply .sub .W64 (g 43) (w64 1) = w64 b := by rw [g43, sub_n (by omega), Nat.add_sub_cancel]
  have e55 : BinOp.apply .add .W64 (BinOp.apply .mul .W64 (g 70) (w64 8)) (BinOp.apply .mul .W64 (BinOp.apply .sub .W64
      (BinOp.apply .add .W64 (g 75) (BinOp.apply .mul .W64 ((c982.envAt k g st.data).load 4 128 8)
        (BinOp.apply .sub .W64 (g 43) (w64 1)))) ((c982.envAt k g st.data).load 6 24 8))
        ((c982.envAt k g st.data).load 6 16 8)) = w64 (x.wordS o q b) := by
    rw [e43, W.l128, L.winF, L.winN, g70, g75, mul_n, mul_n, add_n, sub_n (hx.first_le hb0), mul_n, add_n,
      Nat.mul_comm o 8]
    rfl
  have hc1 : (SBool.not (.cmp .eq .W64 (.bin .sub .W64 (.var 43) (.lit 1)) (.load 4 112 8))).eval
      (c982.envAt k g st.data) = !decide (b = x.gp.firstBlock) := by
    show (!CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (g 43) (w64 1)) ((c982.envAt k g st.data).load 4 112 8)) = _
    rw [e43, W.l112, eq_n h64 hf64]
  have hc2 : (SBool.not (.cmp .ult .W64 (.load 4 80 8) (.bin .add .W64 (.load 4 80 8) (.load 4 88 8)))).eval
      (c982.envAt k g st.data) = !decide (0 < x.gp.g) := by
    show (!CmpOp.apply .ult .W64 ((c982.envAt k g st.data).load 4 80 8) (BinOp.apply .add .W64
      ((c982.envAt k g st.data).load 4 80 8) ((c982.envAt k g st.data).load 4 88 8))) = _
    rw [W.l80, W.l88, add_n, ult_n (by omega) (by omega)]
    congr 1
    exact decide_eq_decide.mpr (by omega)
  -- the first block's ghosts
  have first : ∀ {S : SState} {s : MachineState}, b = x.gp.firstBlock → Match (c982.envAt k g st.data) S s.data →
      writesWithin S [(0, 0, 560)] = true → x.AtF o q l (gOf σ982f (c982.envAt k g st.data)) ∧
        x.GrpS x.G0 x.gp.firstBlock q o (gOf σ982f (c982.envAt k g st.data) 32) s.data.dmem := by
    intro S s hb hm hwi
    subst hb
    refine ⟨⟨hC.congr fun i hi ↦ gOf_off (p := kC) (by decide) hi, e43, W.l128, L.winN, L.winF, e55.trans ?_, L.w,
      W.l96,
      W.l136, W.l144.trans (by rw [hw])⟩, ?_⟩
    · unfold wordS rowU
      rw [Nat.zero_mul, Nat.add_zero, Nat.mul_comm x.gp.B, Nat.add_comm (8 * q), Nat.add_comm (8 * o)]
    · rw [show gOf σ982f (c982.envAt k g st.data) 32 = Commit.off l.1 (8 * 0) from hg32]
      rw [hg32] at hG
      exact hx.grpS_move hrun hs (by omega) (hx.lines_walk hA rfl hg hrun hm hwi) hG
  refine At2.walk hp hA w982 ⟨rfl, trivial, trivial, trivial⟩ ⟨fun s ⟨hm, hc, hpc⟩ ↦ ?_, fun s ⟨hm, hc, hpc⟩ ↦
    .done _ (.inl (.inr ?_)), fun s ⟨hm, hc, hpc⟩ ↦ .done _ (.inl (.inr ?_)), trivial⟩
  · have hne : b ≠ x.gp.firstBlock := by simpa using hc1.symm.trans hc.1
    have hlt : x.gp.firstBlock < b := by omega
    have hcl' := hcl (by unfold GArgs.hiB at hb1; omega)
    refine (hx.rlCall hrl hA rfl hg hGv hrun hm hpc w982_o w982_oa hb1 (o := x.stageLen) (by omega) hGv.2.2.2.2.1
      (hGv.2.1.trans (by rw [hcl'])) e43 (os := some 0) (fun o' ho' ↦ ?_) (fun h ↦ by cases h)
      (r := fun j ↦ 8 * q + j / 8 % 8) (s := fun j ↦ 8 * o + j % 8) hrs ?_ (P' := x.P1178 o q b l)
      fun hgo d hr hGr hkeep ↦ ⟨hlt, hC.congr fun i hi ↦ gOf_off (p := kC) (by decide) hi, fun _ ↦ ?_, e43,
        ⟨len, hr, hlen⟩, ?_, L.w, W.l96, W.l136, W.l128, L.winN, L.winF, e55⟩).mono fun s h ↦ h.imp_left .inl
    · obtain rfl : 0 = o' := Option.some.inj ho'
      exact ⟨by omega, _, _, rfl, hg32, hGv.2.2.1.trans (by rw [hsl])⟩
    · rw [hw]
      rw [hg32] at hG
      intro i hi j hj
      have := grpS_iff.mp hG i hi j hj
      rw [hx.G0_lanes hsrc _ (hrs j) hi] at this ⊢
      exact this
    · rw [show gOf σ982 (c982.envAt k g st.data) 32 = Commit.off l.1 (8 * 0) from hg32]
      rw [hg32] at hG
      rw [hw] at hkeep
      exact grpS_iff.mpr (hkeep 0 _ _ _ _ (by omega) (grpS_iff.mp hG))
    · rw [hw] at hGr
      show x.GrpS x.LG b q o (g 33) d.dmem
      rw [hGv.2.2.2.2.1]
      exact grpS_iff.mpr hGr
  · have hb : b = x.gp.firstBlock := by simpa using hc1.symm.trans hc.2.1
    have hz : x.gp.g = 0 := by simpa using hc2.symm.trans hc.1
    obtain ⟨hF, hG'⟩ := first hb hm (edge_wi w982_z)
    refine ⟨hb, .inr (hx.edgeB hA hg hrun hm hpc w982_z fun hgo hr ↦ ⟨hF, ⟨len, hb ▸ hr, hlen⟩, ?_⟩)⟩
    rw [LG_zero hz]
    exact hG'
  · have hb : b = x.gp.firstBlock := by simpa using hc1.symm.trans hc.2.1
    have hz : 0 < x.gp.g := by simpa using hc2.symm.trans hc.1
    obtain ⟨hF, hG'⟩ := first hb hm (edge_wi w982_f)
    refine ⟨hb, .inl (hx.edgeB hA hg hrun hm hpc w982_f fun hgo hr ↦
      ⟨hF, ⟨len, hb ▸ hr, hlen⟩, hz, hG', W.l80, W.l80, ?_⟩)⟩
    show BinOp.apply .add .W64 ((c982.envAt k g st.data).load 4 80 8) ((c982.envAt k g st.data).load 4 88 8) = _
    rw [W.l80, W.l88, add_n]

/-! ## The drains' heads -/

/-- **From a transformed group to its drain, staged**: `Site` at `c1178` and `c1203`. -/
theorem Ok.siteS {A Bp Bs : Cut2} {σp σs : List (Nat × Sym)} {tot chk lns : Nat} {rw rp : Reg64}
    (V : Site A Bp Bs σp σs tot chk lns rw rp) (hv : tot < 90 ∧ lns < 90 ∧ chk < 90)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH A P g st) {o q b : Nat} {l : BitVec 64 × Nat} {oo ga : Nat}
    (hD : x.DoneS o q b l (g ga) g st.data) (ha : g ga = Commit.off l.1 (8 * oo))
    (hol : oo + x.group ≤ x.stageLen + x.scratchLen)
    (htot : g tot = w64 x.group) (hchk : x.stream = true → g chk = 0) (hlns : g lns = w64 (x.group / 8)) (hga : ga < 60)
    (hσp : σp = σpl tot ga dstS (stS (.var 54) (.var 47)))
    (hσs : σs = σstr lns ga dstW (.bin .mul .W64 (.var 54) (.var 47))) :
    Eventually (step1 Host.exe) (fun s ↦
      AtK k x Bp (fun g' d ↦ x.DrainS o q b l (g' ga) g' d ∧ x.PlS g') s ∨
      AtK k x Bs (fun g' d ↦ x.DrainS o q b l (g' ga) g' d ∧ x.StrS g') s) st := by
  subst hσp hσs
  obtain ⟨hC, hSt, g43, ⟨len, hrun, hlen⟩, hG, g53, g47, g54, g44, g45, g46, g55⟩ := hD
  obtain ⟨hT, hb0, hb1, g41, g42⟩ := id hC
  obtain ⟨hO, hq0, hq1, g74, g75⟩ := id hT
  obtain ⟨hg, hGv, -, hs, ho, -, g72, g70, -⟩ := id hO
  obtain ⟨hw, hgr, hsl, -⟩ := stg hs
  have hg32 : g 32 = Commit.off l.1 (8 * 0) := hGv.2.2.2.1.trans (off_zero _).symm
  have hpi : x.piece = 8 := by unfold GArgs.piece; rw [hs]; rfl
  have hps : x.pstride = x.n := by unfold GArgs.pstride; rw [hs]; rfl
  have hdst : winAddr x.w x.n x.gp.firstRow (x.rowU b (8 * q) 0) (8 * o) = x.w + w64 (x.wordS o q b * 8) := by
    rw [dst]; unfold wordS; rw [Nat.add_comm (8 * o)]
  have drain : ∀ {g' : Nat → BitVec 64} {d : MachineData}, (∀ i, i < 60 ∨ 69 ≤ i ∧ i < 90 → g' i = g i) →
      x.RunG (x.DS o q (b + 1)) l len busy d →
      (∀ p, InRange (lineBlock l).1 (lineBlock l).2 p → d.dmem.get? p = st.data.dmem.get? p) →
      g' 64 = g ga → g' 62 = x.w + w64 (x.wordS o q b * 8) → x.DrainS o q b l (g' ga) g' d := by
    intro g' d hlt hr hsame h64 h62
    have e := hlt ga (.inl hga)
    refine ⟨hC.congr fun i hi ↦ hlt i ?_, fun hlt' ↦ ?_, (hlt 43 (by omega)).trans g43, ⟨len, hr, hlen⟩, ?_,
      h64.trans e.symm,
      h62.trans hdst.symm⟩
    · simp [kC, kT, kO] at hi
      omega
    · have := hSt hlt'
      rw [hlt 32 (by omega), hg32]
      rw [hg32] at this
      exact hx.grpS_move hrun hs (by omega) hsame this
    · rw [e]
      rw [ha] at hG ⊢
      exact hx.grpS_move hrun hs (by omega) hsame hG
  refine hx.site hp V hv hA hg hrun hGv.2.2.2.2.2 htot hchk hlns ?_ ?_
  · intro hstr env d L hlt h91 h93 hgo hr hsame
    obtain ⟨l144, l176, l184⟩ := ldS L
    have hlo : ∀ i, i < 60 ∨ 69 ≤ i ∧ i < 90 → gOf (σpl tot ga dstS (stS (.var 54) (.var 47))) env i = g i := fun i hi ↦
      (gOf_off (p := fun i ↦ decide (i < 60) || decide (69 ≤ i)) (by simp [σpl]) (by simp; omega)).trans
        (hlt i (by omega))
    refine ⟨drain hlo hr hsame (hlt ga (by omega)) ?_, hstr, ?_, l144.trans (by rw [hw]), l176.trans (by rw [hpi]), ?_,
      ?_, ?_⟩
    · show BinOp.apply .add .W64 (BinOp.apply .add .W64 (env.vars 72) (env.vars 53)) (BinOp.apply .mul .W64
        (BinOp.apply .mul .W64 (env.vars 45) (BinOp.apply .sub .W64 (BinOp.apply .add .W64 (env.vars 75)
          (BinOp.apply .mul .W64 (env.vars 44) (env.vars 41))) (env.vars 46))) (w64 8)) = _
      rw [hlt 72 (by decide), hlt 53 (by decide), hlt 45 (by decide), hlt 75 (by decide), hlt 44 (by decide),
        hlt 41 (by decide), hlt 46 (by decide), g72, g53, g45, g75, g44, g41, g46, mul_n, add_n,
        sub_n (hx.first_le hb0),
        mul_n, mul_n, add_w, add_w, BitVec.add_comm (w64 (64 * o)), BitVec.add_assoc, ← BitVec.ofNat_add]
      unfold wordS
      congr 2
      rw [Nat.add_mul, Nat.mul_comm x.n]
      omega
    · show BinOp.apply .sub .W64 (env.vars tot) (env.vars 91) = _
      rw [h91, sub_0, hlt _ hv.1, htot, hgr]
    · show BinOp.apply .shl .W64 (env.load 4 184 8) (w64 3) = _
      rw [l184, hps, shl3_n]
    · show BinOp.apply .sub .W64 (env.load 4 144 8) (env.vars 93) = _
      rw [h93, sub_0, l144, hw]
    · show BinOp.apply .shl .W64 (BinOp.apply .mul .W64 (env.vars 54) (env.vars 47)) (w64 3) = _
      rw [hlt 54 (by decide), hlt 47 (by decide), g54, g47, mul_n, shl3_n]
  · intro hstr env d L hlt h91 hgo hr hsame
    obtain ⟨l144, -, -⟩ := ldS L
    have hlo : ∀ i, i < 60 ∨ 69 ≤ i ∧ i < 90 →
        gOf (σstr lns ga dstW (.bin .mul .W64 (.var 54) (.var 47))) env i = g i :=
      fun i hi ↦ (gOf_off (p := fun i ↦ decide (i < 60) || decide (69 ≤ i)) (by simp [σstr]) (by simp; omega)).trans
        (hlt i (by omega))
    refine ⟨drain hlo hr hsame (hlt ga (by omega)) ?_, hstr, ?_, ?_, rfl, ?_⟩
    · show BinOp.apply .add .W64 (env.vars 53) (BinOp.apply .mul .W64 (env.vars 55) (w64 8)) = _
      rw [hlt 53 (by decide), hlt 55 (by decide), g53, g55, mul_n, add_w]
    · show BinOp.apply .sub .W64 (env.vars lns) (env.vars 91) = _
      rw [h91, sub_0, hlt _ hv.2.1, hlns, hgr]
      congr 1
      omega
    · show BinOp.apply .shr .W64 (env.load 4 144 8) (w64 3) = _
      rw [l144, hw]
      rfl
    · show BinOp.apply .mul .W64 (env.vars 54) (env.vars 47) = _
      rw [hlt 54 (by decide), hlt 47 (by decide), g54, g47, mul_n]

/-- **Another staged block transformed** (`c1178`): to its drain, from the scratch. -/
theorem Ok.s1178 {o q b : Nat} {l : BitVec 64 × Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH c1178 (x.P1178 o q b l) g st) :
    Eventually (step1 Host.exe) (fun s ↦ AtK k x c1427 (x.P1427 o q b l) s ∨ AtK k x c1319 (x.P1319 o q b l) s) st := by
  obtain ⟨hlt, hD⟩ := hA.p
  obtain ⟨-, hGv, hch, hs, -⟩ := id hD.1.1.1
  obtain ⟨-, -, hsl, hcl⟩ := stg hs
  have hcl' := hcl (by have := hD.1.2.2.1; unfold GArgs.hiB at this; omega)
  refine (hx.siteS hp site1178 (by decide) hA hD hGv.2.2.2.2.1 (by omega) (hGv.2.1.trans (by rw [hcl']))
    (fun h ↦ (hch.1 h).1) (hch.2.1.trans (by rw [hcl'])) (by decide) rfl rfl).mono fun s h ↦ h.imp ?_ ?_
  · exact fun ⟨g', h'⟩ ↦ ⟨g', at2_imp h' ⟨hlt, h'.p⟩⟩
  · exact fun ⟨g', h'⟩ ↦ ⟨g', at2_imp h' ⟨hlt, h'.p⟩⟩

/-- **The first staged block transformed** (`c1203`): to its drain, from the stage. -/
theorem Ok.s1203 {o q : Nat} {l : BitVec 64 × Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH c1203 (x.P1203 o q l) g st) :
    Eventually (step1 Host.exe) (fun s ↦ AtK k x c1488 (x.P1488 o q l) s ∨ AtK k x c1365 (x.P1365 o q l) s) st := by
  obtain ⟨⟨hC, g43, g44, g45, g46, g55, g53, g47, g54, -⟩, hR, hG⟩ := hA.p
  obtain ⟨-, hGv, hch, hs, -⟩ := id hC.1.1
  obtain ⟨-, -, hsl, -⟩ := stg hs
  have hD : x.DoneS o q x.gp.firstBlock l (g 32) g st.data :=
    ⟨hC, fun h ↦ absurd h (Nat.lt_irrefl _), g43, hR, hG, g53, g47, g54, g44, g45, g46, g55.trans (by
      unfold wordS rowU
      rw [Nat.zero_mul, Nat.add_zero, Nat.mul_comm x.gp.B, Nat.add_comm (8 * q), Nat.add_comm (8 * o)])⟩
  exact hx.siteS hp site1203 (by decide) hA hD (hGv.2.2.2.1.trans (off_zero _).symm) (by omega)
    (hGv.2.2.1.trans (by rw [hsl])) (fun h ↦ (hch.1 h).2) (hch.2.2.trans (by rw [hsl])) (by decide) rfl rfl

/-! ## The loops -/

/-- **A task's blocks**, from block `b` down to the first. -/
theorem Ok.blocks (hrl : RunLayersSpecD x.Sr) (hI : Inner k x) {o q : Nat} {l : BitVec 64 × Nat} (n : Nat) :
    ∀ {b : Nat} {st : MachineState}, b = x.gp.firstBlock + n → AtK k x c982 (x.P982 o q b l) st →
      Eventually (step1 Host.exe) (fun s ↦ AtK k x c951 (x.P951 o q l) s ∨ AtStop s) st := by
  induction n with
  | zero =>
    rintro b st hb ⟨g, hA⟩
    -- the first block's end
    have fin : ∀ {s : MachineState}, AtK k x c976 (x.P976 o q x.gp.firstBlock l) s →
        Eventually (step1 Host.exe) (fun s ↦ AtK k x c951 (x.P951 o q l) s ∨ AtStop s) s := fun ⟨_, h⟩ ↦
      (hx.s976 hp h).mono fun _ h' ↦ .inl (h'.resolve_left fun h'' ↦ Nat.lt_irrefl _ h''.1)
    have drained : ∀ {s : MachineState}, AtK k x c1203 (x.P1203 o q l) s →
        Eventually (step1 Host.exe) (fun s ↦ AtK k x c951 (x.P951 o q l) s ∨ AtStop s) s := fun ⟨_, h⟩ ↦
      (hx.s1203 hp h).bind fun _ h' ↦ h'.elim (fun ⟨g', h''⟩ ↦ (hI.s1488 o q l g' _ h'').bind fun _ ↦ fin)
        fun ⟨g', h''⟩ ↦ (hI.s1365 o q l g' _ h'').bind fun _ ↦ fin
    refine (hx.s982 hp hrl hA).bind fun s h ↦ ?_
    rcases h with (⟨_, h⟩ | ⟨-, ⟨g', h⟩ | h⟩) | h
    · exact absurd h.p.1 (by omega)
    · exact (hI.s1029 o q l g' _ h).bind fun _ h' ↦ h'.elim drained fun h'' ↦ .done _ (.inr h'')
    · exact drained h
    · exact .done _ (.inr h)
  | succ n ih =>
    rintro b st hb ⟨g, hA⟩
    have next : ∀ {s : MachineState}, AtK k x c976 (x.P976 o q b l) s →
        Eventually (step1 Host.exe) (fun s ↦ AtK k x c951 (x.P951 o q l) s ∨ AtStop s) s := fun ⟨_, h⟩ ↦
      (hx.s976 hp h).bind fun _ h' ↦ h'.elim (fun h'' ↦ ih (by omega) h''.2) fun h'' ↦ .done _ (.inl h'')
    refine (hx.s982 hp hrl hA).bind fun s h ↦ ?_
    rcases h with (⟨g', h⟩ | ⟨h, -⟩) | h
    · exact (hx.s1178 hp h).bind fun _ h' ↦ h'.elim (fun ⟨g', h''⟩ ↦ (hI.s1427 o q b l g' _ h'').bind fun _ ↦ next)
        fun ⟨g', h''⟩ ↦ (hI.s1319 o q b l g' _ h'').bind fun _ ↦ next
    · omega
    · exact .done _ (.inr h)

/-- **An octet's tasks**, from task `q` to the claim's last. -/
theorem Ok.tasks (hrl : RunLayersSpecD x.Sr) (hfill : FillSpec) (hSc : fillStack ≤ x.Sc) (hI : Inner k x) {o : Nat}
    {l : BitVec 64 × Nat} (n : Nat) : ∀ {q : Nat} {st : MachineState}, q + n = x.c.stop →
      AtK k x c956 (x.P956 o q l) st →
        Eventually (step1 Host.exe) (fun s ↦ AtK k x c935 (x.P935 o l) s ∨ AtStop s) st := by
  induction n with
  | zero => rintro q st hq ⟨_, h⟩; exact absurd h.p.2.2.1 (by omega)
  | succ n ih =>
    rintro q st hq ⟨_, h⟩
    refine (hx.s956 hp hfill hSc h).bind fun _ h' ↦ h'.elim (fun ⟨_, h1⟩ ↦ ?_) fun h1 ↦ .done _ (.inr h1)
    have hb := hx.nB_pos
    refine (hx.s967 hp h1).bind fun _ h2 ↦ (hx.blocks hp hrl hI (x.nB - 1) (by unfold GArgs.hiB; omega) h2).bind
      fun _ h3 ↦ h3.elim (fun ⟨_, h4⟩ ↦ ?_) fun h4 ↦ .done _ (.inr h4)
    exact (hx.s951 hp h4).bind fun _ h5 ↦ h5.elim (ih (by omega)) fun h6 ↦ .done _ (.inl h6)

/-- **The staged pass**, from octet `o` to the passes' end. -/
theorem Ok.stagedRun (hrl : RunLayersSpecD x.Sr) (hfill : FillSpec) (hSc : fillStack ≤ x.Sc) (hI : Inner k x)
    {l : BitVec 64 × Nat} (n : Nat) : ∀ {o : Nat} {st : MachineState}, o + n = x.n / 8 →
      AtK k x c941 (x.P941 o l) st → Eventually (step1 Host.exe) (fun s ↦ AtK k x c1516 x.P1516 s ∨ AtStop s) st := by
  induction n with
  | zero => rintro o st ho ⟨_, h⟩; exact absurd h.p.2.1 (by omega)
  | succ n ih =>
    rintro o st ho ⟨_, h⟩
    have hlt := hx.claim.1
    refine (hx.s941 hp h).bind fun _ h1 ↦ (hx.tasks hp hrl hfill hSc hI (x.c.stop - x.c.start) (by omega) h1).bind
      fun _ h2 ↦ h2.elim (fun ⟨_, h3⟩ ↦ ?_) fun h3 ↦ .done _ (.inr h3)
    exact (hx.s935 hp h3).bind fun _ h4 ↦ h4.elim (ih (by omega)) fun h5 ↦ .done _ (.inl h5)

end GCtx

end

end ProverX64V3Clmul.Ntt.Gathered
