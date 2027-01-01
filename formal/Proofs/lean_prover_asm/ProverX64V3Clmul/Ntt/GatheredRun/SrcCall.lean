module

public import ProverX64V3Clmul.Ntt.GatheredRun.SrcRows
public import ProverX64V3Clmul.Ntt.GatheredRun.SrcLayers
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure, for a source that is not staged lanes: a claim's frame, and its calls of `run_layers`

- `SrcCx`: a claim of the pass, with its dispatch, its ghost state and its lines.
- `SrcSite`, `SrcOk`: what the pass and the claim need of their site. `SrcIn`: what holds at each point of the loop
  over tasks.
- `SrcIn.move`: `SrcIn` survives a change of the claim's rows, of its lines and of its stack.
- `srcLayers_run`: a call of `run_layers`, from the premise `RunLayersWide` (`NumPlaced.wide`).
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Ntt ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)

set_option Elab.async false

@[expose] public section

/-- A claim of a pass whose source is the window. `d0` is the memory at the start of its last segment. -/
structure SrcCx (κ : SrcKind) where
  D : Disp
  y : GJob κ
  c : Claim
  m0 : MachineData
  γ : Ghost
  line : BitVec 64 × Nat
  len : Nat
  d0 : DataMem

namespace SrcCx

variable {κ : SrcKind}

/-- The bytes that the claim reads. -/
abbrev Rd [Kraken.Labels] (X : SrcCx κ) : BitVec 64 → Prop := jRd X.D True (fun _ => X.y.R) X.y.W X.c X.m0 X.γ

/-- The bytes that the claim writes. -/
abbrev Wr (X : SrcCx κ) : BitVec 64 → Prop := jWr X.D True X.y.W X.c X.m0 X.γ

/-- A run within the claim's footprint. -/
abbrev Run [Host] (X : SrcCx κ) (P : MachineState → Prop) (st : MachineState) : Prop :=
  Eventually (RunStepIn Host.exe X.D.rt.loose X.Rd X.Wr) P st

/-- The scratch's address: after the stage. -/
def scr (X : SrcCx κ) : BitVec 64 := X.line.1 + BitVec.ofNat 64 (8 * X.y.stageLen)

/-- **What may change** in the loop: the claim's rows, its lines, its stack. -/
def Own (X : SrcCx κ) (q : BitVec 64) : Prop :=
  X.y.W X.c q ∨ InWords (X.γ.tok X.c.worker) q ∨ scratchRet X.m0 X.D.S q

end SrcCx

/-- **What a pass on the window needs of its site**, with `N0` bytes of stack for `run_layers` above the runtime's
budget. The window at a claim's entry is as at the dispatch. -/
structure SrcSite [Host] (D : Disp) {κ : SrcKind} (y : GJob κ) (N0 : Nat) : Prop where
  site : Site D y
  grow : GrowOk D y
  win : WinOk y
  held : 0 < y.gp.held
  dim : y.gp.D ≤ 63
  dpos : 0 < y.gp.D
  dom : y.gp.firstRow + y.gp.held ≤ 2 ^ y.gp.D
  winRec : NoWrap y.win 40
  base : NoWrap y.basep 8
  ntt : NoWrap y.ntt nttBytes
  tabs : ∀ t ∈ transformTables, NoWrap (addrOf t.1) t.2.length ∧ (addrOf t.1).toNat % tableAlign t.1 = 0
  tasks : D.job.tasks = y.gp.step
  room : D.rt.budget + N0 + 560 ≤ D.S
  entry : ∀ q, InRange y.w y.winLen q → D.mem.get? q = D.m.dmem.get? q

/-- **What a claim needs**: its site, and that it is a claim of the job. -/
structure SrcOk [Host] {κ : SrcKind} (X : SrcCx κ) (N0 : Nat) : Prop extends SrcSite X.D X.y N0 where
  co : ClaimOf X.D.T X.D.job.tasks X.c

/-- **In the loop over the claim's tasks**, at the memory `d`. -/
structure SrcIn [Kraken.Labels] {κ : SrcKind} (X : SrcCx κ) (d : DataMem) : Prop where
  pre : ClaimPre X.D.S X.D.job X.D.cell (fun _ => True) (fun _ => False) (fun _ _ => True) X.c X.m0
  stk : rspOf X.m0 = X.D.stk X.c.worker
  read : ∀ q, X.y.R q → d.get? q = X.D.mem.get? q
  foot : ∀ q, X.Wr q → (d.get? q).isSome ∧ GotApart q 1
  tok : X.γ.tok X.c.worker = lineTok X.line
  rt : ∀ q, InWords (X.γ.tok X.c.worker) q → RtMem X.D.σ X.D.T X.D.lines X.D.mem q
  got : WordAt d (gotAddr "memcpy") 8 (Kraken.label! "memcpy").toBitVec.toNat ∧ NoWrap (gotAddr "memcpy") 8
  enough : X.y.need ≤ 8 * X.len
  scr : ScratchF d (cellOf X.D X.c) X.line (2 ^ 64 - 1) X.len
  inv : X.y.Inv d
  nonnull : X.line.1 ≠ 0#64
  kept : Kept X.d0 d
  same : SameOutside X.d0 d X.Own

end

public section

variable [Host] {κ : SrcKind} {X : SrcCx κ} {N0 : Nat} {d d' : DataMem}

/-! ## The claim's bytes -/

omit [Host] in
/-- What may change is in the claim's footprint. -/
theorem SrcCx.own_wr {q : BitVec 64} (h : X.Own q) : X.Wr q := by
  rcases h with h | ⟨b, hb, hin⟩ | h
  · exact .inl h
  · exact .inr (.inr (.inr ⟨b, hb, .inl trivial, hin⟩))
  · exact .inr (.inl h)

/-- What may change may be read too. -/
theorem SrcCx.own_rd {q : BitVec 64} (h : X.Own q) : X.Rd q := .inr (.inr (SrcCx.own_wr h))

/-- The claim's stack. -/
theorem SrcIn.stack (T : SrcOk X N0) (H : SrcIn X d) : StackOk X.m0 X.D.S ∧ 560 ≤ X.D.S := by
  have := T.room
  exact ⟨H.pre.2.2.2.1, by omega⟩

/-- The claim's rows and lines are off its stack. -/
theorem SrcIn.off (T : SrcOk X N0) (H : SrcIn X d) {q : BitVec 64}
    (hq : X.y.W X.c q ∨ InWords (X.γ.tok X.c.worker) q) : ¬ scratchRet X.m0 X.D.S q := fun hs => by
  have hl := LocalJob.scratch_local H.stk T.co hs
  rcases hq with hq | hq
  · exact (T.site.use (.inr hq)).1 hl
  · exact T.site.ok.loc_src hl (src_iff.2 (H.rt q hq))

/-- The claim's rows are off its lines. -/
theorem SrcIn.rows_lines (T : SrcOk X N0) (H : SrcIn X d) {q : BitVec 64} (hq : X.y.W X.c q) :
    ¬ InWords (X.γ.tok X.c.worker) q := fun h => (T.site.use (.inr hq)).2.2.1 (H.rt q h)

/-- **What every claim reads** is data memory, and is not what the claim may change. -/
theorem SrcIn.shared (T : SrcOk X N0) (H : SrcIn X d) {q : BitVec 64} (hq : X.y.R q) :
    (d.get? q).isSome ∧ X.Rd q ∧ ¬ X.Own q := by
  have h := T.site.use (c := X.c) (.inl hq)
  refine ⟨by rw [H.read q hq]; exact h.2.1, .inl hq, fun h' => ?_⟩
  rcases h' with h' | h' | h'
  · exact (T.site.winOff q h'.win).1 hq
  · exact h.2.2.1 (H.rt q h')
  · exact h.1 (LocalJob.scratch_local H.stk T.co h')

/-- The worker's cell is not what the claim may change. -/
theorem SrcIn.cell (T : SrcOk X N0) (H : SrcIn X d) {q : BitVec 64}
    (hq : InRange (cellOf X.D X.c) scratchCellBytes q) : ¬ X.Own q := fun h' => by
  rcases h' with h' | h' | h'
  · exact (T.site.use (.inr h')).2.2.2.2 _ T.co.2.2 hq
  · exact T.site.ok.cell_src T.co.2.2 hq (src_iff.2 (H.rt q h'))
  · exact T.site.ok.cell_loc T.co.2.2 hq (LocalJob.scratch_local H.stk T.co h')

/-- **`SrcIn` survives a change** of what the claim may change. -/
theorem SrcIn.move (T : SrcOk X N0) (H : SrcIn X d) (hk : Kept d d') (hs : SameOutside d d' X.Own) : SrcIn X d' := by
  have hR : ∀ q, X.y.R q → d'.get? q = d.get? q := fun q hq => hs q (H.shared T hq).2.2
  refine ⟨H.pre, H.stk, fun q hq => (hR q hq).trans (H.read q hq), fun q hq => ⟨hk q (H.foot q hq).1, (H.foot q hq).2⟩,
    H.tok, H.rt, ⟨H.got.1.of_agree fun i hi => hR _ (.inr ⟨"memcpy", by decide, ProverAsm.Runtime.inRange_ofLt hi⟩),
      H.got.2⟩, H.enough, ?_, H.inv.agree (fun q hq => hR q (.inl hq)) fun i hi => ?_, H.nonnull,
    fun q hq => hk q (H.kept q hq), fun q hq => (hs q hq).trans (H.same q hq)⟩
  · exact scratchF_congr H.scr (fun q hq => hs q (H.cell T hq)) fun i hi => hk _ (H.scr.2.2.2.2.2.2.2.1 i hi)
  · exact hk _ (H.inv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i hi)

/-- The accesses to the stack. -/
theorem SrcCx.stk_acc {q : BitVec 64} (h : scratchRet X.m0 X.D.S q) : X.Rd q ∧ X.Wr q :=
  ⟨SrcCx.own_rd (.inr (.inr h)), SrcCx.own_wr (.inr (.inr h))⟩

/-- The stack is data memory. -/
theorem SrcIn.stk_map (H : SrcIn X d) {q : BitVec 64} (h : scratchRet X.m0 X.D.S q) : (d.get? q).isSome :=
  (H.foot q (SrcCx.stk_acc h).2).1

omit [Host] in
/-- The jump table is a region that every claim reads. -/
theorem GJob.table_reads [Kraken.Labels] [h : κ.Win] (y : GJob κ) : (addrOf srcTable, 16) ∈ y.reads := by
  cases κ with
  | lanes => exact absurd rfl h.ne
  | copy e => cases e <;> simp [GJob.reads]
  | replicas => simp [GJob.reads]

omit [Host] in
/-- The jump table is in memory. -/
theorem GJob.Inv.table [Kraken.Labels] [h : κ.Win] {y : GJob κ} (hI : y.Inv d) : SrcTableAt d := by
  rcases κ with _ | (_ | _) | _
  · exact absurd rfl h.ne
  · exact hI.2.2.2
  · exact hI.2.2.2.1
  · exact hI.2.2.2

omit [Host] in
/-- The stage and the scratch have a word. -/
theorem GJob.parts_pos [h : κ.Win] (y : GJob κ) (hn : 0 < y.gp.numNtts) : 0 < y.stageLen + y.scrLen := by
  have hp : 0 < y.winGroup := Nat.mul_pos (Nat.two_pow_pos _) hn
  cases κ with
  | lanes => exact absurd rfl h.ne
  | copy _ => exact Nat.lt_of_lt_of_le hp (Nat.le_add_right _ _)
  | replicas => exact Nat.lt_of_lt_of_le hp (Nat.le_add_left _ _)

/-- **The regions that the closure reads in the loop.** -/
theorem SrcIn.reads [κ.Win] (T : SrcOk X N0) (H : SrcIn X d) : WinReads X.y X.m0 X.D.S d X.Rd := by
  have hreg : ∀ r ∈ X.y.reads, ∀ q, InRange r.1 r.2 q → X.y.R q := fun r hr q hq => .inl ⟨r, hr, hq⟩
  have hm : ∀ r ∈ X.y.reads, Mapped d r.1 r.2 := fun r hr i hi =>
    (H.shared T (hreg r hr _ (ProverAsm.Runtime.inRange_ofLt hi))).1
  have ht : (addrOf srcTable, 16) ∈ X.y.reads := X.y.table_reads
  refine ⟨⟨hm _ X.y.pass_reads, T.site.passNw⟩, ⟨hm _ X.y.win_reads, T.winRec⟩, ⟨hm _ X.y.basep_reads, T.base⟩,
    ⟨hm _ ht, H.inv.table⟩, fun q hq => ?_⟩
  have hR : X.y.R q := by
    rcases hq with hq | hq | hq | hq
    · exact hreg _ X.y.pass_reads q hq
    · exact hreg _ X.y.win_reads q hq
    · exact hreg _ X.y.basep_reads q hq
    · exact hreg _ ht q hq
  exact ⟨fun h => (H.shared T hR).2.2 (.inr (.inr h)), (H.shared T hR).2.1⟩

/-! ## The stage and the scratch -/

/-- **The stage and the scratch are in the claim's lines**, and do not wrap around. The scratch is after the stage. -/
theorem SrcIn.groups [κ.Win] (T : SrcOk X N0) (H : SrcIn X d) :
    (∀ q, InRange X.line.1 (8 * X.y.stageLen) q → InWords (X.γ.tok X.c.worker) q) ∧
      X.line.1.toNat + 8 * X.y.stageLen ≤ 2 ^ 64 ∧
      (∀ q, InRange X.scr (8 * X.y.scrLen) q → InWords (X.γ.tok X.c.worker) q) ∧
      (0 < X.y.scrLen → X.scr.toNat + 8 * X.y.scrLen ≤ 2 ^ 64) ∧
      (∀ q, InRange X.line.1 (8 * X.y.stageLen) q → ¬ InRange X.scr (8 * X.y.scrLen) q) ∧ X.y.stageLen < 2 ^ 61 ∧
      X.y.scrLen < 2 ^ 61 := by
  have hen := H.enough
  rw [GJob.need_parts (y := X.y) SrcKind.Win.ne] at hen
  have hle : X.len ≤ X.line.2 := H.scr.2.2.2.1.2
  have hnw : X.line.1.toNat + 64 * X.line.2 ≤ 2 ^ 64 := H.scr.2.2.2.2.2.2.1
  have hft := T.grow.fits
  rw [GJob.need_parts (y := X.y) SrcKind.Win.ne] at hft
  have h0 : X.line.1.toNat ≠ 0 := fun h => H.nonnull (BitVec.eq_of_toNat_eq h)
  -- a scratch with no word can start at the end of the address space
  have e1 : 0 < X.y.scrLen → X.scr.toNat = X.line.1.toNat + 8 * X.y.stageLen := fun h =>
    NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  have pos : ∀ q, InRange X.scr (8 * X.y.scrLen) q → 0 < X.y.scrLen := fun q hq => by
    have hlt : (q - X.scr).toNat < 8 * X.y.scrLen := hq
    omega
  refine ⟨fun q hq => lines_words H.tok ?_, by omega, fun q hq => lines_words H.tok ?_, fun h => by rw [e1 h]; omega,
    fun q hq hq' => ?_, by omega, by omega⟩
  · have hlt : (q - X.line.1).toNat < 8 * X.y.stageLen := hq
    show (q - X.line.1).toNat < 64 * X.line.2
    omega
  · have hp' := pos q hq
    have h := inRange_to (e1 hp') hq (by omega)
    exact inRange_of rfl ⟨by omega, by unfold lineBytes; omega⟩ (by unfold lineBytes; omega)
  · have h := inRange_to rfl hq (by omega)
    have hp' := pos q hq'
    have h' := inRange_to (e1 hp') hq' (by omega)
    omega

/-! ## A call of `run_layers` -/

/-- **After a call of `run_layers`** on a group at `buf`, from the state `st`: at the directive `back`, the callee-saved
registers kept, memory changed in the group and on the stack below the frame, and the block's rows at `buf`. -/
structure SrcBack {κ : SrcKind} (X : SrcCx κ) (k back : Nat) (buf : BitVec 64) (bl t : Nat)
    (st s : MachineState) : Prop where
  pc : s.pc = Host.addrOf (k + back)
  rsp : rspOf s.data = fr X.m0 0 - 48#64 + 8#64
  df : s.data.df = false
  regs : ∀ r, calleeSaved r = true → reg s.data r = reg st.data r
  kept : Kept st.data.dmem s.data.dmem
  same : SameOutside st.data.dmem s.data.dmem fun q => InRange buf (8 * (2 ^ X.y.gp.g * X.y.gp.numNtts)) q ∨
    InRange (rspOf X.m0 - BitVec.ofNat 64 X.D.S) (X.D.S - 504) q
  rows : GroupOut X.y X.D.mem s.data.dmem buf bl t

/-- What a source gives to a call of `run_layers`: nothing for a group in place. -/
@[expose] def SrcArg (X : SrcCx κ) (m : MachineData) (buf srcp : BitVec 64) (len : Nat) :
    Option (BitVec 64 × List K) → Prop
  | none => srcp = 0#64
  | some (p, zs) => srcp = p ∧ p ≠ 0#64 ∧ reg m .r8 = BitVec.ofNat 64 zs.length ∧ zs.length = len ∧ KsAt m.dmem p zs ∧
      (∀ q, InRange p (8 * zs.length) q → InWords (X.γ.tok X.c.worker) q) ∧
      ∀ q, InRange p (8 * zs.length) q → ¬ InRange buf (8 * len) q

/-- **The call of `run_layers`**, on the words `xs` at `buf`, from the source `src`. `hin` states that the call's input
is the task's rows of the source's block. -/
theorem srcLayers_run [κ.Win] {k back bl t : Nat} {buf srcp : BitVec 64} {xs : List K}
    {src : Option (BitVec 64 × List K)} {st : MachineState} (hL : RunLayersWide N0) (T : SrcOk X N0)
    (H : SrcIn X st.data.dmem) (hx : RowIx X.y bl t 0)
    (C : AtCallW k back X.y X.m0 buf srcp (2 ^ X.y.gp.g * X.y.gp.numNtts) bl st)
    (hxl : xs.length = 2 ^ X.y.gp.g * X.y.gp.numNtts) (hxs : KsAt st.data.dmem buf xs)
    (hbw : ∀ q, InRange buf (8 * xs.length) q → InWords (X.γ.tok X.c.worker) q)
    (hsrc : SrcArg X st.data buf srcp xs.length src) (hsm : 2 ^ X.y.gp.g * X.y.gp.numNtts < 2 ^ 61)
    (hin : ∀ i < 2 ^ X.y.gp.g, ∀ l, (src.map fun s => lanesOf X.y.gp.numNtts s.2).getD
      (lanesOf X.y.gp.numNtts xs) i l = if l < X.y.gp.numNtts then
        ProverAsm.Contract.Commit.TransformJobs.winBuf X.D.mem X.y.srcW X.y.gp.numNtts X.y.gp.firstRow
          (X.y.gp.firstRow + X.y.wrow (X.y.srcBlk bl) t i) l else 0) :
    X.Run (fun s => X.D.stop s ∨ SrcBack X k back buf bl t st s) st := by
  obtain ⟨S, eS⟩ : ∃ S, S = X.D.rt.budget + N0 := ⟨_, rfl⟩
  have hS : S + 560 ≤ X.D.S := by
    have := T.room
    omega
  obtain ⟨h0, h560⟩ := H.stack T
  have hok := T.site.gpOk
  have h01 := h0.1
  have h02 := h0.2.1
  have hsp := C.rsp
  have hn0 := T.win.pos
  have hxpos : 0 < xs.length := by
    rw [hxl]
    exact Nat.mul_pos (Nat.two_pow_pos _) hn0
  -- the callee's stack is the claim's, below the frame
  have eb : (rspOf st.data).toNat + 560 = (rspOf X.m0).toNat := by
    rw [hsp, dn_toNat h0 h560]
    exact Nat.sub_add_cancel (Nat.le_trans h560 h01)
  have hb : S ≤ (rspOf st.data).toNat := by omega
  have n1 : S + 8 ≤ S + 560 + 8 := by omega
  have n2 : S + 504 ≤ S + 560 := by omega
  have h3 : ∀ q, scratchRet st.data S q → scratchRet X.m0 X.D.S q := fun q hq =>
    callee_in h0 eb hS (below_toNat hb) n1 hq
  have hlow : ∀ q, ProverAsm.Runtime.scratch st.data S q →
      InRange (rspOf X.m0 - BitVec.ofNat 64 X.D.S) (X.D.S - 504) q := fun q hq =>
    callee_low h0 eb hS (below_toNat hb) n2 hq
  have hst : StackOk st.data S := ⟨hb, by omega, fun j hj =>
    H.stk_map (h3 _ (ProverAsm.Runtime.inRange_ofLt hj))⟩
  -- the bytes that every claim reads: off the callee's stack and off the lines
  have shr : ∀ {q : BitVec 64}, X.y.R q → ¬ scratchRet st.data S q ∧ ¬ InWords (X.γ.tok X.c.worker) q := fun hq =>
    ⟨fun h => (H.shared T hq).2.2 (.inr (.inr (h3 _ h))), fun h => (H.shared T hq).2.2 (.inr (.inl h))⟩
  have wds : ∀ {q : BitVec 64}, InWords (X.γ.tok X.c.worker) q → ¬ scratchRet st.data S q := fun hq h =>
    H.off T (.inr hq) (h3 _ h)
  have hk0 : 0 < 8 * xs.length := by omega
  have reg' : ∀ {p : BitVec 64} {n : Nat}, 0 < n → NoWrap p n → (∀ q, InRange p n q → X.y.R q) →
      OffStack st.data S p n ∧ Apart p n buf (8 * xs.length) := fun hn hw hR =>
    ⟨⟨hw, apart_of hn (by omega) fun q h1 h2 => (shr (hR q h1)).1 h2⟩,
      apart_of hn hk0 fun q h1 h2 => (shr (hR q h1)).2 (hbw q h2)⟩
  -- the table
  have hnttR : ∀ r ∈ nttRegions X.y.ntt X.y.ev X.y.tb X.y.gp.D, ∀ q, InRange r.1 r.2 q → X.y.R q := fun r hr q hq =>
    .inl ⟨r, X.y.rest_reads (List.mem_append_left _ hr), hq⟩
  have hntt : ∀ r ∈ nttRegions X.y.ntt X.y.ev X.y.tb X.y.gp.D,
      OffStack st.data S r.1 r.2 ∧ Apart r.1 r.2 buf (8 * xs.length) := fun r hr => by
    obtain ⟨⟨-, he⟩, -, ht⟩ := H.inv.2.1
    have hR := hnttR r hr
    simp only [nttRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact reg' (show 0 < nttBytes by decide) T.ntt hR
    · exact reg' (Nat.mul_pos (by decide) (nttEvals_pos T.dpos)) he.1 hR
    · refine reg' (Nat.mul_pos (by decide) T.dpos) ?_ hR
      have hw := ht.1
      rw [ProverAsm.Commit.X64.RunLayers.length_nttTables] at hw
      unfold NoWrap at hw ⊢
      show X.y.tb.toNat + 6144 * X.y.gp.D ≤ 2 ^ 64
      omega
  -- the read-only tables
  have hsub : ∀ u ∈ runLayersTables, u ∈ transformTables := fun u hu => List.mem_append_left _ hu
  have htabR : ∀ u ∈ runLayersTables, ∀ q, InRange (addrOf u.1) u.2.length q → X.y.R q := fun u hu q hq =>
    .inl ⟨(addrOf u.1, u.2.length), X.y.rest_reads (List.mem_append_right _ (List.mem_map.mpr
      ⟨u, hsub u hu, rfl⟩)), hq⟩
  have htabs : TablesAt st.data S runLayersTables := fun u hu => by
    obtain ⟨h1, h2⟩ := T.tabs u (hsub u hu)
    have g := reg' (runLayersTables_pos u hu) h1 (htabR u hu)
    exact ⟨⟨H.inv.2.2.1 u (hsub u hu), h2⟩, fun i hi => (H.shared T (htabR u hu _
      (ProverAsm.Runtime.inRange_ofLt hi))).1, h1, g.1.2⟩
  have htabsOff : ApartTables buf (8 * xs.length) runLayersTables := fun u hu =>
    apart_of hk0 (runLayersTables_pos u hu) fun q h1 h2 => (shr (htabR u hu q h2)).2 (hbw q h1)
  have hmc : ∀ q, InRange (gotAddr "memcpy") 8 q → X.y.R q := fun q hq => .inr ⟨"memcpy", by decide, hq⟩
  -- the block is in the domain
  have hbl : bl < 2 ^ X.y.gp.layer := by
    have hB := block_pos (gp := X.y.gp)
    obtain ⟨-, a2, a3⟩ := hx.at' hok
    have e : 2 ^ X.y.gp.D = 2 ^ X.y.gp.layer * X.y.gp.B := by
      show 2 ^ X.y.gp.D = 2 ^ X.y.gp.layer * 2 ^ (X.y.gp.D - X.y.gp.layer)
      rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_trans (Nat.le_add_right _ _) hok.layer_g)]
    have hdom := T.dom
    rw [e] at hdom
    exact Nat.lt_of_mul_lt_mul_right (a := X.y.gp.B) (by omega)
  let a : RunLayersArgs := ⟨X.y.gp.layer + X.y.gp.g, buf, xs, src, X.y.gp.numNtts, X.y.gp.layer, X.y.gp.layer, bl,
    none⟩
  have hrows : 2 ^ (X.y.gp.layer + X.y.gp.g - X.y.gp.layer) = 2 ^ X.y.gp.g := by rw [Nat.add_sub_cancel_left]
  have hargm : ∀ i < 48, scratchRet X.m0 X.D.S (off (rspOf st.data) 8 + BitVec.ofNat 64 i) := fun i hi => by
    show scratchRet X.m0 X.D.S (rspOf st.data + BitVec.ofNat 64 8 + BitVec.ofNat 64 i)
    rw [hsp, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact dn_in h0 h560 (ProverAsm.Runtime.inRange_ofLt (by omega))
  have hstk : ∀ i v, (8 * i, v) ∈ [(8, X.y.gp.numNtts), (16, X.y.gp.layer), (24, X.y.gp.layer), (32, bl), (40, 0)] →
      stackArg st.data i = v := fun i v h => by
    show wordOf st.data.dmem (rspOf st.data + BitVec.ofNat 64 (8 * i)) 8 = v
    rw [hsp]
    exact (C.args (8 * i, v) h).2
  have hargOff : NoWrap (rspOf st.data) 56 ∧ Apart (off (rspOf st.data) 8) 48 buf (8 * xs.length) := by
    refine ⟨?_, apart_of (by decide) hk0 fun q h1 h2 => ?_⟩
    · have := (rspOf X.m0).isLt
      unfold NoWrap
      omega
    · have h1' : InRange (fr X.m0 0 - 48#64 + BitVec.ofNat 64 8) 48 q := by
        rw [← hsp]
        exact h1
      exact H.off T (.inr (hbw q h2)) (dn_in h0 h560 (inRange_part (by decide) h1'))
  -- the source
  have argOk : ∀ z : Option (BitVec 64 × List K), SrcArg X st.data buf srcp xs.length z → match z with
      | none => reg st.data .rcx = 0
      | some (p, zs) => reg st.data .rcx = p ∧ p ≠ 0 ∧ (reg st.data .r8).toNat = zs.length ∧
          zs.length = xs.length ∧ KsAt st.data.dmem p zs ∧ OffStack st.data S p (8 * zs.length) ∧
          Apart p (8 * zs.length) buf (8 * xs.length) := by
    rintro (_ | ⟨p, zs⟩) h
    · exact C.rcx.trans h
    · obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h
      have hz0 : 0 < 8 * zs.length := by omega
      refine ⟨C.rcx.trans b1, b2, ?_, b4, b5, ⟨b5.1, apart_of hz0 (by omega) fun q hq h => wds (b6 q hq) h⟩,
        apart_of hz0 hk0 b7⟩
      rw [b3, BitVec.toNat_ofNat, b4, hxl]
      omega
  have hP : RunLayersWidePre S X.y.gp.D X.y.ev X.y.tb a st.data := by
    refine ⟨C.df, ?_, hst, htabs, htabsOff, H.got, fun q hq => ⟨(shr (hmc q hq)).1, fun h => (shr (hmc q hq)).2
      (hbw q h)⟩, ?_, fun r hr => ?_, C.rsi, ?_, hxs, ⟨hxs.1, apart_of hk0 (by omega) fun q hq h => wds (hbw q hq) h⟩,
      ?_, hn0, ?_, ?_, ⟨hstk 1 X.y.gp.numNtts (by simp),
      hstk 2 X.y.gp.layer (by simp), hstk 3 X.y.gp.layer (by simp), hstk 4 bl (by simp), hstk 5 0 (by simp)⟩, rfl,
      fun i hi => H.stk_map (hargm i hi), hargOff,
      ⟨Nat.le_refl _, Nat.le_add_right _ _, hok.layer_g, T.dim, hbl⟩⟩
    · have h16 := H.pre.2.2.2.2.1
      rw [hsp, dn_toNat h0 h560]
      omega
    · rw [C.rdi]
      exact H.inv.2.1
    · rw [C.rdi] at hr
      exact hntt r hr
    · show (reg st.data .rdx).toNat = xs.length
      rw [C.rdx, BitVec.toNat_ofNat, hxl]
      omega
    · show xs.length = 2 ^ (X.y.gp.layer + X.y.gp.g - X.y.gp.layer) * X.y.gp.numNtts
      rw [hrows, hxl]
    · exact argOk src hsrc
    · show (reg st.data .r9).toNat = X.y.gp.layer + X.y.gp.g
      have := hok.layer_g
      have := T.dim
      rw [C.r9, BitVec.toNat_ofNat]
      omega
  -- the call's entry has `RunLayersPre`'s clauses on the GOT slot: the source is in the worker's words
  have _hG : LayersGot S a st.data := hP.layersGot fun s hs q hq hq' => by
    obtain ⟨p, zs⟩ := s
    have hs' : src = some (p, zs) := hs
    rw [hs'] at hsrc
    obtain ⟨-, -, -, -, -, hw, -⟩ := hsrc
    exact (shr (hmc q hq)).2 (hw q hq')
  have hval : ∀ r < 2 ^ X.y.gp.g, ∀ l < X.y.gp.numNtts,
      layersWide X.y.gp.D a r l = X.y.outV X.D.mem bl t r l := fun r hr l hl =>
    layersW_eq (d0 := X.D.mem) hok T.site.inv.2.2.2 ⟨hx.lo, hx.hi, hx.task, hr⟩ (buf := lanesOf X.y.gp.numNtts xs)
      (src := src.map fun s : BitVec 64 × List K => lanesOf X.y.gp.numNtts s.2) hin hl
  subst eS
  have R := hL X.y.gp.D X.y.ev X.y.tb a X.D.rt X.Rd X.Wr st.data hP ?rd ?wr
  case rd =>
    intro q hq
    rcases hq with ⟨r, hr, hq⟩ | ⟨⟨p, zs⟩, hs, hq⟩ | hq | hq | hq | hq
    · refine .inl ?_
      rcases List.mem_append.mp hr with hr | hr
      · rw [C.rdi] at hr
        exact hnttR r hr q hq
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
        exact htabR u hu q hq
    · have hs' : src = some (p, zs) := hs
      rw [hs'] at hsrc
      obtain ⟨-, -, -, -, -, b6, -⟩ := hsrc
      exact SrcCx.own_rd (.inr (.inl (b6 q hq)))
    · exact .inl (hmc q hq)
    · exact SrcCx.own_rd (.inr (.inl (hbw q hq)))
    · exact (SrcCx.stk_acc (h3 q hq)).1
    · have hlt : (q - off (rspOf st.data) 8).toNat < 48 := hq
      rw [← BarFix.at_off (off (rspOf st.data) 8) q]
      exact (SrcCx.stk_acc (hargm _ hlt)).1
  case wr =>
    intro q hq
    rcases hq with hq | hq
    · exact SrcCx.own_wr (.inr (.inl (hbw q hq)))
    · exact (SrcCx.stk_acc (h3 q (BarFix.toRet hq))).2
  have es : (⟨st.data, Kraken.label! runLayersLabel⟩ : MachineState) = st := by
    show _ = (⟨st.data, st.pc⟩ : MachineState)
    rw [C.pc]
    rfl
  rw [es] at R
  refine Eventually.monoR R fun s hs => ?_
  obtain ⟨p1, p2, P⟩ := hs
  · refine .inr ⟨p1.trans C.ret, p2.trans (by rw [hsp]), P.df, P.saved.1, P.saved.2, P.same.mono fun q hq => ?_,
      GroupOut.of_bytes fun r hr l hl => ?_⟩
    · rcases hq with hq | hq
      · refine .inl ?_
        rw [← hxl]
        exact hq
      · exact .inr (hlow q hq)
    · have h := P.rows r (by
        show r < 2 ^ (X.y.gp.layer + X.y.gp.g - X.y.gp.layer)
        rw [hrows]
        exact hr) l hl
      rw [hval r hr l hl] at h
      exact h

end

#guard_axioms SrcIn.move
#guard_axioms srcLayers_run

end ProverX64V3Clmul.Ntt.GatheredRun
