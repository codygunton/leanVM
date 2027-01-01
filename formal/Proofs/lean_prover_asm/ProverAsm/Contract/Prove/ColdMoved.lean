module

public import ProverAsm.Contract.Prove.ColdRun
public import ProverAsm.Contract.Prove.SetUpShared
public import ProverAsm.Contract.Prove.LateStart
public import ProverX64V3Clmul.Runtime.Ghost.Bound
import ProverAsm.Contract.Prove.ImageAll
import ProverAsm.Contract.Prove.ImageHere
import ProverAsm.Contract.Layout.TraceFrame
import ProverAsm.Contract.Bus.LayoutMove
import ProverAsm.Heavy

/-!
# The build's start with the pool put in place

A build that sets the pool up on its way reaches, after the setup, a state with a pool, while its start `m0` had none.
The theorems after a dispatch
compare with a start that has one. Here that start is made: the memory `d'` is `m0`'s, but it has the value after the
setup (`e`) where the runtime could
write or the setup wrote (`WasNew`): the runtime's memory at `m0`, unmapped memory, the dispatcher's scratch, `POOL`,
std's statics (`spawnObjs`), and the blocks `gone`, the start's blocks that the build or the scratch may have given back
before the setup. The start's line is always one of them. The runtime's state there is `movedRt`: the threads and the
pool's blocks after the setup, the dispatcher's line, and the blocks live at `m0` but `gone`; it owns what the runtime
owns after the setup, and the other blocks that the build got before it (`SinceStart`).

No run was in this state, so the runtime's own invariant is not known in it. `weakRt` is the runtime with the least
invariant.

- `BeforeSetup`: what the build's facts at the setup's call say of the start;
- `Moved`: the memory `d'`; `exists_moved`: there is one;
- `Moved.ready`, `.places`, `.placed`, `.runtime`, `.same_firm`: the pool, the runtime and the caller's bytes at the
moved start.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Layout.X64.Build
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)
open NativeRustcX64.Sym.Cfg (Unm)
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

set_option Elab.async false

@[expose] public section

/-- **`rt` with the least invariant**: the state names the threads `t` with the records `r`, and each named worker's
record is its real one. -/
def weakRt (rt : Runtime) (t r : Nat → BitVec 64) : Runtime where
  budget := rt.budget
  current := rt.current
  pre := rt.pre
  Inv σ d := σ.tls = t ∧ σ.thr = r ∧ ∀ i, 0 < i → σ.tls i ≠ 0 → ThreadRec rt.current σ d i
  inv_frame σ d d' h hs := by
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1, h2, fun i h0 hi ↦ ?_⟩
    obtain ⟨a1, v, a2, a3, a4⟩ := h3 i h0 hi
    refine ⟨a1, v, a2.of_agree fun j hj ↦ hs _ (a1 _ (ProverAsm.Runtime.inRange_add hj)), a3, fun hv ↦ ?_⟩
    obtain ⟨b1, b2⟩ := a4 hv
    exact ⟨b1, b2.of_agree fun j hj ↦ hs _ (b1 _ (ProverAsm.Runtime.inRange_add hj))⟩
  inv_rec _ _ h := h.2.2
  inv_tls σ σ' _ h h' i _ _ := ⟨by rw [h.1, h'.1], by rw [h.2.1, h'.2.1]⟩

section
variable [Kraken.Labels]

/-- What the runtime could write from the start on, and what the pool's setup writes. -/
def WasNew (σ0 : RtState) (tb : BitVec 64) (off : Nat) (gone : List (BitVec 64 × Nat)) (m0 : MachineData)
    (q : BitVec 64) : Prop :=
  σ0.own q ∨ (m0.dmem.get? q).isNone ∨
    (InRange (scratchCell tb off) scratchCellBytes q ∨ InRegions gone q) ∨
    ∃ o ∈ Obj.static (poolLabel, 16) :: spawnObjs, InRange (o.at tb).1 (o.at tb).2 q

/-- **The build before the setup**, from the start `m0` with the runtime at `σ0` to the setup's call `m` with the
runtime at `σ`. `line` is the dispatcher's line at the call, and `gone` are blocks of the start that may not be live
there, or may have other bytes: the start's line, and what the build gave back. -/
structure BeforeSetup (rt : Runtime) (S : Nat) (σ0 : RtState) (tb : BitVec 64) (off : Nat)
    (gone : List (BitVec 64 × Nat)) (line : BitVec 64 × Nat) (m0 : MachineData) (σ : RtState) (m : MachineData) :
    Prop where
  cold : ColdAt proveImage rt σ tb off line m
  threads : SameThreads σ0 σ
  own : ∀ q, σ.own q → σ0.own q ∨ Unm m0 q ∨ InRegions gone q
  live : ∀ b ∈ σ0.live, b ∈ gone ∨ b ∈ σ.live
  lineOld : lineBlock line ∈ σ0.live → lineBlock line ∈ gone
  new : ∀ b ∈ σ.live, b ∉ σ0.live → ∀ q, InRange b.1 b.2 q → σ0.own q ∨ Unm m0 q ∨ InRegions gone q
  kept : ∀ q, ¬ σ0.own q → ¬ InRegions gone q → (m0.dmem.get? q).isSome → (m.dmem.get? q).isSome
  same : ∀ q, (m0.dmem.get? q).isSome → ¬ σ0.own q → ¬ scratchRet m0 S q → ¬ Fragment.InFrag m0 2888 q →
    ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q → ¬ InRange (scratchCell tb off) scratchCellBytes q →
    ¬ InRegions gone q → m.dmem.get? q = m0.dmem.get? q

/-- **The start's memory with the pool put in place**: `e`'s values where the runtime or the setup could write, `m0`'s
elsewhere. -/
structure Moved (σ0 : RtState) (tb : BitVec 64) (off : Nat) (gone : List (BitVec 64 × Nat)) (m0 e : MachineData)
    (d' : DataMem) : Prop where
  new : ∀ q, WasNew σ0 tb off gone m0 q → d'.get? q = e.dmem.get? q
  old : ∀ q, ¬ WasNew σ0 tb off gone m0 q → d'.get? q = m0.dmem.get? q

end

/-- A block that the build got between the start (`σ0`) and the setup's call (`σ`), not the dispatcher's line `l`. -/
def SinceStart (σ0 σ : RtState) (gone : List (BitVec 64 × Nat)) (l b : BitVec 64 × Nat) : Prop :=
  b ∈ σ.live ∧ (b ∈ σ0.live → b ∈ gone) ∧ b ≠ l

instance {σ0 σ : RtState} {gone : List (BitVec 64 × Nat)} {l b : BitVec 64 × Nat} : Decidable (SinceStart σ0 σ gone l b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- **The runtime's state at the moved start**, `σ0` at the start, `σ` at the setup's call, `σ'` after the setup, `l`
the block of the dispatcher's line. -/
def movedRt (σ0 σ σ' : RtState) (gone : List (BitVec 64 × Nat)) (l : BitVec 64 × Nat) : RtState :=
  { σ' with
    own := fun q ↦ σ'.own q ∨ ∃ b, SinceStart σ0 σ gone l b ∧ InRange b.1 b.2 q
    live := σ'.live.filter fun b ↦ !decide (SinceStart σ0 σ gone l b) }

end

public section

theorem mem_movedRt {σ0 σ σ' : RtState} {gone : List (BitVec 64 × Nat)} {l b : BitVec 64 × Nat} :
    b ∈ (movedRt σ0 σ σ' gone l).live ↔ b ∈ σ'.live ∧ ¬ SinceStart σ0 σ gone l b := by
  unfold movedRt
  simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]

section
variable [Kraken.Labels] {rt : Runtime} {σ0 σ σ' : RtState} {tb p wp : BitVec 64} {off n S Si : Nat}
    {gone : List (BitVec 64 × Nat)} {line : BitVec 64 × Nat}
  {m0 m e : MachineData} {d' : DataMem} {q : BitVec 64}

theorem exists_moved (σ0 : RtState) (tb : BitVec 64) (off : Nat) (gone : List (BitVec 64 × Nat)) (m0 e : MachineData) :
    ∃ d', Moved σ0 tb off gone m0 e d' := by
  classical
  obtain ⟨d', h⟩ := ProverAsm.Runtime.exists_mem fun q ↦
    if WasNew σ0 tb off gone m0 q then e.dmem.get? q else m0.dmem.get? q
  exact ⟨d', fun q hq ↦ (h q).trans (ite_eq_left hq), fun q hq ↦ (h q).trans (ite_eq_right hq)⟩

/-- **A byte of the start that no setup and no call of the runtime changes**: data memory, not the runtime's, not the
image's, off the blocks that may be gone. -/
structure Firm (σ0 : RtState) (tb : BitVec 64) (gone : List (BitVec 64 × Nat)) (m0 : MachineData) (q : BitVec 64) :
    Prop where
  mapped : (m0.dmem.get? q).isSome
  own : ¬ σ0.own q
  image : ¬ InRegions (imageRegions proveImage tb) q
  gone : ¬ InRegions gone q

omit [Kraken.Labels] in
private theorem writes_sub : Obj.static (poolLabel, 16) :: spawnObjs ⊆ setupObjs := by decide +kernel

omit [Kraken.Labels] in
private theorem writes_ne : ∀ o ∈ Obj.static (poolLabel, 16) :: spawnObjs, o ≠ .cell (inTaskDtpoffLabel, 1) ∧
    o ≠ .static (gPowTablesLabel, 56) := by
  decide +kernel

/-- What the setup makes: the pool's memory, the scratches, the threads' words and the threads' own memory. -/
@[expose] def PoolSrc (σ' : RtState) (p wp : BitVec 64) (n off : Nat) (line : BitVec 64 × Nat) (e : MachineData)
    (q : BitVec 64) : Prop :=
  PoolMem p wp n e.dmem q ∨ InRegions ((setUpScratches σ' off line).regions n) q ∨ (∃ i < n, ThreadWord σ'.tls i q) ∨
      2 ≤ n ∧ LateOwn σ' n σ'.tls q

section
variable (B : BeforeSetup rt S σ0 tb off gone line m0 σ m) (su : SetUp proveImage rt Si σ σ' tb off line n p wp m e)
  (M : Moved σ0 tb off gone m0 e d') (hl : ImageLink proveImage tb) (h2 : 2 ≤ n)
  (hsi : ∀ q, scratchRet m Si q → scratchRet m0 S q) (hi : ImageOffFrame S tb m0) (hS8 : 8 ≤ S)
      (hS : S ≤ (rspOf m0).toNat)
  (hst : ∀ q, scratchRet m0 S q ∨ Fragment.InFrag m0 2888 q → Firm σ0 tb gone m0 q)

include B in
/-- A byte in the dispatcher's line is in a block that was live at the setup's call. -/
theorem BeforeSetup.line_live (hq : InRange (lineBlock line).1 (lineBlock line).2 q) : lineBlock line ∈ σ.live :=
  (B.cold.scratch 0 Nat.one_pos).2.1 (Nat.pos_of_ne_zero fun h0 ↦ by simp [InRange, lineBlock, h0] at hq)

include B in
/-- At the start it was the runtime's, not data memory, or in a block that is gone. -/
theorem BeforeSetup.line_start (hq : InRange (lineBlock line).1 (lineBlock line).2 q) :
    σ0.own q ∨ Unm m0 q ∨ InRegions gone q := by
  by_cases h0 : lineBlock line ∈ σ0.live
  · exact .inr (.inr ⟨_, B.lineOld h0, hq⟩)
  · exact B.new _ (B.line_live hq) h0 q hq

/-- Such a byte is one where the moved start has the value after the setup. -/
theorem wasNew_of (h : σ0.own q ∨ Unm m0 q ∨ InRegions gone q) : WasNew σ0 tb off gone m0 q := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl (.inr h)))

include B in
theorem Firm.not_new (h : Firm σ0 tb gone m0 q) : ¬ WasNew σ0 tb off gone m0 q := by
  rintro (hx | hx | (hx | hx) | ⟨o, ho, hx⟩)
  · exact h.own hx
  · have := h.mapped
    rw [Option.isNone_iff_eq_none.mp hx] at this
    cases this
  · rw [scratchCell_obj B.cold.loader.scratch] at hx
    exact h.image ⟨_, Obj.region (setupObj_in setup_sub_prove scratch_obj), hx⟩
  · exact h.gone hx
  · exact h.image ⟨_, Obj.region (setupObj_in setup_sub_prove (writes_sub ho)), hx⟩

omit [Kraken.Labels] in
/-- A byte of the start that is data memory, not the runtime's and in no block that may be gone. -/
theorem not_loose (hm : (m0.dmem.get? q).isSome) (ho : ¬ σ0.own q) (hg : ¬ InRegions gone q) :
    ¬ (σ0.own q ∨ Unm m0 q ∨ InRegions gone q) := by
  rintro (h | h | h)
  · exact ho h
  · exact unm_none h hm
  · exact hg h

include B in
/-- At the call it is a byte that no setup can give to the pool. -/
theorem Firm.clear (h : Firm σ0 tb gone m0 q) : Clear σ tb off line m q where
  mapped := B.kept q h.own h.gone h.mapped
  own ho := not_loose h.mapped h.own h.gone (B.own q ho)
  cell hx := by
    rw [scratchCell_obj B.cold.loader.scratch] at hx
    exact h.image ⟨_, Obj.region (setupObj_in setup_sub_prove scratch_obj), hx⟩
  word hx := h.image ⟨_, Obj.region (setupObj_in setup_sub_prove worker_obj), hx⟩
  line hx := not_loose h.mapped h.own h.gone (B.line_start hx)
  starts l hl' hx := h.image ⟨_, Obj.region (setupObj_in setup_sub_prove (start_obj l hl')), hx⟩

include B su hsi in
/-- **After the setup a byte is as at the start**, unless the runtime or the setup could write it or it is on the stack,
in the frame or `IN_TASK`. -/
theorem after_same (hn : ¬ WasNew σ0 tb off gone m0 q) (h1 : ¬ scratchRet m0 S q) (hf : ¬ Fragment.InFrag m0 2888 q)
    (ht : ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) : e.dmem.get? q = m0.dmem.get? q := by
  have hm : (m0.dmem.get? q).isSome := by
    cases hc : m0.dmem.get? q with
    | some _ => rfl
    | none => exact absurd (.inr (.inl (by rw [hc]; rfl))) hn
  have ho : ¬ σ0.own q := fun h ↦ hn (.inl h)
  have hg : ¬ InRegions gone q := fun h ↦ hn (.inr (.inr (.inl (.inr h))))
  rw [su.kept.same q (B.kept q ho hg hm) (fun h ↦ not_loose hm ho hg (B.own q h)) (fun h ↦ h1 (hsi q h))
    fun o hx h ↦ hn (.inr (.inr (.inr ⟨o, hx, h⟩)))]
  exact B.same q hm ho h1 hf ht (fun h ↦ hn (.inr (.inr (.inl (.inl h))))) hg

include B su M hsi in
/-- **The moved start agrees with the state after the setup** off the stack, the frame and `IN_TASK`. -/
theorem Moved.after (h1 : ¬ scratchRet m0 S q) (hf : ¬ Fragment.InFrag m0 2888 q)
    (ht : ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) :
    d'.get? q = e.dmem.get? q := by
  by_cases hn : WasNew σ0 tb off gone m0 q
  · exact M.new q hn
  · rw [M.old q hn, after_same B su hsi hn h1 hf ht]

include M in
theorem Moved.some_of_after (h : (e.dmem.get? q).isSome) : (d'.get? q).isSome := by
  by_cases hn : WasNew σ0 tb off gone m0 q
  · rw [M.new q hn]; exact h
  · rw [M.old q hn]
    cases hc : m0.dmem.get? q with
    | some _ => rfl
    | none => exact absurd (.inr (.inl (by rw [hc]; rfl))) hn

include B su M in
theorem Moved.some_of_start (h : (m0.dmem.get? q).isSome) (ho : ¬ σ0.own q) (hg : ¬ InRegions gone q) :
    (d'.get? q).isSome := by
  by_cases hn : WasNew σ0 tb off gone m0 q
  · rw [M.new q hn]
    exact su.kept.kept q (B.kept q ho hg h) fun hx ↦ not_loose h ho hg (B.own q hx)
  · rw [M.old q hn]; exact h

include B M in
theorem Moved.same_firm (h : Firm σ0 tb gone m0 q) : d'.get? q = m0.dmem.get? q := M.old q (h.not_new B)

include B in
/-- What was not data memory at the setup's call was the runtime's at the start, not data memory, or is gone. -/
theorem BeforeSetup.unm (h : (m.dmem.get? q).isNone) : σ0.own q ∨ Unm m0 q ∨ InRegions gone q := by
  refine Classical.byContradiction fun hx ↦ ?_
  simp only [not_or] at hx
  have := B.kept q hx.1 hx.2.2 (by
    cases hc : m0.dmem.get? q with
    | none => exact absurd (show Unm m0 q by unfold Unm; rw [hc]; rfl) hx.2.1
    | some _ => rfl)
  rw [Option.isNone_iff_eq_none.mp h] at this
  cases this

include B in
/-- The bytes of a block that the build got since the start. -/
theorem BeforeSetup.since {b : BitVec 64 × Nat} (h : SinceStart σ0 σ gone (lineBlock line) b) (hq : InRange b.1 b.2 q) :
    σ0.own q ∨ Unm m0 q ∨ InRegions gone q := by
  by_cases h0 : b ∈ σ0.live
  · exact .inr (.inr ⟨b, h.2.1 h0, hq⟩)
  · exact B.new b h.1 h0 q hq

include B su in
/-- What the moved state owns was the runtime's at the start, was not data memory then, or is in a block that is gone.
-/
theorem movedRt_own (h : (movedRt σ0 σ σ' gone (lineBlock line)).own q) : σ0.own q ∨ Unm m0 q ∨ InRegions gone q := by
  rcases h with h | ⟨b, hb, hq⟩
  · exact (su.kept.own q h).elim (B.own q) B.unm
  · exact B.since hb hq

include B su in
theorem not_own_moved (h : (m0.dmem.get? q).isSome) (ho : ¬ σ0.own q) (hg : ¬ InRegions gone q) :
    ¬ (movedRt σ0 σ σ' gone (lineBlock line)).own q := fun hx ↦ not_loose h ho hg (movedRt_own B su hx)

include B su in
/-- A live block of the moved state is one of the start's that is not gone, or its bytes were the runtime's at the
start, not data memory, or in a block that is gone. -/
theorem movedRt_live {b : BitVec 64 × Nat} (hb : b ∈ (movedRt σ0 σ σ' gone (lineBlock line)).live) :
    b ∈ σ0.live ∨ ∀ q, InRange b.1 b.2 q → σ0.own q ∨ Unm m0 q ∨ InRegions gone q := by
  obtain ⟨h1, h⟩ := mem_movedRt.mp hb
  by_cases h0 : b ∈ σ0.live
  · exact .inl h0
  refine .inr fun q hq ↦ ?_
  by_cases hl : b = lineBlock line
  · subst hl
    exact B.line_start hq
  · exact (su.kept.new b h1 (fun h2 ↦ h ⟨h2, fun h3 ↦ absurd h3 h0, hl⟩) q hq).elim (B.own q) B.unm

include B su in
/-- **What the setup made is in no block that the build got before it.** -/
theorem src_not_fresh (h : PoolSrc σ' p wp n off line e q) {b : BitVec 64 × Nat}
    (hb : SinceStart σ0 σ gone (lineBlock line) b) : ¬ InRange b.1 b.2 q := fun hq ↦ by
  have hla := B.cold.run.2.1
  rcases su.src q h with (hx | hx) | hx | ⟨hx, -⟩
  · rw [scratchCell_obj B.cold.loader.scratch] at hx
    exact ((B.cold.image _ (Obj.region (setupObj_in setup_sub_prove scratch_obj))).2 q hx).2 b hb.1 hq
  · exact ((B.cold.image _ (Obj.region (setupObj_in setup_sub_prove worker_obj))).2 q hx).2 b hb.1 hq
  · exact hb.2.2 (live_eq hla hb.1 (B.line_live hx) hq hx)
  · have h1 := (hla.2.2 b hb.1).1
    rcases hx with hx | hx
    · obtain ⟨i, hi, rfl⟩ := range_offset hq
      exact hla.1 b hb.1 i hi hx
    · have := BarFix.mapped h1 hq
      rw [Option.isNone_iff_eq_none.mp hx] at this
      cases this

/-! ## The pool -/

include su in
theorem Clear.not_src (c : Clear σ tb off line m q) : ¬ PoolSrc σ' p wp n off line e q := fun h ↦ by
  rcases su.src q h with (hx | hx) | hx | ⟨hx, -⟩
  · exact c.cell hx
  · exact c.word hx
  · exact c.line hx
  · rcases hx with hx | hx
    · exact c.own hx
    · have := c.mapped
      rw [Option.isNone_iff_eq_none.mp hx] at this
      cases this

include B su M hl hsi hst in
theorem Moved.src (h : PoolSrc σ' p wp n off line e q) : d'.get? q = e.dmem.get? q := by
  refine M.after B su hsi (fun hx ↦ (hst q (.inl hx)).clear B |>.not_src su h) (fun hx ↦ (hst q (.inr hx)).clear B
      |>.not_src su h) fun hx ↦ ?_
  have := BarFix.one hx
  subst this
  exact (B.cold.clear_inTask hl setup_sub_prove).not_src su h

include B su M hl hsi hi hS8 hS in
/-- An object of the image but `IN_TASK`. -/
theorem Moved.obj {o : Obj} (ho : o ∈ setupObjs) (hne : o ≠ .cell (inTaskDtpoffLabel, 1)) (hq : InRange (o.at tb).1
    (o.at tb).2 q) :
    d'.get? q = e.dmem.get? q := by
  have hx := image_off_frame hi hS8 hS ⟨_, Obj.region (setupObj_in setup_sub_prove ho), hq⟩
  exact M.after B su hsi hx.1 hx.2 fun h ↦
    obj_disjoint hl (setupObj_in setup_sub_prove ho) (setupObj_in setup_sub_prove inTask_obj) hne hq h

include su M in
theorem Moved.apart : LiveApart (movedRt σ0 σ σ' gone (lineBlock line)) d' := by
  refine ⟨fun b hb i hi ho ↦ ?_, su.run.2.1.2.1.filter _, fun b hb ↦ ?_⟩
  · obtain ⟨h1, h3⟩ := mem_movedRt.mp hb
    rcases ho with ho | ⟨c, hc, hq⟩
    · exact su.run.2.1.1 b h1 i hi ho
    · obtain rfl := live_eq su.run.2.1 h1 (su.kept.live c hc.1) (inRange_offset hi) hq
      exact h3 hc
  · obtain ⟨h1, h3⟩ := su.run.2.1.2.2 b (mem_movedRt.mp hb).1
    exact ⟨fun i hi ↦ M.some_of_after (h1 i hi), h3⟩

omit [Kraken.Labels] in
theorem lines_empty {i : Nat} (hi : i ≠ 0) (h : 0 < ((setUpScratches σ' off line).lines i).2) : False := by
  unfold setUpScratches at h
  simp only [hi, ite_false] at h
  exact absurd h (by decide)

include B su M hl hsi hst hi hS8 hS h2 in
/-- **The pool is ready at the moved start.** -/
theorem Moved.ready : PoolReady (movedRt σ0 σ σ' gone (lineBlock line)) n p wp (tb + addrOf workerIdDtpoffLabel)
    (setUpScratches σ' off line)
    d' := by
  have fresh : ∀ {q}, PoolSrc σ' p wp n off line e q → (movedRt σ0 σ σ' gone (lineBlock line)).own q → σ'.own q :=
      fun h ho ↦
    ho.elim id fun ⟨b, hb, hq⟩ ↦ absurd hq (src_not_fresh B su h hb)
  have tls : ∀ i < n, ∀ q, TlsByte (setUpScratches σ' off line) i q → PoolSrc σ' p wp n off line e q := fun i hi' q hq ↦
    hq.elim (fun h ↦ .inr (.inl ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi', List.mem_cons_self⟩, h⟩)) fun h ↦
        .inr (.inr (.inl ⟨i, hi', h⟩))
  refine PoolReady.of_agree_lines su.ready ⟨rfl, rfl⟩ (M.apart su) (fun i hi' q hq ↦ ?_) (fun q hq hs ↦ ?_)
      (fun i hi' h0 hb ↦ ?_) (fun b hb hp ↦ ?_)
    (fun q hq ho ↦ .inl (fresh (hq.elim .inl fun ⟨i, hi', h⟩ ↦ tls i hi' q h) ho)) (fun b hb ↦ .inl (mem_movedRt.mp hb).1)
    fun q ⟨i, _, hi', hx⟩ ↦ M.src B su hl hsi hst (tls i hi' q (.inr (.inl hx)))
  · exact M.some_of_after ((su.ready.1.2.2.2.1 i hi').2.2.2.2.2.1 q hq).1
  · rcases hq with (hq | hq | hq | hq | hq) | ⟨i, hi', hq⟩
    · exact M.src B su hl hsi hst (.inl hq)
    · exact M.obj B su hl hsi hi hS8 hS (o := .static (topologyLabel, 24)) (by decide +kernel) (by decide)
        (Nat.lt_of_lt_of_le hq (show topoBytes ≤ 24 by decide))
    · exact M.obj B su hl hsi hi hS8 hS (o := .static (poolLabel, 16)) (by decide +kernel) (by decide)
        (Nat.lt_of_lt_of_le hq (show poolStaticBytes ≤ 16 by decide))
    · exact M.obj B su hl hsi hi hS8 hS worker_obj (by decide +kernel) hq
    · exact M.obj B su hl hsi hi hS8 hS (o := .static (globalPanicCountLabel, 8)) (by decide +kernel) (by decide) hq
    · exact M.src B su hl hsi hst (tls i hi' q (.inl hq))
  · by_cases h : i = 0
    · subst h
      exact mem_movedRt.mpr ⟨hb, fun h ↦ h.2.2 rfl⟩
    · exact (lines_empty h h0).elim
  · refine mem_movedRt.mpr ⟨hb, fun h1 ↦ ?_⟩
    rcases hp with ⟨q, hq, hp⟩ | ⟨i, hi0, hi', rfl⟩
    · exact src_not_fresh B su (.inl hp) h1 hq
    · have hx : InRange (σ'.thr i) threadBytes (σ'.thr i) := inRange_self (by decide)
      exact src_not_fresh B su (.inr (.inr (.inr ⟨h2, .inl ⟨i, hi0, hi', .inl hx⟩⟩))) h1 hx

include B su M hl hsi hst h2 in
theorem Moved.array (hq : InRange wp (workerBytes * n) q) : d'.get? q = e.dmem.get? q :=
    M.src B su hl hsi hst (.inl ⟨h2, .inr (.inl hq)⟩)

include B su M hl hsi hst h2 in
theorem Moved.once {i : Nat} (hi' : i < n) {v : Nat} : ProverAsm.Runtime.WordAt d' (onceAddr wp i) 4 v ↔
    ProverAsm.Runtime.WordAt e.dmem (onceAddr wp i) 4 v := by
  have h : ∀ j < 4, d'.get? (onceAddr wp i + BitVec.ofNat 64 j) = e.dmem.get? (onceAddr wp i + BitVec.ofNat 64 j) :=
      fun j hj ↦ by
    refine M.array B su hl h2 hsi hst ?_
    unfold onceAddr
    rw [ProverAsm.Runtime.add_ofNat_add]
    refine inRange_offset ?_
    have h1 : workerBytes * i + workerBytes ≤ workerBytes * n := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ hi'
    have h3 : workerOnce + 4 ≤ workerBytes := by decide
    omega
  exact ⟨fun hw ↦ hw.of_agree fun j hj ↦ (h j hj).symm, fun hw ↦ hw.of_agree h⟩

include B su M hl hsi hst h2 in
/-- **What a dispatch and the threads use is the same** at the moved start and after the setup. -/
theorem Moved.shared : Shared (movedRt σ0 σ σ' gone (lineBlock line)) n p wp (tb + addrOf workerIdDtpoffLabel)
    (setUpScratches σ' off line) d'
    q ↔
    Shared σ' n p wp (tb + addrOf workerIdDtpoffLabel) (setUpScratches σ' off line) e.dmem q := by
  have ha : ∀ q, InRange wp (workerBytes * n) q → d'.get? q = e.dmem.get? q := fun q hq ↦ M.array B su hl h2 hsi hst hq
  have hp := ProverX64V3Clmul.Runtime.poolMem_congr (p := p) ha q
  have hw : WorkerMem (movedRt σ0 σ σ' gone (lineBlock line)) wp n σ'.tls d' q ↔ WorkerMem σ' wp n σ'.tls e.dmem q := by
    refine or_congr (exists_congr fun i ↦ and_congr_right fun hi' ↦ or_congr (and_congr_right fun _ ↦
        and_congr_right fun _ ↦ ?_) Iff.rfl) Iff.rfl
    rw [ProverX64V3Clmul.Runtime.threadOf_congr hi' ha, M.once B su hl h2 hsi hst hi']
  exact or_congr (or_congr hp Iff.rfl) hw

include B su M hl hsi hst h2 in
theorem Moved.places : PoolPlaces (movedRt σ0 σ σ' gone (lineBlock line)) n p wp (tb + addrOf workerIdDtpoffLabel)
    (setUpScratches σ' off
    line) d' := by
  have ha : ∀ q, InRange wp (workerBytes * n) q → d'.get? q = e.dmem.get? q := fun q hq ↦ M.array B su hl h2 hsi hst hq
  exact ⟨su.places.start, fun i hi' q hq ↦ ⟨fun hx ↦ (su.places.lines i hi' q hq).1
      ((ProverX64V3Clmul.Runtime.poolMem_congr ha q).mp hx),
    (su.places.lines i hi' q hq).2⟩, su.places.cells, su.places.words⟩

/-! ## The runtime -/

include B su M hl hsi hst in
/-- **The runtime with the least invariant at the moved start.** -/
theorem Moved.runtime (hr : RtPre rt S σ0 m0) (hgf : GotApart (Fragment.fragBase m0) (2888 + 8)) :
    RtPre (weakRt rt σ'.tls σ'.thr) S (movedRt σ0 σ σ' gone (lineBlock line)) { m0 with dmem := d' } := by
  have own_e : ∀ {q}, σ'.own q → d'.get? q = e.dmem.get? q := fun h ↦ M.new _ (wasNew_of (movedRt_own B su (.inl h)))
  obtain ⟨hstk, -, -, hoff, -, hgot⟩ := hr
  refine ⟨⟨hstk.1, hstk.2.1, fun i hi' ↦ ?_⟩, ⟨rfl, rfl, fun i h0 hne ↦ ?_⟩, M.apart su, fun q hq ↦
      ?_, ⟨fun l hl' ↦ ?_, fun b hb ↦ ?_, su.run.2.2.2.2⟩, hgot⟩
  · have := hst _ (.inl (inRange_offset hi' : scratchRet m0 S _))
    exact M.some_of_start B su this.mapped this.own this.gone
  · obtain ⟨a1, v, a2, a3, a4⟩ := rt.inv_rec σ' _ su.run.1 i h0 hne
    refine ⟨fun q hq ↦ .inl (a1 q hq), v, a2.of_agree fun j hj ↦ own_e (a1 _ (ProverAsm.Runtime.inRange_add hj)), a3,
        fun hv ↦ ?_⟩
    obtain ⟨b1, b2⟩ := a4 hv
    exact ⟨fun q hq ↦ .inl (b1 q hq), b2.of_agree fun j hj ↦ own_e (b1 _ (ProverAsm.Runtime.inRange_add hj))⟩
  · have := hst q (.inl hq)
    exact not_own_moved B su this.mapped this.own this.gone
  · obtain ⟨g1, g2, g3⟩ := su.run.2.2.1 l hl'
    refine ⟨g1.of_agree fun i hi' ↦ ?_, g2, fun i hi' ho ↦ ?_⟩
    · by_cases hn : WasNew σ0 tb off gone m0 (gotAddr l + BitVec.ofNat 64 i)
      · exact M.new _ hn
      · refine M.after B su hsi (hgot l hl' i hi') (fun hx ↦ hgf l hl' i hi' hx) fun hx ↦ ?_
        exact hl.got (Obj.region (setupObj_in setup_sub_prove inTask_obj)) l hl' i hi' hx
    · rcases ho with ho | ⟨b, hb, hq⟩
      · exact g3 i hi' ho
      · exact B.cold.run.2.2.2.1 b hb.1 l hl' i hi' hq
  · exact su.run.2.2.2.1 b (mem_movedRt.mp hb).1

end

end

end

#guard_axioms exists_moved
#guard_axioms Moved.ready
#guard_axioms Moved.places
#guard_axioms Moved.runtime

end ProverAsm.Contract.Prove.EntryImage
