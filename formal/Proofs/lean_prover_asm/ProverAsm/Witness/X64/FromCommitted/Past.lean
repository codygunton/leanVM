module

public import ProverAsm.Witness.X64.FromCommitted.Entry
public import ProverAsm.Witness.X64.FromCommitted.Quiet
import ProverAsm.Heavy

/-!
# `from_committed`: a program point against the entry

`Past c σ1 l s X` is what the call `c` has at a point with the runtime at `σ1`, the workers' lines `l` and the state `s`: the runtime and
the pool as after a call that dispatches (`DispatchRt`), and memory changed only in what such code may write and in `X`. `Past.refl`: at the
entry; `Past.quiet`: after code without a dispatch; `Past.dispatch`: after a dispatch.
-/

namespace ProverAsm.Witness.X64.FromCommitted

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime (isNone_of_keptOff)

@[expose] public section

variable [Kraken.Labels]

/-- **A program point against the entry.** -/
structure Past (c : Fn) (σ1 : RtState) (l : Nat → BitVec 64 × Nat) (s : MachineData) (X : BitVec 64 → Prop) : Prop where
  rt : DispatchRt c.rt c.σ σ1 c.pool c.wp c.cell c.T c.sc [] l c.m s
  kept : KeptOff (RtMem c.σ c.T c.sc.lines c.m.dmem) c.m.dmem s.dmem
  hole : HoleKept c.m s
  same : SameOutside c.m.dmem s.dmem (fun q ↦ DispatchMem c.S c.σ c.pool c.wp c.T c.sc c.m q ∨ X q)

/-- **What a dispatch may write besides its stack**, the function entered: the runtime's memory, what was unmapped, the pool's memory,
what its threads write, the workers' scratches. -/
def Fn.Disp (c : Fn) (q : BitVec 64) : Prop :=
  c.σ.own q ∨ (c.m.dmem.get? q).isNone ∨ (PoolMem c.pool c.wp c.T c.m.dmem q ∨ 2 ≤ c.T ∧ LateMem c.σ c.T c.sc.tbs q) ∨
    ScratchFree c.σ c.T c.sc.tbs c.sc.off c.sc.lines c.m.dmem q

end

public section

variable [Kraken.Labels] {c : Fn} {σ1 σ2 : RtState} {l l2 : Nat → BitVec 64 × Nat} {s e : MachineData} {X Y : BitVec 64 → Prop}
  {freed : List (BitVec 64 × Nat)}

theorem QuietStep.refl {rt : Runtime} {T : Nat} {p wp cell : BitVec 64} {sc : Scratches} {σ : RtState} {d : DataMem} (h : RtAt rt σ d) :
    QuietStep rt T p wp cell sc [] σ σ d d :=
  ⟨h, ⟨rfl, rfl⟩, fun _ h _ ↦ h, fun _ h hn ↦ absurd h hn, fun _ h ↦ .inl h, fun _ _ h ↦ h, fun _ _ ↦ rfl, fun _ h ↦ (nomatch h),
    fun _ h ↦ (nomatch h), fun _ _ h ↦ (nomatch h), fun _ _ _ h ↦ (nomatch h)⟩

/-- **At the entry.** -/
theorem Past.refl (hrt : RtAt c.rt c.σ c.m.dmem) (hP : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m.dmem) :
    Past c c.σ c.sc.lines c.m X :=
  ⟨(QuietStep.refl hrt).dispatchRt hP, fun _ _ h ↦ h, fun _ _ h ↦ h, fun _ _ ↦ rfl⟩

theorem Past.mono (P : Past c σ1 l s X) (h : ∀ q, X q → Y q) : Past c σ1 l s Y :=
  ⟨P.rt, P.kept, P.hole, fun q hq ↦ P.same q fun hx ↦ hq (hx.imp_right (h q))⟩

/-- **What the runtime could change at the point**, it could at the entry. -/
theorem Past.rtMem (P : Past c σ1 l s X) {q : BitVec 64} (h : RtMem σ1 c.T l s.dmem q) : RtMem c.σ c.T c.sc.lines c.m.dmem q :=
  (rtMem_trans P.rt (fun p hp ↦ P.kept p fun hx ↦ hp (.inl hx)) h).elim id fun ⟨_, hb, _⟩ ↦ (nomatch hb)

theorem Past.own (P : Past c σ1 l s X) {q : BitVec 64} (h : σ1.own q) : RtMem c.σ c.T c.sc.lines c.m.dmem q := P.rtMem (.inl h)

theorem Past.unm (P : Past c σ1 l s X) {q : BitVec 64} (h : (s.dmem.get? q).isNone) : RtMem c.σ c.T c.sc.lines c.m.dmem q :=
  P.rtMem (.inr (.inl h))

theorem Past.line (P : Past c σ1 l s X) {i : Nat} (hi : i < c.T) {q : BitVec 64} (h : InRange (lineBlock (l i)).1 (lineBlock (l i)).2 q) :
    RtMem c.σ c.T c.sc.lines c.m.dmem q := P.rtMem (.inr (.inr ⟨i, hi, h⟩))

/-- A block that is live at the point and was not at the entry. -/
theorem Past.new (P : Past c σ1 l s X) {b : BitVec 64 × Nat} (hb : b ∈ σ1.live) (hn : b ∉ c.σ.live ∨ b ∈ c.sc.blocks c.T) {q : BitVec 64}
    (h : InRange b.1 b.2 q) : RtMem c.σ c.T c.sc.lines c.m.dmem q := by
  rcases hn with hn | hn
  · exact (P.rt.2.2.2.2.2.1 b hb hn q h).elim id fun ⟨_, hb, _⟩ ↦ (nomatch hb)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
    exact .inr (.inr ⟨i, List.mem_range.mp hi, h⟩)

omit [Kraken.Labels] in
theorem lineBlock_scratch {x : BitVec 64} {ln : BitVec 64 × Nat} {q : BitVec 64} (h : InRange (lineBlock ln).1 (lineBlock ln).2 q) :
    InScratch x ln q := .inr h

/-- What the runtime could change is what a dispatch may write. -/
theorem rtMem_disp {q : BitVec 64} (h : RtMem c.σ c.T c.sc.lines c.m.dmem q) : c.Disp q :=
  h.elim .inl fun h ↦ h.elim (fun h ↦ .inr (.inl h)) fun ⟨i, hi, h⟩ ↦ .inr (.inr (.inr (.inl ⟨i, hi, lineBlock_scratch h⟩)))

/-- A mapped byte that is none of the runtime's, that the pool does not use and that is in no scratch is none of them. -/
theorem Fn.not_disp {q : BitVec 64} (h1 : ¬ c.σ.own q) (h2 : (c.m.dmem.get? q).isSome)
    (h3 : ¬ (DispatchReads c.pool c.wp c.T c.cell c.m.dmem q ∨ WorkerMem c.σ c.wp c.T c.sc.tbs c.m.dmem q))
    (h4 : ¬ InRegions (c.sc.regions c.T) q) : ¬ c.Disp q := by
  rintro (hx | hx | (hx | ⟨hT, hx | ⟨i, h0, hi, hx⟩⟩) | ⟨i, hi, hx | hx⟩ | hx | hx)
  · exact h1 hx
  · exact some_none h2 hx
  · exact h3 (.inl (.inl hx))
  · exact h3 (.inr (.inr ⟨hT, hx⟩))
  · exact h3 (.inr (.inl ⟨i, hi, .inr hx⟩))
  · exact h4 ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hx⟩
  · exact h4 ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hx⟩
  · exact h1 hx
  · exact some_none h2 hx

/-- **A byte of the function's stack** is none of them. -/
theorem Fn.Pre.stk_disp (h : c.Pre) {q : BitVec 64} (hq : scratchRet c.m c.S q) : ¬ c.Disp q := by
  have hrt := h.2.2.1
  have hSO : ∀ p, InRegions (c.sc.regions c.T) p → ¬ scratchRet c.m c.S p := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hSO, -⟩ := h
    exact hSO
  obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange hq
  exact Fn.not_disp (hrt.2.2.2.1 _ hq) (hrt.1.2.2 j hj) (fun hx ↦ (h.reads hx).1 hq) fun hx ↦ hSO _ hx hq

/-- **A mapped byte of an argument's region** is none of them. -/
theorem Fn.Pre.rs_disp (h : c.Pre) {r : BitVec 64 × Nat} (hr : r ∈ c.rs) {q : BitVec 64} (hq : InRange r.1 r.2 q)
    (hm : (c.m.dmem.get? q).isSome) : ¬ c.Disp q := by
  obtain ⟨-, h2, -, h4, h5⟩ := h.reg hr hq
  exact Fn.not_disp h2 hm h5 h4

/-- **What a dispatch from the point may write**: its stack, and what the function's dispatches may. -/
theorem Past.disp (P : Past c σ1 l s X) {S1 : Nat} {q : BitVec 64}
    (h : DispatchMem S1 σ1 c.pool c.wp c.T { c.sc with lines := l } s q) : scratch s S1 q ∨ c.Disp q := by
  have thr := P.rt.2.2.2.2.2.2.2
  rcases h with h | h | h | (h | ⟨hT, h⟩) | h
  · exact .inl h
  · exact .inr (rtMem_disp (P.own h))
  · exact .inr (rtMem_disp (P.unm h))
  · rcases P.rt.2.2.2.1 q h with h' | ⟨i, h0, hi, hx⟩
    · exact .inr (.inr (.inr (.inl (.inl h'))))
    · exact .inr (.inr (.inr (.inl (.inr ⟨h.1, .inl (.inl ⟨i, h0, hi, .inl hx⟩)⟩))))
  · refine .inr (.inr (.inr (.inl (.inr ⟨hT, h.imp_left fun h ↦ h.imp_left fun ⟨i, h0, hi, hx⟩ ↦ ⟨i, h0, hi, hx.imp_left fun hx ↦ ?_⟩⟩))))
    rw [← thr.2]; exact hx
  · rcases h with ⟨i, hi, h | h⟩ | h | h
    · exact .inr (.inr (.inr (.inr (.inl ⟨i, hi, .inl h⟩))))
    · exact .inr (rtMem_disp (P.line hi h))
    · exact .inr (rtMem_disp (P.own h))
    · exact .inr (rtMem_disp (P.unm h))

/-- **After a dispatch.** -/
theorem Past.dispatch (P : Past c σ1 l s X) (hrt : RtAt c.rt c.σ c.m.dmem)
    (hP : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m.dmem)
    (h : DispatchRt c.rt σ1 σ2 c.pool c.wp c.cell c.T { c.sc with lines := l } [] l2 s e)
    (hk : KeptOff (RtMem σ1 c.T l s.dmem) s.dmem e.dmem) (hh : HoleKept s e) {S1 : Nat}
    (hst : ∀ q, scratch s S1 q → scratch c.m c.S q)
    (hs : SameOutside s.dmem e.dmem (fun q ↦ DispatchMem S1 σ1 c.pool c.wp c.T { c.sc with lines := l } s q ∨ X q)) :
    Past c σ2 l2 e X := by
  refine ⟨P.rt.trans h (fun p hp ↦ P.kept p fun hx ↦ hp (.inl hx)) hrt hP fun _ h ↦ (nomatch h), fun q hq hm ↦ ?_,
    fun q hq hn ↦ hh q hq (P.hole q hq hn), fun q hq ↦ ?_⟩
  · exact hk q (fun hx ↦ hq (P.rtMem hx)) (P.kept q hq hm)
  · exact (hs q fun hx ↦ hq (hx.imp_left fun hx ↦ (P.disp hx).imp_left (hst q))).trans (P.same q hq)

/-- **After code without a dispatch**, which may free blocks that are new since the entry. -/
theorem Past.quiet (P : Past c σ1 l s X)
    (h : QuietStep c.rt c.T c.pool c.wp c.cell { c.sc with lines := l } freed σ1 σ2 s.dmem e.dmem)
    (hf : ∀ b ∈ freed, b ∉ c.σ.live ∨ b ∈ c.sc.blocks c.T) (hh : HoleKept s e)
    (hs : SameOutside s.dmem e.dmem (fun q ↦ scratch c.m c.S q ∨ σ1.own q ∨ (s.dmem.get? q).isNone ∨ InRegions freed q ∨ X q)) :
    Past c σ2 l e X := by
  have hd := h.dispatchRt P.rt.2.2.1
  have fr : ∀ q, InRegions freed q → RtMem c.σ c.T c.sc.lines c.m.dmem q := fun q ⟨b, hb, hq⟩ ↦ P.new (h.freedLive b hb) (hf b hb) hq
  have hl : ∀ b ∈ c.σ.live, b ∉ c.sc.blocks c.T → b ∈ σ2.live := fun b hb hn ↦
    h.live b (P.rt.2.1 b hb hn List.not_mem_nil) fun hx ↦ (hf b hx).elim (fun h ↦ h hb) hn
  obtain ⟨t1, -, t3, t4, t5, t6, t7, t8⟩ := P.rt.trans_live hd (fun p hp ↦ P.kept p fun hx ↦ hp (.inl hx)) fun b hb hn _ ↦ hl b hb hn
  rw [List.nil_append] at t5 t6 t7
  refine ⟨⟨t1, fun b hb hn _ ↦ hl b hb hn, t3, t4, fun i hi q hq ↦ .inl ((t5 i hi q hq).elim id (fr q)),
    fun b hb hn q hq ↦ .inl ((t6 b hb hn q hq).elim id (fr q)), fun q hq ↦ ?_, t8⟩, fun q hq hm ↦ ?_,
    fun q hq hn ↦ hh q hq (P.hole q hq hn), fun q hq ↦ ?_⟩
  · have : RtMem c.σ c.T c.sc.lines c.m.dmem q := by
      rcases t7 q hq with hx | hx | ⟨b, hb, hx⟩
      · exact .inl hx
      · exact .inr (.inl hx)
      · rcases List.mem_append.mp hb with hb | hb
        · exact fr q ⟨b, hb, hx⟩
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
          exact .inr (.inr ⟨i, List.mem_range.mp hi, hx⟩)
    exact this.imp_right fun h ↦ h.imp_right fun ⟨i, hi, hx⟩ ↦ ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, hx⟩
  · exact h.kept q (fun hx ↦ hq (hx.elim P.own (fr q))) (P.kept q hq hm)
  · refine (hs q fun hx ↦ hq ?_).trans (P.same q hq)
    rcases hx with hx | hx | hx | hx | hx
    · exact .inl (.inl hx)
    · exact .inl (.inr (rtMem_disp (P.own hx)))
    · exact .inl (.inr (rtMem_disp (P.unm hx)))
    · exact .inl (.inr (rtMem_disp (fr q hx)))
    · exact .inr hx

end

end ProverAsm.Witness.X64.FromCommitted
