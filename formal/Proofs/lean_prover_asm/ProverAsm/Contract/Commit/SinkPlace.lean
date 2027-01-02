module

public import ProverAsm.Runtime.X64.DrainCause
public import ProverAsm.Contract.Commit.SinkPool
public import ProverAsm.Runtime.Placed
import ProverAsm.Heavy

/-!
# Where the sink's bytes are during a dispatch

`TrampOk` asks where the job's bytes are in each state of the dispatch. Here they come from facts of the entry alone.

- `PoolSince`: what the moves since the entry did to the runtime's state (`Since`).
- `JobPlace`: the facts of the entry, on the machine's memory. `JobEntry`: the same on the memory of the call of
  `drain`, and `JobEntry.place` goes from the second to the first.
- `JobPlace.byte`, `JobPlace.fresh`, `JobPlace.init`: the premises `job`, `fix`, `fresh` and `init` of `TrampOk`. A
  block of the heap that was live at the entry and not in the job's heap there is covered: it lies in `Fresh`, and
  `JobPlace.old` puts such a block off what the pool's code uses.
- `SinkLeft`, `SinkEnd`: what the claims leave. `SinkLeft.runtime`: the runtime's part of `drain`'s post on the real
  memory. Each new block is in the job's heap, or it is a worker's line.
-/

namespace ProverAsm.Contract.Commit

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-- **What the moves since the entry did to the runtime's state**: each byte that is freed or in a worker's hands is one
that blocks come from. -/
structure PoolSince (D : Disp) (γ : Ghost) (M : DataMem) : Prop where
  since : Since D.T (entGhost D) γ γ.rt.live D.mem M
  gone : ∀ q, γ.gone q → LocalJob.S0 D q
  tok : ∀ w < D.T, ∀ q, InWords (γ.tok w) q → LocalJob.S0 D q

/-- **Where the sink's bytes are at the entry of the dispatch**, on the memory that the machine starts from:

- `off`: a byte of the job is shared data memory that no block comes from, and off the scratches' cells;
- `fix`: if it is not a read-only byte in `Ro`, it is none of the bytes that the pool's code reads;
- `held`: the job's heap is live;
- `old`: a live block's byte in `Fresh` is off what the pool's code uses;
- `src`: what blocks come from is in `Fresh`. -/
structure JobPlace [Host] {Loc : Type} (D : Disp) (P : SinkParts Loc) : Prop where
  off : ∀ q, JobByte P.J P.H D.mem q → ¬ D.Local q ∧ (D.mem.get? q).isSome ∧ ¬ LocalJob.S0 D q ∧ ¬ D.Barred q ∧
    ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q
  fix : ∀ q, JobByte P.J P.H D.mem q → (P.J q → ¬ P.Ro q) → ¬ D.Fixed q
  held : ∀ b ∈ P.H D.mem, b ∈ D.σ.live
  old : ∀ b ∈ D.σ.live, ∀ q, InRange b.1 b.2 q → P.j.Fresh q → ¬ D.Local q ∧ ¬ D.Barred q ∧ ¬ D.Fixed q
  src : ∀ q, LocalJob.S0 D q → P.j.Fresh q

/-- **`JobPlace` on the memory of the call of `drain`**, without the claims' stacks. -/
structure JobEntry [Host] {Loc : Type} (D : Disp) (P : SinkParts Loc) : Prop where
  reads : HeapReads P.J P.H
  off : ∀ q, JobByte P.J P.H D.m.dmem q → ¬ scratch D.m (D.S + drainFrame) q ∧ ¬ D.Id q ∧ ¬ D.Barred q ∧
    (D.m.dmem.get? q).isSome ∧ ¬ RtMem D.σ D.T D.lines D.m.dmem q ∧
    ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q
  fix : ∀ q, JobByte P.J P.H D.m.dmem q → (P.J q → ¬ P.Ro q) → ¬ D.Fixed q
  held : ∀ b ∈ P.H D.m.dmem, b ∈ D.σ.live
  old : ∀ b ∈ D.σ.live, ∀ q, InRange b.1 b.2 q → P.j.Fresh q →
    ¬ scratch D.m (D.S + drainFrame) q ∧ ¬ D.Id q ∧ ¬ D.Barred q ∧ ¬ D.Fixed q
  src : ∀ q, RtMem D.σ D.T D.lines D.m.dmem q → P.j.Fresh q

/-- **The bytes that a dispatch can change**, for claims that write shared memory only by the sink and in their worker's
`SCRATCH` cell. -/
def SinkFoot {Loc : Type} (D : Disp) (P : SinkParts Loc) (q : BitVec 64) : Prop :=
  D.Local q ∨ LocalJob.S0 D q ∨ P.J q ∨ P.j.Fresh q ∨ HeapAt P.H D.mem q ∨
    ∃ w < D.T, InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q

/-- **What the claims leave**, at the machine's end, for the tiling `cs` and the model's state `s`:

- `ran`: `s` is after an interleaving of the claims' steps; `model`: the machine has the model's bytes up to `Same`, on
  the job's bytes and on `Fresh`;
- `heap`: each block of the job's heap is held, and it was in the heap at the entry or lies in `Fresh`; `old`: the heap
  keeps its blocks; `known`: each other held block was held at the entry;
- `since`, `ghost`, `rest`: the runtime's state, each worker at rest;
- `ids`, `same`: the workers' numbers and all memory off `SinkFoot` are as at the entry. -/
structure SinkLeft [Kraken.Labels] {Loc : Type} (D : Disp) (P : SinkParts Loc)
    (steps : Claim → List (DataMem × Loc → DataMem × Loc)) (l0 : Claim → Loc) (Same : DataMem → DataMem → Prop)
    (γ : Ghost) (M : DataMem) (cs : List Claim) (s : DataMem × (Claim → Loc)) : Prop where
  tiles : Tiles D.T D.first D.job.tasks cs
  ran : RanTo D.T steps l0 D.mem cs s
  model : ∃ d, Same d s.1 ∧ ∀ q, JobByte P.J P.H M q ∨ P.j.Fresh q → M.get? q = d.get? q
  heap : ∀ x ∈ P.H M, HeldBlock D.T γ x ∧ (x ∈ P.H D.mem ∨ ∀ q, InRange x.1 x.2 q → P.j.Fresh q)
  old : ∀ x ∈ P.H D.mem, x ∈ P.H M
  known : ∀ x, HeldBlock D.T γ x → HeldBlock D.T (entGhost D) x ∨ x ∈ P.H M
  since : PoolSince D γ M
  ghost : GhostOk D.rt D.T γ M
  rest : ∀ w < D.T, AtRest D.tbs D.off γ M w
  ids : ∀ q, D.Id q → M.get? q = D.mem.get? q
  same : SameOutside D.mem M (SinkFoot D P)

/-- **What the claims leave**, for some tiling and some state of the model. -/
def SinkEnd [Host] {Loc : Type} (D : Disp) (P : SinkParts Loc)
    (steps : Claim → List (DataMem × Loc → DataMem × Loc)) (l0 : Claim → Loc) (Same : DataMem → DataMem → Prop)
    (γ : Ghost) (M : DataMem) : Prop :=
  ∃ cs s, SinkLeft D P steps l0 Same γ M cs s

end

public section

/-- What the claims leave does not name the dispatch's stops. -/
theorem SinkEnd.toStop [Host] {Loc : Type} {D : Disp} {P : SinkParts Loc} {steps : Claim → List (DataMem × Loc → DataMem × Loc)} {l0 : Claim → Loc} {Same : DataMem → DataMem → Prop}
    {γ : Ghost} {M : DataMem} (h : SinkEnd D P steps l0 Same γ M) (stop : MachineState → Prop) : SinkEnd { D with stop } P steps l0 Same γ M := by
  obtain ⟨cs, s, h⟩ := h
  have a : PoolSince { D with stop } γ M := by
    have p := h.since
    because_of p
  exact ⟨cs, s, by because_of h⟩

/-- The places of the job's bytes name no stop, and no cause of a refused request. -/
theorem JobPlace.because [Host] {Loc : Type} {D : Disp} {P : SinkParts Loc} (h : JobPlace D P) (short : Prop) (stop : MachineState → Prop) : @JobPlace (Host.because short) Loc { D with stop } P := by
  because_of h at short

end

public section

/-! ## The runtime's state since the entry -/

section
variable {D : Disp} {γ γ' : Ghost} {M M' : DataMem} {q : BitVec 64}

/-- `Since` with other blocks named as the new ones. -/
theorem since_blocks {T : Nat} {γ γ' : Ghost} {K K' : List (BitVec 64 × Nat)} {d d' : DataMem}
    (h : Since T γ γ' K d d') (hK : ∀ b ∈ γ'.rt.live, (b ∉ γ.rt.live ∨ ∃ w < T, b ∈ γ.tok w) →
      b ∈ K' ∨ ∃ w < T, b ∈ γ'.tok w) : Since T γ γ' K' d d' :=
  ⟨h.kept, h.live, h.own, h.born, h.held, hK, h.hole, h.tls⟩

theorem PoolSince.refl (D : Disp) : PoolSince D (entGhost D) D.mem :=
  ⟨since_blocks (Since.refl _ _ _) fun _ hb _ ↦ .inl hb, fun _ h ↦ h.elim, fun w hw _ h ↦ .inr (.inr ⟨w, hw, h⟩)⟩

theorem PoolSince.view (h : PoolSince D γ M) (he : ∀ q, (M'.get? q).isSome = (M.get? q).isSome) : PoolSince D γ M' :=
  ⟨h.since.view he, h.gone, h.tok⟩

/-- **One segment of worker `w`** that changes no worker's own blocks and frees no byte. -/
theorem PoolSince.step [Host] {rt : Runtime} {w : Nat} (h : PoolSince D γ M) (hG : GhostOk rt D.T γ M)
    (hG' : GhostOk rt D.T γ' M') (hw : w < D.T) (hs : GhostStep w γ γ' M M') (htok : γ'.tok = γ.tok)
    (hgone : ∀ q, γ'.gone q → γ.gone q) (hh : ∀ p, InHole p → (M.get? p).isNone → (M'.get? p).isNone) :
    PoolSince D γ' M' where
  since := h.since.step hw hG.2.1 hs
    (fun b hb ↦ (hs.2.2.1 b hb).elim id fun hb ↦ hG'.2.1 w hw b (by rw [htok]; exact hb)) (fun _ hb _ ↦ .inl hb) hh
  gone q hq := h.gone q (hgone q hq)
  tok v hv q hq := h.tok v hv q (by rw [← htok]; exact hq)

/-- A byte that was data memory and that no block comes from is as free as a claim needs it. -/
theorem PoolSince.plain (h : PoolSince D γ M) (h0 : ¬ LocalJob.S0 D q) (hm : (D.mem.get? q).isSome) :
    (M.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q ∧ ∀ w < D.T, ¬ InWords (γ.tok w) q :=
  ⟨h.since.kept q h0 hm, fun ho ↦ h0 (h.since.own q ho), fun hg ↦ h0 (h.gone q hg), fun w hw ht ↦ h0 (h.tok w hw q ht)⟩

/-- What is not data memory now can be a new block's. -/
theorem PoolSince.back (h : PoolSince D γ M) (hn : (M.get? q).isNone) : LocalJob.S0 D q := by
  by_cases h0 : LocalJob.S0 D q
  · exact h0
  cases e : (D.mem.get? q).isSome with
  | false => exact .inr (.inl (by rw [← Option.not_isSome, e]; rfl))
  | true =>
    have h1 : (M.get? q).isSome = true := h.since.kept q h0 e
    rw [← Option.not_isSome, h1] at hn
    cases hn

end

/-! ## The job's bytes -/

section
variable [Host] {Loc : Type} {D : Disp} {P : SinkParts Loc} {γ : Ghost} {M : DataMem} {q : BitVec 64}

/-- **Where a byte of the job is now**: the premises `job` and `fix` of `TrampOk`, and off the scratches' cells. -/
theorem JobPlace.byte (J : JobPlace D P) (E : LocalJob.EntryOk D) (hS : PoolSince D γ M) (hG : GhostOk D.rt D.T γ M)
    (hheap : ∀ x ∈ P.H M, x ∈ P.H D.mem ∨ ∀ q, InRange x.1 x.2 q → P.j.Fresh q)
    (hheld : ∀ x ∈ P.H M, HeldBlock D.T γ x) (hq : JobByte P.J P.H M q) :
    (¬ D.Local q ∧ Plain D M γ q) ∧ (∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q) ∧
      ((P.J q → ¬ P.Ro q) → ¬ D.Fixed q) := by
  by_cases h : JobByte P.J P.H D.mem q
  · obtain ⟨h1, h2, h3, h4, h5⟩ := J.off q h
    obtain ⟨a1, a2, a3, a4⟩ := hS.plain h3 h2
    exact ⟨⟨h1, a1, a2, a3, h4, a4⟩, h5, J.fix q h⟩
  -- a block that is not in the job's heap at the entry
  rcases hq with hj | ⟨x, hx, hin⟩
  · exact absurd (.inl hj) h
  have hf : P.j.Fresh q := (hheap x hx).elim (fun h' ↦ absurd (.inr ⟨x, h', hin⟩) h) fun h' ↦ h' q hin
  obtain ⟨hl, ht⟩ := hheld x hx
  obtain ⟨a1, a2, a3⟩ := SlotJob.live_plain hG hl hin
  have a4 : ∀ w < D.T, ¬ InWords (γ.tok w) q := fun w hw ⟨y, hy, hyq⟩ ↦ by
    have e := live_eq hG hl (hG.2.1 w hw y hy) hin hyq
    subst e
    exact ht w hw hy
  by_cases h0 : x ∈ D.σ.live
  · obtain ⟨b1, b2, b3⟩ := J.old x h0 q hin hf
    exact ⟨⟨b1, a1, a2, a3, b2, a4⟩, fun w hw hc ↦ (E.tls w hw).2.2.2.2.2.2 q (.inl hc) x h0 hin, fun _ ↦ b3⟩
  · have hs : LocalJob.S0 D q := hS.since.born x hl h0 q hin
    have hr : RtMem D.σ D.T D.lines D.mem q := src_iff.1 hs
    exact ⟨⟨fun h' ↦ E.loc_src h' hs, a1, a2, a3, fun h' ↦ (E.bar q h').2.2.1 hr, a4⟩,
      fun w hw hc ↦ E.cell_src hw hc hs, fun _ h' ↦ (E.fix q h').2.1 hr⟩

omit [Host] in
/-- **The premise `fresh` of `TrampOk`.** -/
theorem JobPlace.fresh [Host] (J : JobPlace D P) (hS : PoolSince D γ M) :
    RtFresh P.j γ.rt M ∧ ∀ w < D.T, ∀ q, InWords (γ.tok w) q → P.j.Fresh q := by
  refine ⟨fun q hq ↦ J.src q ?_, fun w hw q hq ↦ J.src q (hS.tok w hw q hq)⟩
  rcases hq with hq | hq | ⟨i, hi, -⟩
  · exact hS.since.own q hq
  · exact hS.back hq
  · exact absurd hi (Nat.not_lt_zero i)

/-- **The premise `init` of `TrampOk`**: the ghost state holds at the entry, and the job's heap is held. -/
theorem JobPlace.init (J : JobPlace D P) (E : LocalJob.EntryOk D) :
    GhostOk D.rt D.T (entGhost D) D.mem ∧ ∀ b ∈ P.H D.mem, HeldBlock D.T (entGhost D) b := by
  have first : ∀ {line : BitVec 64 × Nat}, 0 < line.2 →
      InRange (lineBlock line).1 (lineBlock line).2 (lineBlock line).1 :=
    fun h ↦ by simp [InRange, lineBlock, lineBytes]; omega
  refine ⟨⟨E.rt, fun w hw b hb ↦ ?_, fun w hw w' hw' hne b hb hb' ↦ ?_, fun _ h ↦ h.elim⟩,
    fun b hb ↦ ⟨J.held b hb, fun w hw h ↦ ?_⟩⟩
  · obtain ⟨rfl, h⟩ := mem_lineTok.1 hb
    exact (E.tls w hw).2.1 h
  · obtain ⟨rfl, h⟩ := mem_lineTok.1 hb
    obtain ⟨e, -⟩ := mem_lineTok.1 hb'
    exact (E.tls w hw).2.2.1 w' hw' hne _ (.inr (first h)) (.inr (e ▸ first h))
  · obtain ⟨rfl, h'⟩ := mem_lineTok.1 h
    exact (J.off _ (.inr ⟨_, hb, first h'⟩)).2.2.1 (.inr (.inr ⟨w, hw, _, h, first h'⟩))

/-- **From the call of `drain` to the machine's start**: the claims' stacks are at any legal place. -/
theorem JobEntry.place (J : JobEntry D P) (E : EntryAt D)
    (Pl : ProverAsm.Runtime.Placed D.S D.T D.stk D.σ D.m D.mem) : JobPlace D P := by
  have loc : ∀ q, ¬ scratch D.m (D.S + drainFrame) q → ¬ D.Id q → ¬ D.Barred q → (D.m.dmem.get? q).isSome →
      ¬ D.Local q ∧ D.mem.get? q = D.m.dmem.get? q := fun q h1 h2 h3 h4 ↦ by
    have hs := Pl.off h4 h1
    refine ⟨?_, Pl.eq hs⟩
    rintro ((h | h) | h | h)
    · exact hs h
    · exact h1 h
    · exact h2 h
    · exact E.not_ctr h3 h
  obtain ⟨eH, hiff⟩ := jobByte_same (M := D.m.dmem) (M' := D.mem) J.reads fun q hq ↦ by
    obtain ⟨h1, h2, h3, h4, -⟩ := J.off q hq
    exact (loc q h1 h2 h3 h4).2
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ J.fix q ((hiff q).1 hq), fun b hb ↦ J.held b (eH ▸ hb), fun b hb q hin hf ↦ ?_,
    fun q hq ↦ J.src q (Pl.rtMem (src_iff.1 hq))⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := J.off q ((hiff q).1 hq)
    exact ⟨(loc q h1 h2 h3 h4).1, Pl.mapped h4, fun h ↦ h5 (Pl.rtMem (src_iff.1 h)), h3, h6⟩
  · obtain ⟨h1, h2, h3, h4⟩ := J.old b hb q hin hf
    exact ⟨(loc q h1 h2 h3 (live_mapped E.rt hb hin)).1, h3, h4⟩

/-! ## The end -/

/-- **The runtime's part of `drain`'s post, on the real memory `d`** when the wait is over. A new block that no worker
has in its hands is in the job's heap (`SinkLeft.known`). -/
theorem SinkLeft.runtime {steps : Claim → List (DataMem × Loc → DataMem × Loc)} {l0 : Claim → Loc}
    {Same : DataMem → DataMem → Prop} {cs : List Claim} {s : DataMem × (Claim → Loc)}
    (L : SinkLeft D P steps l0 Same γ M cs s) {j : Nat} {d : DataMem} (E : EntryAt D)
    (Pl : ProverAsm.Runtime.Placed D.S D.T D.stk D.σ D.m D.mem) (hd : EndMem D.S D.T D.stk D.m j M d) :
    ∃ lines', (∀ w < D.T, γ.tok w = lineTok (lines' w)) ∧
      RtStep D.rt D.T D.tbs D.off D.σ D.lines γ.rt lines' D.m { D.m with dmem := d } ∧
      NewLiveIn D.σ γ.rt D.T D.lines lines' (P.H M) ∧ HoleKept D.m { D.m with dmem := d } ∧
      KeptOff (RtMem D.σ D.T D.lines D.m.dmem) D.m.dmem d := by
  have hnew : ∀ b ∈ γ.rt.live, (b ∉ D.σ.live ∨ ∃ w < D.T, b ∈ lineTok (D.lines w)) →
      b ∈ P.H M ∨ ∃ w < D.T, b ∈ γ.tok w := fun b hb hn ↦ by
    by_cases ht : ∃ w < D.T, b ∈ γ.tok w
    · exact .inr ht
    refine .inl ((L.known b ⟨hb, fun w hw h ↦ ht ⟨w, hw, h⟩⟩).resolve_left fun h ↦ ?_)
    exact hn.elim (fun hn ↦ hn h.1) fun ⟨w, hw, h'⟩ ↦ h.2 w hw h'
  obtain ⟨lines', h1, h2, h3, h4, h5⟩ :=
    end_runtime (m := D.ent) (E.ok Pl).tls (since_blocks (K' := P.H M) L.since.since hnew) L.ghost L.rest
  refine ⟨lines', h1, hd.rtStep E Pl h2, h3, fun q hq hn ↦ ?_, fun q hq hm ↦
    hd.mapped hm (h5 q (fun h ↦ hq (Pl.rtMem h)) (Pl.mapped hm))⟩
  have hn : (D.m.dmem.get? q).isNone := hn
  show (d.get? q).isNone
  by_cases hs : ∃ w < D.T, D.Stk w q
  · rw [← Option.not_isSome, hd.1 q hs, Option.not_isSome]
    exact hn
  · have hc : ¬ Counts (reg D.m .rdi) q := fun hc ↦
      (E.bar q (.inl (.inl (counts_pool hc)))).2.2.1 (.inr (.inl hn))
    rw [hd.eq hs hc]
    exact h4 q hq (by show (D.mem.get? q).isNone; rw [Pl.eq hs]; exact hn)

end

end

#guard_axioms PoolSince.step
#guard_axioms JobPlace.byte
#guard_axioms JobPlace.fresh
#guard_axioms JobPlace.init
#guard_axioms JobEntry.place
#guard_axioms SinkLeft.runtime

end ProverAsm.Contract.Commit
