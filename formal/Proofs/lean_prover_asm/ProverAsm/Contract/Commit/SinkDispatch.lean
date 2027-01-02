module

public import ProverAsm.Contract.Commit.SinkDrain
public import ProverAsm.Contract.Commit.TransformOnce
public import ProverAsm.Runtime.ClaimIn
import ProverAsm.Heavy

/-!
# A dispatch of the sink's claims, from the pool's contract to the caller's memory

`TrampOk` and the sink's contract give a job that is safe on the machine. The pool's contract (`DrainSpecMachine`) takes
the site from the opening of the dispatch to the end of its wait. There a worker's thread can still start or go to sleep
(`Late`), so the memory is not the one at the machine's end.

- `sink_safe`: the job is safe, from the sink's contract (`SinkStepsRealizedOnce`), the model (`ReadySteps`) and the
  caller's `TrampOk`.
- `SinkPost`: what the dispatch leaves, for some legal place of the claims' stacks. `sink_dispatch`: the site's run.
- `rtStep_late`, `late_same`: the runtime's step and the bytes that a late start keeps, as `LocalMid.late` has them for
  a job of the machine without a sink.
- `SinkLeft.late_real`, `sink_end`: the caller's memory is the sink's effects on any memory `e` that the call's memory
is up to bytes `G`, but for `G` and `DispFree`, and not on the job's bytes.
-/

namespace ProverAsm.Contract.Commit

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-- The sink's part with the fields that the site knows. The end of a dispatch (`SinkLeft`) reads no other field. -/
def siteParts (Loc : Type) (S : Nat) (sink : Sink) (j : SinkJob) (J Ro : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (first k : Nat) (blk : Nat → List K) : SinkParts Loc where
  S := S
  sink := sink
  j := j
  J := J
  Ro := Ro
  H := H
  first := first
  k := k
  blk := blk
  L _ := []
  W _ := False
  bsteps _ _ := []
  Op _ := False
  Rep _ _ _ := False
  Bl _ _ _ := False
  Rd _ _ _ _ _ _ := False
  Wr _ _ _ _ _ _ := False
  Priv _ _ _ _ _ _ := False
  segs _ _ := []
  At _ _ _ _ _ _ _ _ := False

/-- **What a dispatch leaves in the memory `d'` at the end of the site's wait**, the runtime at `γ.rt`: for some place
of the claims' stacks, the machine's end (`SinkEnd`), the real memory there (`EndMem`), and what the pool's threads did
since (`Late`). -/
def SinkPost [Host] {Loc : Type} (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job)
    (cell : BitVec 64) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) (slot priv : BitVec 64 → Prop)
    (stop : MachineState → Prop) (wp : BitVec 64) (P : SinkParts Loc)
    (steps : Claim → List (DataMem × Loc → DataMem × Loc)) (l0 : Claim → Loc) (γ : Ghost) (d' : DataMem) : Prop :=
  ∃ stk mem, ProverAsm.Runtime.Placed S T stk σ m mem ∧ ∃ γ0 M j d,
    SinkEnd (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) P steps l0 P.j.Same γ0 M ∧
      EndMem S T stk m j M d ∧ Late rt T wp tbs γ0.rt d γ.rt d'

/-- **The bytes that a dispatch leaves unstated** in the terms of the call of `drain`: its stack, the counter and the
pool's counts, what the pool's threads can write, what the runtime can change, and the scratches' cells. -/
def DispFree [Host] (D : Disp) (q : BitVec 64) : Prop :=
  scratch D.m (D.S + drainFrame) q ∨ InRange (reg D.m .rdi + BitVec.ofNat 64 poolCounter) 8 q ∨
    Counts (reg D.m .rdi) q ∨ LateFree D.σ D.wp D.T D.tbs q ∨ RtMem D.σ D.T D.lines D.m.dmem q ∨
      ∃ w < D.T, InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q

end

public section

/-! ## The site's run -/

section
variable {Loc : Type} {steps : Claim → List (DataMem × Loc → DataMem × Loc)} {l0 : Claim → Loc}

/-- **The job is safe on the machine**, for each placement `D` of the claims' stacks: from the sink's code, the model's
steps, the blocks ready at the start, and the caller's own code (`tramp`). -/
theorem sink_safe [Host] {StpS : MachineState → Prop} {D : Disp} {Bad Ro : BitVec 64 → Prop} {sink : Sink} {j : SinkJob} {J : BitVec 64 → Prop}
    {H : DataMem → List (BitVec 64 × Nat)} {Ss first k : Nat} {blk : Nat → List K}
    {L : DataMem → List (BitVec 64 × Nat)} {W : BitVec 64 → Prop} {Pre : DataMem → Prop}
    (hreal : SinkStepsRealizedAt StpS Bad Ro Host.exe D.rt Ss sink j J H D.T D.job.tasks first k blk L W steps l0 Pre
      j.Same)
    (hstp : ∀ st, StpS st → D.stop st)
    (hready : ReadySteps Pre j.Inv l0 (fun c d ↦ ∀ i, c.start ≤ i → i < c.stop → BlockReady j first k blk i d) steps
      D.job.tasks)
    (hpre : Pre D.mem) (hblk : ∀ i < D.job.tasks, BlockReady j first k blk i D.mem)
    (hrest : ∀ w < D.T, AtRest D.tbs D.off (entGhost D) D.mem w)
    (tramp : ∀ (bsteps : Claim → Nat → List (DataMem × Loc → DataMem × Loc)) (Op : Loc → Prop)
      (Rep : DataMem → Ghost → DataMem × (Claim → Loc) → Prop) (Bl : Claim → Nat → Loc → Prop)
      (Rd Wr : Claim → Nat → MachineData → Nat → DataMem × (Claim → Loc) → BitVec 64 → Prop)
      (Priv : Claim → Nat → Nat → Option OnceRun → MachineState → BitVec 64 → Prop)
      (segs : Claim → Nat → List (List (DataMem × Loc → DataMem × Loc)))
      (At : Claim → Nat → MachineData → Nat → Ghost → Option OnceRun → MachineState → DataMem × (Claim → Loc) → Prop),
      (∀ c i, 0 < (segs c i).length) →
      SinkCodeStepsOnceTo StpS Bad (HeldBlock D.T (entGhost D)) (H D.mem) Host.exe D.rt Ss sink j J H D.T D.job.tasks first k
        blk L W steps bsteps l0 Op Pre j.Same Rep Bl Rd Wr Priv segs At →
      ∀ Q, ∃ X : SinkTramp Loc,
        let P : SinkParts Loc :=
          ⟨Ss, sink, j, J, Ro, H, first, k, blk, L, W, bsteps, Op, Rep, Bl, Rd, Wr, Priv, segs, At⟩
        TrampOk D P X Q Bad steps l0 j.Same (SinkEnd D P steps l0 j.Same)) :
    ∃ (X : Type) (Inv : X → Conf → Prop) (fp : X → Conf → Nat → Foot),
      Safe D (SinkEnd D (siteParts Loc Ss sink j J Ro H first k blk) steps l0 j.Same) Inv fp := by
  obtain ⟨bsteps, Op, Rep, Bl, Rd, Wr, Priv, segs, At, hlen, hu, hc⟩ := hreal (HeldBlock D.T (entGhost D)) (H D.mem)
  obtain ⟨Q, q0, qi, qs, qr⟩ := id hready
  obtain ⟨X, t⟩ := tramp bsteps Op Rep Bl Rd Wr Priv segs At hlen hc Q
  have C := codeSteps_of_sink
    (P := ⟨Ss, sink, j, J, Ro, H, first, k, blk, L, W, bsteps, Op, Rep, Bl, Rd, Wr, Priv, segs, At⟩) hc t hstp hu hpre
    (q0 _ hpre) qi qs fun c c' a b ap f hf s hs hl ↦
    qr c c' a b ap f hf s hs hl
  obtain ⟨_, _, _, h⟩ := C.safe hready hpre (fun c hcl _ i _ hi ↦ hblk i (Nat.lt_of_lt_of_le hi hcl.2.1)) hrest
  exact ⟨_, _, _, h.post_mono fun _ _ ⟨cs, s, E⟩ ↦
    ⟨cs, s, ⟨E.tiles, E.ran, E.model, E.heap, E.old, E.known, E.since, E.ghost, E.rest, E.ids, E.same⟩⟩⟩

variable [Host] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {job : Job} {cell : BitVec 64} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {wp : BitVec 64} {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop}
  {out : Int64} {J₀ I stop : MachineState → Prop} {P : SinkParts Loc}

/-- **The dispatch of the sink's claims, from the pool's one contract**: from the opening of the dispatch a claim stops,
or the site is at `out`, its wait over, with `SinkPost`. -/
theorem sink_dispatch (hd : DrainSpecMachine rt S cell off)
    (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop)
    {stops : Prop → MachineState → Prop} (hC : CauseStops stops stop)
    (hsafe : ∀ short stk mem, ProverAsm.Runtime.Placed S T stk σ m mem →
      ∃ (X : Type) (Inv : X → Conf → Prop) (fp : X → Conf → Nat → Foot),
        @Safe (Host.because short) (dispOf rt S T tbs off job cell σ lines 0 m slot priv (fun st ↦ stops short st ∨ stop st) stk mem)
          (SinkEnd (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) P steps l0 P.j.Same) X Inv fp) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      ∃ γ, SinkPost rt S T tbs off job cell σ lines m slot priv stop wp P steps l0 γ st.data.dmem) o := by
  obtain ⟨μ, hopen⟩ := hA.opened
  refine (hd T job 0 σ tbs lines (SinkPost rt S T tbs off job cell σ lines m slot priv stop wp P steps l0) slot out
    priv J₀ I (fun short st ↦ stops short st ∨ stop st) μ wp o m hA.pre hA.cellEq hA.rtAt hA.tls hA.cells hA.loc hA.there hA.room hA.entry0 hA.exited0 hopen
    hA.quiet (hC.ok hA.stops) fun short stk mem Pl ↦ ⟨hA.slots stk mem, ?_⟩).1.mono fun st h ↦ h.imp hC.drain ?_
  · obtain ⟨X, Inv, fp, h⟩ := hsafe short stk mem Pl
    exact ⟨X, Inv, fp, h.post_mono fun γ M hE j _ d hd σ' d' hl ↦ ⟨stk, mem, Pl, γ, M, j, d, hE, hd, hl⟩⟩
  · rintro ⟨h1, h2, ⟨j, -, h3⟩, h4⟩
    exact ⟨h1, h2, ⟨j, h3⟩, h4⟩

end

/-! ## A late start of a worker -/

section
variable [Host] {D : Disp} {σ1 σ' : RtState} {lines' : Nat → BitVec 64 × Nat} {d d' : DataMem}

/-- **A late start keeps the runtime's step** and what stays mapped. -/
theorem rtStep_late (E : EntryAt D)
    (h : RtStep D.rt D.T D.tbs D.off D.σ D.lines σ1 lines' D.m { D.m with dmem := d })
    (hk : KeptOff (RtMem D.σ D.T D.lines D.m.dmem) D.m.dmem d) (hl : Late D.rt D.T D.wp D.tbs σ1 d σ' d') :
    RtStep D.rt D.T D.tbs D.off D.σ D.lines σ' lines' D.m { D.m with dmem := d' } ∧
      KeptOff (RtMem D.σ D.T D.lines D.m.dmem) D.m.dmem d' := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := h
  have own : ∀ q, σ1.own q → RtMem D.σ D.T D.lines D.m.dmem q := r5
  have un : ∀ q, (d.get? q).isNone → RtMem D.σ D.T D.lines D.m.dmem q := fun q hq ↦ by
    by_cases hr : RtMem D.σ D.T D.lines D.m.dmem q
    · exact hr
    · refine absurd (hk q hr ?_) (not_isSome hq)
      cases e : (D.m.dmem.get? q).isSome with
      | true => rfl
      | false => exact absurd (.inr (.inl (by rw [← Option.not_isSome, e]; rfl))) hr
  have cell : ∀ w < D.T, ∀ q, InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q → d'.get? q = d.get? q :=
    fun w hw q hq ↦ hl.same q fun h ↦ h.elim (fun h ↦ (E.late ((lateFree_congr r7).1 h)).2.2 w hw hq) fun h ↦
      h.elim ((r2 w hw).2.2.2.1 q hq).1 fun h ↦
        not_isSome h (LocalJob.mapped_at (r2 w hw).1.2.2.2.2.2.2.2.2.1 hq)
  refine ⟨⟨hl.rt, fun w hw ↦ ?_, r3, fun b hb hn ↦ hl.live ▸ r4 b hb hn, fun q hq ↦ (hl.own q hq).elim (own q) (un q),
    fun b hb hn ↦ r6 b (hl.live ▸ hb) hn, ⟨hl.threads.1.trans r7.1, hl.threads.2.trans r7.2⟩⟩,
    fun q hq hm ↦ hl.kept q (fun h' ↦ hq (own q h')) (hk q hq hm)⟩
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := r2 w hw
  refine ⟨LocalJob.scratchAt_congr k1 (cell w hw) fun i hi ↦ hl.kept _ ?_ (k1.2.2.2.2.2.2.2.1 i hi),
    fun hp ↦ hl.live ▸ k2 hp, k3, fun p hp ↦ ⟨fun ho ↦ ?_, (k4 p hp).2⟩, (congrFun hl.threads.1 w).trans k5,
    fun p hp ↦ ⟨hl.kept p (k6 p hp).2.1 (k6 p hp).1, fun ho ↦ ?_, (k6 p hp).2.2⟩,
    fun p hp b hb ↦ k7 p hp b (hl.live ▸ hb)⟩
  · exact r1.2.1.1 _ (k2 (by unfold lineBytes at hi; omega)) i hi
  · exact (hl.own p ho).elim (k4 p hp).1 fun h' ↦ not_isSome h' (LocalJob.mapped_at k1.2.2.2.2.2.2.2.2.1 hp)
  · exact (hl.own p ho).elim (k6 p hp).2.1 fun h' ↦ not_isSome h' (k6 p hp).1

/-- **A late start keeps the claims' shared bytes**: data memory that is not the runtime's, off what each worker has for
itself and off the pool's memory. -/
theorem late_same (E : EntryAt D) (ht : SameThreads D.σ σ1) (hl : Late D.rt D.T D.wp D.tbs σ1 d σ' d') {q : BitVec 64}
    (a1 : ¬ D.Local q) (a2 : ¬ D.Barred q) (a3 : (d.get? q).isSome) (a4 : ¬ σ1.own q) : d'.get? q = d.get? q := by
  refine hl.same q fun h ↦ h.elim (fun h ↦ ?_) fun h ↦ h.elim a4 fun h ↦ not_isSome h a3
  rcases (lateFree_congr ht).1 h with (h' | ⟨i, -, hi, h'⟩) | ⟨i, h0, hi, h'⟩
  · exact a2 (.inl (.inr (.inr (.inr (.inr ⟨E.there.two, h'⟩)))))
  · exact a1 (.inr (.inl (.inr ⟨E.idsOk, i, hi, by rw [E.idAt]; exact h'⟩)))
  · refine a2 (.inl (.inr (.inl ⟨E.there.two, .inr (.inl ?_)⟩)))
    have := (E.rt.2.1.2.2 _ E.there.live.2.1).2.1
    unfold NoWrap workerBytes at this
    unfold InRange workerBytes at *
    bv_omega

end

/-! ## The caller's memory -/

/-- **A byte off the job**, its `Fresh` and the scratches' cells is after the sink's effects on `e` as in `e`. -/
theorem sinkRel_same {j : SinkJob} {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {T off : Nat}
    {tbs : Nat → BitVec 64} {blk : Nat → List K} {bs : List Nat} {F : BitVec 64 → Prop} {d' e : DataMem}
    (hc : j.Composes J H) (hag : ∀ d d', j.Same d d' → ∀ q, ¬ J q → ¬ j.Fresh q →
      ¬ (∃ w < T, InRange (scratchCell (tbs w) off) scratchCellBytes q) → d.get? q = d'.get? q)
    (h : SinkRel j F d' (runBlocks j blk bs e)) {q : BitVec 64} (h1 : ¬ JobByte J H e q) (h2 : ¬ j.Fresh q)
    (h3 : ¬ ∃ w < T, InRange (scratchCell (tbs w) off) scratchCellBytes q) (h4 : ¬ F q) : d'.get? q = e.get? q := by
  obtain ⟨d, a, b⟩ := h
  exact (b q h4).trans ((hag _ _ a q (fun h ↦ h1 (.inl h)) h2 h3).trans
    (runBlocks_off hc (fun h ↦ h1 (.inl h)) h2 bs e fun h ↦ h1 (.inr h)))

section
variable [Host] {Loc : Type} {D : Disp} {P : SinkParts Loc} {steps : Claim → List (DataMem × Loc → DataMem × Loc)}
  {l0 : Claim → Loc} {γ : Ghost} {M d d' : DataMem} {cs : List Claim} {s : DataMem × (Claim → Loc)} {i : Nat}
  {σ' : RtState}

/-- **The workers' array is at the machine's end as at the call of `drain`.** -/
theorem SinkLeft.array (L : SinkLeft D P steps l0 P.j.Same γ M cs s) (E : EntryAt D) (J : JobEntry D P)
    (Pl : ProverAsm.Runtime.Placed D.S D.T D.stk D.σ D.m D.mem) (hd : EndMem D.S D.T D.stk D.m i M d) {q : BitVec 64}
    (hq : InRange D.wp (workerBytes * D.T) q) : d.get? q = D.m.dmem.get? q := by
  have hp : PoolMem (reg D.m .rdi) D.wp D.T D.m.dmem q := ⟨E.there.two, .inr (.inl hq)⟩
  have hbar : D.Barred q := .inl (.inr (.inl hp))
  obtain ⟨b1, b2, b3, b4⟩ := E.bar q hbar
  have hm : (D.m.dmem.get? q).isSome := live_mapped E.rt E.there.live.2.1 hq
  have hs := Pl.off hm b1
  have Jp := J.place E Pl
  have hc : ¬ Counts (reg D.m .rdi) q := fun h ↦ E.arr_pool hq (counts_pool h)
  refine (hd.eq hs hc).trans ((L.same q ?_).trans (Pl.eq hs))
  rintro ((h | h | h) | h | h | h | h | ⟨w, hw, h⟩)
  · exact (show (∃ w < D.T, D.Stk w q) ∨ scratch D.m (D.S + drainFrame) q from h).elim hs b1
  · exact b2 h
  · rcases h with h | ⟨w, h0, hw, h1, h⟩
    · exact E.arr_pool hq (ctr_pool h)
    · exact (E.prk h0 hw h1 h).2.2.2 hq
  · exact b3 (Pl.rtMem (src_iff.1 h))
  · exact (Jp.off q (.inl h)).2.2.2.1 hbar
  · exact (J.old _ E.there.live.2.1 q hq h).2.2.1 hbar
  · exact (Jp.off q (.inr h)).2.2.2.1 hbar
  · exact b4 w hw h

/-- **The end on the memory `d'`** that the caller has when its wait is over: `d` is the real memory at the machine's
end,
and the pool's threads went on from it to `d'` (`hl`). The facts on the job's bytes at the start are asked of any memory
that has the call's bytes there (`hstart`). The effects run from `e`, which the call's memory is up to `Same`, but for
bytes `G` off the job. -/
theorem SinkLeft.late_real (L : SinkLeft D P steps l0 P.j.Same γ M cs s) (E : EntryAt D) (J : JobEntry D P)
    (Pl : ProverAsm.Runtime.Placed D.S D.T D.stk D.σ D.m D.mem) (hd : EndMem D.S D.T D.stk D.m i M d)
    (hl : Late D.rt D.T D.wp D.tbs γ.rt d σ' d') {Pre : DataMem → Prop} {be : Nat → DataMem → DataMem}
    (hlin : Linearizable Pre P.j.Same steps l0 (claimEff be) D.T)
    (hstart : ∀ mem, (∀ q, JobByte P.J P.H D.m.dmem q → mem.get? q = D.m.dmem.get? q) →
      Pre mem ∧ P.j.Inv mem ∧ ∀ i < D.job.tasks, BlockReady P.j P.first P.k P.blk i mem)
    (hbe : ∀ i d, be i d = P.j.eff (P.first + i * 2 ^ P.k) (P.blk (P.first + i * 2 ^ P.k)) d)
    (hc : P.j.Composes P.J P.H) (hst : P.j.Steps)
    (htr : ∀ d d' d'', P.j.Same d d' → P.j.Same d' d'' → P.j.Same d d'')
    (hag : ∀ d d', P.j.Same d d' → ∀ q, ¬ P.J q → ¬ P.j.Fresh q →
      ¬ (∃ w < D.T, InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q) → d.get? q = d'.get? q)
    (h0 : D.first = 0) (hn : 0 < D.job.tasks) (hdv : 2 ^ P.k ∣ P.first) {G : BitVec 64 → Prop} {e : DataMem}
    (hG : ∀ q, G q → ¬ P.J q ∧ ¬ HeapAt P.H D.m.dmem q) (hrel : SinkRel P.j G D.m.dmem e) :
    ∃ lines' bs, RtStep D.rt D.T D.tbs D.off D.σ D.lines σ' lines' D.m { D.m with dmem := d' } ∧
      NewLiveIn D.σ σ' D.T D.lines lines' (P.H d') ∧ JobHeap σ' D.T D.tbs D.off lines' P.H d' ∧
      (∀ q, HeapAt P.H d' q → HeapAt P.H D.m.dmem q ∨ P.j.Fresh q) ∧
      HoleKept D.m { D.m with dmem := d' } ∧ KeptOff (RtMem D.σ D.T D.lines D.m.dmem) D.m.dmem d' ∧
      Woken D.T D.wp D.σ.thr D.m.dmem d' ∧ (WorkerIdsSet D.T D.wp D.tbs D.m.dmem → WorkerIdsSet D.T D.wp D.tbs d') ∧
      bs.Perm ((List.range D.job.tasks).map fun i ↦ P.first + i * 2 ^ P.k) ∧
      SinkRel P.j (fun q ↦ (G q ∨ DispFree D q) ∧ ¬ JobByte P.J P.H d' q) d' (runBlocks P.j P.blk bs e) := by
  have Jp := J.place E Pl
  -- the job's bytes at the machine's start are those at the call
  have off : ∀ q, JobByte P.J P.H D.m.dmem q → ¬ ∃ w < D.T, D.Stk w q := fun q hq ↦
    Pl.off (J.off q hq).2.2.2.1 (J.off q hq).1
  have hjm : ∀ q, JobByte P.J P.H D.m.dmem q → D.mem.get? q = D.m.dmem.get? q := fun q hq ↦ Pl.eq (off q hq)
  obtain ⟨eH0, hiff0⟩ := jobByte_same (M := D.m.dmem) (M' := D.mem) J.reads hjm
  obtain ⟨hpre, hinv, hok⟩ := hstart D.mem hjm
  obtain ⟨bs, hperm, hR⟩ := L.rel Jp hlin hpre hbe hc hst htr hag h0 hn hdv hinv hok
    (G := fun q ↦ G q ∨ ∃ w < D.T, D.Stk w q) (e := e) (fun q hq ↦ by
      have hnj : ¬ JobByte P.J P.H D.m.dmem q := fun hj ↦ hq.elim
        (fun h ↦ hj.elim (hG q h).1 (hG q h).2) (off q hj)
      exact ⟨fun h ↦ hnj (.inl h), fun h ↦ hnj ((hiff0 q).1 (.inr h))⟩) (by
      obtain ⟨d1, a1, a2⟩ := hrel
      exact ⟨d1, a1, fun q hq ↦ (Pl.eq fun h ↦ hq (.inr h)).trans (a2 q fun h ↦ hq (.inl h))⟩)
  obtain ⟨lines', eM, h1, h2, h3, h4, h5, h6, h7⟩ := L.real Jp J.reads E Pl hd
  obtain ⟨d2, b1, b2⟩ := h7 (fun q ↦ (G q ∨ ∃ w < D.T, D.Stk w q) ∨ SinkFree D q) _ hR
  obtain ⟨g1, g2⟩ := rtStep_late E h1 h5 hl
  have ht : SameThreads D.σ γ.rt := h1.2.2.2.2.2.2
  have hown : ∀ q, γ.rt.own q → RtMem D.σ D.T D.lines D.m.dmem q := h1.2.2.2.2.1
  have hlate : ∀ q, JobByte P.J P.H d q → d'.get? q = d.get? q := fun q hq ↦ by
    obtain ⟨a1, a2, a3, a4⟩ := h6 q hq
    exact late_same E ht hl a1 a2 a3 a4
  obtain ⟨eH, hiff⟩ := jobByte_same (M := d) (M' := d') J.reads hlate
  -- the workers' numbers: none of the claims', kept by them (`L.ids`)
  have idk : ∀ q, IdMem D.T D.tbs q → d.get? q = D.m.dmem.get? q := fun q hq ↦ by
    have hI := E.id_of hq
    have hs := Pl.off (E.loc q (.inr (.inl hI))).2 (E.cell q hI)
    exact (hd.eq hs fun h ↦ (E.bar q (.inl (.inl (counts_pool h)))).2.1 hI).trans ((L.ids q hI).trans (Pl.eq hs))
  refine ⟨lines', bs, g1, fun b hb ho ↦ ?_, fun b hb ↦ ?_, fun q ⟨x, hx, hin⟩ ↦ ?_,
    fun q hq hn ↦ hl.hole q hq (h4 q hq hn), g2, ?_,
    fun hw ↦ hl.ids (hw.of_same (fun _ q hq ↦ L.array E J Pl hd hq) idk), hperm,
    d2, b1, fun q hq ↦ ?_⟩
  · rw [eH]
    exact h2 b (by rw [← hl.live]; exact hb) ho
  · obtain ⟨c1, c2⟩ := h3 b (by rw [← eH]; exact hb)
    exact ⟨by rw [hl.live]; exact c1, fun p hp ↦ ⟨fun ho ↦ (hl.own p ho).elim (c2 p hp).1 fun hn ↦
      not_isSome hn (live_mapped h1.1 c1 hp), (c2 p hp).2⟩⟩
  · rw [eH, eM] at hx
    exact (L.heap x hx).2.elim (fun h ↦ .inl ⟨x, by rw [← eH0]; exact h, hin⟩) fun h ↦ .inr (h q hin)
  · -- the workers' array
    refine Woken.congr (fun i hi k hk ↦ L.array E J Pl hd ?_) ?_
    · have := (E.rt.2.1.2.2 _ E.there.live.2.1).2.2.2.1
      unfold workerBytes at *
      simp only at this
      unfold InRange
      rw [show ∀ a b : BitVec 64, a + b - a = b from fun a b ↦ by bv_omega, BitVec.toNat_ofNat]
      have := Nat.mul_le_mul_left 24 (Nat.succ_le_of_lt hi)
      omega
    · have := hl.woken
      rw [ht.2] at this
      exact this
  · by_cases hj : JobByte P.J P.H d' q
    · have hj' := (hiff q).1 hj
      exact (hlate q hj').trans (b2 q fun h ↦ h.2 hj')
    have hfr : ¬ (G q ∨ DispFree D q) := fun h ↦ hq ⟨h, hj⟩
    have hrt : ¬ RtMem D.σ D.T D.lines D.m.dmem q := fun h ↦ hfr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
    have hlf : ¬ LateFree D.σ D.wp D.T D.tbs q := fun h ↦ hfr (.inr (.inr (.inr (.inr (.inl h)))))
    have hstk : ¬ ∃ w < D.T, D.Stk w q := fun h ↦ (Pl.stk h).2.elim (fun h ↦ hfr (.inr (.inl h))) fun h ↦
      hrt (.inr (.inl h.1))
    have hdn : ¬ (d.get? q).isNone := fun hn ↦ by
      refine not_isSome hn (h5 q hrt ?_)
      cases hm : (D.m.dmem.get? q).isSome with
      | true => rfl
      | false => exact absurd (.inr (.inl (by rw [← Option.not_isSome, hm]; rfl))) hrt
    have e1 : d'.get? q = d.get? q := hl.same q fun h ↦ h.elim (fun h ↦ hlf ((lateFree_congr ht).1 h)) fun h ↦
      h.elim (fun h ↦ hrt (hown q h)) hdn
    have stacks : ¬ D.Stacks q := fun h ↦
      (show (∃ w < D.T, D.Stk w q) ∨ scratch D.m (D.S + drainFrame) q from h).elim hstk fun h ↦ hfr (.inr (.inl h))
    refine e1.trans (b2 q ?_)
    rintro ⟨((h | h) | h) | h | h, -⟩
    · exact hfr (.inl h)
    · exact hstk h
    · rcases h with h | h | h
      · exact stacks h
      · rcases h with h | ⟨w, h0, hw, h1, h⟩
        · exact hfr (.inr (.inr (.inl h)))
        · exact hlf (E.prk h0 hw h1 h).2.2.1
      · exact hfr (.inr (.inr (.inr (.inr (.inr (.inr h))))))
    · exact stacks h
    · exact hfr (.inr (.inr (.inr (.inl h))))

end

section
variable [Host] {Loc : Type} {steps : Claim → List (DataMem × Loc → DataMem × Loc)} {l0 : Claim → Loc} {rt : Runtime}
  {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {job : Job} {cell : BitVec 64} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {wp : BitVec 64} {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop}
  {out : Int64} {J₀ I stop : MachineState → Prop} {P : SinkParts Loc} {γ : Ghost} {d' : DataMem}

/-- **The memory at the end of the site's wait**, in the terms of the call of `drain` (`SinkLeft.late_real`). -/
theorem sink_end (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop)
    (h : SinkPost rt S T tbs off job cell σ lines m slot priv stop wp P steps l0 γ d')
    (J : ∀ stk mem, JobEntry (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) P)
    {Pre : DataMem → Prop} {be : Nat → DataMem → DataMem}
    (hlin : Linearizable Pre P.j.Same steps l0 (claimEff be) T)
    (hstart : ∀ mem, (∀ q, JobByte P.J P.H m.dmem q → mem.get? q = m.dmem.get? q) →
      Pre mem ∧ P.j.Inv mem ∧ ∀ i < job.tasks, BlockReady P.j P.first P.k P.blk i mem)
    (hbe : ∀ i d, be i d = P.j.eff (P.first + i * 2 ^ P.k) (P.blk (P.first + i * 2 ^ P.k)) d)
    (hc : P.j.Composes P.J P.H) (hst : P.j.Steps)
    (htr : ∀ d d' d'', P.j.Same d d' → P.j.Same d' d'' → P.j.Same d d'')
    (hag : ∀ d d', P.j.Same d d' → ∀ q, ¬ P.J q → ¬ P.j.Fresh q →
      ¬ (∃ w < T, InRange (scratchCell (tbs w) off) scratchCellBytes q) → d.get? q = d'.get? q)
    (hn : 0 < job.tasks) (hdv : 2 ^ P.k ∣ P.first) {G : BitVec 64 → Prop} {e : DataMem}
    (hG : ∀ q, G q → ¬ P.J q ∧ ¬ HeapAt P.H m.dmem q) (hrel : SinkRel P.j G m.dmem e) :
    ∃ lines' bs, RtStep rt T tbs off σ lines γ.rt lines' m { m with dmem := d' } ∧
      NewLiveIn σ γ.rt T lines lines' (P.H d') ∧ JobHeap γ.rt T tbs off lines' P.H d' ∧
      (∀ q, HeapAt P.H d' q → HeapAt P.H m.dmem q ∨ P.j.Fresh q) ∧
      HoleKept m { m with dmem := d' } ∧ KeptOff (RtMem σ T lines m.dmem) m.dmem d' ∧ Woken T wp σ.thr m.dmem d' ∧
      (WorkerIdsSet T wp tbs m.dmem → WorkerIdsSet T wp tbs d') ∧
      bs.Perm ((List.range job.tasks).map fun i ↦ P.first + i * 2 ^ P.k) ∧
      SinkRel P.j (fun q ↦ (G q ∨
        DispFree (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ ↦ 0) m.dmem) q) ∧
          ¬ JobByte P.J P.H d' q) d' (runBlocks P.j P.blk bs e) := by
  have ew := there_wp hA.there
  subst ew
  obtain ⟨stk, mem, Pl, γ0, M, i, d, ⟨cs, s, L⟩, hd, hl⟩ := h
  exact L.late_real (D := dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) (hA.entry stk mem)
    (J stk mem) Pl hd hl hlin hstart hbe hc hst htr hag rfl hn hdv hG hrel

end

end

#guard_axioms sink_safe
#guard_axioms sink_dispatch
#guard_axioms rtStep_late
#guard_axioms SinkLeft.late_real
#guard_axioms sinkRel_same
#guard_axioms sink_end

end ProverAsm.Contract.Commit
