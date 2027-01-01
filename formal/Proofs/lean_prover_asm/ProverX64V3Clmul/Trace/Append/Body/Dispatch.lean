module

public import ProverAsm.Runtime.ClaimDrains
public import ProverX64V3Clmul.Trace.Append.Body.Prologue
public import ProverAsm.Runtime.ClaimIn
public import ProverAsm.Runtime.ThereOf

/-!
# The pool's side of the body: from the entry to a dispatch's opening (x86-64)

A dispatch asks the pool's contract `DrainSpecMachine` for three things: `DispatchAt` (the site and the pool), `JobOk` (the job's
bytes) and the claims' walk (`ClaimRunIn`). This module says what of them the call's entry gives, and what is left.

- `PoolWayNew`: what the code from the entry to a dispatch must keep. `LoopRt.way` proves it of a cut of the `XOR` table's
  tasks' loop, so it holds at the body's first cut (`AtStart.way`) and still at the tasks' end.
- `Opening`: `PoolWayNew`, and what the publication itself must show at the instruction that opens the dispatch.
- `Opening.dispatchAt`: they give `DispatchAt`. `Opening.jobOk`: with the places of the job's bytes (`JobBytes`), `JobOk`.

NO DISPATCH OF THE BODY IS PROVED HERE, and nothing says that the code reaches an `Opening`. Of the `XOR` table, the
tasks' loop (`append_tasks`), the resize (`append_resize`), the copy of the chunks' pointers (`append_copy`) and the job's words
with the call of `__tls_get_addr` (`append_tls`) and the head of its publication, to `POOL`'s test or the inline path
(`append_xhead`), are proved. Not proved on this base: the other tables' loops, resizes and copies, the rest of the publication
(`POOL`'s test, the lock, the window, the inline path), and the trampolines' walks as claims that run at the same time
(`ClaimRunIn`).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

section
variable [Kraken.Labels]

/-- **What the code from `RowSet::append`'s entry `m` to a dispatch must keep for the pool**, the runtime at `σ`, the
workers' lines `lines`, memory `d`: only the runtime's bytes and the blocks `CallG.regs` may be unmapped or taken, and the
threads are the same (`since`); each other live block is live; the `Pool` still names the workers' array; the vtables' `call`
slots, the statics that a dispatch reads and `WORKER_ID` are as at the entry, as are the words of the image that the pool's
threads read; the runtime's state and the workers' scratches are in place. -/
structure PoolWay (rt : Runtime) (C : CallG) (m : MachineData) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (d : DataMem) :
    Prop where
  since : CallSince C.T C.p C.wp C.regs C.σ C.lines m.dmem σ lines d
  live : ∀ b ∈ C.σ.live, (∀ i < C.T, b ≠ lineBlock (C.lines i)) → b ∉ C.regs → b ∈ σ.live
  workers : WordAt d (C.p + BitVec.ofNat 64 poolWorkers) 8 C.wp.toNat
  len : WordAt d (C.p + BitVec.ofNat 64 poolWorkersLen) 8 C.T
  stat : ∀ q, (∃ tb : Tbl, InRange (tb.vt + BitVec.ofNat 64 vtableCall) 8 q) ∨ Statics q ∨ InRange C.cell 8 q →
    d.get? q = m.dmem.get? q
  ro : ∀ q, ThreadRo q → d.get? q = m.dmem.get? q
  rt : RtAt rt σ d
  tls : TlsScratch σ C.T C.tbs C.off lines d

/-- **`PoolWay`, and what the new live blocks are made of**: each byte of a block that is not live at the entry is loose there. -/
structure PoolWayNew (rt : Runtime) (C : CallG) (m : MachineData) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (d : DataMem) : Prop
    extends PoolWay rt C m σ lines d where
  new : ∀ b ∈ σ.live, b ∉ C.σ.live → ∀ q, InRange b.1 b.2 q → Loose C.σ C.T C.lines C.regs m.dmem q

/-- **The workers' numbers across a dispatch** whose end keeps them for the array that the `Pool` at `RDI` names
(`DrainEnd.ids`), in the blocks that the runtime's state names. -/
theorem PoolWay.dispatchIds {rt : Runtime} {C : CallG} {m md : MachineData} {σ : RtState} {l : Nat → BitVec 64 × Nat}
    (w : PoolWay rt C m σ l md.dmem) (hrdi : reg md .rdi = C.p) {d' : DataMem}
    (hD : ∀ wp : BitVec 64, WordAt md.dmem (reg md .rdi + BitVec.ofNat 64 poolWorkers) 8 wp.toNat →
      WorkerIdsSet C.T wp C.tbs md.dmem → WorkerIdsSet C.T wp C.tbs d') :
    WorkerIdsSet C.T C.wp σ.tls md.dmem → WorkerIdsSet C.T C.wp σ.tls d' := fun hw ↦
  have e : ∀ i < C.T, σ.tls i = C.tbs i := fun i hi ↦ (w.tls i hi).2.2.2.2.1
  (hD C.wp (by rw [hrdi]; exact w.workers) (hw.congr_tbs e)).congr_tbs fun i hi ↦ (e i hi).symm

/-- **The places of the job's bytes `J`** at the sequential view `md` of `drain`'s call, of them `Wr` those that a claim
writes: data memory, off `drain`'s stack, the runtime's state, the scratches and the bytes that the site keeps for itself
(`priv`), and none of the pool's or its threads' bytes at the entry `m`; a written byte is also none of the vtable's slot, of
the site's `slot`s and of the words of the image that the pool's threads read. -/
structure JobBytes (C : CallG) (tb : Tbl) (Sd : Nat) (m : MachineData) (σ : RtState) (lines : Nat → BitVec 64 × Nat)
    (md : MachineData) (slot priv J Wr : BitVec 64 → Prop) : Prop where
  mapped : ∀ q, J q → (md.dmem.get? q).isSome
  stack : ∀ q, J q → ¬ scratchRet md (Sd + drainFrame) q
  pool : ∀ q, J q → ¬ PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q
  off : ∀ q, J q → OffRt σ C.T C.tbs C.off lines q
  priv : ∀ q, J q → ¬ priv q
  wr : ∀ q, Wr q → J q ∧ ¬ InRange (tb.vt + BitVec.ofNat 64 vtableCall) 8 q ∧ ¬ slot q ∧ ¬ ThreadRo q

end

/-- **What `RowSet::append`'s publication must show at the opening `o` of table `tb`'s dispatch**, `md` the sequential view of
its call of `drain`, for `n` tasks whose environment is at `data`: the way from the entry (`PoolWayNew`); `drain`'s stack within
the call's, 16-byte aligned, the direction flag clear; the job's words in the `Pool`, its three counts `0`, room for the
counter; and the site's code before and after the call (`QuietOpen`, `QuietWait`). -/
structure Opening [Host] (rt : Runtime) (S Sd : Nat) (C : CallG) (tb : Tbl) (data : BitVec 64) (n : Nat) (m : MachineData)
    (σ : RtState) (lines : Nat → BitVec 64 × Nat) (o : MachineState) (md : MachineData) (slot priv : BitVec 64 → Prop)
    (out : Int64) (J I stop : MachineState → Prop) : Prop where
  way : PoolWayNew rt C m σ lines md.dmem
  site : SiteOn m md (S + 224) Sd C.p slot priv
  align : (rspOf md).toNat % 16 = 8
  df : md.df = false
  data0 : data ≠ 0
  data : WordAt md.dmem (C.p + BitVec.ofNat 64 poolJob) 8 data.toNat
  vtable : WordAt md.dmem (C.p + BitVec.ofNat 64 (poolJob + 8)) 8 tb.vt.toNat
  tasks : WordAt md.dmem (C.p + BitVec.ofNat 64 (poolJob + 16)) 8 n
  counter : WordAt md.dmem (C.p + BitVec.ofNat 64 poolCounter) 8 0
  entry0 : WordAt md.dmem (C.p + BitVec.ofNat 64 poolEntry) 8 0
  exited0 : WordAt md.dmem (C.p + BitVec.ofNat 64 poolExited) 8 0
  room : CounterRoom C.T n 0
  opened : ∃ μ, QuietOpen Host.exe rt Sd C.T C.wp σ slot priv o md J μ
  quiet : QuietWait Host.exe C.p slot md J out I
  stops : StopsOk stop

end

public section

/-! ## The way to a cut of the tasks' loop -/

section
variable [Kraken.Labels] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **The way to a cut of the `XOR` table's tasks' loop.** The loop gives the runtime only blocks that it got from it, so all
that the pool uses is as at the entry. `dS` is the memory at the loop's start, which differs from the entry's in the frame. -/
theorem LoopRt.way (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {σ : RtState} {hv : VecHdr} {dS d : DataMem}
    {K Z : BitVec 64 → Prop} {B : List (BitVec 64 × Nat)} (l : LoopRt rt S m C.σ dS C.F K Z B σ hv d)
    (hs : SameOutside m.dmem dS (InRange (C.F - 8#64) 232)) : PoolWayNew rt C m σ C.lines d := by
  have E := h.entry hT .xor
  -- A byte of the entry's data memory, off the call's stack and not the runtime's, is as it was.
  have same : ∀ {q}, (m.dmem.get? q).isSome → ¬ C.σ.own q → ¬ scratchRet m (S + 224) q → d.get? q = m.dmem.get? q :=
    fun hm ho hr ↦ (l.same _ fun hq ↦ hq.elim (fun hq ↦ hr (h.low_scr hq)) fun hq ↦ hq.elim ho fun hn ↦ by
      rw [← Option.not_isSome, hm] at hn; cases hn).trans (hs _ fun hq ↦ hr (h.frame_scr hq))
  have pool : ∀ q, PoolMem C.p C.wp C.T m.dmem q → d.get? q = m.dmem.get? q := fun q hq ↦
    have h' := E.shared.2.2.2.1 q (.inl (.inl hq))
    same ((h.pool hT).pool.2.2.2.2.2.2.2.2.2.2.2.1 q hq) h'.2.1 h'.1
  have inPool : ∀ {o}, o + 8 ≤ poolBytes → ∀ i < 8, PoolMem C.p C.wp C.T m.dmem (C.p + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun ho i hi ↦ ⟨hT, .inl (BarFix.sub (inRange_ofLt hi) ho (by decide))⟩
  -- A byte that the entry has mapped, not the runtime's, is not taken later.
  have notOwn : ∀ {q}, (m.dmem.get? q).isSome → ¬ C.σ.own q → ¬ σ.own q := fun hm ho hq ↦ (l.ownL _ hq).elim ho fun hn ↦ by
    rw [← Option.not_isSome, hm] at hn; cases hn
  have notNew : ∀ {q}, (m.dmem.get? q).isSome → ¬ C.σ.own q → (∀ b ∈ C.σ.live, ¬ InRange b.1 b.2 q) → ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q :=
    fun hm ho hl b hb hq ↦ by
      by_cases hb' : b ∈ C.σ.live
      · exact hl b hb' hq
      · refine (l.growL b hb hb' _ hq).elim ho fun hn ↦ ?_
        rw [← Option.not_isSome, hm] at hn; cases hn
  exact
    { since := .of_agree (fun q hn hm ↦ l.kept q (fun ho ↦ hn (.inl (.inl ho))) hm) (fun q hq ↦ .inl ((l.ownL q hq).imp_right .inl))
        (fun w hw _ hq ↦ .inl (.inr (.inr ⟨w, hw, hq⟩))) l.threads (PoolAt.array (h.pool hT).pool).2
        (fun q hq ↦ pool q ⟨hT, hq.elim (fun hq ↦ .inl (BarFix.sub hq (show poolWorkers + 8 ≤ poolBytes by decide) (by decide)))
          fun hq ↦ .inr (.inl hq)⟩)
        -- The workers' `WORKER_ID` words: data memory, not the runtime's, off the stack (`SharedApart`).
        fun q ⟨i, _, hi, hq⟩ ↦ by
          rw [(E.ready.1.2.2.2.1 i hi).2.2.2.2.1] at hq
          have h' := E.shared.2.2.2.1 q (.inr (.inl ⟨i, hi, .inr hq⟩))
          exact same ((E.ready.1.2.2.2.1 i hi).2.2.2.2.2.1 q (.inl hq)).1 h'.2.1 h'.1
      live := fun b hb _ _ ↦ l.liveL b hb
      new := fun b hb hn q hq ↦ .inl ((l.growL b hb hn q hq).imp_right .inl)
      workers := (h.pool hT).pool.2.2.2.2.2.2.2.1.of_agree fun i hi ↦ pool _ (inPool (by decide) i hi)
      len := (h.pool hT).pool.2.2.2.2.2.2.2.2.1.of_agree fun i hi ↦ pool _ (inPool (by decide) i hi)
      stat := fun q hq ↦ by
        have hF : C.Fixed m.dmem q := CallG.fixed_of (hq.imp_right fun hq ↦ hq.imp_right fun hq ↦ .inr (.inl hq))
        obtain ⟨h1, h2, -, h4, -⟩ := h.fixed q (.inl hF)
        exact same h1 h2 h4
      ro := fun q hq ↦ by
        have h' := E.shared.2.2.2.2.1 hT q hq
        exact same ((E.shared.2.2.2.2.2 hT).1 q (.inr hq)) h'.2.1 h'.1
      rt := l.rt
      tls := fun i hi ↦ by
        obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := h.scratch hT i hi
        have cell : ∀ q, InRange (scratchCell (C.tbs i) C.off) scratchCellBytes q →
            (m.dmem.get? q).isSome ∧ ¬ C.σ.own q ∧ ¬ scratchRet m (S + 224) q := fun q hq ↦ by
          obtain ⟨h1, h2, -, h4, -⟩ := h.fixed q (.inr ⟨hT, i, hi, hq⟩)
          exact ⟨h1, h2, h4⟩
        refine ⟨LocalJob.scratchAt_congr t1 (fun q hq ↦ same (cell q hq).1 (cell q hq).2.1 (cell q hq).2.2) fun j hj ↦ ?_,
          fun hp ↦ l.liveL _ (t2 hp), t3, fun q hq ↦ ⟨notOwn (cell q hq).1 (cell q hq).2.1, (t4 q hq).2⟩,
          by rw [l.threads.1]; exact t5, fun q hq ↦ ⟨l.kept q (t6 q hq).2.1 (t6 q hq).1, notOwn (t6 q hq).1 (t6 q hq).2.1, (t6 q hq).2.2⟩,
          fun q hq ↦ ?_⟩
        · have hp : 0 < (C.lines i).2 := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at hj; simp at hj
          exact (l.rt.2.1.2.2 _ (l.liveL _ (t2 hp))).1 j hj
        · have hm : (m.dmem.get? q).isSome ∧ ¬ C.σ.own q := hq.elim (fun hq ↦ ⟨(cell q hq).1, (cell q hq).2.1⟩)
            fun hq ↦ ⟨(t6 q hq).1, (t6 q hq).2.1⟩
          exact notNew hm.1 hm.2 (t7 q hq) }

end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat}

/-- **The way to the body's first cut.** -/
theorem AtStart.way (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {st : MachineState} (hs : AtStart K0 rt S C m st) :
    ∃ σ, PoolWayNew rt C m σ C.lines st.data.dmem := by
  obtain ⟨h1, -, -, -, h5⟩ := hs
  rcases h1 with ⟨-, -, σ, _, hl, -⟩ | ⟨-, σ, _, hl, -⟩
  · exact ⟨σ, hl.way h hT h5⟩
  · exact ⟨σ, hl.way h hT h5⟩

end

/-! ## From the way to the dispatch -/

section
variable [Kraken.Labels] {rt : Runtime} {S S' : Nat} {T : Nat} {σ0 σ : RtState} {pool wp cell : BitVec 64}
  {sc : ProverAsm.Statement.Commit.X64.Scratches} {rs : List (BitVec 64 × Nat)} {m md : MachineData} {job : Job}
  {lines : Nat → BitVec 64 × Nat} {slot priv : BitVec 64 → Prop}

/-- **A byte of the call's stack at the dispatch**: still data memory, and none of the runtime's or a scratch's. -/
theorem stack_since {vt : BitVec 64} (E : EntryOk rt S σ0 T pool wp cell sc rs vt m)
    (L : CallSince T pool wp rs σ0 sc.lines m.dmem σ lines md.dmem) {q : BitVec 64} (hr : scratchRet m S q) :
    (md.dmem.get? q).isSome ∧ OffRt σ T sc.tbs sc.off lines q := by
  obtain ⟨hsS, -, -, hso, -, hgo⟩ := E.rt
  have hm := BarFix.mapped hsS.2.2 hr
  have hR : ∀ w < T, ∀ q, InScratch (scratchCell (sc.tbs w) sc.off) (sc.lines w) q → ProverAsm.Statement.Commit.X64.InRegions (sc.regions T) q :=
    fun w hw q hq ↦ hq.elim (fun hq ↦ ⟨_, List.mem_flatMap.2 ⟨w, List.mem_range.2 hw, List.mem_cons_self⟩, hq⟩)
      fun hq ↦ ⟨_, List.mem_flatMap.2 ⟨w, List.mem_range.2 hw, List.mem_cons_of_mem _ List.mem_cons_self⟩, hq⟩
  have hl : ¬ Loose σ0 T sc.lines rs m.dmem q := by
    rintro ((h | h | ⟨w, hw, h⟩) | h)
    · exact hso q hr h
    · rw [← Option.not_isSome, hm] at h; cases h
    · exact E.scr q (hR w hw q (.inr h)) hr
    · exact (E.given q h).1 hr
  refine ⟨L.kept q hl hm, fun h ↦ hl (L.own q h), fun l hsym i hi h ↦ ?_, fun w hw h ↦ h.elim (fun h ↦ E.scr q (hR w hw q (.inl h)) hr)
    fun h ↦ hl (L.lines w hw q h)⟩
  obtain rfl := BarFix.one h
  exact hgo l hsym i hi hr

/-- `slotsOk_of_since` for a call that may have given a block back: `free` and `realloc` may unmap it, so not all of the
entry's memory is mapped at the dispatch, but the call's stack is. -/
theorem slotsOk_since (hT2 : 2 ≤ T) (E : EntryOk rt S σ0 T pool wp cell sc rs job.vtable m)
    (L : CallSince T pool wp rs σ0 sc.lines m.dmem σ lines md.dmem) (A : SiteOn m md S S' pool slot priv) {c0 : Nat}
    {stk : Nat → BitVec 64} {mem : DataMem} {stop : MachineState → Prop} :
    (dispOf rt S' T sc.tbs sc.off job cell σ lines c0 md slot priv stop stk mem).SlotsOk := by
  have hsh := E.shared.2.2.2.1
  intro q hq
  obtain ⟨hr, hn⟩ := A.slot q hq
  obtain ⟨hm, ho⟩ := stack_since E L hr
  have hpb : ¬ PoolBytes σ0 T pool wp cell sc.tbs m.dmem q := fun h ↦ (hsh q h).1 hr
  obtain ⟨h1, h2⟩ := free_byte (S' := S') (c0 := c0) (stk := stk) (mem := mem) (slot := slot) (priv := fun _ ↦ False) (stop := stop)
    hT2 E L A.rdi hpb ho.2.1 not_false
  refine ⟨hm, hn, h2, fun h ↦ h1 (.inl h), ho, ?_, fun h ↦ (E.vt q h).2.2.1 hr, fun h ↦ hpb (.inl (.inr (.inr (.inr (.inr h))))),
    fun h ↦ (E.shared.2.2.2.2.1 hT2 q h).1 hr⟩
  rintro (h | h | h)
  · exact hpb (.inl (.inr (.inl h)))
  · exact hpb (.inl (.inr (.inr (.inl h))))
  · exact hpb (.inl (.inr (.inr (.inr (.inl h)))))

end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m md : MachineData} {tb : Tbl} {data : BitVec 64} {n : Nat}
  {σ : RtState} {lines : Nat → BitVec 64 × Nat} {o : MachineState} {slot priv : BitVec 64 → Prop} {out : Int64}
  {J I stop : MachineState → Prop}

/-- **`drain`'s precondition at the view** of table `tb`'s call. -/
theorem Opening.drainPre (O : Opening rt S Sd C tb data n m σ lines o md slot priv out J I stop)
    (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) : DrainPre Sd C.T (appendJob tb.kind data tb.vt n) C.cell 0 0 md := by
  have W := O.way
  have hrdi := O.site.rdi
  have stat : ∀ {a : BitVec 64} {k v : Nat}, (∀ q, InRange a k q → (∃ tb : Tbl, InRange (tb.vt + BitVec.ofNat 64 vtableCall) 8 q) ∨
      Statics q ∨ InRange C.cell 8 q) → WordAt m.dmem a k v → WordAt md.dmem a k v := fun ha hw ↦
    hw.of_agree fun i hi ↦ W.stat _ (ha _ (inRange_ofLt hi))
  have htopo : TopologyAt C.T md.dmem :=
    TopologyAt.of_agree h.pub.topo fun i hi ↦ W.stat _ (.inr (.inl (.inl (inRange_ofLt hi))))
  have hjob : JobAt C.p (appendJob tb.kind data tb.vt n) md.dmem :=
    ⟨O.data0, O.data, O.vtable, O.tasks, stat (fun q hq ↦ .inl ⟨tb, hq⟩) (h.vt tb), h.vtNw tb⟩
  have hnw : NoWrap C.p poolBytes := (PoolAt.bytes (h.pool hT).pool).2
  have hcw : WordAt md.dmem C.cell 8 0 := stat (fun q hq ↦ .inr (.inr hq)) (h.entry hT tb).ready.1.2.2.1
  have hctr := O.counter
  rw [← hrdi] at hjob hnw hctr
  exact ⟨O.site.stack, O.align, htopo, hnw, hctr, hjob, hcw, Nat.lt_of_lt_of_le Nat.zero_lt_two hT, O.df⟩

/-- **`DispatchAt` for table `tb`'s dispatch**, from the call's entry and what the publication shows at the opening. The
entry gives the rest: the pool in its place (`AppendCallSite.poolThere`) and its bytes (`AppendCallSite.barFix`), the site's
slots, the thread's `WORKER_ID` and `TOPOLOGY`, the vtable's slot, the cells off the GOT. -/
theorem Opening.dispatchAt (O : Opening rt S Sd C tb data n m σ lines o md slot priv out J I stop)
    (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) :
    DispatchAt rt Sd C.T C.tbs C.off (appendJob tb.kind data tb.vt n) C.cell σ lines C.wp o md slot priv out J I stop := by
  have W := O.way
  have there := h.poolThere (job := appendJob tb.kind data tb.vt n) hT rfl W.since O.site W.live W.workers W.len W.ro
  have hpre := O.drainPre h hT
  have E := h.entry hT tb
  have hcell := E.ready.1.2.2.2.2.1
  have hcg := E.ready.2.1
  have hloc : ∀ q, scratchRet md (Sd + drainFrame) q → OffRt σ C.T C.tbs C.off lines q := fun q hq ↦
    (stack_since E W.since (O.site.sub q hq)).2
  have hrdi := O.site.rdi
  have he := O.entry0
  have hx := O.exited0
  have hq := O.quiet
  rw [← hrdi] at he hx hq
  exact ⟨hpre, hcell, W.rt, W.tls, hcg, hloc, there, O.room, he, hx, O.opened, hq, O.stops,
    fun _ _ ↦ slotsOk_since (job := appendJob tb.kind data tb.vt n) hT E W.since O.site,
    fun _ _ ↦ h.barFix (job := appendJob tb.kind data tb.vt n) hT rfl W.since O.site⟩

/-- **`JobOk` for table `tb`'s job**, from the places of its bytes. -/
theorem Opening.jobOk (O : Opening rt S Sd C tb data n m σ lines o md slot priv out J I stop)
    (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {Jb Wr : BitVec 64 → Prop} {R W : Claim → BitVec 64 → Prop}
    (hB : JobBytes C tb Sd m σ lines md slot priv Jb Wr) (hR : ∀ c q, ClaimOf C.T n c → R c q → Jb q ∨ CallGot q)
    (hW : ∀ c q, ClaimOf C.T n c → W c q → Wr q) (stk : Nat → BitVec 64) (mem : DataMem) :
    JobOk (dispOf rt Sd C.T C.tbs C.off (appendJob tb.kind data tb.vt n) C.cell σ lines 0 md slot priv stop stk mem) Jb R W := by
  have E := h.entry hT tb
  have L := O.way.since
  refine ⟨hB.mapped, fun q hq ↦ ?_, hR, fun c q hc hq ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := free_byte (job := appendJob tb.kind data tb.vt n) (S' := Sd) (c0 := 0) (stk := stk) (mem := mem)
      (slot := slot) (stop := stop) hT E L O.site.rdi (hB.pool q hq) (hB.off q hq).2.1 (hB.priv q hq)
    exact ⟨fun hs ↦ hB.stack q hq (BarFix.toRet hs), h2, h1, hB.off q hq⟩
  · obtain ⟨hj, h1, h2, h3⟩ := hB.wr q (hW c q hc hq)
    exact ⟨hj, free_write (rt := rt) (S' := Sd) (σ := σ) (sc := ⟨C.tbs, C.off, C.lines⟩) (md := md)
      (job := appendJob tb.kind data tb.vt n) (lines := lines) (c0 := 0) (stk := stk) (mem := mem) (slot := slot) (priv := priv)
      (stop := stop) (hB.pool q hj) (hB.off q hj).2.1 h1 (fun hr ↦ hB.stack q hj (BarFix.ret O.site.stack hr).1) h2 h3⟩

end

end

#guard_axioms LoopRt.way
#guard_axioms AtStart.way
#guard_axioms slotsOk_since
#guard_axioms Opening.dispatchAt
#guard_axioms Opening.jobOk

end ProverX64V3Clmul.Trace.Append.Body
