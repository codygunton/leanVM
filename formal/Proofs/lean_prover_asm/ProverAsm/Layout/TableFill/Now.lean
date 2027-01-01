module

public import ProverAsm.Contract.Layout.TableFill
public import ProverAsm.Contract.Layout.PoolAtStartKept
public import ProverAsm.Layout.FnSite.End
public import ProverAsm.Layout.FillJob.Inv

/-!
# `Table::fill`: the runtime and the pool since the entry

- `Entry.ok`: the entry's facts as the dispatch sites take them (`EntryOk`).
- `Now c σ1 l1 d`: the runtime at `σ1`, the workers' lines at `l1` and the pool ready for a dispatch, in the memory
  `d` of the function, which differs
  from the entry's only on the call's stack, in the pool's and the runtime's memory and in the bytes that the fill
  writes (`Moved`).
- `Now.start`: after `__tls_get_addr`'s call; `Now.write`: after writes on the stack and in the bytes that the fill
  writes.
- `Now.same`: a byte that the fill or its claims read is as at the entry.
- `Now.post`: at the return, the postcondition from `Now` and what the function itself leaves.
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout ProverX64V3Clmul.Runtime
open ProverAsm.Layout.FnSite (PoolW)

@[expose] public section

/-- **Where the fill's memory may differ from the entry's.** -/
def Moved [Kraken.Labels] (c : Call) (q : BitVec 64) : Prop :=
  scratch c.m0 c.S q ∨ (2 ≤ c.T ∧ PoolW c.σ c.T c.pool c.wp c.sc.tbs q) ∨ RtMem c.σ c.T c.sc.lines c.m0.dmem q ∨
      InRegions c.ws q

/-- **The runtime and the pool since the entry**, in memory `d`. -/
structure Now [Kraken.Labels] (c : Call) (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (d : DataMem) : Prop where
  rt : RtAt c.rt σ1 d
  ready : PoolAtStart c.cold σ1 c.T c.pool c.wp c.cell { c.sc with lines := l1 } d
  live : ∀ b, b ∈ σ1.live ↔ b ∈ c.σ.live
  lines : ∀ i < c.T, l1 i = c.sc.lines i
  since : 2 ≤ c.T → CallSince c.T c.pool c.wp [] c.σ c.sc.lines c.m0.dmem σ1 l1 d
  own : ∀ q, σ1.own q → RtMem c.σ c.T c.sc.lines c.m0.dmem q
  threads : SameThreads c.σ σ1
  hole : ∀ q, InHole q → (c.m0.dmem.get? q).isNone → (d.get? q).isNone
  kept : KeptOff (RtMem c.σ c.T c.sc.lines c.m0.dmem) c.m0.dmem d
  out : SameOutside c.m0.dmem d (Moved c)

end

public section

theorem not_none {d : DataMem} {q : BitVec 64} (h : (d.get? q).isSome) (h' : (d.get? q).isNone) : False := by
  rw [Option.isNone_iff_eq_none.mp h'] at h
  cases h

section
variable [Kraken.Labels] {c : Call} (he : Entry c)
include he

/-- A byte of a worker's `SCRATCH` cell or line. -/
theorem Entry.scr_byte {i : Nat} (hi : i < c.T) {q : BitVec 64} (h : InScratch (scratchCell (c.sc.tbs i) c.sc.off)
    (c.sc.lines i) q) :
    ¬ scratchRet c.m0 c.S q ∧ ¬ InRegions c.ws q :=
  ⟨he.scr q (h.elim (fun h ↦ ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, h⟩)
      fun h ↦ ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, h⟩),
    fun hw ↦ (he.wsUse q hw).1.off.2.2 i hi h⟩

/-- **The entry's facts for a dispatch site**, with the pool ready, whose job's vtable is one of the fills'. -/
theorem Entry.ok (hw : c.cold = none) {v : Kraken.Label × Kraken.Label} (hv : v ∈ tableFillVtables) :
    EntryOk c.rt c.S c.σ c.T c.pool c.wp c.cell c.sc [] (addrOf v.1) c.m0 where
  rt := he.rtPre
  ready := by
    have h := he.ready
    rwa [hw] at h
  shared := he.shared
  scr := he.scr
  given q hq := absurd hq.choose_spec.1 List.not_mem_nil
  ro _ q _ hq := absurd hq.choose_spec.1 List.not_mem_nil
  vt q hq := by
    have h := (he.src q (.inr (.inr (.inr (.inr (.inl ⟨v, hv, hq⟩)))))).1
    refine ⟨h.mapped, h.off.1, h.stack, fun ⟨r, hr, hin⟩ ↦ ?_⟩
    rw [List.append_nil] at hr
    obtain ⟨i, hi, hr⟩ := List.mem_flatMap.1 hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h.off.2.2 i (List.mem_range.1 hi) (.inl hin)
    · exact h.off.2.2 i (List.mem_range.1 hi) (.inr hin)

/-- **A byte of the pool or of its threads** is off the call's stack, the runtime's memory and what the fill writes.
-/
theorem Entry.pool_byte {q : BitVec 64} (h : PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q) :
    ¬ scratchRet c.m0 c.S q ∧ ¬ c.σ.own q ∧ ¬ InRegions c.ws q ∧ ∀ i < c.T, ¬ InScratch (scratchCell
        (c.sc.tbs i) c.sc.off) (c.sc.lines i) q := by
  obtain ⟨h1, h2, -, h4⟩ := he.shared.2.2.2.1 q h
  refine ⟨h1, h2, fun hw ↦ (he.wsUse q hw).2.1 h, fun i hi hs ↦ h4 ?_⟩
  rw [List.append_nil]
  exact hs.elim (fun h ↦ ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, h⟩)
    fun h ↦ ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, h⟩

/-- **A static that a dispatch reads** is as at the entry wherever the fill's memory differs only at `Moved`. -/
theorem Entry.static_not_moved {q : BitVec 64} (h : InRange (addrOf topologyLabel) topoBytes q ∨ InRange
    (addrOf poolLabel) poolStaticBytes q ∨
    InRange c.cell 8 q ∨ InRange (addrOf globalPanicCountLabel) 8 q) : ¬ Moved c q := by
  have hb : DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q := .inr h
  obtain ⟨h1, h2, h3, h4⟩ := he.pool_byte (.inl hb)
  have hm := he.ready.static_mapped h
  have st : DispatchStatics c.cell q ∨ InRange (addrOf globalPanicCountLabel) 8 q := by
    rcases h with h | h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr h))
    · exact .inr h
  rintro (h | ⟨hT, h⟩ | (h | h | ⟨i, hi, h⟩) | h)
  · exact h1 (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
  · have pm : ¬ PoolMem c.pool c.wp c.T c.m0.dmem q := fun hx ↦ by
      obtain ⟨a, b⟩ := ((he.ready.warm hT).1.2.1 hT).statics q hx
      exact st.elim a b
    rcases h with h | h | h
    · exact pm ⟨hT, .inl h⟩
    · exact pm ⟨hT, .inr (.inl h)⟩
    · obtain ⟨-, -, a, b⟩ := (he.ready.warm hT).2.2.1 hT q h
      exact st.elim a b
  · exact h2 h
  · exact not_none hm h
  · exact h4 i hi (.inr h)
  · exact h3 h

omit he in
/-- **A byte that the caller gives, but that the fill does not write**, is as at the entry. -/
theorem Call.Usable.not_moved {q : BitVec 64} (h : c.Usable q) (hw : ¬ InRegions c.ws q) : ¬ Moved c q := by
  rintro (hx | ⟨hT, hx⟩ | (hx | hx | ⟨i, hi, hx⟩) | hx)
  · exact h.stack (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))
  · exact h.pool (hx.net hT)
  · exact h.off.1 hx
  · exact not_none h.mapped hx
  · exact h.off.2.2 i hi (.inr hx)
  · exact hw hx

omit he in
/-- A stack byte of the call is mapped at the entry and none of the runtime's. -/
theorem Entry.stack_byte (he : Entry c) {q : BitVec 64} (h : scratchRet c.m0 c.S q) :
    (c.m0.dmem.get? q).isSome ∧ ¬ RtMem c.σ c.T c.sc.lines c.m0.dmem q := by
  have hm : (c.m0.dmem.get? q).isSome := by
    have := he.rtPre.1.2.2 _ h
    rwa [BarFix.at_off] at this
  refine ⟨hm, ?_⟩
  rintro (hx | hx | ⟨i, hi, hx⟩)
  · exact he.rtPre.2.2.2.1 q h hx
  · exact not_none hm hx
  · exact (he.scr_byte hi (.inr hx)).1 h

omit he in
/-- A byte that the caller gives is none of the runtime's memory. -/
theorem Call.Usable.not_rt {q : BitVec 64} (h : c.Usable q) : ¬ RtMem c.σ c.T c.sc.lines c.m0.dmem q := by
  rintro (hx | hx | ⟨i, hi, hx⟩)
  · exact h.off.1 hx
  · exact not_none h.mapped hx
  · exact h.off.2.2 i hi (.inr hx)

end

namespace Now
section
variable [Kraken.Labels] {c : Call} (he : Entry c) {σ1 : RtState} {l1 : Nat → BitVec 64 × Nat} {d d' : DataMem}

/-- **A byte that the fill or its claims read** is as at the entry. -/
theorem same (N : Now c σ1 l1 d) {q : BitVec 64} (h : c.Usable q) (hw : ¬ InRegions c.ws q) :
    d.get? q = c.m0.dmem.get? q :=
  N.out q (h.not_moved hw)

/-- The bytes that the caller gives are still data memory. -/
theorem mapped (N : Now c σ1 l1 d) {q : BitVec 64} (h : c.Usable q) : (d.get? q).isSome := N.kept q h.not_rt h.mapped

/-- They are off the runtime's memory and the workers' scratches. -/
theorem off (N : Now c σ1 l1 d) {q : BitVec 64} (h : c.Usable q) : OffRt σ1 c.T c.sc.tbs c.sc.off l1 q :=
  ⟨fun ho ↦ h.not_rt (N.own q ho), h.off.2.1, fun i hi ↦ by rw [N.lines i hi]; exact h.off.2.2 i hi⟩

include he

/-- **The call's stack** is data memory, off the runtime's memory and the workers' scratches. -/
theorem stack (N : Now c σ1 l1 d) {q : BitVec 64} (h : scratchRet c.m0 c.S q) :
    (d.get? q).isSome ∧ OffRt σ1 c.T c.sc.tbs c.sc.off l1 q := by
  obtain ⟨h1, h2⟩ := he.stack_byte h
  refine ⟨N.kept q h2 h1, fun ho ↦ h2 (N.own q ho), fun l hl i hi hq ↦ ?_, fun i hi hs ↦ ?_⟩
  · obtain ⟨j, hj, e⟩ := ProverAsm.Layout.FnSite.inRange_split hq
    obtain rfl : j = 0 := by omega
    rw [BitVec.add_zero] at e
    exact he.rtPre.2.2.2.2.2 l hl i hi (e ▸ h)
  · rw [N.lines i hi] at hs
    exact (he.scr_byte hi hs).1 h

/-- **What `PoolReady` reads now**: the pool's bytes at the entry, or a cell. -/
theorem reads (N : Now c σ1 l1 d) {q : BitVec 64} (h : PoolReads c.pool c.wp c.T c.cell c.sc.tbs c.sc.off d q) :
    ¬ scratchRet c.m0 c.S q ∧ ¬ InRegions c.ws q := by
  rcases h with h | ⟨i, hi, h⟩
  · have hb : PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q := by
      rcases h with h | h
      · rcases poolMem_since h.1 (N.since h.1) h with hx | hx
        · exact .inl (.inl hx)
        · exact .inr (.inr ⟨h.1, hx⟩)
      · exact .inl (.inr h)
    exact ⟨(he.pool_byte hb).1, (he.pool_byte hb).2.2.1⟩
  · exact he.scr_byte hi (.inl h)

/-- **Writes on the call's stack or in the bytes that the fill writes** leave the runtime and the pool as they are. -/
theorem write (N : Now c σ1 l1 d) {W : BitVec 64 → Prop} (hk : Kept d d') (hs : SameOutside d d' W)
    (hW : ∀ q, W q → scratch c.m0 c.S q ∨ InRegions c.ws q) : Now c σ1 l1 d' := by
  have hret : ∀ {q}, scratch c.m0 c.S q → scratchRet c.m0 c.S q := fun h ↦ Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
  have hoff : ∀ q, W q → OffRt σ1 c.T c.sc.tbs c.sc.off l1 q := fun q hq ↦
    (hW q hq).elim (fun h ↦ (N.stack he (hret h)).2) fun h ↦ N.off (he.wsUse q h).1
  have hself : ∀ a : BitVec 64, InRange a 1 a := fun a ↦ by unfold InRange; rw [BitVec.sub_self]; decide
  have hrt : RtAt c.rt σ1 d' := RtAt.of_same N.rt hk hs (fun q hq ↦ (hoff q hq).1) fun l hl i hi hq ↦
      (hoff _ hq).2.1 l hl i hi (hself _)
  have hrd : ∀ q, PoolReads c.pool c.wp c.T c.cell c.sc.tbs c.sc.off d q → d'.get? q = d.get? q :=
      fun q hq ↦ hs q fun hx ↦ by
    obtain ⟨h1, h2⟩ := N.reads he hq
    exact (hW q hx).elim (fun h ↦ h1 (hret h)) h2
  have hm0 : ∀ q, W q → (c.m0.dmem.get? q).isSome := fun q hq ↦
    (hW q hq).elim (fun h ↦ (he.stack_byte (hret h)).1) fun h ↦ (he.wsUse q h).1.mapped
  -- a worker's `WORKER_ID` is a byte of the pool's, off the stack and what the fill writes
  have hid : ∀ q, IdMem c.T c.sc.tbs q → d'.get? q = d.get? q := fun q ⟨i, _, hi, hx⟩ ↦ hs q fun hw ↦ by
    have hb := he.pool_byte (.inr (.inl ⟨i, hi, .inr hx⟩))
    exact (hW q hw).elim (fun h ↦ hb.1 (hret h)) hb.2.2.1
  refine ⟨hrt, N.ready.of_agree ⟨rfl, rfl⟩ N.rt.2.1 hrt.2.1 (fun q _ h ↦ hk q h) (fun q hq _ ↦ hrd q hq) (fun _ h ↦ h)
      (fun _ h ↦ h) (fun _ h ↦ .inl h) hid,
    N.live, N.lines, fun hT ↦ (N.since hT).trans (CallSince.write hk ((he.ready.warm hT).1.2.1
        hT).pool.2.2.2.2.2.2.2.2.2.2.1 (fun q hq ↦
      hrd q (.inl (.inl ⟨hT, ?_⟩))) fun q ⟨i, h0, hi, hx⟩ ↦ hid q ⟨i, h0, hi, by
        rw [← (he.ready.tls i hi).2.2.2.2.1, ← N.threads.1]; exact hx⟩), N.own, N.threads, fun q hq hn ↦ ?_, fun q hn hm ↦ hk q (N.kept q hn hm),
          fun q hn ↦ ?_⟩
  · rcases hq with hq | hq
    · exact .inl (BarFix.sub hq (show poolWorkers + 8 ≤ poolBytes by decide) (show poolBytes ≤ 2 ^ 32 by decide))
    · exact .inr (.inl hq)
  · rw [hs q fun hx ↦ not_none (hm0 q hx) hn]
    exact N.hole q hq hn
  · exact (hs q fun hx ↦ hn ((hW q hx).imp_right fun h ↦ .inr (.inr h))).trans (N.out q hn)

omit he in
/-- **After `__tls_get_addr`'s call**: the runtime at `σc` in the memory of `m1`, which differs from the entry's only
on the stack, in `filled` and in the
runtime's memory. -/
theorem start (he : Entry c) {σc : RtState} {Sr : Nat} {d1 m1 : MachineData} (hpost : RtPost c.rt Sr c.σ σc
    (fun _ ↦ False) d1 m1) (hlive : σc.live = c.σ.live)
    (hhole : HoleKept d1 m1) (hk1 : Kept c.m0.dmem d1.dmem) (hs1 : ∀ q, ¬ scratchRet c.m0 c.S q → ¬ InRegions c.ws q →
        d1.dmem.get? q = c.m0.dmem.get? q)
    (hk : KeptOff c.σ.own c.m0.dmem m1.dmem)
    (hs : SameOutside c.m0.dmem m1.dmem fun q ↦ scratch c.m0 c.S q ∨ InRange (Statement.Commit.off c.ctx 96) 8 q ∨
        c.σ.own q ∨ (c.m0.dmem.get? q).isNone) :
    Now c σc c.sc.lines m1.dmem := by
  have hown : ∀ q, σc.own q → c.σ.own q ∨ (c.m0.dmem.get? q).isNone := fun q hq ↦ by
    rcases hpost.2.2.2.2.1 q hq with h | h | h
    · exact .inl h
    · refine .inr ?_
      cases hx : c.m0.dmem.get? q with
      | none => rfl
      | some v => exact (not_none (hk1 q (by rw [hx]; rfl)) h).elim
    · exact h.elim
  have hrt : RtAt c.rt σc m1.dmem := ⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2.1⟩
  have hthr : SameThreads c.σ σc := hpost.2.2.2.2.2.2
  have filled : ∀ {q}, InRange (Statement.Commit.off c.ctx 96) 8 q → InRegions c.ws q := fun h ↦ ⟨_,
      List.mem_append_right _ List.mem_cons_self, h⟩
  have hrd : ∀ q, PoolReads c.pool c.wp c.T c.cell c.sc.tbs c.sc.off c.m0.dmem q → (c.m0.dmem.get? q).isSome →
      m1.dmem.get? q = c.m0.dmem.get? q := by
    intro q hq hm
    have hx : ¬ scratchRet c.m0 c.S q ∧ ¬ InRegions c.ws q ∧ ¬ c.σ.own q := by
      rcases hq with hq | ⟨i, hi, hq⟩
      · obtain ⟨a, b, e, -⟩ := he.pool_byte (.inl hq)
        exact ⟨a, e, b⟩
      · obtain ⟨a, b⟩ := he.scr_byte hi (.inl hq)
        exact ⟨a, b, ((he.ready.tls i hi).2.2.2.1 q hq).1⟩
    refine hs q ?_
    rintro (h | h | h | h)
    · exact hx.1 (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
    · exact hx.2.1 (filled h)
    · exact hx.2.2 h
    · exact not_none hm h
  -- a worker's `WORKER_ID`: a mapped byte of the pool's, off the stack, `filled` and the runtime's memory
  have hid : ∀ q, IdMem c.T c.sc.tbs q → m1.dmem.get? q = c.m0.dmem.get? q := fun q ⟨i, _, hi, hx⟩ ↦ by
    obtain ⟨a, b, e, -⟩ := he.pool_byte (.inr (.inl ⟨i, hi, .inr hx⟩))
    refine hs q ?_
    rintro (h | h | h | h)
    · exact a (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
    · exact e (filled h)
    · exact b h
    · exact not_none ((he.ready.tls i hi).2.2.2.2.2.1 q (.inl hx)).1 h
  refine ⟨hrt, he.ready.of_agree hthr he.rtPre.2.2.1 hrt.2.1 hk hrd (fun b h ↦ by rw [hlive]; exact h) (fun b h ↦ by
      rw [← hlive]; exact h) hown hid,
    fun b ↦ by rw [hlive], fun _ _ ↦ rfl, fun hT ↦ ?_, fun q hq ↦ (hown q hq).imp_right .inl, hthr,
        fun q hq hn ↦ hhole q hq ?_, fun q hn hm ↦ hk q (fun h ↦ hn (.inl h)) hm,
    fun q hn ↦ hs q fun hx ↦ hn ?_⟩
  · refine CallSince.call (G := fun _ ↦ False) (Rel := fun _ ↦ False) (fun q hn hm ↦ hk q (fun h ↦ hn (.inl h)) hm)
        (fun q hq ↦ (hown q hq).imp_right .inl) hthr
      (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) ((he.ready.warm hT).1.2.1 hT).pool.2.2.2.2.2.2.2.2.2.2.1 (fun q hq ↦ ?_)
      fun q ⟨i, h0, hi, hx⟩ ↦ hid q ⟨i, h0, hi, by rw [← (he.ready.tls i hi).2.2.2.2.1]; exact hx⟩
    have hp : DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q := .inl ⟨hT, hq.elim
      (fun hq ↦ .inl (BarFix.sub hq (show poolWorkers + 8 ≤ poolBytes by decide)
          (show poolBytes ≤ 2 ^ 32 by decide))) fun hq ↦ .inr (.inl hq)⟩
    exact hrd q (.inl hp) (ProverAsm.Runtime.PoolReady.reads_mapped (he.ready.warm hT) (.inl hp))
  · rw [hs1 q (fun h ↦ not_none (he.stack_byte h).1 hn) fun h ↦ not_none (he.wsUse q h).1.mapped hn]
    exact hn
  · rcases hx with h | h | h | h
    · exact .inl h
    · exact .inr (.inr (.inr (filled h)))
    · exact .inr (.inr (.inl (.inl h)))
    · exact .inr (.inr (.inl (.inr (.inl h))))

/-- **The statics that a dispatch reads** are as at the entry. -/
theorem static (N : Now c σ1 l1 d) {q : BitVec 64} (h : InRange (addrOf topologyLabel) topoBytes q ∨ InRange
    (addrOf poolLabel) poolStaticBytes q ∨
    InRange c.cell 8 q ∨ InRange (addrOf globalPanicCountLabel) 8 q) : d.get? q = c.m0.dmem.get? q := N.out q
        (he.static_not_moved h)

/-- **`TABLES` is in place.** -/
theorem tables (N : Now c σ1 l1 d) : GPowTablesAt σ1 d ∧ TablesBuilt d ∧ gPowBlocks d = gPowBlocks c.m0.dmem := by
  have h56 : ∀ q, InRange (addrOf gPowTablesLabel) 56 q → d.get? q = c.m0.dmem.get? q := fun q hq ↦
    have h := he.src q (.inr (.inr (.inl hq)))
    N.same h.1 h.2
  have hgb : ∀ q, InRegions (gPowBlocks c.m0.dmem) q → d.get? q = c.m0.dmem.get? q := fun q hq ↦
    have h := he.src q (.inr (.inr (.inr (.inl hq))))
    N.same h.1 h.2
  have hl : (fun b : BitVec 64 × Nat ↦ b ∈ σ1.live) = fun b ↦ b ∈ c.σ.live := funext fun b ↦ propext (N.live b)
  refine ⟨⟨fun i hi ho ↦ ?_, ?_⟩, ?_, gPowBlocks_agree h56⟩
  · exact (he.src _ (.inr (.inr (.inl (inRange_ofLt hi))))).1.not_rt (N.own _ ho)
  · rw [hl]
    exact gPowTablesMem_agree he.gTables.2 fun p hp ↦ hp.elim (h56 p) (hgb p)
  · have hb := he.built
    unfold TablesBuilt at hb ⊢
    have hw : WordAt c.m0.dmem (addrOf gPowTablesLabel + 48#64) 4 (wordOf c.m0.dmem
        (addrOf gPowTablesLabel + 48#64) 4) :=
      ⟨fun i hi ↦ by
        rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, add_ofNat_add]
        exact he.gTables.2.1 _ (by omega), rfl⟩
    rw [(hw.of_agree fun i hi ↦ h56 _ (by
      rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, add_ofNat_add]
      exact inRange_ofLt (by omega))).2]
    exact hb

/-- **The postcondition**, at the return: `Now`, the saved registers, `IN_TASK` clear, `filled` and the windows. -/
theorem post {m' : MachineData} (N : Now c σ1 l1 m'.dmem) (hdf : m'.df = false) (hsv : ∀ r, calleeSaved r = true →
    m'.regs.get64 r = c.m0.regs.get64 r)
    (hit : WordAt m'.dmem c.it 1 0) (hfl : UsizeAt m'.dmem (Statement.Commit.off c.ctx 96) c.n)
    (hcol : ∀ i (h : i < c.a.windows.length), c.a.windows[i].2 = c.a.height →
      KsAt m'.dmem c.a.windows[i].1 ((c.kind.fill (c.a.ctx c.kind) c.a.out).getD i #[]).toList) : FillPost c m' := by
  have hnew : ∀ b ∈ σ1.live, b ∉ c.σ.live → False := fun b hb hn ↦ hn ((N.live b).1 hb)
  obtain ⟨t1, t2, t3⟩ := N.tables he
  refine ⟨σ1, l1, ⟨⟨N.rt, fun b hb _ _ ↦ (N.live b).2 hb, N.ready, fun q hq ↦ ?_, fun i hi p hp ↦ ?_, fun b hb hn ↦
      (hnew b hb hn).elim,
    fun p hp ↦ ?_, N.threads⟩, ⟨hsv, N.kept⟩, hdf, fun q hn ↦ ?_⟩, N.lines, N.live, N.hole, hit, hfl, hcol, t1, t2, t3,
        N.since⟩
  · exact poolMem_thr hq.1 (N.since hq.1) hq
  · rw [N.lines i hi] at hp
    exact .inl (.inr (.inr ⟨i, hi, hp⟩))
  · rcases N.own p hp with h | h | ⟨i, hi, h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩), h⟩)
  · by_cases hq : InRange c.it 1 q
    · obtain ⟨j, hj, rfl⟩ := ProverAsm.Layout.FnSite.inRange_split hq
      rw [hit.byte hj, he.inTask.byte hj]
    refine N.out q fun hx ↦ hn ?_
    have nl : ¬ NewLive c.σ σ1 c.T c.sc.lines l1 q := by
      rintro ⟨b, hb, h1 | ⟨i, hi, h1⟩, h2, -⟩
      · exact hnew b hb h1
      · exact h2 i hi (by rw [N.lines i hi]; exact h1)
    rcases hx with h | ⟨hT, h⟩ | h | ⟨r, hr, h⟩
    · exact .inl ⟨.inl h, nl⟩
    · refine .inl ⟨.inr (.inr (.inr (.inl ?_))), nl⟩
      rcases h with h | h | h
      · exact .inl ⟨hT, .inl h⟩
      · exact .inl ⟨hT, .inr (.inl h)⟩
      · exact .inr ⟨hT, h⟩
    · refine .inl ⟨?_, nl⟩
      rcases h with h | h | ⟨i, hi, h⟩
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr h⟩))))
    · refine .inr ?_
      rcases List.mem_append.1 hr with hr | hr
      · exact .inl ⟨r, hr, h⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact .inr h
        · exact absurd h hq

end
end Now

#guard_axioms ProverAsm.Layout.TableFill.Now.write
#guard_axioms ProverAsm.Layout.TableFill.Now.start
#guard_axioms ProverAsm.Layout.TableFill.Now.post

end

end ProverAsm.Layout.TableFill
