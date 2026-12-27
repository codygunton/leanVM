module

public import ProverX64V3Clmul.Ntt.Transform.TpReturn
public import ProverX64V3Clmul.Ntt.Transform.TpDrained
public import ProverX64V3Clmul.Ntt.Transform.TpJoin
import ProverAsm.Heavy

/-!
# `transform`: from the end of the pool's wait for the transpose, the machine reaches the cut `c425`

`Call.Transposed.at425`: from 366, the wait over (`Call.Transposed`), the site releases the pool's locks (`tile_join`)
and is at `c425`, as after the inline call. So `Call.s425` runs on. `Call.PoolT.to438` joins the dispatch, the release
and that run.

The pool's words at 366 are `WaitEnd`'s: the site took the dispatch lock (`PubMem`), the pool was ready at 305
(`PoolSite.pool`), and neither the claims nor the pool's threads write these words (`Call.Transposed.shared`). The bytes
of the cut's regions are as at 305 but for the site's words of the frame (`Call.Transposed.regs_same`).

**The premise** `Call.CallerPool` is what `TransformPre` does not say: the stack argument's word and `IN_TASK`'s byte
are none of the pool's bytes. `Keep.first_callerPool` proves it for the first invocation.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

set_option Elab.async false

@[expose] public section

/-- **The stack argument's word and `IN_TASK`'s byte `it` are none of the pool's bytes.** -/
structure Call.CallerPool [Kraken.Labels] (c : Call) (it : BitVec 64) : Prop where
  arg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q
  it : ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem it

end

public section

section
variable [Host] {k S : Nat} {c : Call} {it : BitVec 64} {σ : RtState} {m : MachineData} {st : MachineState}

/-- **A byte of the window** is none of the pool's bytes and not on the call's stack. -/
theorem Pre.window_off (hp : Pre c) (hin : c.InlShared it) {q : BitVec 64}
    (hq : InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) :
    ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q ∧ ¬ scratchRet c.m0 c.S q := by
  obtain ⟨ev, tb, hN, -, -, hI⟩ := hp.inputs hin
  have hr : InRegions (c.inRs ev tb) q := ⟨(c.a.w, 8 * (c.a.windowRows * c.a.numNtts)),
    List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), hq⟩
  exact ⟨(hp.input_pool hN hr).1, (hI q hr).1⟩

/-- **A byte that neither the claims nor the pool's threads write** is at 366 as at `drain`'s entry `m`. -/
theorem Call.Transposed.core {s0 : MachineData} (h : c.Transposed it k S σ s0.dmem m st) (hp : Pre c)
    (hrl : ¬ ReadsLanes c.T c.a.N c.a.numNtts c.a.start) {q : BitVec 64} (h1 : ¬ σ.own q)
    (h2 : ∀ i < c.T, ¬ InScratch (scratchCell (c.sc.tbs i) c.sc.off) (c.sc.lines i) q) (h3 : (m.dmem.get? q).isSome)
    (h4 : ¬ scratch m (S + drainFrame) q)
    (h5 : ¬ InRange (c.pool + BitVec.ofNat 64 poolCounter) 8 q ∧ ¬ Counts c.pool q)
    (h6 : ¬ LateFree σ c.wp c.T c.sc.tbs q) (h7 : ¬ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) :
    st.data.dmem.get? q = m.dmem.get? q := by
  obtain ⟨_, E⟩ := h.entry
  obtain ⟨σ', lines', P⟩ := h.post
  refine P.same q fun hx => ?_
  rw [E.rdi] at hx
  rcases hx with (hx | hx | hx | hx) | (hx | hx | ⟨i, hi, hx⟩) | ⟨i, hi, hx⟩ | hx
  · exact h4 hx
  · exact h5.1 hx
  · exact h5.2 hx
  · exact h6 hx
  · exact h1 hx
  · exact ProverAsm.Runtime.not_none_of_some h3 hx
  · exact h2 i hi (.inr hx)
  · exact h2 i hi (.inl hx)
  · exact h7 (Nat.lt_of_lt_of_le hx (Call.tcap_out_le hp hrl))

/-- The pool's bytes since `transform`'s entry, at `drain`'s entry. -/
theorem DrainEntry.sinceFacts {o : MachineState} {s0 : MachineData} (E : DrainEntry tileSite c it k S σ s0.dmem o m)
    (h : PoolSite tileSite c it σ s0) (hp : Pre c) (hs : c.PubShared it) :
    SinceFacts c.S c.σ σ c.T c.pool c.wp c.cell c.sc [] c.m0 c.sc.lines m.dmem :=
  since_facts h.two (hp.entryOk h.two hs) (E.mem.since h tileSite_ok hp hs) fun b hb _ _ => by rw [h.live]; exact hb

/-- **A byte that a dispatch reads**, `GLOBAL_PANIC_COUNT`'s, `TOPOLOGY`'s or the pool's but its counts, is at 366 as at
`drain`'s entry. -/
theorem Call.Transposed.shared {s0 : MachineData} (h : c.Transposed it k S σ s0.dmem m st)
    (hS0 : PoolSite tileSite c it σ s0) (hp : Pre c) (hs : c.PubShared it) (hin : c.InlShared it)
    (hS : S + drainFrame + 624 ≤ c.S) (hrl : ¬ ReadsLanes c.T c.a.N c.a.numNtts c.a.start) {q : BitVec 64}
    (hq : InRange c.pool poolBytes q ∨ InRange (addrOf topologyLabel) topoBytes q ∨
      InRange (addrOf globalPanicCountLabel) 8 q) (hm : (c.m0.dmem.get? q).isSome)
    (h5 : ¬ InRange (c.pool + BitVec.ofNat 64 poolCounter) 8 q ∧ ¬ Counts c.pool q) :
    st.data.dmem.get? q = m.dmem.get? q := by
  obtain ⟨_, E⟩ := id h.entry
  have PP := hS0.pool
  have hPB : PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q := by
    rcases hq with hq | hq | hq
    · exact .inl (.inl ⟨hS0.two, .inl hq⟩)
    · exact .inl (.inr (.inl hq))
    · exact .inl (.inr (.inr (.inr (.inr hq))))
  obtain ⟨⟨f1, -, f2⟩, f3, f4⟩ := (E.sinceFacts hS0 hp hs).shared q hPB hm
  have late := E.there.late
  rw [E.rdi] at late
  refine h.core hp hrl f1 f2 f4 (fun hx => f3 (hp.callee_stk hS E.rsp (BarFix.toRet hx)).1) h5 (fun hx => ?_)
    fun hx => (hp.window_off hin hx).1 hPB
  rcases hx with hx | ⟨i, h0, hi, hx⟩
  · obtain ⟨l1, -, l3, l4⟩ := late hS0.two q hx
    rcases hq with hq | hq | hq
    · exact l1 hq
    · exact l3 (.inl hq)
    · exact l4 hq
  · have hA := ProverX64V3Clmul.Runtime.PoolAt.array PP.pool
    have ha : InRange c.wp (workerBytes * c.T) q := by
      have hnw : c.wp.toNat + 24 * c.T ≤ 2 ^ 64 := hA.2
      have hx : InRange (c.wp + BitVec.ofNat 64 (24 * i)) 24 q := hx
      rw [po_in (by decide) (by omega)] at hx
      show InRange c.wp (24 * c.T) q
      rw [NativeRustcX64.Sym.inRange_iff hnw]
      omega
    rcases hq with hq | hq | hq
    · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart PP.workers
        (ProverX64V3Clmul.Runtime.PoolAt.bytes PP.pool).2 hA.2 ha hq
    · exact PP.not_statics ⟨hS0.two, .inr (.inl ha)⟩ (.inl hq)
    · exact PP.not_statics ⟨hS0.two, .inr (.inl ha)⟩ (.inr (.inr hq))

/-- **A byte off the pool's bytes and the stack** is at 366 as at `drain`'s entry. -/
theorem Call.Transposed.far {s0 : MachineData} (h : c.Transposed it k S σ s0.dmem m st)
    (hS0 : PoolSite tileSite c it σ s0) (hp : Pre c) (hs : c.PubShared it)
    (hrl : ¬ ReadsLanes c.T c.a.N c.a.numNtts c.a.start) {q : BitVec 64}
    (h1 : ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q) (h2 : ¬ σ.own q)
    (h3 : ∀ i < c.T, ¬ InScratch (scratchCell (c.sc.tbs i) c.sc.off) (c.sc.lines i) q) (h4 : (m.dmem.get? q).isSome)
    (h5 : ¬ scratch m (S + drainFrame) q) (h6 : ¬ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) :
    st.data.dmem.get? q = m.dmem.get? q := by
  obtain ⟨_, E⟩ := id h.entry
  have hP : ∀ {o : Nat}, o + 8 ≤ 640 → InRange (c.pool + BitVec.ofNat 64 o) 8 q → False := fun ho hx =>
    h1 (.inl (.inl ⟨hS0.two, .inl (BarFix.sub hx ho (by decide))⟩))
  refine h.core hp hrl h2 h3 h4 h5 ⟨fun hx => hP (by decide) hx, fun hx => hx.elim (fun hx => hP (by decide) hx)
    fun hx => hP (by decide) hx⟩ (fun hx => ?_) h6
  rcases hx with hx | ⟨i, h0, hi, hx⟩
  · exact h1 ((E.sinceFacts hS0 hp hs).late q (lateMem_same hS0.since.threads hx)).1
  · refine h1 (.inl (.inl ⟨hS0.two, .inr (.inl ?_)⟩))
    have hnw : c.wp.toNat + 24 * c.T ≤ 2 ^ 64 := (ProverX64V3Clmul.Runtime.PoolAt.array hS0.pool.pool).2
    have hx : InRange (c.wp + BitVec.ofNat 64 (24 * i)) 24 q := hx
    rw [po_in (by decide) (by omega)] at hx
    show InRange c.wp (24 * c.T) q
    rw [NativeRustcX64.Sym.inRange_iff hnw]
    omega

/-- **The bytes of the cut's regions**, but the site's words of the frame, are at 366 as at 305, and are not the
pool's. -/
theorem Call.Transposed.regs_same {s0 : MachineData} (h : c.Transposed it k S σ s0.dmem m st)
    (hS0 : PoolSite tileSite c it σ s0) (hp : Pre c) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hs : c.PubShared it)
    (hin : c.InlShared it) (hc : c.CallerOff it) (hcp : c.CallerPool it) (hS : S + drainFrame + 624 ≤ c.S)
    (hrl : ¬ ReadsLanes c.T c.a.N c.a.numNtts c.a.start) {q : BitVec 64} (hq : InRegions c.regs q ∨ q = it)
    (hw : ¬ tileSite.InWr c.fbase q) :
    st.data.dmem.get? q = s0.dmem.get? q ∧ ¬ InRange c.pool poolBytes q := by
  obtain ⟨_, E⟩ := id h.entry
  have PP := hS0.pool
  have F := E.sinceFacts hS0 hp hs
  obtain ⟨f1, f2, f3⟩ := hp.regs_free hit hin hs hc hq
  have pool : ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q → ¬ InRange c.pool poolBytes q :=
    fun h1 hx => h1 (.inl (.inl ⟨hS0.two, .inl hx⟩))
  have go : ¬ InRange c.pool poolBytes q → st.data.dmem.get? q = m.dmem.get? q →
      st.data.dmem.get? q = s0.dmem.get? q ∧ ¬ InRange c.pool poolBytes q := fun h1 h2 =>
    ⟨h2.trans (E.mem.same q fun hx => hx.elim hw h1), h1⟩
  -- off the stack
  have off1 : ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q → ¬ c.σ.own q → ¬ scratchRet c.m0 c.S q →
      st.data.dmem.get? q = s0.dmem.get? q ∧ ¬ InRange c.pool poolBytes q := fun h1 h2 h3 => by
    obtain ⟨g1, g2, g3⟩ := F.off q h3 h2 f3 (by rwa [List.append_nil])
    exact go (pool h1) (h.far hS0 hp hs hrl h1 g1 g2 g3
      (fun hx => h3 (hp.callee_stk hS E.rsp (BarFix.toRet hx)).1) f1)
  -- an argument's region
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, hntt, hrdx, -, -, -, -, -, -, -, -, hr8, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, hR, -, -, -, hSA, -⟩ := hp.pre
  have hl : c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++ tableRegions transformTables =
      (reg c.m0 .rdi, 48) :: (c.a.win, windowBytes) :: (c.a.w, 8 * (c.a.windowRows * c.a.numNtts)) ::
        (c.a.src, 32) :: ((c.a.msgPtr, 8 * c.a.msg.length) :: (nttRegions (reg c.m0 .rsi) ev tb c.a.N ++
          tableRegions transformTables)) := by
    simp only [TransformArgs.regions, List.cons_append, List.nil_append]
  have arg : ∀ r', r' ∈ (reg c.m0 .rdi, 48) :: (c.a.win, windowBytes) ::
      (c.a.w, 8 * (c.a.windowRows * c.a.numNtts)) :: (c.a.src, 32) :: ((c.a.msgPtr, 8 * c.a.msg.length) ::
        (nttRegions (reg c.m0 .rsi) ev tb c.a.N ++ tableRegions transformTables)) → InRange r'.1 r'.2 q →
      st.data.dmem.get? q = s0.dmem.get? q ∧ ¬ InRange c.pool poolBytes q := fun r' hr' hx => by
    have hr' : r' ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++ tableRegions transformTables := by
      rw [hl]
      exact hr'
    obtain ⟨g1, g2, -⟩ := region_off hp hR hr' hx
    exact off1 (fun hP => (hSA.2.2.2.1 q hP).2.2.2 ⟨r', List.mem_append_right _ hr', hx⟩) g2 g1
  rcases hq with ⟨r, hr, hx⟩ | rfl
  · simp only [Call.regs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · by_cases ha : InRange (off (rspOf c.m0) 8) 8 q
      · exact off1 (hcp.arg q ha) (harg q ha).1 (harg q ha).2
      · -- the frame
        obtain ⟨g1, g2, g3, g4⟩ := hp.geo
        have hfr : InRange c.fbase 632 q := by
          have hx : (q - c.fbase).toNat < 640 := hx
          have ha : ¬ (q - (rspOf c.m0 + BitVec.ofNat 64 8)).toNat < 8 := ha
          show (q - c.fbase).toNat < 632
          rw [BitVec.toNat_sub, g4] at hx ⊢
          rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at ha
          have := q.isLt
          have := (rspOf c.m0).isLt
          omega
        have hst := hp.fr_stk hfr
        obtain ⟨o1, -, -, o4, o5⟩ := hS0.stack_off hp hs hst
        have hlow : c.fbase.toNat + 8 ≤ q.toNat := by
          refine Nat.le_of_not_lt fun hlt => hw (tileSite_ok.slotWr ?_)
          have hB : c.fbase.toNat + 632 ≤ 2 ^ 64 := hp.fr_nw
          rw [NativeRustcX64.Sym.inRange_iff hB] at hfr
          rw [NativeRustcX64.Sym.inRange_iff (by omega)]
          omega
        refine go (fun hx => o1 ⟨hS0.two, .inl hx⟩) (h.far hS0 hp hs hrl
          (fun hP => (hSA.2.2.2.1 q hP).1 hst) o4 o5 (E.mem.kept q (hS0.stk q hst)) (fun hx => ?_) f1)
        have := (hp.callee_stk hS E.rsp (BarFix.toRet hx)).2
        omega
    · refine arg _ (List.mem_cons_of_mem _ List.mem_cons_self) ?_
      show InRange c.a.win windowBytes q
      rw [← hrdx]
      exact Nat.lt_of_lt_of_le hx (by decide : 33 ≤ windowBytes)
    · exact arg (reg c.m0 .rsi, nttBytes) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
          (by simp [nttRegions]))))))) hx
    · rw [hr8] at hx
      exact arg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hx
    · exact arg _ List.mem_cons_self hx
    · -- `TOPOLOGY`
      have hn : ¬ InRange c.pool poolBytes q := fun hP => PP.not_statics ⟨hS0.two, .inl hP⟩ (.inl hx)
      refine go hn (h.shared hS0 hp hs hin hS hrl (.inr (.inl hx)) f3
        ⟨fun hx => hn (BarFix.sub hx (by decide) (by decide)), fun hx => hx.elim
          (fun hx => hn (BarFix.sub hx (by decide) (by decide))) fun hx => hn (BarFix.sub hx (by decide) (by decide))⟩)
  · exact off1 hcp.it hit.2.1 hc.itStack

/-- **The pool's words at 366** are those of the end of a wait. -/
theorem Call.Transposed.waitEnd {s0 : MachineData} (h : c.Transposed it k S σ s0.dmem m st)
    (hS0 : PoolSite tileSite c it σ s0) (hp : Pre c) (hs : c.PubShared it) (hin : c.InlShared it)
    (hS : S + drainFrame + 624 ≤ c.S) (hrl : ¬ ReadsLanes c.T c.a.N c.a.numNtts c.a.start) :
    WaitEnd c.pool st.data.dmem := by
  obtain ⟨_, E⟩ := id h.entry
  have PP := hS0.pool
  have hpa := PP.pool
  have hP0 : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem := hp.pre.2.2.2.1
  have hp0 := (hP0.1.2.1 hS0.two).pool
  have hnw : c.pool.toNat + 640 ≤ 2 ^ 64 := (ProverX64V3Clmul.Runtime.PoolAt.bytes hpa).2
  have word : ∀ {o n v : Nat}, 392 ≤ o ∧ o + n ≤ 640 → WordAt m.dmem (c.pool + BitVec.ofNat 64 o) n v →
      WordAt st.data.dmem (c.pool + BitVec.ofNat 64 o) n v := fun {o n v} ho hw => hw.of_agree fun i hi => by
    rw [po_off]
    have hin' : InRange c.pool poolBytes (c.pool + BitVec.ofNat 64 (o + i)) :=
      ProverX64V3Clmul.Runtime.inRange_add (by decide) (by show o + i < 640; omega)
    have hno : ∀ {x : Nat}, x + 8 ≤ 392 →
        ¬ InRange (c.pool + BitVec.ofNat 64 x) 8 (c.pool + BitVec.ofNat 64 (o + i)) := fun hx hq => by
      rw [po_in (by decide) (by omega), po_add (by omega)] at hq
      omega
    refine h.shared hS0 hp hs hin hS hrl (.inl hin')
      (BarFix.mapped (ProverX64V3Clmul.Runtime.PoolAt.bytes hp0).1 hin')
      ⟨hno (by decide), fun hx => hx.elim (hno (by decide)) (hno (by decide))⟩
  have h5 : WordAt m.dmem (c.pool + BitVec.ofNat 64 poolPanicLock) 5 0 :=
    ProverX64V3Clmul.Runtime.wordAt_pool E.mem.pool (by decide)
      (fun j hj => by unfold ProverX64V3Clmul.Runtime.PubOff poolPanicLock; omega) hpa.2.2.2.2.2.1
  have h5 := word (o := poolPanicLock) (by decide) h5
  refine ⟨word (o := poolDispatchLock) (by decide) E.mem.lock, ?_, ?_, word (o := poolPanicPayload) (by decide)
    (ProverX64V3Clmul.Runtime.wordAt_pool E.mem.pool (by decide)
      (fun j hj => by unfold ProverX64V3Clmul.Runtime.PubOff poolPanicPayload; omega) hpa.2.2.2.2.2.2.1), ?_⟩
  · have := ProverX64V3Clmul.Runtime.WordAt.zero_sub h5 (o := 0) (m := 4) (by decide)
    rwa [BitVec.add_zero] at this
  · have := ProverX64V3Clmul.Runtime.WordAt.zero_sub h5 (o := 4) (m := 1) (by decide)
    rwa [po_off] at this
  · -- no thread panics
    have h0 : WordAt s0.dmem (addrOf globalPanicCountLabel) 8 0 := ProverX64V3Clmul.Runtime.PoolAt.noPanic hpa
    refine h0.of_agree fun i hi => ?_
    have hG : InRange (addrOf globalPanicCountLabel) 8 (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) :=
      ProverX64V3Clmul.Runtime.inRange_add (by decide) hi
    have hn : ¬ InRange c.pool poolBytes (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) := fun hP =>
      PP.not_statics ⟨hS0.two, .inl hP⟩ (.inr (.inr hG))
    have sub : ∀ {o : Nat}, o + 8 ≤ 640 → ¬ InRange (c.pool + BitVec.ofNat 64 o) 8
        (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) := fun ho hx => hn (BarFix.sub hx ho (by decide))
    refine (h.shared hS0 hp hs hin hS hrl (.inr (.inr hG))
      ((ProverX64V3Clmul.Runtime.PoolAt.noPanic hp0).1 i hi)
      ⟨sub (by decide), fun hx => hx.elim (sub (by decide)) (sub (by decide))⟩).trans
      (E.mem.far tileSite_ok hp (fun hq => (hS0.stack_off hp hs hq).2.1 (.inr (.inr hG))) hn)

end

section
variable [Host] {k kt kr ka kf S : Nat} {c : Call} {Sc : Nat} {it : BitVec 64}

/-- **From the end of the pool's wait to `c425`**, `s` the state at 305. -/
theorem Call.Transposed.at425 {σ : RtState} {m : MachineData} {s st : MachineState}
    (h : c.Transposed it k S σ s.data.dmem m st) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k)
    (hp : Pre c) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hs : c.PubShared it)
    (hin : c.InlShared it) (hc : c.CallerOff it) (hcp : c.CallerPool it) (hS : S + drainFrame + 624 ≤ c.S)
    {g : Nat → BitVec 64}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c305 (c.PoolT Sc it) g s (rtRel c.σ.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      At2 k c.m0 fsz c.Out (fun _ _ => False) c425 (c.TiledAt it) g st' (rtRel c.RtGone) ∧
        Released c.pool st.data.dmem st'.data.dmem) st := by
  obtain ⟨s0, he, hS0⟩ := id h.site
  have h' : c.Transposed it k S σ s0.dmem m st := by
    rw [he]
    exact h
  obtain ⟨_, E⟩ := id h'.entry
  have hT := hA.p.1
  have hrl := hT.plan.noLanes
  have PP := hS0.pool
  have hB : c.fbase.toNat + 632 ≤ 2 ^ 64 := hp.fr_nw
  have h17 : g 17 = c.fbase := by
    show g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  obtain ⟨σ', lines', P⟩ := id h.post
  -- the registers at the end of the wait
  have hout : k + tileSite.ret + tileSite.out = k + 366 := Nat.add_assoc k 347 19
  obtain ⟨hsp, haft, hdf⟩ := tileSite_ok.at_out hk h.regs (by rw [hout]; exact h.pc)
  have haft : ∀ r ∈ [Reg64.rbx, .rbp], reg st.data r = reg m r := haft
  have hsp : rspOf st.data = c.fbase + 8#64 := by rw [hsp, E.rsp]
  have hbx : reg st.data .rbx = c.pool := (haft _ List.mem_cons_self).trans E.pool
  have hbp : reg st.data .rbp = g 25 := by
    refine (haft _ (List.mem_cons_of_mem _ List.mem_cons_self)).trans (BitVec.eq_of_toNat_eq ?_)
    have e : (reg m .rbp).toNat = c.floorN := E.regs
    rw [e]
    exact hT.plan.floor.symm
  -- a byte of the frame at 366, as at `drain`'s entry
  have fr : ∀ o, 8 ≤ o → o < 632 →
      st.data.dmem.get? (c.fbase + BitVec.ofNat 64 o) = m.dmem.get? (c.fbase + BitVec.ofNat 64 o) := fun o h8 ho => by
    have hfr : InRange c.fbase 632 (c.fbase + BitVec.ofNat 64 o) :=
      ProverX64V3Clmul.Runtime.inRange_add (by decide) ho
    have hst := hp.fr_stk hfr
    obtain ⟨-, -, -, o4, o5⟩ := hS0.stack_off hp hs hst
    refine h'.far hS0 hp hs hrl (fun hP => ((hp.entryOk hS0.two hs).shared.2.2.2.1 _ hP).1 hst) o4 o5
      (E.mem.kept _ (hS0.stk _ hst)) (fun hx => ?_) fun hx => (hp.window_off hin hx).2 hst
    have := (hp.callee_stk hS E.rsp (BarFix.toRet hx)).2
    rw [po_add (by omega)] at this
    omega
  have fw : ∀ {o v : Nat}, 8 ≤ o ∧ o + 8 ≤ 632 → WordAt m.dmem (c.fbase + BitVec.ofNat 64 o) 8 v →
      WordAt st.data.dmem (c.fbase + BitVec.ofNat 64 o) 8 v := fun ho hw => hw.of_agree fun i hi => by
    rw [po_off]
    exact fr _ (by omega) (by omega)
  -- `start` at `128(%rsp)`
  have h136 : WordAt st.data.dmem (c.fbase + BitVec.ofNat 64 136) 8 (g 2).toNat := by
    refine fw (by decide) (ProverAsm.Runtime.wordAt_of_digits (g 2).isLt fun i hi => ?_)
    have h1 := hA.m.known ⟨0, 136, 8, .var 2⟩ (by decide +kernel) i hi
    have h0 : (c305.regions g)[0]? = some (g 17, fsz + 8) := rfl
    rw [ProverX64V3Clmul.Ntt.Transpose.env_byte (C := c305) (d := s.data) h0, h17] at h1
    have h1 : s.data.dmem.get? (c.fbase + BitVec.ofNat 64 (136 + i)) =
        some (NativeRustcX64.Sym.byteOf (g 2) i) := h1
    rw [po_off, E.mem.same _ fun hx => ?_, he, h1, NativeRustcX64.Sym.byteOf, Nat.pow_mul]
    rcases hx with hx | hx
    · exact tp_word_off hp (by omega) hx
    · exact (hS0.stack_off hp hs (hp.fr_stk (ProverX64V3Clmul.Runtime.inRange_add (by decide) (by omega)))).1
        ⟨hS0.two, .inl hx⟩
  -- nothing of the entry's memory is gone but what the closure may release
  have hgone : KeptOff c.RtGone s.data.dmem st.data.dmem := fun q hn hm => by
    have hm1 : (m.dmem.get? q).isSome := E.mem.kept q (by rw [he]; exact hm)
    refine P.kept q (fun hx => ?_) hm1
    rcases hx with hx | hx | hx
    · rcases hS0.since.own q hx with (hx | hx | hx) | ⟨_, hx, -⟩
      · exact hn (.inl hx)
      · exact hn (.inr (.inl hx))
      · exact hn (.inr (.inr hx))
      · exact absurd hx List.not_mem_nil
    · exact ProverAsm.Runtime.not_none_of_some hm1 hx
    · exact hn (.inr (.inr hx))
  -- the walk's memory
  have hwf : (poEnv c.fbase c.pool st.data).WFRo := by
    have hw0 : (poEnv c.fbase c.pool s0).WFRo := by
      refine poEnv_wf hS0.two PP hp.fr_nw (fun i hi => hS0.stk _ (hp.fr_stk ?_))
        (hp.entryOk hS0.two hs).shared.2.2.1 hp.sharedApart.1 fun q hq => ?_
      · exact ProverX64V3Clmul.Runtime.inRange_add (by decide) hi
      · have ho := hS0.stack_off hp hs (hp.fr_stk hq)
        exact ⟨ho.1, ho.2.1⟩
    refine ⟨hw0.noWrap, fun r b n hb j hj => ?_, hw0.disjointOf⟩
    have hm0 := hw0.mapped r b n hb j hj
    have hm1 : (m.dmem.get? (b + BitVec.ofNat 64 j)).isSome := E.mem.kept _ hm0
    have F := E.sinceFacts hS0 hp hs
    refine P.kept _ (fun hx => ?_) hm1
    have ho : ¬ σ.own (b + BitVec.ofNat 64 j) ∧ ∀ i < c.T,
        ¬ InScratch (scratchCell (c.sc.tbs i) c.sc.off) (c.sc.lines i) (b + BitVec.ofNat 64 j) := by
      have hb : ([(c.fbase, 632), (addrOf poolLabel, poolStaticBytes), (addrOf globalPanicCountLabel, 8),
        (c.pool, poolBytes)] : List (BitVec 64 × Nat))[r]? = some (b, n) := hb
      have hmem := List.mem_of_getElem? hb
      have hbj : InRange b n (b + BitVec.ofNat 64 j) := ProverAsm.Runtime.inRange_ofLt hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      have far := E.there.far
      rw [E.rdi] at far
      rcases hmem with hr | hr | hr | hr <;> cases hr
      · obtain ⟨-, -, -, o4, o5⟩ := hS0.stack_off hp hs (hp.fr_stk hbj)
        exact ⟨o4, o5⟩
      · obtain ⟨⟨o1, -, o2⟩, -⟩ := far _ (.inr (.inl (.inr (.inl hbj))))
        exact ⟨o1, o2⟩
      · obtain ⟨⟨o1, -, o2⟩, -⟩ := far _ (.inr (.inr (.inl hbj)))
        exact ⟨o1, o2⟩
      · obtain ⟨⟨o1, -, o2⟩, -⟩ := far _ (.inl ⟨hS0.two, .inl hbj⟩)
        exact ⟨o1, o2⟩
    rcases hx with hx | hx | ⟨i, hi, hx⟩
    · exact ho.1 hx
    · exact ProverAsm.Runtime.not_none_of_some hm1 hx
    · exact ho.2 i hi (.inr hx)
  have own : ∀ q, InRegions c.regs q ∨ q = it → ¬ c.σ.own q := by
    rintro q (hq | rfl)
    · exact (hp.regs_off harg hS hq).1
    · exact hit.2.1
  refine (tile_join hk hwf h.pc hsp hbx (fw (by decide) (E.mem.lockw 104 rfl)) (fw (by decide) E.mem.itw) h136
    (h'.waitEnd hS0 hp hs hin hS hrl)).mono fun st' ⟨p1, p2, p3, p4, p5, p6, hrel⟩ => ⟨?_, hrel⟩
  have hA' : At2 k c.m0 fsz c.Out (fun _ _ => False) (tpCut 305 c305.ret regsT) (c.PoolT Sc it) g s
      (rtRel c.σ.own) := by
    rw [← c305_cut]
    exact hA
  refine Call.at425_of hp hA' hT p1 p2 p4 (p6.trans hbp) p5 (p3.trans hdf)
    (fun q hn hm => hrel.kept q (hgone q hn hm)) (fun q hq => hp.regs_gone hit hin hs hc (own q hq) hq)
    fun q hq hw => ?_
  obtain ⟨e1, e2⟩ := h'.regs_same hS0 hp hit harg hs hin hc hcp hS hrl hq hw
  rw [hrel.far q e2, e1, he]

/-- **`transform`'s transpose on the pool's path, to the gathered passes' call**: from 305 through the dispatch, the
wait (`Call.Transposed`, at `st`) and the locks' release to 438, before the call of `__tls_get_addr@PLT` runs, or past
the passes (820). -/
theorem Call.PoolT.to438 (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k)
    (hkt : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0.code kt)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (hp : Pre c) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hSc : Sc + 624 ≤ c.S)
    (hsh : c.OffShared it) (hs : c.PubShared it) (hv : c.TpShared it) (hin : c.InlShared it) (ht : c.ScratchTls it)
    (hc : c.CallerOff it) (hcp : c.CallerPool it) (hS : S + drainFrame + 624 ≤ c.S) (hroom : c.rt.budget + 304 ≤ S)
    (hd : DrainSpecMachine c.rt S c.cell c.sc.off) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c305 (c.PoolT Sc it) g s (rtRel c.σ.own)) :
    Eventually (step1 Host.exe) (fun s' => AtStop s' ∨ ∃ (σ : RtState) (m : MachineData) (st st1 : MachineState),
      c.Transposed it k S σ s.data.dmem m st ∧
      Released c.pool st.data.dmem st1.data.dmem ∧
      ((c.a.start < planDeepStart c.T c.a.N c.a.numNtts c.a.start ∧ c.LandsR k c.RtGone c438t (c.TiledAt it) s') ∨
        (planDeepStart c.T c.a.N c.a.numNtts c.a.start ≤ c.a.start ∧ c.LandsR k c.RtGone c820t (c.TiledAt it) s')) ∧
      Kept st1.data.dmem s'.data.dmem ∧ SameOutside st1.data.dmem s'.data.dmem (c.WD it)) s := by
  refine (Call.PoolT.transposed hk hkt hkr hka hkf hp hSc hsh hs hv hin ht hS hroom hd hA).bind fun st h => ?_
  rcases h with h | ⟨σ, m, h⟩
  · exact .done _ (.inl h)
  refine (h.at425 hk hp hit harg hs hin hc hcp hS hA).bind fun st1 ⟨h1, h2⟩ => ?_
  exact (Call.s425 hp hk ⟨g, h1⟩).mono fun s' h' => .inr ⟨σ, m, st, st1, h, h2, h'⟩

end

end

#guard_axioms Call.Transposed.waitEnd
#guard_axioms Call.Transposed.at425
#guard_axioms Call.PoolT.to438

end ProverX64V3Clmul.Ntt.Transform
