module

public import ProverX64V3Clmul.Ntt.Transform.PoJoin
public import ProverX64V3Clmul.Ntt.Transform.PoQuiet
public import ProverAsm.Runtime.PoolCarry
import ProverAsm.Heavy

/-!
# `transform`'s sites on the pool: memory at the end of the site's wait

- `Call.WaitSame`: what each dispatch gives: a byte that neither the pool's threads nor the claims write is as at
`drain`'s entry. `W` is what the claims write.
- `Call.WaitSame.shared`, `Call.WaitSame.far`: the bytes that a dispatch reads, and the bytes off the pool's.
- `Call.WaitSame.frame`, `DrainEntry.env_wf`: the frame, and the memory of the walk that releases the locks.
- `Call.WaitSame.waitEnd`: the pool's words are `WaitEnd`'s, which the release of the locks needs.
- `Call.WaitSame.words`: after the release they are a ready pool's (`PoolWords`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

set_option Elab.async false

@[expose] public section

/-- **A byte that neither the pool's threads nor the claims write** is in `d` as at `drain`'s entry `m`: the runtime at
`σ`, the workers' lines `ls`, a claim's stack of `S` bytes, the claims' writes `W`. -/
def Call.WaitSame [Kraken.Labels] (c : Call) (S : Nat) (σ : RtState) (ls : Nat → BitVec 64 × Nat) (W : BitVec 64 → Prop)
    (m : MachineData) (d : DataMem) : Prop :=
  ∀ q, ¬ σ.own q → (∀ i < c.T, ¬ InScratch (scratchCell (c.sc.tbs i) c.sc.off) (ls i) q) → (m.dmem.get? q).isSome →
    ¬ scratch m (S + drainFrame) q →
    ¬ InRange (c.pool + BitVec.ofNat 64 poolCounter) 8 q ∧ ¬ Counts c.pool q → ¬ LateFree σ c.wp c.T c.sc.tbs q →
    ¬ W q → d.get? q = m.dmem.get? q

end

public section

variable [Host] {X : PubSite} {k S : Nat} {c : Call} {it : BitVec 64} {σ : RtState} {ls : Nat → BitVec 64 × Nat}
  {m0 m : MachineData} {o : MachineState} {W : BitVec 64 → Prop} {d d' : DataMem}

/-- The pool's bytes since `transform`'s entry, at `drain`'s entry. -/
theorem DrainEntry.sinceFacts (E : DrainEntry X c it k S ls σ m0.dmem o m) (h : PoolSite X c it ls σ m0) (hX : X.Ok)
    (hp : Pre c) (hs : c.PubShared it) :
    SinceFacts c.S c.σ σ c.T c.pool c.wp c.cell c.sc [] c.m0 ls m.dmem :=
  since_facts h.two (hp.entryOk h.two hs) (E.mem.since h hX hp hs) fun b hb h1 _ => h.live b hb h1

/-- **A byte that a dispatch reads**, `GLOBAL_PANIC_COUNT`'s, `TOPOLOGY`'s or the pool's but its counts, is as at
`drain`'s entry. -/
theorem Call.WaitSame.shared (h : c.WaitSame S σ ls W m d) (E : DrainEntry X c it k S ls σ m0.dmem o m)
    (hS0 : PoolSite X c it ls σ m0) (hX : X.Ok) (hp : Pre c) (hs : c.PubShared it) (hS : S + drainFrame + 624 ≤ c.S)
    (hW : ∀ q, PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q → ¬ W q) {q : BitVec 64}
    (hq : InRange c.pool poolBytes q ∨ InRange (addrOf topologyLabel) topoBytes q ∨
      InRange (addrOf globalPanicCountLabel) 8 q) (hm : (c.m0.dmem.get? q).isSome)
    (h5 : ¬ InRange (c.pool + BitVec.ofNat 64 poolCounter) 8 q ∧ ¬ Counts c.pool q) :
    d.get? q = m.dmem.get? q := by
  have PP := hS0.pool
  have hPB : PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q := by
    rcases hq with hq | hq | hq
    · exact .inl (.inl ⟨hS0.two, .inl hq⟩)
    · exact .inl (.inr (.inl hq))
    · exact .inl (.inr (.inr (.inr (.inr hq))))
  obtain ⟨⟨f1, -, f2⟩, f3, f4⟩ := (E.sinceFacts hS0 hX hp hs).shared q hPB hm
  have late := E.there.late
  rw [E.rdi] at late
  refine h q f1 f2 f4 (fun hx => f3 (hp.callee_stk hS E.rsp (BarFix.toRet hx)).1) h5 (fun hx => ?_)
    (hW q hPB)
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

/-- **A byte off the pool's bytes, the stack and the claims' writes** is as at `drain`'s entry. -/
theorem Call.WaitSame.far (h : c.WaitSame S σ ls W m d) (E : DrainEntry X c it k S ls σ m0.dmem o m)
    (hS0 : PoolSite X c it ls σ m0) (hX : X.Ok) (hp : Pre c) (hs : c.PubShared it) {q : BitVec 64}
    (h1 : ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q) (h2 : ¬ σ.own q)
    (h3 : ∀ i < c.T, ¬ InScratch (scratchCell (c.sc.tbs i) c.sc.off) (ls i) q) (h4 : (m.dmem.get? q).isSome)
    (h5 : ¬ scratch m (S + drainFrame) q) (h6 : ¬ W q) : d.get? q = m.dmem.get? q := by
  have hP : ∀ {o : Nat}, o + 8 ≤ 640 → InRange (c.pool + BitVec.ofNat 64 o) 8 q → False := fun ho hx =>
    h1 (.inl (.inl ⟨hS0.two, .inl (BarFix.sub hx ho (by decide))⟩))
  refine h q h2 h3 h4 h5 ⟨fun hx => hP (by decide) hx, fun hx => hx.elim (fun hx => hP (by decide) hx)
    fun hx => hP (by decide) hx⟩ (fun hx => ?_) h6
  rcases hx with hx | ⟨i, h0, hi, hx⟩
  · exact h1 ((E.sinceFacts hS0 hX hp hs).late q (lateMem_same hS0.since.threads hx)).1
  · refine h1 (.inl (.inl ⟨hS0.two, .inr (.inl ?_)⟩))
    have hnw : c.wp.toNat + 24 * c.T ≤ 2 ^ 64 := (ProverX64V3Clmul.Runtime.PoolAt.array hS0.pool.pool).2
    have hx : InRange (c.wp + BitVec.ofNat 64 (24 * i)) 24 q := hx
    rw [po_in (by decide) (by omega)] at hx
    show InRange c.wp (24 * c.T) q
    rw [NativeRustcX64.Sym.inRange_iff hnw]
    omega

/-- **A byte of the frame**, above `drain`'s return address, is as at `drain`'s entry. -/
theorem Call.WaitSame.frame (h : c.WaitSame S σ ls W m d) (E : DrainEntry X c it k S ls σ m0.dmem o m)
    (hS0 : PoolSite X c it ls σ m0) (hX : X.Ok) (hp : Pre c) (hs : c.PubShared it) (hS : S + drainFrame + 624 ≤ c.S)
    (hW : ∀ q, scratchRet c.m0 c.S q → ¬ W q) {i : Nat} (h8 : 8 ≤ i) (hi : i < 632) :
    d.get? (c.fbase + BitVec.ofNat 64 i) = m.dmem.get? (c.fbase + BitVec.ofNat 64 i) := by
  have hB : c.fbase.toNat + 632 ≤ 2 ^ 64 := hp.fr_nw
  have hst := hp.fr_stk (ProverX64V3Clmul.Runtime.inRange_add (a := c.fbase) (n := 632) (by decide) hi)
  obtain ⟨-, -, -, o4, o5⟩ := hS0.stack_off hp hs hst
  refine h.far E hS0 hX hp hs (fun hP => ((hp.entryOk hS0.two hs).shared.2.2.2.1 _ hP).1 hst) o4 o5
    (E.mem.kept _ (hS0.stk _ hst)) (fun hx => ?_) (hW _ hst)
  have := (hp.callee_stk hS E.rsp (BarFix.toRet hx)).2
  rw [po_add (by omega)] at this
  omega

/-- **The memory of the release's walk**, at the end of the wait. -/
theorem DrainEntry.env_wf (E : DrainEntry X c it k S ls σ m0.dmem o m) (hS0 : PoolSite X c it ls σ m0)
    (hp : Pre c) (hs : c.PubShared it) {st : MachineState} (hk : KeptOff (RtMem σ c.T ls m.dmem) m.dmem st.data.dmem) :
    (poEnv c.fbase c.pool st.data).WFRo := by
  have PP := hS0.pool
  have hw0 : (poEnv c.fbase c.pool m0).WFRo := by
    refine poEnv_wf hS0.two PP hp.fr_nw (fun i hi => hS0.stk _ (hp.fr_stk ?_))
      (hp.entryOk hS0.two hs).shared.2.2.1 hp.sharedApart.1 fun q hq => ?_
    · exact ProverX64V3Clmul.Runtime.inRange_add (by decide) hi
    · have ho := hS0.stack_off hp hs (hp.fr_stk hq)
      exact ⟨ho.1, ho.2.1⟩
  refine ⟨hw0.noWrap, fun r b n hb j hj => ?_, hw0.disjointOf⟩
  have hm0 := hw0.mapped r b n hb j hj
  have hm1 : (m.dmem.get? (b + BitVec.ofNat 64 j)).isSome := E.mem.kept _ hm0
  refine hk _ (fun hx => ?_) hm1
  have ho : ¬ σ.own (b + BitVec.ofNat 64 j) ∧ ∀ i < c.T,
      ¬ InScratch (scratchCell (c.sc.tbs i) c.sc.off) (ls i) (b + BitVec.ofNat 64 j) := by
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

/-- **The pool's words at the end of the wait** are those that the release needs. -/
theorem Call.WaitSame.waitEnd (h : c.WaitSame S σ ls W m d) (E : DrainEntry X c it k S ls σ m0.dmem o m)
    (hS0 : PoolSite X c it ls σ m0) (hX : X.Ok) (hp : Pre c) (hs : c.PubShared it) (hS : S + drainFrame + 624 ≤ c.S)
    (hW : ∀ q, PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q → ¬ W q) : WaitEnd c.pool d := by
  have PP := hS0.pool
  have hpa := PP.pool
  have hP0 : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem := hp.pre.2.2.2.1
  have hp0 := (hP0.1.2.1 hS0.two).pool
  have hnw : c.pool.toNat + 640 ≤ 2 ^ 64 := (ProverX64V3Clmul.Runtime.PoolAt.bytes hpa).2
  have word : ∀ {o n v : Nat}, 392 ≤ o ∧ o + n ≤ 640 → WordAt m.dmem (c.pool + BitVec.ofNat 64 o) n v →
      WordAt d (c.pool + BitVec.ofNat 64 o) n v := fun {o n v} ho hw => hw.of_agree fun i hi => by
    rw [po_off]
    have hin' : InRange c.pool poolBytes (c.pool + BitVec.ofNat 64 (o + i)) :=
      ProverX64V3Clmul.Runtime.inRange_add (by decide) (by show o + i < 640; omega)
    have hno : ∀ {x : Nat}, x + 8 ≤ 392 →
        ¬ InRange (c.pool + BitVec.ofNat 64 x) 8 (c.pool + BitVec.ofNat 64 (o + i)) := fun hx hq => by
      rw [po_in (by decide) (by omega), po_add (by omega)] at hq
      omega
    refine h.shared E hS0 hX hp hs hS hW (.inl hin')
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
    have h0 : WordAt m0.dmem (addrOf globalPanicCountLabel) 8 0 := ProverX64V3Clmul.Runtime.PoolAt.noPanic hpa
    refine h0.of_agree fun i hi => ?_
    have hG : InRange (addrOf globalPanicCountLabel) 8 (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) :=
      ProverX64V3Clmul.Runtime.inRange_add (by decide) hi
    have hn : ¬ InRange c.pool poolBytes (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) := fun hP =>
      PP.not_statics ⟨hS0.two, .inl hP⟩ (.inr (.inr hG))
    have sub : ∀ {o : Nat}, o + 8 ≤ 640 → ¬ InRange (c.pool + BitVec.ofNat 64 o) 8
        (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) := fun ho hx => hn (BarFix.sub hx ho (by decide))
    refine (h.shared E hS0 hX hp hs hS hW (.inr (.inr hG))
      ((ProverX64V3Clmul.Runtime.PoolAt.noPanic hp0).1 i hi)
      ⟨sub (by decide), fun hx => hx.elim (sub (by decide)) (sub (by decide))⟩).trans
      (E.mem.far hX hp (fun hq => (hS0.stack_off hp hs hq).2.1 (.inr (.inr hG))) hn)

/-- **The pool's words after the release** are those of a ready pool. -/
theorem Call.WaitSame.words (h : c.WaitSame S σ ls W m d) (E : DrainEntry X c it k S ls σ m0.dmem o m)
    (hS0 : PoolSite X c it ls σ m0) (hX : X.Ok) (hp : Pre c) (hs : c.PubShared it) (hS : S + drainFrame + 624 ≤ c.S)
    (hW : ∀ q, PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q → ¬ W q)
    (hw : ∃ j, Waited (reg m .rdi) j d) (hrel : Released c.pool d d') : PoolWords c.pool c.wp c.T d' := by
  have PP := hS0.pool
  have hnw : c.pool.toNat + 640 ≤ 2 ^ 64 := (ProverX64V3Clmul.Runtime.PoolAt.bytes PP.pool).2
  have hPR : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem := hp.pre.2.2.2.1
  have hp0 := (hPR.1.2.1 hS0.two).pool
  have inP : ∀ i < 640, InRange c.pool poolBytes (c.pool + BitVec.ofNat 64 i) := fun i hi =>
    ProverX64V3Clmul.Runtime.inRange_add (by decide) hi
  have some : ∀ i < 640, (c.m0.dmem.get? (c.pool + BitVec.ofNat 64 i)).isSome := fun i hi =>
    BarFix.mapped (ProverX64V3Clmul.Runtime.PoolAt.bytes hp0).1 (inP i hi)
  have w0 := PP.words
  have byte : ∀ i < 640, ¬ (536 ≤ i ∧ i < 540 ∨ 544 ≤ i ∧ i < 548 ∨ 552 ≤ i ∧ i < 560) → 392 ≤ i ∧ (i < 512 ∨ 540 ≤ i) →
      d'.get? (c.pool + BitVec.ofNat 64 i) = m0.dmem.get? (c.pool + BitVec.ofNat 64 i) := fun i hi hn h1 => by
    have hno : ∀ {x : Nat}, x + 8 ≤ 392 →
        ¬ InRange (c.pool + BitVec.ofNat 64 x) 8 (c.pool + BitVec.ofNat 64 i) := fun hx hq => by
      rw [po_in (by decide) (by omega), po_add (by omega)] at hq
      omega
    refine (hrel.pool i hi hn).trans ((h.shared E hS0 hX hp hs hS hW (.inl (inP i hi))
      (some i hi)
      ⟨hno (by decide), fun hx => hx.elim (hno (by decide)) (hno (by decide))⟩).trans (E.mem.pool i hi ?_))
    unfold ProverX64V3Clmul.Runtime.PubOff
    omega
  have word : ∀ {o n v : Nat}, 560 ≤ o ∧ o + n ≤ 640 → WordAt m0.dmem (c.pool + BitVec.ofNat 64 o) n v →
      WordAt d' (c.pool + BitVec.ofNat 64 o) n v := fun ho hw => hw.of_agree fun i hi => by
    rw [po_off]
    exact byte _ (by omega) (by omega) (by omega)
  -- a lock: its futex word is written, its poison byte is not
  have lock : ∀ {o : Nat}, o = 536 ∨ o = 544 → WordAt d' (c.pool + BitVec.ofNat 64 o) 4 0 →
      WordAt m0.dmem (c.pool + BitVec.ofNat 64 o) 5 0 → WordAt d' (c.pool + BitVec.ofNat 64 o) 5 0 := fun ho h1 h2 =>
    ProverX64V3Clmul.Runtime.wordAt_zero_iff.mpr fun i hi => by
      by_cases h4 : i < 4
      · exact ProverX64V3Clmul.Runtime.wordAt_zero_iff.mp h1 i h4
      · have := ProverX64V3Clmul.Runtime.wordAt_zero_iff.mp h2 i hi
        rw [po_off] at this ⊢
        exact (byte _ (by omega) (by omega) (by omega)).trans this
  obtain ⟨w1, w2, -, w4, w5, -⟩ := w0
  obtain ⟨j, hw, -⟩ := hw
  rw [E.rdi] at hw
  refine ⟨lock (.inl rfl) hrel.lock w1, lock (.inr rfl) hrel.panicLock w2, hrel.payload, word (by decide) w4,
    word (by decide) w5, _, Nat.le_add_right _ j, hw.of_agree fun i hi => ?_⟩
  rw [po_off]
  exact hrel.pool _ (by unfold poolEntry poolBytes; omega) (by unfold poolEntry; omega)

end

#guard_axioms Call.WaitSame.shared
#guard_axioms Call.WaitSame.far
#guard_axioms Call.WaitSame.frame
#guard_axioms DrainEntry.env_wf
#guard_axioms Call.WaitSame.waitEnd
#guard_axioms Call.WaitSame.words

end ProverX64V3Clmul.Ntt.Transform
