module

public import ProverX64V3Clmul.Trace.Append.Body.XDropJoin
public import ProverX64V3Clmul.Trace.Append.Body.XDropWay
public import ProverX64V3Clmul.Trace.Append.Body.XWay
public import ProverAsm.Runtime.PoolCarry

/-!
# The pool's way after the pooled `XOR` publication, at `.LBB507_105` (x86-64)

`XHead.poolWay`: with the frees' end `XPoolDropped` (`XHead.poolDrop`) for the runtime `σ2` and the lines `l2` that the pool
contract's `DrainEnd` returns, and the workers' array as `Woken` says from the view to the wait's `out`, what the code must keep for
the next dispatch (`PoolWay`) holds at `.LBB507_105` for the frees' last runtime `σF` and the lines `l2`:

- at `out` (`XHead.wayOut`): the view's `PoolWay` (`XHead.wayView`), then the dispatch's step (`CallSince.dispatch`, from `RtStep`
  and `DrainEnd.saved`); the `Pool`'s `workers` and `len` words, the vtables' `call` slots, the statics, `WORKER_ID` and the words
  only the threads read are the view's (`DrainEnd.run`: none is a row, on `drain`'s stack, the counter or the counts, `LateFree` or
  `RtMem` at the view), the dispatcher's entry of the array too, so `Woken` gives the workers that started (`Woken.started`);
- the release (`PoolWay.of_release`: its writes are `Pool` words from `p + 536`, none that `PoolWay` reads);
- the fix-up (`PoolWay.of_writeL`: `IN_TASK`, the `XOR` table's length, its chunks' entries; not `σ2`'s by `XHead.tabRt`);
- `dst`'s and the tasks' frees (`PoolWay.of_freeL`): each block is live at `σ2`, its bytes fresh at the entry, and no line of `l2`
  (a line of `l2` is `RtMem` at the view, `RtStep`; the block's bytes are not).

`PoolWay.of_writeL` (`XWay`) and `PoolWay.of_freeL` (`XDropWay`) are the writes and frees for any lines `l`; `of_writeG` and
`of_freeG` are their `C.lines` instances. `xor_release'` keeps `Woken` of `ClaimRunIn.dispatch`; `xor_dropW` is `xor_drop` that ends
in `XPoolDroppedW` (`XPoolDropped` and `PoolWay`).

Map for later shared pooled proofs (MUL, not used here): from its `POOL` test, MUL's pooled path is XOR's instruction for
instruction, labels shifted by `+106` (`_45→_151`, `_46→_152`, `_48→_154`, `_50→_156`, `_52→_158`, `_54→_160`, `_55→_161`,
`_57→_163`, `_58→_164`, `_60→_166`, `_62→_168`, `_63→_169`, `_65→_171`, `_75→_181`, `_76→_182`, `_77→_183`, `_85→_193`, …,
`_92→_200`); the registers differ: the lock's address `r14→rbx`, `IN_TASK`'s address `rbx→r12`, the payload `rbx→r14`; the
anonymous vtable/constant `.27→.28`. The frame's and the `Pool`'s offsets are the same.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Kraken.Labels] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}


/-- **`PoolWay` survives the release's writes**: words of the `Pool` from `p + 536` to `p + 560` (its locks and the panic's
payload), none of which `PoolWay` reads; the runtime owns none (a byte it owns was loose at the entry, the pool's were not). -/
theorem PoolWay.of_release (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {σ : RtState} {l : Nat → BitVec 64 × Nat}
    {d d' : DataMem} {W : BitVec 64 → Prop} (w : PoolWay rt C m σ l d) (hk : Kept d d') (hs : SameOutside d d' W)
    (hW : ∀ q, W q → InRange (C.p + BitVec.ofNat 64 536) 24 q) : PoolWay rt C m σ l d' := by
  have E := h.entry hT .xor
  have PP := h.pool hT
  have pnw : NoWrap C.p ProverAsm.Runtime.poolBytes := PP.pool.2.2.2.1
  have anw : NoWrap C.wp (workerBytes * C.T) := (PoolAt.array PP.pool).2
  have inP : ∀ {q}, W q → InRange C.p ProverAsm.Runtime.poolBytes q := fun hq ↦
    BarFix.sub (hW _ hq) (by unfold ProverAsm.Runtime.poolBytes; omega) (by decide)
  have pm : ∀ {q}, W q → PoolMem C.p C.wp C.T m.dmem q := fun hq ↦ ⟨hT, .inl (inP hq)⟩
  have own : ∀ q, W q → ¬ σ.own q := fun q hq ho ↦ by
    have hpb : PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q := Or.inl (Or.inl (pm hq))
    have h' := E.shared.2.2.2.1 q hpb
    rcases w.since.own q ho with (h1 | h1 | ⟨i, hi, h1⟩) | ⟨rg, hrg, hin⟩
    · exact h'.2.1 h1
    · exact isSome_not_isNone (E.poolBytes_mapped hT hpb) h1
    · exact h'.2.2.2 ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩), h1⟩
    · exact h'.2.2.2 ⟨rg, List.mem_append_right _ hrg, hin⟩
  have wordOff : ∀ {o : Nat}, 560 ≤ o → o + 8 ≤ 640 → ∀ i < 8, ¬ W (C.p + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
    intro o h1 h2 i hi hw
    have := hW _ hw
    unfold NoWrap ProverAsm.Runtime.poolBytes at pnw
    unfold InRange at this
    bv_omega
  have arrOff : ∀ {q}, InRange C.wp (workerBytes * C.T) q → ¬ W q := fun ha hw ↦
    ProverX64V3Clmul.Runtime.not_inRange_of_apart PP.workers pnw anw ha (inP hw)
  have wkOff : ∀ {q}, InRange (C.p + BitVec.ofNat 64 poolWorkers) 8 q → ¬ W q := fun hq hw ↦ by
    have := hW _ hw
    unfold NoWrap ProverAsm.Runtime.poolBytes at pnw
    unfold InRange poolWorkers at *
    bv_omega
  refine
    { since := w.since.trans (CallSince.write hk anw fun q hq ↦ hs q (hq.elim wkOff arrOff))
      live := w.live
      workers := w.workers.of_agree fun i hi ↦
        hs _ (wordOff (by unfold poolWorkers; omega) (by unfold poolWorkers; omega) i hi)
      len := w.len.of_agree fun i hi ↦
        hs _ (wordOff (by unfold poolWorkersLen; omega) (by unfold poolWorkersLen; omega) i hi)
      stat := fun q hq ↦ (hs q fun hw ↦ ?_).trans (w.stat q hq)
      ro := fun q hq ↦ (hs q fun hw ↦ ((E.ready.2.2.2 hT).2.2 q hq).1 (pm hw)).trans (w.ro q hq)
      rt := RtAt.of_same w.rt hk hs own fun l hl i hi hq ↦ PP.got l hl i hi (pm hq)
      tls := fun i hi ↦ ?_ }
  · rcases hq with ⟨t, ht⟩ | hq | hq
    · have hi : (q - (t.vt + BitVec.ofNat 64 vtableCall)).toNat < 8 := by unfold InRange at ht; exact ht
      have h1 := h.poolVt hT t _ hi
      rw [ProverX64V3Clmul.Runtime.addr_of_sub'] at h1
      exact h1 (pm hw)
    · have h1 := PP.statics q (pm hw)
      rcases hq with hq | hq | hq
      · exact h1.1 (Or.inl hq : DispatchStatics C.cell q)
      · exact h1.1 (Or.inr (Or.inl hq) : DispatchStatics C.cell q)
      · exact h1.2 hq
    · exact (PP.statics q (pm hw)).1 (Or.inr (Or.inr hq) : DispatchStatics C.cell q)
  · obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := w.tls i hi
    refine ⟨LocalJob.scratchAt_congr t1 (fun q hq ↦ hs q ?_) fun j hj ↦ hk _ (t1.2.2.2.2.2.2.2.1 j hj), t2, t3, t4, t5,
      fun q hq ↦ ⟨hk q (t6 q hq).1, (t6 q hq).2.1, (t6 q hq).2.2⟩, t7⟩
    exact fun hw ↦ h.scrPool q ⟨hT, i, hi, .inl hq⟩ ⟨hT, pm hw⟩

end

end

@[expose] public section

/-- **The pooled frees' end with the pool's way** (`XPoolDropped` and `PoolWay` for its last runtime `σF` and the lines `l2`). -/
def XPoolDroppedW [Host] (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (hv hc : VecHdr) (dp : BitVec 64)
    (cp : Nat → BitVec 64) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat) (s95 stD : MachineState) : Prop :=
  ∃ (stE : MachineState) (σ1 : RtState) (d1 : DataMem) (σF : RtState),
    (XJEnd (K0 + b119Offset) C.F C.sf hc.ptr C.it (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) (C.start .xor)
        (chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0)) s95.data.dmem (C.Q .xor).pp stE ∧
      ((chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) = 0 ∧ σ1 = σ2 ∧ d1 = stE.data.dmem) ∨
        (chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) ≠ 0 ∧
          XFree rt S C.F σ2 stE.data.dmem σ1 d1 (dp, 8 * chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0)))) ∧
      ((hv.cap.toNat = 0 ∧ σF = σ1 ∧ stD.data.dmem = d1) ∨
        (hv.cap.toNat ≠ 0 ∧ XFree rt S C.F σ1 d1 σF stD.data.dmem (hv.ptr, 32 * hv.cap.toNat))) ∧
      stD.pc = Host.addrOf (K0 + b129Offset) ∧ reg stD.data .rsp = C.F ∧ stD.data.df = false ∧ reg stD.data .rbx = C.sf ∧
      reg stD.data .r14 = (C.Q .xor).pp ∧ RtAt rt σF stD.data.dmem ∧
      ∀ q, XTab C hc cp q → stD.data.dmem.get? q = stE.data.dmem.get? q) ∧
    PoolWay rt C m σF l2 stD.data.dmem

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- A line of a worker at the entry with a byte `q` is a live block there. -/
theorem lineLiveE (h : AppendCallPre rt S Sw Sd C m) (hT : 2 ≤ C.T) {i : Nat} {q : BitVec 64} (hi : i < C.T)
    (hq : InRange (lineBlock (C.lines i)).1 (lineBlock (C.lines i)).2 q) : lineBlock (C.lines i) ∈ C.σ.live := by
  have hp0 : 0 < (C.lines i).2 := Nat.pos_of_ne_zero fun h0 ↦ by
    simp only [lineBlock, lineBytes, InRange, h0] at hq
    omega
  exact (h.scratch hT i hi).2.1 hp0

/-- A fixed byte is in no line of a worker at the entry. -/
theorem lineFixedE (h : AppendCallPre rt S Sw Sd C m) (hT : 2 ≤ C.T) {q : BitVec 64} (hq : C.Fixed m.dmem q) :
    ∀ i < C.T, ¬ InRange (lineBlock (C.lines i)).1 (lineBlock (C.lines i)).2 q :=
  fun _ hi hin ↦ (h.fixed q (.inl hq)).2.2.1 ⟨_, lineLiveE h hT hi hin, hin⟩

/-- A byte the runtime owned at the entry, unmapped there or of a block of the `RowSet` is in no line of a worker at the entry. -/
theorem lineLooseE (h : AppendCallPre rt S Sw Sd C m) (hT : 2 ≤ C.T) {q : BitVec 64}
    (hq : C.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions C.sfBlks q) :
    ∀ i < C.T, ¬ InRange (lineBlock (C.lines i)).1 (lineBlock (C.lines i)).2 q := by
  intro i hi hin
  rcases hq with h1 | h1 | ⟨b', hb', hin'⟩
  · exact (fresh_off h (.inl h1)).2 ⟨hT, i, hi, .inr hin⟩
  · exact (fresh_off h (.inr (.inl h1))).2 ⟨hT, i, hi, .inr hin⟩
  · have hb'' := List.mem_append_left C.Bp hb'
    exact inRange_live_apart h.la (lineLiveE h hT hi hin) (h.blk_live hb'') (fun e ↦ h.linesB hT i hi (e ▸ hb'')) hin hin'

/-- **A block of fresh bytes and the blocks live at the entry**: no block live at the entry but the `RowSet`'s is it. -/
theorem fresh_ne (h : AppendCallPre rt S Sw Sd C m) {b : BitVec 64 × Nat}
    (hb : ∀ q, InRange b.1 b.2 q → C.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions C.sfBlks q) :
    ∀ b0 ∈ C.σ.live, b0 ∉ C.sfBlks → b0 ≠ b := by
  intro b0 hb0 hn e
  subst e
  have hla := h.la
  have hpos : 0 < b0.2 := (hla.2.2 _ hb0).2.2.2.2.1
  have hq : InRange b0.1 b0.2 b0.1 := by unfold InRange; simp; omega
  rcases hb _ hq with h1 | h1 | ⟨b', hb', hin'⟩
  · exact (InLive.not_own hla ⟨b0, hb0, hq⟩) h1
  · exact isSome_not_isNone (InLive.mapped hla ⟨b0, hb0, hq⟩) h1
  · exact inRange_live_apart hla hb0 (h.blk_live (List.mem_append_left _ hb')) (fun e ↦ hn (e ▸ hb')) hq hin'

/-- Fresh bytes are loose at the entry. -/
theorem fresh_loose' {q : BitVec 64} (hq : C.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions C.sfBlks q) :
    Loose C.σ C.T C.lines C.regs m.dmem q := by
  rcases hq with h1 | h1 | ⟨b', hb', hin⟩
  · exact .inl (.inl h1)
  · exact .inl (.inr (.inl h1))
  · exact .inr ⟨b', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hb')), hin⟩

end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat}
  {dS dT dJ d2 : DataMem} {σT σ σ' : RtState} {hv hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64}

/-- **The `XOR` table's bytes are not `RtMem` at a view** `md` that keeps the head's memory: mapped at the head, not the head's
runtime's (`XHead.tabOff`), and in no line of a worker at the entry. -/
theorem XHead.tabRt (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {mL md : MachineData}
    (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL) (hK : Kept mL.dmem md.dmem) {q : BitVec 64}
    (hq : XTab C hc cp q) : ¬ RtMem σ' C.T C.lines md.dmem q := by
  have hP := h.toAppendCallPre
  obtain ⟨h1, h2, -, -, -⟩ := r.tabOff hP (fun _ h ↦ h) hq
  have hl : ∀ i < C.T, ¬ InRange (lineBlock (C.lines i)).1 (lineBlock (C.lines i)).2 q := by
    rcases hq with hq | hq | ⟨c, hcN, hq⟩ | hq
    · exact lineFixedE hP hT (.inr (.inr (.inl hq)))
    · exact lineFixedE hP hT (.inl ⟨.xor, .inl hq⟩)
    · exact lineLooseE hP hT (r.chunkLoose hcN hq)
    · have hc0 : hc.cap ≠ 0 := fun e ↦ by rw [e] at hq; unfold InRange at hq; simp at hq
      exact lineLooseE hP hT (r.bufLoose hc0 hq)
  rintro (h3 | h3 | ⟨i, hi, h3⟩)
  · exact h2 h3
  · exact isSome_not_isNone (hK q h1) h3
  · exact hl i hi h3

/-- **The `XOR` table's bytes are apart from the GOT slots.** -/
theorem XHead.tabGot (hP : AppendCallPre rt S Sw Sd C m) {mL : MachineData}
    (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL) {q : BitVec 64} (hq : XTab C hc cp q) : GotApart q 1 := by
  rcases hq with hq | hq | ⟨c, hcN, hq⟩ | hq
  · exact (hP.fixed q (.inl (.inr (.inr (.inl hq))))).2.2.2.2
  · exact (hP.fixed q (.inl (.inl ⟨.xor, .inl hq⟩))).2.2.2.2
  · exact (r.liveW (by rw [r.call.live]; exact r.rsz.chunks _ hcN) hq).2
  · have hc0 : hc.cap ≠ 0 := fun e ↦ by rw [e] at hq; unfold InRange at hq; simp at hq
    have hmem : (hc.ptr, 24 * hc.cap.toNat) ∈ hc.block 24 := by
      simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
    exact (r.liveW (by rw [r.call.live]; exact (r.rsz.live _ hmem).1) hq).2

/-- **`PoolWay` at the wait's `out`** (x86-64): from the view `md` of `drain`'s call, whose `PoolWay` is the head's
(`XHead.wayView`), the pool contract's `DrainEnd` to `dout` with the runtime `σ2` and the lines `l2`, and the workers' array as
`Woken` says. -/
theorem XHead.wayOut (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {mL mW md0 md : MachineData}
    (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL) (x : XWin C ((C.Q .xor).idx (C.Q .xor).P 0) mL mW)
    (w : XWoken C Sw mW md0) (hk : Kept md0.dmem md.dmem) (hsm : SameOutside md0.dmem md.dmem (InRange (C.F - 8#64) 8))
    (hrsp : rspOf md = C.F - 8#64) (hrdi : reg md .rdi = C.p)
    {job : Job} (hjob : job.tasks = (xLayout C hv dp cp).n) {dout : DataMem} {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat}
    (hE : DrainEnd Sd C.T job 0 (appendEff .drow cp (xLayout C hv dp cp).bytes (xLayout C hv dp cp).pos
      (xLayout C hv dp cp).len (xLayout C hv dp cp).n) (LateFree σ' C.wp C.T C.tbs) rt σ' C.tbs C.off C.lines md
      { md with dmem := dout } σ2 l2)
    (hwk : Woken C.T C.wp σ'.thr md.dmem dout) : PoolWay rt C m σ2 l2 dout := by
  have hP := h.toAppendCallPre
  have E := h.entry hT .xor
  have PP := h.pool hT
  have w1 : PoolWay rt C m σ' C.lines md.dmem := r.wayView h hT x w hk hsm
  have hE0 : EntrySince rt S C .xor m σ' mL.dmem :=
    ((EntrySince.of_resize hP r.start r.loop r.rsz).tls hP r.call r.rt2).head hP r.kept r.same r.rs.rt
  have hthr : σ'.thr = C.σ.thr := hE0.threads.2
  have pnw : NoWrap C.p ProverAsm.Runtime.poolBytes := PP.pool.2.2.2.1
  have anw : NoWrap C.wp (workerBytes * C.T) := (PoolAt.array PP.pool).2
  have hlo := E.ready.2.2.1 hT
  have hstep := hE.step
  obtain ⟨hrt2, htls2, -, hlive2, -, -, -⟩ := hstep
  -- The contract's run: the tasks `0` to `n` of the view, outside its exceptions.
  obtain ⟨cs, ht, hso⟩ := hE.run
  rw [hjob] at ht
  have e := appendEff_tiles (L := xLayout C hv dp cp) ht md.dmem
  simp only [show (xLayout C hv dp cp).chunkPtr = cp from rfl] at e
  rw [e] at hso
  have dsub : ∀ {q : BitVec 64}, scratch md (Sd + drainFrame) q → scratchRet m (S + 224) q := fun hq ↦
    (drain_sub hP hrsp (scratchRet_of_scratch hq)).1
  have late0 : ∀ {q : BitVec 64}, LateMem σ' C.T C.tbs q → LateMem C.σ C.T C.tbs q := fun hq ↦ by
    unfold LateMem StartMem at hq ⊢
    rwa [hthr] at hq
  have arrIn : ∀ {i : Nat} {q : BitVec 64}, i < C.T → InRange (C.wp + BitVec.ofNat 64 (workerBytes * i)) workerBytes q →
      InRange C.wp (workerBytes * C.T) q := fun {i q} hi hq ↦ by
    have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
    have := anw
    unfold NoWrap workerBytes at this
    unfold InRange workerBytes at *
    bv_omega
  have poolArr : ∀ {q : BitVec 64}, InRange C.wp (workerBytes * C.T) q → ¬ InRange C.p ProverAsm.Runtime.poolBytes q :=
    fun ha hp ↦ ProverX64V3Clmul.Runtime.not_inRange_of_apart PP.workers pnw anw ha hp
  have cntIn : ∀ {q : BitVec 64}, InRange (C.p + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts C.p q →
      InRange C.p ProverAsm.Runtime.poolBytes q := by
    rintro q (hx | hx | hx)
    · exact BarFix.sub hx (by unfold ProverAsm.Runtime.poolBytes poolCounter; omega) (by decide)
    · exact BarFix.sub hx (by unfold ProverAsm.Runtime.poolBytes poolEntry; omega) (by decide)
    · exact BarFix.sub hx (by unfold ProverAsm.Runtime.poolBytes poolExited; omega) (by decide)
  -- A byte that is none of the run's exceptions and no row: the view's.
  have outEq : ∀ q, ¬ scratchRet m (S + 224) q →
      ¬ (InRange (C.p + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts C.p q) → ¬ LateFree σ' C.wp C.T C.tbs q →
      ¬ Loose C.σ C.T C.lines C.regs m.dmem q → OffRows .drow (xLayout C hv dp cp) q → dout.get? q = md.dmem.get? q := by
    intro q h1 h2 h3 h4 h5
    refine (hso q fun hx ↦ ?_).trans (doneTo_out (r.ctx hP).hc h5 _ _ _ _)
    rcases hx with hx | hx | hx | ⟨hx, -⟩
    · exact h1 (dsub hx)
    · rw [hrdi] at hx
      exact h2 hx
    · exact h3 hx
    · exact h4 (w1.since.loose (.inl hx))
  have rowsPB : ∀ {q : BitVec 64}, PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q → OffRows .drow (xLayout C hv dp cp) q :=
    fun hpb _ _ hi hr ↦ (xLoose_off h hT (r.rowWhere hi hr).2).1 hpb
  have pbLoose : ∀ {q : BitVec 64}, PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q →
      ¬ Loose C.σ C.T C.lines C.regs m.dmem q := fun {q} hpb ↦ by
    have h' := E.shared.2.2.2.1 q hpb
    rintro ((h1 | h1 | ⟨i, hi, h1⟩) | ⟨rg, hrg, hin⟩)
    · exact h'.2.1 h1
    · exact isSome_not_isNone (E.poolBytes_mapped hT hpb) h1
    · exact h'.2.2.2 ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩), h1⟩
    · exact h'.2.2.2 ⟨rg, List.mem_append_right _ hrg, hin⟩
  -- The `Pool`'s words from `p + 576` (`workers`, `len`).
  have poolW : ∀ {o : Nat} {q : BitVec 64}, 576 ≤ o → o + 8 ≤ 592 → InRange (C.p + BitVec.ofNat 64 o) 8 q →
      dout.get? q = md.dmem.get? q := by
    intro o q ho1 ho2 hq
    have hp : InRange C.p ProverAsm.Runtime.poolBytes q :=
      BarFix.sub hq (show o + 8 ≤ ProverAsm.Runtime.poolBytes by unfold ProverAsm.Runtime.poolBytes; omega) (by decide)
    have hpb : PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q := Or.inl (Or.inl ⟨hT, .inl hp⟩)
    refine outEq q (E.shared.2.2.2.1 q hpb).1 (fun hx ↦ ?_) (fun hx ↦ ?_) (pbLoose hpb) (rowsPB hpb)
    · have := pnw
      unfold NoWrap ProverAsm.Runtime.poolBytes at this
      rcases hx with hx | hx | hx
      · unfold InRange at hx hq; unfold poolCounter at hx; bv_omega
      · unfold InRange at hx hq; unfold poolEntry at hx; bv_omega
      · unfold InRange at hx hq; unfold poolExited at hx; bv_omega
    · rcases hx with lm | ⟨i, -, hi, ha⟩
      · exact (hlo q (late0 lm)).1 hp
      · exact poolArr (arrIn hi ha) hp
  -- The dispatcher's entry of the workers' array.
  have arrEq : ∀ q, InRange C.wp workerBytes q → dout.get? q = md.dmem.get? q := by
    intro q ha0
    have ha : InRange C.wp (workerBytes * C.T) q := by
      have := hT
      unfold InRange workerBytes at ha0 ⊢
      omega
    have hpb : PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q := Or.inl (Or.inl ⟨hT, .inr (.inl ha)⟩)
    refine outEq q (E.shared.2.2.2.1 q hpb).1 (fun hx ↦ poolArr ha (cntIn hx)) (fun hx ↦ ?_) (pbLoose hpb) (rowsPB hpb)
    rcases hx with lm | ⟨i, h0, hi, hl'⟩
    · exact (hlo q (late0 lm)).2.1 ha
    · have h1' := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
      have := anw
      unfold NoWrap workerBytes at this
      unfold InRange workerBytes at ha0 hl'
      unfold workerBytes at h1'
      bv_omega
  -- The vtables' `call` slots, the statics, `WORKER_ID`.
  have statEq : ∀ q, (∃ tb : Tbl, InRange (tb.vt + BitVec.ofNat 64 vtableCall) 8 q) ∨ Statics q ∨ InRange C.cell 8 q →
      dout.get? q = md.dmem.get? q := by
    intro q hq
    have hF : (∃ t : Tbl, InRange (t.vt + BitVec.ofNat 64 vtableCall) 8 q) ∨ Statics q ∨ InRange C.it 1 q ∨
        InRange C.cell 8 q ∨ InRange (addrOf inTaskTlsld) 16 q :=
      hq.imp_right fun hq ↦ hq.imp_right fun hq ↦ .inr (.inl hq)
    obtain ⟨h1, h2, h3, h4, -⟩ := h.fixed q (.inl (CallG.fixed_of hF))
    have hit : ¬ InRange C.it 1 q := fun hit ↦ by
      obtain rfl := eq_of_inRange_one hit
      have hii : InRange C.it 1 C.it := by simp [InRange]
      rcases hq with ⟨t, ht⟩ | hs | hc
      · have hv := h.vtIt t _ ht
        rw [addr_of_sub'] at hv
        exact hv hii
      · exact h.pub.itStatics hs
      · exact h.pub.itCell hc
    have hn : ¬ Loose C.σ C.T C.lines C.regs m.dmem q := by
      rintro ((h5 | h5 | ⟨i, hi, h5⟩) | ⟨r, hr, hin⟩)
      · exact h2 h5
      · exact isSome_not_isNone h1 h5
      · exact h3 ⟨_, lineLiveE hP hT hi h5, h5⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · obtain ⟨tb, htb⟩ := rows_hdr h.sfNw hin
          exact h.noHdr hF tb htb
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hit hin
        · exact h3 ⟨r, h.blk_live hr, hin⟩
    have npm : ¬ PoolMem C.p C.wp C.T m.dmem q := fun hpm ↦ by
      rcases hq with ⟨t, ht⟩ | hq | hq
      · have hi : (q - (t.vt + BitVec.ofNat 64 vtableCall)).toNat < 8 := by unfold InRange at ht; exact ht
        have h6 := h.poolVt hT t _ hi
        rw [ProverX64V3Clmul.Runtime.addr_of_sub'] at h6
        exact h6 hpm
      · have h6 := PP.statics q hpm
        rcases hq with hq | hq | hq
        · exact h6.1 (Or.inl hq : DispatchStatics C.cell q)
        · exact h6.1 (Or.inr (Or.inl hq) : DispatchStatics C.cell q)
        · exact h6.2 hq
      · exact (PP.statics q hpm).1 (Or.inr (Or.inr hq) : DispatchStatics C.cell q)
    refine outEq q h4 (fun hx ↦ npm ⟨hT, .inl (cntIn hx)⟩) (fun hx ↦ ?_) hn
      fun _ _ hi hr ↦ r.fixedOff hP (CallG.fixed_of hF) (r.rowWhere hi hr).1
    rcases hx with lm | ⟨i, -, hi, ha⟩
    · have hl := hlo q (late0 lm)
      rcases hq with ⟨t, ht⟩ | hq | hq
      · have hi : (q - (t.vt + BitVec.ofNat 64 vtableCall)).toNat < 8 := by unfold InRange at ht; exact ht
        have h6 := h.lateVt hT t _ hi
        rw [ProverX64V3Clmul.Runtime.addr_of_sub'] at h6
        exact h6 (late0 lm)
      · rcases hq with hq | hq | hq
        · exact hl.2.2.1 (Or.inl hq : DispatchStatics C.cell q)
        · exact hl.2.2.1 (Or.inr (Or.inl hq) : DispatchStatics C.cell q)
        · exact hl.2.2.2 hq
      · exact hl.2.2.1 (Or.inr (Or.inr hq) : DispatchStatics C.cell q)
    · exact npm ⟨hT, .inr (.inl (arrIn hi ha))⟩
  -- The words that only the threads' code reads.
  have roEq : ∀ q, ThreadRo q → dout.get? q = md.dmem.get? q := by
    intro q hq
    have h' := E.shared.2.2.2.2.1 hT q hq
    have hm := (E.shared.2.2.2.2.2 hT).1 q (.inr hq)
    have rdy := (E.ready.2.2.2 hT).2.2 q hq
    have hn : ¬ Loose C.σ C.T C.lines C.regs m.dmem q := by
      rintro ((h5 | h5 | ⟨i, hi, h5⟩) | ⟨rg, hrg, hin⟩)
      · exact h'.2.1 h5
      · exact isSome_not_isNone hm h5
      · exact h'.2.2.2.1 ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩, h5⟩
      · exact E.ro hT q hq ⟨rg, hrg, hin⟩
    refine outEq q h'.1 (fun hx ↦ rdy.1 ⟨hT, .inl (cntIn hx)⟩) (fun hx ↦ ?_) hn
      fun _ _ hi hr ↦ (xLoose_off h hT (r.rowWhere hi hr).2).2.2.2.2 hq
    rcases hx with lm | ⟨i, -, hi, ha⟩
    · exact rdy.2 (late0 lm)
    · exact rdy.1 ⟨hT, .inr (.inl (arrIn hi ha))⟩
  -- The dispatch's step.
  have hw : wordOf dout (C.p + BitVec.ofNat 64 poolWorkers) 8 = wordOf md.dmem (C.p + BitVec.ofNat 64 poolWorkers) 8 :=
    wordOf_congr fun j hj ↦ poolW (by unfold poolWorkers; omega) (by unfold poolWorkers; omega)
      (NativeRustcX64.Sym.Cfg.inRange_base_add hj)
  have ds : CallSince C.T C.p C.wp C.regs σ' C.lines md.dmem σ2 l2 dout :=
    CallSince.dispatch hE.step hE.saved.2 hw fun i hi hs ↦ Woken.started hwk arrEq hi hs
  exact
    { since := w1.since.trans ds
      live := fun b hb hnl hnr ↦ hlive2 b (w1.live b hb hnl hnr) hnl
      workers := w1.workers.of_agree fun i hi ↦
        poolW (by unfold poolWorkers; omega) (by unfold poolWorkers; omega) (NativeRustcX64.Sym.Cfg.inRange_base_add hi)
      len := w1.len.of_agree fun i hi ↦
        poolW (by unfold poolWorkersLen; omega) (by unfold poolWorkersLen; omega) (NativeRustcX64.Sym.Cfg.inRange_base_add hi)
      stat := fun q hq ↦ (statEq q hq).trans (w1.stat q hq)
      ro := fun q hq ↦ (roEq q hq).trans (w1.ro q hq)
      rt := hrt2
      tls := htls2 }

/-- **`PoolWay` at the pooled frees' end** (x86-64): from `.LBB507_95` (`s95`, after the release `XRelW` from `dout`), with the view's
`DrainEnd` to `dout` returning `σ2` and `l2` and the workers' array as `Woken` says, the frees' end `XPoolDropped` for that `σ2`
has `PoolWay` for its last runtime `σF` and the lines `l2`. -/
theorem XHead.poolWay (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {mL mW md0 md : MachineData}
    (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL) (x : XWin C ((C.Q .xor).idx (C.Q .xor).P 0) mL mW)
    (w : XWoken C Sw mW md0) (hk : Kept md0.dmem md.dmem) (hsm : SameOutside md0.dmem md.dmem (InRange (C.F - 8#64) 8))
    (hrsp : rspOf md = C.F - 8#64) (hrdi : reg md .rdi = C.p)
    {job : Job} (hjob : job.tasks = (xLayout C hv dp cp).n) {dout : DataMem} {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat}
    (hE : DrainEnd Sd C.T job 0 (appendEff .drow cp (xLayout C hv dp cp).bytes (xLayout C hv dp cp).pos
      (xLayout C hv dp cp).len (xLayout C hv dp cp).n) (LateFree σ' C.wp C.T C.tbs) rt σ' C.tbs C.off C.lines md
      { md with dmem := dout } σ2 l2)
    (hwk : Woken C.T C.wp σ'.thr md.dmem dout) {s95 stD : MachineState} (hR : XRelW C.p C.F dout s95.data)
    (hD : XPoolDropped K0 rt S C hv hc dp cp σ2 s95 stD) : XPoolDroppedW K0 rt S C m hv hc dp cp σ2 l2 s95 stD := by
  obtain ⟨stE, σ1, d1, σF, hx, hdst, htask, hrest⟩ := hD
  refine ⟨stE, σ1, d1, σF, ⟨hx, hdst, htask, hrest⟩, ?_⟩
  have hP := h.toAppendCallPre
  have PP := h.pool hT
  have hK := xview_kept x w hk
  have hla' : LiveApart σ' mL.dmem := r.rs.rt.2.1
  obtain ⟨-, -, hlines2, hlive2, hown2, -, -⟩ := hE.step
  -- At the release's end.
  have pnw : NoWrap C.p ProverAsm.Runtime.poolBytes := PP.pool.2.2.2.1
  have w95 : PoolWay rt C m σ2 l2 s95.data.dmem :=
    PoolWay.of_release h hT (r.wayOut h hT x w hk hsm hrsp hrdi hjob hE hwk) hR.kept hR.same fun q hq ↦ by
      unfold NoWrap ProverAsm.Runtime.poolBytes at pnw
      rcases hq with hq | hq | hq <;> (unfold InRange at hq ⊢; bv_omega)
  -- At the fix-up's end.
  obtain ⟨⟨-, -, -, -, hkE, hsE, -, -, -⟩, -⟩ := hx
  have hcap : chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) ≤ hc.cap.toNat := r.rsz.capC
  have entBuf : ∀ {c : Nat} {q : BitVec 64}, c < chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) →
      InRange (centry hc.ptr c + 16#64) 8 q → InRange hc.ptr (24 * hc.cap.toNat) q := by
    intro c q hc' hq
    have hnw := (r.cl hP).entNw
    unfold InRange centry at *
    bv_omega
  have lenHdr : ∀ {q : BitVec 64}, InRange (C.sf + BitVec.ofNat 64 24) 8 q → C.Hdr .xor q := fun hq ↦ by
    unfold CallG.Hdr
    rw [xorHb]
    have := hP.sfNw
    unfold NoWrap at this
    unfold InRange at *
    bv_omega
  have wE : PoolWay rt C m σ2 l2 stE.data.dmem := by
    refine PoolWay.of_writeL h hT .xor w95 hkE hsE fun q hq ↦ ?_
    have ht : XTab C hc cp q := by
      rcases hq with hq | hq | ⟨c, -, hc', hq⟩
      · exact .inl hq
      · exact .inr (.inl (lenHdr hq))
      · exact .inr (.inr (.inr (entBuf hc' hq)))
    refine ⟨?_, fun ho ↦ r.tabRt h hT hK ht (hown2 q ho), r.tabGot hP ht⟩
    rcases hq with hq | hq | ⟨c, -, hc', hq⟩
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr (lenHdr hq)))
    · have hin := entBuf hc' hq
      have hc0 : hc.cap ≠ 0 := fun e ↦ by rw [e] at hin; unfold InRange at hin; simp at hin
      exact .inr (.inl (fresh_loose' (r.bufLoose hc0 hin)))
  -- A block live at the head's end, its bytes fresh at the entry: live at `σ2`, and none of `l2`'s lines.
  have blk : ∀ {b : BitVec 64 × Nat}, b ∈ σ'.live →
      (∀ q, InRange b.1 b.2 q → C.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions C.sfBlks q) →
      b ∈ σ2.live ∧ ∀ i < C.T, 0 < (l2 i).2 → lineBlock (l2 i) ≠ b := by
    intro b hb hf
    have hpos : 0 < b.2 := (hla'.2.2 _ hb).2.2.2.2.1
    have hq0 : InRange b.1 b.2 b.1 := by unfold InRange; simp; omega
    refine ⟨hlive2 b hb fun i hi e ↦ ?_, fun i hi _ e ↦ ?_⟩
    · have hin : InRange (lineBlock (C.lines i)).1 (lineBlock (C.lines i)).2 b.1 := e ▸ hq0
      exact lineLooseE hP hT (hf _ hq0) i hi hin
    · have hin : InRange (lineBlock (l2 i)).1 (lineBlock (l2 i)).2 b.1 := e ▸ hq0
      rcases hlines2 i hi _ hin with h1 | h1 | ⟨j, hj, h1⟩
      · exact InLive.not_own hla' ⟨b, hb, hq0⟩ h1
      · exact isSome_not_isNone (hK _ (InLive.mapped hla' ⟨b, hb, hq0⟩)) h1
      · exact lineLooseE hP hT (hf _ hq0) j hj h1
  -- `dst`'s free.
  have dstF : ∀ q, InRange dp (8 * chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0)) q →
      C.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions C.sfBlks q := fun q hq ↦ by
    rcases r.loop.fresh_entry (r.dst.fresh q hq) with h1 | h1 | ⟨b, hb, hin⟩
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr ⟨b, CallG.mem_sfBlks (CallG.buf_sfBlk hb), hin⟩)
  have w1 : PoolWay rt C m σ1 l2 d1 := by
    rcases hdst with ⟨-, rfl, rfl⟩ | ⟨h0, x1⟩
    · exact wE
    · obtain ⟨hb2, hlb⟩ := blk (r.dst.live (Nat.pos_of_ne_zero h0)) dstF
      exact PoolWay.of_freeL h hT wE x1 hb2 (fun q hq ↦ fresh_loose' (dstF q hq)) (fresh_ne hP dstF) hlb
  -- The tasks' free.
  rcases htask with ⟨-, rfl, rfl⟩ | ⟨h0, x2⟩
  · exact w1
  · obtain ⟨h1, -, h3⟩ := r.tasksIn hP h0
    have hc0 : hv.cap ≠ 0 := fun e ↦ h0 (by rw [e]; rfl)
    have hmem : (hv.ptr, 32 * hv.cap.toNat) ∈ hv.block 32 := by
      simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
    have tF : ∀ q, InRange hv.ptr (32 * hv.cap.toNat) q → C.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions C.sfBlks q :=
      fun q hq ↦ (r.loop.freshT q ⟨_, hmem, hq⟩).elim .inl fun h1 ↦ .inr (.inl h1)
    obtain ⟨hb2, hlb⟩ := blk h1 tF
    have hb1 : (hv.ptr, 32 * hv.cap.toNat) ∈ σ1.live := by
      rcases hdst with ⟨-, rfl, -⟩ | ⟨-, x1⟩
      · exact hb2
      · rw [x1.live]; exact (List.mem_erase_of_ne h3).mpr hb2
    exact PoolWay.of_freeL h hT w1 x2 hb1 (fun q hq ↦ fresh_loose' (tF q hq)) (fresh_ne hP tF) hlb

end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **The pooled `XOR` publication from its opening `o` to its frees' end with the pool's way** (`.LBB507_105`): `xor_drop`, with
`PoolWay` for the frees' last runtime and the lines that the pool contract's `DrainEnd` returns (`XHead.poolWay`), from the same
witnesses (`AtXOpen.winW`, the view of `o`, `xor_release'`'s `DrainEnd` and `Woken`). -/
theorem xor_dropW {K0 KT : Nat} (hd : DrainSpecMachine rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m)
    (hfree : FreeSpec rt S)
    (hcode : Placed code K0) (hpT : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code KT) (h56 : 56 ≤ Sd)
    (hbud : rt.budget ≤ Sd + drainFrame) {o : MachineState} (ho : AtXOpen K0 rt S C m o)
    {dS σT hv dT σ hc cp dp dJ σ' d2} {mL : MachineData} (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL)
    (x : XOpenSt C ((C.Q .xor).idx (C.Q .xor).P 0) mL o.data) :
    Eventually (step1 Host.exe) (fun s ↦ ∃ (s95 : MachineState) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat),
      XPoolDroppedW K0 rt S C m hv hc dp cp σ2 l2 s95 s) o := by
  have hT : 2 ≤ C.T := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, hT, -⟩ := ho
    exact hT
  obtain ⟨w, wk⟩ := AtXOpen.winW (Sw := Sw) h ho r x
  have hv := AtXOpen.viewEntry (Sw := Sw) h ho
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hrsp, hrdi, -, -, -, -⟩ := hv
  have hmem := xview_mem (C := C) (Sd := Sd) K0 o.data
  have hk : Kept (xmW C o.data).dmem (xview K0 C Sd o.data).dmem := fun q hq ↦ by rw [hmem]; exact Open.put_kept hq
  have hsm : SameOutside (xmW C o.data).dmem (xview K0 C Sd o.data).dmem (InRange (C.F - 8#64) 8) := fun q hq ↦ by
    rw [hmem]; exact Open.put_off hq
  refine (xor_release' hd h hcode hpT h56 hbud ho r x).bind fun s95 ⟨hpc, _, _, hR, hwk, σ2, l2, hE⟩ ↦ ?_
  exact (XHead.poolDrop hcode h hT hfree r w wk hk hsm hrsp hrdi (job := xorJob C) rfl hE hR hpc).mono
    fun s hs ↦ ⟨s95, σ2, l2, XHead.poolWay h hT r w wk hk hsm hrsp hrdi (job := xorJob C) rfl hE hwk hR hs⟩

end

end

#guard_axioms PoolWay.of_release
#guard_axioms XHead.wayOut
#guard_axioms XHead.poolWay
#guard_axioms xor_dropW

end ProverX64V3Clmul.Trace.Append.Body
