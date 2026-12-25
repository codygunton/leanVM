module

public import ProverX64V3Clmul.Pool.FinishCall.CntInline
public import ProverX64V3Clmul.Pool.FinishCall.CntPub

/-!
# The count pass's published path in `segments::run`, to `drain`'s call (x86-64)

`cnt_drain`: from the chain's end at `POOL`'s test (`3965`), with two threads or more and at least
`4097` pcs, the publication (`cnt_pub`) reaches `drain`'s call with what `finishCounts_site_env`
takes (`CountsPre`), for the runtime's state `σ'` after the buffer's allocation and the count
pass's layout over the buffer (`CntDrain`).

The allocation moves the runtime from `σ` to `σ'`, owning only what it owned or what was unmapped
(`AllocOut.own`): a byte mapped at `L608` and not the runtime's then is not the runtime's now
(`AllocOut.notOwn`, `AllocOut.offRt`). The buffer's bytes were the runtime's or unmapped at `L608`,
so they are no scratch's and no GOT slot's (`AllocOut.bufOff`).
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.SegmentsRun

@[expose] public section

section
variable [Kraken.Labels]

/-- What `finishCounts_site_env` takes at `drain`'s call, for the layout `C`, on `S` bytes of
`drain`'s stack. -/
def CountsPre (S T : Nat) (vt cell : BitVec 64) (w0 : Nat) (rt : Runtime) (σ : RtState)
    (tbs : Nat → BitVec 64) (off : Nat) (lines : Nat → BitVec 64 × Nat) (C : CountsLayout)
    (m : MachineData) : Prop :=
  DrainPre S T (finishCountsJob C.data vt C.P) cell 0 w0 m ∧ CountsInv C m.dmem ∧
    RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
    (∀ p, C.J p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
    ∀ p, scratchRet m (S + drainFrame) p → ¬ C.J p

end

section
variable [Host]

/-- **At `drain`'s call for the count pass's job**, from the chain's memory `d0`, the runtime at `σ`:
`drain(p)` with the return address directive `4007`, RSP the return slot, R13 `0`, the `Pool` as the
join reads it (`JoinAt`), what `finishCounts_site_env` takes (`CountsPre`) for the layout over the
buffer `b`, the lock's address in the frame at `128` and `IN_TASK`'s at `64`; memory kept from `d0`,
changed only in the stack, `IN_TASK` and the pool's memory, the `Pool` only at the publication's
offsets, the workers' array not; the pool at `d0` (`PPool`), off the runtime's state and holding no
count; the stack and the statics off the runtime's state, the stack mapped, `TOPOLOGY` at `d0`. -/
structure CntDrain (k S Sd : Nat) (rt : Runtime) (σ : RtState) (R it cell b tot : BitVec 64)
    (seg : Nat → BitVec 64) (L P T w0 : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (lines : Nat → BitVec 64 × Nat) (p wp : BitVec 64) (d0 : DataMem) (st : MachineState) :
    Prop where
  pc : st.pc = Kraken.label! drainLabel
  ret : retOf st.data = Host.addrOf (k + 4007)
  rsp : reg st.data .rsp = R - 8#64
  rdi : reg st.data .rdi = p
  r13 : reg st.data .r13 = 0#64
  rbp : reg st.data .rbp = p
  join : JoinAt p st.data.dmem
  pre : CountsPre Sd T (vtA cntVt) cell w0 rt σ tbs off lines (cntLayout R tot b seg L P) st.data
  lock : WordAt st.data.dmem (R + 128#64) 8 (p + BitVec.ofNat 64 poolDispatchLock).toNat
  itW : WordAt st.data.dmem (R + 64#64) 8 it.toNat
  kept : Kept d0 st.data.dmem
  same : SameOutside d0 st.data.dmem (fun q ↦ stk R S q ∨ InRange it 1 q ∨ PoolMem p wp T d0 q)
  poolKeep : ∀ i < poolBytes, ¬ PubOff i →
    st.data.dmem.get? (p + BitVec.ofNat 64 i) = d0.get? (p + BitVec.ofNat 64 i)
  arr : ∀ q, InRange wp (workerBytes * T) q → st.data.dmem.get? q = d0.get? q
  pp : PPool cntVt S R it cell p wp T σ d0
  ppOff : ∀ q, PoolMem p wp T d0 q → OffRt σ T tbs off lines q
  ppCnt : ∀ q, PoolMem p wp T d0 q → ∀ j < P, ¬ slotReg tot seg L j q
  stkOff : ∀ q, stk R S q → OffRt σ T tbs off lines q ∧ (d0.get? q).isSome
  statOff : ∀ q, Statics q → OffRt σ T tbs off lines q
  topo : TopologyAt T d0
  fw : FWords cntOs R d0 st.data.dmem

end

end

public section

/-! ## The runtime after the allocation -/

section
variable [Kraken.Labels]

theorem PoolAt.memMapped {p wp : BitVec 64} {T : Nat} {d : DataMem} (h : PoolAt p wp T d)
    {q : BitVec 64} (hq : PoolMem p wp T d q) : (d.get? q).isSome :=
  h.2.2.2.2.2.2.2.2.2.2.2.1 q hq

/-- The statics are mapped where `TOPOLOGY` and the pool are. -/
theorem statics_mapped {T : Nat} {p wp : BitVec 64} {d : DataMem} (ht : TopologyAt T d)
    (hp : PoolAt p wp T d) {q : BitVec 64} (hq : Statics q) : (d.get? q).isSome := by
  rcases hq with hq | hq | hq
  · obtain ⟨i, hi, rfl⟩ : ∃ i < topoBytes, q = addrOf topologyLabel + BitVec.ofNat 64 i :=
      ⟨_, hq, (addr_of_sub' _ _).symm⟩
    exact TopologyAt.mapped ht i hi
  · obtain ⟨i, hi, rfl⟩ : ∃ i < poolStaticBytes, q = addrOf poolLabel + BitVec.ofNat 64 i :=
      ⟨_, hq, (addr_of_sub' _ _).symm⟩
    exact PoolAt.staticMapped hp i hi
  · obtain ⟨i, hi, rfl⟩ : ∃ i < 8, q = addrOf globalPanicCountLabel + BitVec.ofNat 64 i :=
      ⟨_, hq, (addr_of_sub' _ _).symm⟩
    exact (PoolAt.noPanic hp).1 i hi

variable {rt : Runtime} {Sa : Nat} {R it b : BitVec 64} {L : Nat} {σ σ' : RtState}
  {d d1 : DataMem}

/-- A byte mapped at `L608` and not the runtime's is not the runtime's after the allocation. -/
theorem AllocOut.notOwn (ha : AllocOut rt Sa R it σ σ' b L d d1) {q : BitVec 64}
    (hq : (d.get? q).isSome) (ho : ¬ σ.own q) : ¬ σ'.own q := fun h' ↦
  (ha.own q h').elim ho fun hn ↦ by
    rw [Option.isNone_iff_eq_none] at hn
    rw [hn] at hq
    exact absurd hq (by simp)

theorem AllocOut.offRt (ha : AllocOut rt Sa R it σ σ' b L d d1) {T : Nat} {tbs : Nat → BitVec 64}
    {off : Nat} {lines : Nat → BitVec 64 × Nat} {q : BitVec 64} (hoff : OffRt σ T tbs off lines q)
    (hq : (d.get? q).isSome) : OffRt σ' T tbs off lines q :=
  ⟨ha.notOwn hq hoff.1, hoff.2.1, hoff.2.2⟩

/-- **The buffer's bytes are off the runtime's state** after the allocation: not its, no GOT
slot's (the buffer is a live block), and no scratch's (each scratch's cell and lines were mapped
and not the runtime's at `L608`, where the buffer's bytes were the runtime's or unmapped). -/
theorem AllocOut.bufOff (ha : AllocOut rt Sa R it σ σ' b L d d1) {T : Nat}
    {tbs : Nat → BitVec 64} {off : Nat} {lines : Nat → BitVec 64 × Nat}
    (htls : TlsScratch σ T tbs off lines d) (hla : LiveApart σ d) {q : BitVec 64}
    (hq : InRange b (8 * L) q) : OffRt σ' T tbs off lines q := by
  rcases ha.blk with hL | ⟨hlive, -, hbb⟩
  · subst hL; unfold InRange at hq; omega
  have e := addr_of_sub' b q
  have hb := hbb _ hq
  rw [e] at hb
  -- A byte mapped at `L608` and not the runtime's is not the buffer's.
  have hno : (d.get? q).isSome → ¬ σ.own q → False := fun hm ho ↦
    hb.1.elim ho fun hn ↦ by
      rw [Option.isNone_iff_eq_none] at hn
      rw [hn] at hm
      exact absurd hm (by simp)
  refine ⟨hb.2, fun l hl i hi hin ↦ ?_, fun i hi hs ↦ ?_⟩
  · have := (ha.rt.2.2.2.1 _ hlive) l hl i hi
    rw [eq_of_inRange_one hin] at this
    exact this hq
  · obtain ⟨hsc, hl0, -, hown⟩ := htls i hi
    rcases hs with hs | hs
    · have hm := hsc.2.2.2.2.2.2.2.2.1 _ hs
      rw [addr_of_sub'] at hm
      exact hno hm (hown q hs).1
    · have hm : (d.get? ((lineBlock (lines i)).1 +
          BitVec.ofNat 64 (q - (lineBlock (lines i)).1).toNat)).isSome := hsc.2.2.2.2.2.2.2.1 _ hs
      rw [addr_of_sub'] at hm
      have hpos : 0 < (lines i).2 := by
        unfold InRange lineBlock at hs
        rcases Nat.eq_zero_or_pos (lines i).2 with h0 | h0
        · rw [h0] at hs; simp at hs
        · exact h0
      have := hla.1 _ (hl0 hpos) _ hs
      rw [addr_of_sub'] at this
      exact hno hm this

/-- The workers' scratches after the allocation, in memory `d'` that keeps `d`'s cells. -/
theorem TlsScratch.alloc {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {lines : Nat → BitVec 64 × Nat} (ha : AllocOut rt Sa R it σ σ' b L d d1)
    (h : TlsScratch σ T tbs off lines d) {d' : DataMem} (hk : Kept d d')
    (hag : ∀ i < T, ∀ q, InRange (scratchCell (tbs i) off) scratchCellBytes q → d'.get? q = d.get? q) :
    TlsScratch σ' T tbs off lines d' := fun i hi ↦ by
  obtain ⟨hsc, hl0, hdis, hown⟩ := h i hi
  refine ⟨hsc.of_sameOutside (R := fun q ↦ ¬ InRange (scratchCell (tbs i) off) scratchCellBytes q) hk
      (fun q hq ↦ hag i hi q (Classical.not_not.mp hq)) fun j hj _ hR ↦ hR (inRange_add (by decide) hj),
    fun h0 ↦ ha.live _ (hl0 h0), hdis, fun q hq ↦ ⟨ha.notOwn ?_ (hown q hq).1, (hown q hq).2⟩⟩
  have hm := hsc.2.2.2.2.2.2.2.2.1 _ hq
  rwa [addr_of_sub'] at hm

end

/-! ## The published path -/

section
variable [Host] {k : Nat}

/-- **The runtime at the chain's end**: at `σ'` after the allocation, the buffer, the chain's words
and `IN_TASK` off its memory. -/
theorem chain_rt {rt : Runtime} {S Sw Sd Sa : Nat} {R it cell base rs tot : BitVec 64}
    {seg : Nat → BitVec 64} {L P T w0 : Nat} {σ σ' : RtState} {tbs : Nat → BitVec 64} {off : Nat}
    {lines : Nat → BitVec 64 × Nat} {d d1 : DataMem}
    (h : CntSite rt S Sw Sd Sa R it cell base rs tot seg L P T w0 σ tbs off lines d)
    {b : BitVec 64} {dc : DataMem} (ha : AllocOut rt Sa R it σ σ' b L d d1)
    (hcp : Copied b base L d1 dc L) {m : MachineData} (ho : ChainOut R it b tot seg L P dc m) :
    RtAt rt σ' m.dmem := by
  have hF := h.frame
  have hitm : (d.get? it).isSome := by have := h.itm 0 (by decide); rwa [BitVec.add_zero] at this
  refine RtAt.of_same (W := fun q ↦ InRange b (8 * L) q ∨ chainW R q ∨ InRange it 1 q) ha.rt
    (fun q hq ↦ ho.kept q (hcp.2.2 q hq))
    (fun q hq ↦ (ho.same q fun h' ↦ hq (.inr h')).trans (hcp.2.1 q fun h' ↦ hq (.inl h')))
    (fun q hq ↦ ?_) fun l hl i hi hq ↦ ?_
  · rcases hq with hq | hq | hq
    · rcases ha.blk with hL | ⟨-, -, hbb⟩
      · subst hL; unfold InRange at hq; omega
      · have := (hbb _ hq).2
        rwa [addr_of_sub'] at this
    · have hs := chainW_stk hF hq
      exact ha.notOwn (h.lowOk q hs).1 (h.lowOk q hs).2
    · rw [eq_of_inRange_one hq]
      exact ha.notOwn hitm h.itOwn
  · rcases hq with hq | hq | hq
    · rcases ha.blk with hL | ⟨hlive, -, -⟩
      · subst hL; unfold InRange at hq; omega
      · exact (ha.rt.2.2.2.1 _ hlive) l hl i hi hq
    · exact h.got l hl i hi (chainW_stk hF hq)
    · exact h.itGot l hl i hi (by rw [eq_of_inRange_one hq]; simp [InRange])

/-- **The count pass's published path** (`POOL`'s test, `3965`, to `drain`'s call): from the chain's
end, with at least two threads, `drain(p)` with what `finishCounts_site_env` takes (`CntDrain`), the
runtime at its state `σ'` after the allocation. -/
theorem cnt_drain (hp : Placed code k) {rt : Runtime} {S Sw Sd Sa : Nat}
    {R it cell base rs tot : BitVec 64} {seg : Nat → BitVec 64} {L P T w0 : Nat} {σ : RtState}
    {tbs : Nat → BitVec 64} {off : Nat} {lines : Nat → BitVec 64 × Nat} {d : DataMem}
    (h : CntSite rt S Sw Sd Sa R it cell base rs tot seg L P T w0 σ tbs off lines d)
    (hwake : FutexWakeSpec Sw) {st0 st st' : MachineState}
    (hc : CHead k rt Sa R it base L σ d st0 st) (hpc : st'.pc = Host.addrOf (k + 3965))
    (hT : 2 ≤ T) (hdf : st'.data.df = false)
    (ho : ChainOut R it (reg st.data .rax) tot seg L P st.data.dmem st'.data) :
    Eventually (step1 Host.exe) (fun s ↦ ∃ σ' p wp, (∃ d1, AllocOut rt Sa R it σ σ' (reg st.data .rax) L d d1) ∧
      PPool cntVt S R it cell p wp T σ d ∧ CntDrain k S Sd rt σ' R it cell (reg st.data .rax) tot seg L P T w0 tbs off lines p wp
        st'.data.dmem s) st' := by
  have hF := h.frame
  have hsa := h.sa
  have hnb := hc.notBuf
  have hkm : Kept d st'.data.dmem := fun q hq ↦ ho.kept q (hc.kept q hq)
  have keep : ∀ q, (d.get? q).isSome → ¬ σ.own q → ¬ stk R S q → ¬ InRange it 1 q →
      st'.data.dmem.get? q = d.get? q := fun q hq hown hs hi ↦ chain_keep hF hsa hc ho hq hown hs hi
  obtain ⟨hscan, hsh⟩ := cnt_scanOk h hc ho
  obtain ⟨-, -, -, -, -, σ', d1, ha, hcp⟩ := hc
  set b := reg st.data .rax
  set dm := st'.data.dmem with hdm
  have hrt' : RtAt rt σ' dm := chain_rt h ha hcp ho
  have hL8 : 8 * L < 2 ^ 64 := by have := h.o64; omega
  have hitm : (d.get? it).isSome := by have := h.itm 0 (by decide); rwa [BitVec.add_zero] at this
  have hitS : ∀ q, InRange it 1 q → ¬ stk R S q := fun q hq hs ↦ by
    rw [eq_of_inRange_one hq] at hs; exact h.itLow hs
  -- The pool at the chain's end.
  obtain ⟨p, wp, hpp, hppOff, hppFar⟩ := h.pool hT
  have hpool := hpp.pre.pool
  have hstatM : ∀ q, Statics q → (d.get? q).isSome := fun q hq ↦ statics_mapped h.topo hpool hq
  have hitNS : ∀ q, Statics q → ¬ InRange it 1 q := fun q hq hi ↦
    h.itStatics (eq_of_inRange_one hi ▸ hq)
  have hstat : ∀ q, Statics q → dm.get? q = d.get? q := fun q hq ↦
    keep q (hstatM q hq) (h.statOff q hq).1 (h.statLow q hq) (hitNS q hq)
  have hagP : ∀ q, PoolMem p wp T d q → dm.get? q = d.get? q := fun q hq ↦
    keep q (PoolAt.memMapped hpool hq) (hppOff q hq).1 (hpp.lowPool q hq)
      fun hi ↦ hpp.pre.itApart (eq_of_inRange_one hi ▸ hq)
  have hiff : ∀ q, PoolMem p wp T dm q ↔ PoolMem p wp T d q :=
    poolMem_congr fun q hq ↦ hagP q ⟨hT, .inr (.inl hq)⟩
  have hppm : PPool cntVt S R it cell p wp T σ' dm :=
    ⟨hpp.pre.of_agree hT (fun q hq ↦ hq.elim (hagP q) (hstat q))
        (fun q hq ↦ ha.notOwn (PoolAt.memMapped hpool hq) (hpp.pre.own q hq)),
      fun q hq ↦ hpp.lowPool q ((hiff q).mp hq), fun i hi hq ↦ hpp.vtPool i hi ((hiff _).mp hq)⟩
  -- The publication's hypotheses at the chain's end.
  have htopo : TopologyAt T dm := TopologyAt.of_agree h.topo fun i hi ↦
    hstat _ (.inl (inRange_add (by decide) hi))
  have hy : PHyp cntVt finishCountsTrampoline rt S Sw Sd R it cell T w0 σ' dm :=
    { frame := hF, align := h.align, sw := h.sw, sd := h.sd
      lowOk := fun q hq ↦ ⟨hkm q (h.lowOk q hq).1, ha.notOwn (h.lowOk q hq).1 (h.lowOk q hq).2⟩
      got := h.got, rt := hrt', topo := htopo
      topoNw := h.topoNw, poolNw := h.poolNw, panicNw := h.panicNw, tlt := h.tlt
      cellW := h.cellW.of_agree fun i hi ↦ keep _ (h.cellW.1 i hi) (h.cellOwn i hi) (h.cellLow i hi)
        fun hi' ↦ h.itCell (eq_of_inRange_one hi' ▸ inRange_add (by decide) hi)
      w0 := h.w0, statLow := h.statLow, cellLow := h.cellLow, itLow := h.itLow
      vt := h.vt.of_agree fun i hi ↦ keep _ (h.vt.1 i hi) (h.vtOff i hi).2.2 (h.vtOff i hi).1
        (h.vtOff i hi).2.1
      vtNw := h.vtNw, vtOff := fun i hi ↦ ⟨(h.vtOff i hi).1, (h.vtOff i hi).2.1⟩ }
  have hP64 : (P + 4096 - 1) / 4096 < 2 ^ 64 := by have := h.totNw; omega
  refine (cnt_pub hp hy hppm hT hwake hP64 hsh.nT hpc ho.rsp hdf rfl).mono fun s hs ↦
    ⟨σ', p, wp, ⟨d1, ha⟩, hpp, ?_⟩
  obtain ⟨hpc2, hret2, hrsp2, hrdi2, hr132, hrbp2, hjoin2, hpre2, hrt2, hla2, hk2, hs2, hpk2, harr2⟩ := hs
  set m2 := s.data.dmem
  -- What the publication writes is the stack's or the pool's.
  have hW : ∀ q, pubW 128 R Sw p wp T dm q → stk R S q ∨ PoolMem p wp T dm q := by
    intro q hq
    rcases hq with hq | hq | hq | hq
    · exact .inl (hF.win_stk (lo := 128) (by decide) (by decide) hq)
    · exact .inr ⟨hT, .inl hq⟩
    · exact .inr (hq.poolMem hT)
    · exact .inl (wakeSt_stk hF h.sw hq)
  have hsm : SameOutside dm m2 (fun q ↦ stk R S q ∨ InRange it 1 q ∨ PoolMem p wp T dm q) :=
    fun q hq ↦ hs2 q fun hw ↦ (hW q hw).elim (fun h' ↦ hq (.inl h')) fun h' ↦ hq (.inr (.inr h'))
  have hk02 : Kept d m2 := fun q hq ↦ hk2 q (hkm q hq)
  -- A byte mapped at `L608`, not the runtime's, off the stack, `IN_TASK` and the pool.
  have keep2 : ∀ q, (d.get? q).isSome → ¬ σ.own q → ¬ stk R S q → ¬ InRange it 1 q →
      ¬ PoolMem p wp T d q → m2.get? q = d.get? q := fun q hq hown hs hi hpm ↦
    (hsm q fun hc ↦ hc.elim hs fun hc ↦ hc.elim hi fun hc ↦ hpm ((hiff q).mp hc)).trans
      (keep q hq hown hs hi)
  -- The buffer holds no byte mapped at `L608` and not the runtime's.
  have hbufS : ∀ q, InRange b (8 * L) q → ¬ stk R S q := fun q hq hs ↦
    hnb q (h.lowOk q hs).1 (h.lowOk q hs).2 hq
  have hbufP : ∀ q, InRange b (8 * L) q → ¬ PoolMem p wp T dm q := fun q hq hpm ↦ by
    have hpm' := (hiff q).mp hpm
    exact hnb q (PoolAt.memMapped hpool hpm') (hppOff q hpm').1 hq
  have hrspm : rspOf s.data = R - 8#64 := hrsp2
  have hsr : ∀ q, scratchRet s.data (Sd + drainFrame) q → wakeSt R (Sd + drainFrame) q := fun q hq ↦ by
    unfold scratchRet at hq; rw [hrspm] at hq; exact hq
  -- The trampoline's words survive the publication.
  have hreads : ∀ q, (cntLayout R tot b seg L P).Reads q → m2.get? q = dm.get? q := by
    intro q hq
    refine hs2 q fun hw ↦ ?_
    rcases cntReads hL8 hq with ⟨o, ho1, ho2, hin⟩ | hin
    · have hge := hF.win_ge (by omega) (by decide) hin
      have hs : stk R S q := hF.win_stk (by omega) (by decide) hin
      rcases hw with hw | hw | hw | hw
      · have := hF.win_ge (lo := 128) (n := 8) (by decide) (by decide) hw
        omega
      · exact hpp.lowPool q ((hiff q).mp ⟨hT, .inl hw⟩) hs
      · exact hpp.lowPool q ((hiff q).mp (hw.poolMem hT)) hs
      · have := wakeSt_lt hF h.sw hw
        omega
    · rcases hW q hw with hs | hpm
      · exact hbufS q hin hs
      · exact hbufP q hin hpm
  have hcntOff : ∀ q, (cntLayout R tot b seg L P).J q ∨ scratchRet s.data (Sd + drainFrame) q →
      OffRt σ' T tbs off lines q := by
    rintro q (hq | hq)
    · rcases hq with hq | ⟨j, hj, hr⟩
      · rcases cntReads hL8 hq with ⟨o, -, ho2, hin⟩ | hin
        · have hs : stk R S q := hF.win_stk (by omega) (by decide) hin
          exact ha.offRt (h.rtOff q (.inl hs)) (h.lowOk q hs).1
        · exact ha.bufOff h.tls h.rt.2.1 hin
      · exact ha.offRt (h.rtOff q (.inr (.inr (.inr (.inr ⟨j, hj, hr⟩))))) (h.slotOk hj hr).1
    · have hs := wakeSt_stk hF h.sd (hsr q hq)
      exact ha.offRt (h.rtOff q (.inl hs)) (h.lowOk q hs).1
  have hnotJ : ∀ q, scratchRet s.data (Sd + drainFrame) q → ¬ (cntLayout R tot b seg L P).J q := by
    intro q hq hj
    have hw := hsr q hq
    have hs := wakeSt_stk hF h.sd hw
    rcases hj with hj | ⟨j, hj, hr⟩
    · rcases cntReads hL8 hj with ⟨o, -, ho2, hin⟩ | hin
      · have := hF.win_ge (by omega) (by decide) hin
        have := wakeSt_lt hF h.sd hw
        omega
      · exact hbufS q hin hs
    · exact h.frameCnt q hs j hj hr
  -- The workers' scratches' cells: off the stack, `IN_TASK` and the pool.
  have htls : TlsScratch σ' T tbs off lines m2 := by
    refine TlsScratch.alloc ha h.tls hk02 fun i hi q hq ↦ ?_
    obtain ⟨hsc, -, -, hown⟩ := h.tls i hi
    have hm := hsc.2.2.2.2.2.2.2.2.1 _ hq
    rw [addr_of_sub'] at hm
    refine keep2 q hm (hown q hq).1 (fun hs ↦ (h.rtOff q (.inl hs)).2.2 i hi (.inl hq))
      (fun hit ↦ (h.rtOff q (.inr (.inl hit))).2.2 i hi (.inl hq))
      fun hpm ↦ (hppOff q hpm).2.2 i hi (.inl hq)
  have hitW : WordAt m2 (R + 64#64) 8 it.toNat := hsh.itW.of_agree fun i hi ↦ by
    have e : R + 64#64 + BitVec.ofNat 64 i = R + BitVec.ofNat 64 (64 + i) := add_ofNat_add_ofNat _ _ _
    have hs : stk R S (R + 64#64 + BitVec.ofNat 64 i) :=
      hF.win_stk (lo := 64) (n := 8) (by decide) (by decide) (inRange_add (by decide) hi)
    refine hs2 _ fun hw ↦ ?_
    rcases hw with hw | hw | hw | hw
    · rw [e] at hw; exact hF.not_win_lt (lo := 128) (n := 8) (by omega) (by omega) hw
    · exact hpp.lowPool _ ((hiff _).mp ⟨hT, .inl hw⟩) hs
    · exact hpp.lowPool _ ((hiff _).mp (hw.poolMem hT)) hs
    · rw [e] at hw; exact not_wakeSt_off hF h.sw (by omega) hw
  exact ⟨hpc2, hret2, hrsp2, hrdi2, hr132, hrbp2, hjoin2,
    ⟨hpre2, hsh.inv.of_reads hk2 hreads, hrt2, htls, hcntOff, hnotJ⟩, hla2, hitW, hk2, hsm,
    hpk2, harr2, hppm,
    fun q hq ↦ ha.offRt (hppOff q ((hiff q).mp hq)) (PoolAt.memMapped hpool ((hiff q).mp hq)),
    fun q hq j hj hr ↦ hppFar q (.inr (.inr ⟨j, hj, hr⟩)) ((hiff q).mp hq),
    fun q hq ↦ ⟨ha.offRt (h.rtOff q (.inl hq)) (h.lowOk q hq).1, hkm q (h.lowOk q hq).1⟩,
    fun q hq ↦ ha.offRt (h.statOff q hq) (hstatM q hq), htopo,
    fwords_pub hF h.sw (by decide) hT (fun q hq ↦ hppm.lowPool q hq) hs2 (by decide)⟩

end

end

end ProverX64V3Clmul.Pool.FinishCall
