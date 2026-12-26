module

public import ProverX64V3Clmul.Trace.Append.JoinR
public import ProverAsm.Heavy

/-!
# From `drain`'s return to a table's join's end (x86-64)

`set_after_drain` (the `SET` table) and `tbl_after_drain` (every table): from `drain`'s call (`PCall`, which carries
`JoinAt` from the publication) and its run (`AppendPost`), with the bytes the join reads left by `drain` (`DrainOff`,
`DrainOffT`), the join's walk (`set_join`, `tbl_join`) reaches the join's end with the `Pool` between two dispatches
again (`PoolAt.of_join`).
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-! ## From `drain`'s return -/

section
variable [Kraken.Labels]

/-- **A byte `drain` leaves**: off the runtime's state, mapped, not `drain`'s scratch stack, not the
counter: no part of `DrainFrame`. -/
theorem not_drainFrame {Sd : Nat} {σ : RtState} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {lines : Nat → BitVec 64 × Nat} {m : MachineData} {F p q : BitVec 64}
    (hrsp : rspOf m = F - 8#64) (hrdi : reg m .rdi = p) (hoff : OffRt σ T tbs off lines q)
    (hmap : (m.dmem.get? q).isSome) (hs : ¬ wakeSt F (Sd + drainFrame) q)
    (hc : ¬ InRange (p + BitVec.ofNat 64 poolCounter) 8 q) : ¬ DrainFrame Sd σ T lines m q := by
  rintro (h | h | h | h | ⟨i, hi, h⟩)
  · refine hs ?_
    unfold scratch at h
    rw [hrsp] at h
    unfold wakeSt InRange at *
    omega
  · rw [hrdi] at h; exact hc h
  · exact hoff.1 h
  · rw [Option.isNone_iff_eq_none] at h; rw [h] at hmap; cases hmap
  · exact hoff.2.2 i hi (.inr h)

end

/-- The counter's bytes are the `Pool`'s, at offsets `128` to `136`. -/
theorem counter_off {p : BitVec 64} (hnw : NoWrap p poolBytes) {i : Nat} (hi : i < poolBytes)
    (h : InRange (p + BitVec.ofNat 64 poolCounter) 8 (p + BitVec.ofNat 64 i)) : 128 ≤ i ∧ i < 136 := by
  unfold NoWrap poolBytes at hnw
  unfold poolBytes at hi
  have e1 : (p + BitVec.ofNat 64 poolCounter).toNat = p.toNat + 128 := toNat_add_ofNat _ _ (by
    unfold poolCounter; omega)
  have e2 : (p + BitVec.ofNat 64 i).toNat = p.toNat + i := toNat_add_ofNat _ _ (by omega)
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1, e2] at h
  omega

section
variable [Host]

/-- What the join takes of the bytes `drain` must leave, from `drain`'s call `m` (memory `d`,
runtime at `σ`, scratches `lines`) for the `Pool` at `p` (workers at `wp`, `T` of them): the `Pool`,
the workers' array, the statics and the frame's word at `F + 160` off the runtime's state (`OffRt`),
mapped, no row of the table's rows (`pos 0` to `pos N` of the chunks `cp`); the `Pool`, the array and
the statics off `drain`'s stack; the `Pool` apart from the frame, the array and the statics, the
frame apart from `GLOBAL_PANIC_COUNT`. -/
structure DrainOff (σ : RtState) (T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (lines : Nat → BitVec 64 × Nat) (S : Nat) (F p wp : BitVec 64) (cp : Nat → BitVec 64)
    (pos : Nat → Nat) (N : Nat) (d : DataMem) : Prop where
  off : ∀ q, (InRange p poolBytes q ∨ InRange wp (workerBytes * T) q ∨ Statics q ∨ InRange (slot F 160) 8 q) →
    OffRt σ T tbs off lines q ∧ (d.get? q).isSome ∧
      ∀ i, pos 0 ≤ i → i < pos N → ¬ rowReg .srow cp i q
  low : ∀ q, (InRange p poolBytes q ∨ InRange wp (workerBytes * T) q ∨ Statics q) → ¬ low F S q
  frameP : Apart (F - 8#64) 176 p poolBytes
  frameG : Apart (F - 8#64) 176 (addrOf globalPanicCountLabel) 8
  poolG : Apart p poolBytes (addrOf globalPanicCountLabel) 8
  poolW : Apart p poolBytes wp (workerBytes * T)
  poolS : ∀ q, InRange p poolBytes q → ¬ Statics q
  frameMapped : Mapped d (F - 8#64) 176

/-- **After `drain`'s return, the `SET` dispatch's join**: from `drain`'s call (`PCall`, memory `d0`
before the publication) and `drain`'s run (`AppendPost`, RSP back at `F`), with the bytes the join
reads left by `drain` (`DrainOff`), the machine reaches `.LBB507_311`, RSP `F`, memory as `drain` left
it but in the `Pool`, and the `Pool` between two dispatches again (`PoolAt`). -/
theorem set_after_drain {K0 : Nat} (hcode : Placed code K0) {rt : Runtime} {S Sw Sd : Nat}
    {σ : RtState} {F it cell : BitVec 64} {n C : Nat} {dp p wp : BitVec 64} {T w0 : Nat} {d0 : DataMem}
    {tbs : Nat → BitVec 64} {off : Nat} {lines : Nat → BitVec 64 × Nat} {cp : Nat → BitVec 64}
    {bytes : Nat → Nat → UInt8} {pos : Nat → Nat} {N : Nat} (hF : FrameFit S F) (hsd : Sd + drainFrame ≤ S)
    (hpool : PoolAt p wp T d0) {st : MachineState}
    (hc : PCall .set (K0 + b305Offset) Sd rt σ F it cell n C dp p wp T w0 Sw d0 st)
    (hd : DrainOff σ T tbs off lines S F p wp cp pos N st.data.dmem) {m' : MachineData}
    (hpost : AppendPost Tbl.set.kind cp bytes pos N Sd σ T lines st.data m') (hrsp' : reg m' .rsp = F)
    (hdf' : m'.df = false) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Kraken.label! ".LRowSetAppend_311" ∧
      reg st'.data .rsp = F ∧ st'.data.df = false ∧ Kept m'.dmem st'.data.dmem ∧
      SameOutside m'.dmem st'.data.dmem (InRange p poolBytes) ∧ PoolAt p wp T st'.data.dmem)
      ⟨m', Host.addrOf (K0 + b305Offset + Tbl.set.pRet)⟩ := by
  obtain ⟨-, -, hrsp, hrdi, -, -, -, -, hk0, -, hlk, hr13c, hjoin, hpk0, harr0, hst0⟩ := hc
  obtain ⟨hbytes, ⟨hsv, hkm⟩, -⟩ := hpost
  set m := st.data with hm
  have hrspm : rspOf m = F - 8#64 := hrsp
  have hpb := PoolAt.bytes hpool
  -- `drain` keeps a byte the join reads.
  have keep : ∀ q, (InRange p poolBytes q ∨ InRange wp (workerBytes * T) q ∨ Statics q ∨
      InRange (slot F 160) 8 q) → ¬ wakeSt F (Sd + drainFrame) q →
      ¬ InRange (p + BitVec.ofNat 64 poolCounter) 8 q → m'.dmem.get? q = m.dmem.get? q :=
    fun q hq hs hcn ↦ by
      obtain ⟨hoff, hmap, hrow⟩ := hd.off q hq
      exact (hbytes q (not_drainFrame hrspm hrdi hoff hmap hs hcn)).2 hrow
  have hnc : ∀ q, ¬ InRange p poolBytes q → ¬ InRange (p + BitVec.ofNat 64 poolCounter) 8 q :=
    fun q hq hin ↦ hq (inRange_shift hin (by decide) (by decide))
  have hnw : ∀ q, (InRange p poolBytes q ∨ InRange wp (workerBytes * T) q ∨ Statics q) →
      ¬ wakeSt F (Sd + drainFrame) q := fun q hq h ↦ hd.low q hq (wakeSt_low hF hsd h)
  have hPi : ∀ {i : Nat}, i < poolBytes → InRange p poolBytes (p + BitVec.ofNat 64 i) := fun hi ↦
    inRange_off0 hi (by decide)
  -- A `Pool` byte off the counter, kept by `drain`.
  have keepP : ∀ i < poolBytes, (i < 128 ∨ 136 ≤ i) →
      m'.dmem.get? (p + BitVec.ofNat 64 i) = m.dmem.get? (p + BitVec.ofNat 64 i) := fun i hi hic ↦
    keep _ (.inl (hPi hi)) (hnw _ (.inl (hPi hi))) fun h ↦ by
      have := counter_off hpb.2 hi h
      omega
  have hGS : ∀ i < 8, Statics (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inr (inRange_off0 hi (by decide)))
  have keepS : ∀ q, Statics q → m'.dmem.get? q = m.dmem.get? q := fun q hq ↦
    keep q (.inr (.inr (.inl hq))) (hnw q (.inr (.inr hq))) (hnc q fun h ↦ hd.poolS q h hq)
  have hjoin' : JoinAt p m'.dmem := hjoin.of_agree hkm
    (fun i hi1 hi2 ↦ keepP i hi2 (by unfold poolEntry at hi1; omega)) (fun i hi ↦ keepS _ (hGS i hi))
  -- The frame's word at `F + 160`: no `Pool` byte, off `drain`'s stack.
  have hlk0 : WordAt m.dmem (slot F 160) 8 (p + BitVec.ofNat 64 poolDispatchLock).toNat := hlk
  have hlk' : WordAt m'.dmem (slot F 160) 8 (p + BitVec.ofNat 64 poolDispatchLock).toNat :=
    hlk0.of_agree fun i hi ↦ by
      have hfr : InRange (F - 8#64) 176 (slot F 160 + BitVec.ofNat 64 i) :=
        frame_of_inRange hF (slot_inRange (by omega) hF.hi)
      refine keep _ (.inr (.inr (.inr (inRange_off0 hi (by decide))))) (slot_not_wakeSt hF hsd (by omega))
        (hnc _ fun h ↦ not_inRange_of_apart hd.frameP hF.noWrap hpb.2 h hfr)
  have hrsp'' : reg m' .rsp = F := hrsp'
  have hr13 : reg m' .r13 = p := (hsv .r13 rfl).trans hr13c
  have hpc : Host.addrOf (K0 + b305Offset + Tbl.set.pRet) = Host.addrOf (K0 + b316Offset + 0) := by
    congr 1
  refine Eventually.mono (set_join (joinSeg_placed hcode) (st := ⟨m', Host.addrOf (K0 + b305Offset + Tbl.set.pRet)⟩)
      hpc hrsp'' hdf' hr13 ⟨hjoin', fun i hi ↦ hkm _ (hd.frameMapped i hi), hF.noWrap, hlk', hd.frameP,
        hd.poolG, hd.frameG⟩)
    fun st' ⟨hpc', hrsp2, hdf2, hjp⟩ ↦ ⟨hpc', hrsp2, hdf2, hjp.kept, fun q hq ↦ hjp.same q fun ⟨i, hi, _, e⟩ ↦
      hq (e ▸ hPi hi), ?_⟩
  -- The `Pool` between two dispatches again.
  have hjw : ∀ q, ¬ InRange p poolBytes q → st'.data.dmem.get? q = m'.dmem.get? q := fun q hq ↦
    hjp.same q fun ⟨i, hi, _, e⟩ ↦ hq (e ▸ hPi hi)
  refine PoolAt.of_join hpool (fun q hq ↦ hjp.kept q (hkm q (hk0 q hq))) (fun i hi hP hJ ↦ ?_)
    (fun q hq ↦ ?_) (fun q hq ↦ ?_) hjp.lock hjp.panicLock hjp.payload
  · rw [hjp.same _ fun ⟨j, hj, hJj, e⟩ ↦ hJ (by
      have e' := congrArg BitVec.toNat e
      rw [toNat_add_ofNat _ _ (by have := hpb.2; unfold NoWrap at this; omega),
        toNat_add_ofNat _ _ (by have := hpb.2; unfold NoWrap at this; omega)] at e'
      rw [show i = j by omega]; exact hJj),
      keepP i hi (by unfold PubOff at hP; omega)]
    exact hpk0 i hi hP
  · have hnp : ¬ InRange p poolBytes q := not_inRange_of_apart hd.poolW hpb.2 (PoolAt.array hpool).2 hq
    rw [hjw q hnp, keep q (.inr (.inl hq)) (hnw q (.inr (.inl hq))) (hnc q hnp)]
    exact harr0 q hq
  · have hnp : ¬ InRange p poolBytes q := fun h ↦ hd.poolS q h hq
    rw [hjw q hnp, keepS q hq]
    exact hst0 q hq
end

/-! ## Every table's join -/

/-- The frame's word with the dispatch lock's address (but `KECCAK`'s, in RBX). -/
def lockW (t : Tbl) (F q : BitVec 64) : Prop := t.isKec = false ∧ InRange (slot F t.lockSlot) 8 q

section
variable [Kraken.Labels]

/-- What the join takes of the bytes `drain` must leave (`DrainOff`, for table `t`'s lock word
`lockW`): the `Pool`, the workers' array, the statics and the lock word off the runtime's state,
mapped, no row; the `Pool`, the array and the statics off `drain`'s stack; the `Pool` apart from
the frame, the array and the statics, the frame apart from `GLOBAL_PANIC_COUNT`. -/
structure DrainOffT (t : Tbl) (σ : RtState) (T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (lines : Nat → BitVec 64 × Nat) (S : Nat) (F p wp : BitVec 64) (cp : Nat → BitVec 64)
    (pos : Nat → Nat) (N : Nat) (d : DataMem) : Prop where
  off : ∀ q, (InRange p poolBytes q ∨ InRange wp (workerBytes * T) q ∨ Statics q ∨ lockW t F q) →
    OffRt σ T tbs off lines q ∧ (d.get? q).isSome ∧ ∀ i, pos 0 ≤ i → i < pos N → ¬ rowReg t.kind cp i q
  low : ∀ q, (InRange p poolBytes q ∨ InRange wp (workerBytes * T) q ∨ Statics q) → ¬ low F S q
  frameP : Apart (F - 8#64) 176 p poolBytes
  frameG : Apart (F - 8#64) 176 (addrOf globalPanicCountLabel) 8
  poolG : Apart p poolBytes (addrOf globalPanicCountLabel) 8
  poolW : Apart p poolBytes wp (workerBytes * T)
  poolS : ∀ q, InRange p poolBytes q → ¬ Statics q
  frameMapped : Mapped d (F - 8#64) 176

end

section
variable [Host]

/-- **After `drain`'s return, table `t`'s join**: from `drain`'s call (`PCall`, memory `d0` before
the publication; `CLOSED` in R13 for `KECCAK`) and `drain`'s run (`AppendPost`, RSP back at `F`), with
the bytes the join reads left by `drain` (`DrainOffT`), the machine reaches `Tbl.lJ`, RSP `F`, memory
as `drain` left it but in the `Pool`, and the `Pool` between two dispatches again (`PoolAt`). -/
theorem tbl_after_drain (t : Tbl) {K0 : Nat} (hcode : Placed code K0) {rt : Runtime} {S Sw Sd : Nat}
    {σ : RtState} {F it cell : BitVec 64} {n C : Nat} {dp p wp : BitVec 64} {T w0 : Nat} {d0 : DataMem}
    {tbs : Nat → BitVec 64} {off : Nat} {lines : Nat → BitVec 64 × Nat} {cp : Nat → BitVec 64}
    {bytes : Nat → Nat → UInt8} {pos : Nat → Nat} {N : Nat} (hF : FrameFit S F) (hsd : Sd + drainFrame ≤ S)
    (hpool : PoolAt p wp T d0) {st : MachineState}
    (hc : PCall t (K0 + t.pOff) Sd rt σ F it cell n C dp p wp T w0 Sw d0 st)
    (h13 : t.isKec = true → reg st.data .r13 = BitVec.ofNat 64 closedBit)
    (hd : DrainOffT t σ T tbs off lines S F p wp cp pos N st.data.dmem) {m' : MachineData}
    (hpost : AppendPost t.kind cp bytes pos N Sd σ T lines st.data m') (hrsp' : reg m' .rsp = F)
    (hdf' : m'.df = false) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Kraken.label! t.lJ ∧
      reg st'.data .rsp = F ∧ st'.data.df = false ∧ Kept m'.dmem st'.data.dmem ∧
      SameOutside m'.dmem st'.data.dmem (InRange p poolBytes) ∧ PoolAt p wp T st'.data.dmem)
      ⟨m', Host.addrOf (K0 + t.pOff + t.pRet)⟩ := by
  obtain ⟨-, -, hrsp, hrdi, -, -, -, -, hk0, -, hlk, hr13c, hjoin, hpk0, harr0, hst0⟩ := hc
  obtain ⟨hbytes, ⟨hsv, hkm⟩, -⟩ := hpost
  set m := st.data with hm
  have hrspm : rspOf m = F - 8#64 := hrsp
  have hpb := PoolAt.bytes hpool
  -- `drain` keeps a byte the join reads.
  have keep : ∀ q, (InRange p poolBytes q ∨ InRange wp (workerBytes * T) q ∨ Statics q ∨ lockW t F q) →
      ¬ wakeSt F (Sd + drainFrame) q →
      ¬ InRange (p + BitVec.ofNat 64 poolCounter) 8 q → m'.dmem.get? q = m.dmem.get? q :=
    fun q hq hs hcn ↦ by
      obtain ⟨hoff, hmap, hrow⟩ := hd.off q hq
      exact (hbytes q (not_drainFrame hrspm hrdi hoff hmap hs hcn)).2 hrow
  have hnc : ∀ q, ¬ InRange p poolBytes q → ¬ InRange (p + BitVec.ofNat 64 poolCounter) 8 q :=
    fun q hq hin ↦ hq (inRange_shift hin (by decide) (by decide))
  have hnw : ∀ q, (InRange p poolBytes q ∨ InRange wp (workerBytes * T) q ∨ Statics q) →
      ¬ wakeSt F (Sd + drainFrame) q := fun q hq h ↦ hd.low q hq (wakeSt_low hF hsd h)
  have hPi : ∀ {i : Nat}, i < poolBytes → InRange p poolBytes (p + BitVec.ofNat 64 i) := fun hi ↦
    inRange_off0 hi (by decide)
  have keepP : ∀ i < poolBytes, (i < 128 ∨ 136 ≤ i) →
      m'.dmem.get? (p + BitVec.ofNat 64 i) = m.dmem.get? (p + BitVec.ofNat 64 i) := fun i hi hic ↦
    keep _ (.inl (hPi hi)) (hnw _ (.inl (hPi hi))) fun h ↦ by
      have := counter_off hpb.2 hi h
      omega
  have hGS : ∀ i < 8, Statics (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inr (inRange_off0 hi (by decide)))
  have keepS : ∀ q, Statics q → m'.dmem.get? q = m.dmem.get? q := fun q hq ↦
    keep q (.inr (.inr (.inl hq))) (hnw q (.inr (.inr hq))) (hnc q fun h ↦ hd.poolS q h hq)
  have hjoin' : JoinAt p m'.dmem := hjoin.of_agree hkm
    (fun i hi1 hi2 ↦ keepP i hi2 (by unfold poolEntry at hi1; omega)) (fun i hi ↦ keepS _ (hGS i hi))
  -- The lock word: in the frame, no `Pool` byte, off `drain`'s stack; or RBX, kept.
  have hlk' : t.isKec = false →
      WordAt m'.dmem (slot F t.lockSlot) 8 (p + BitVec.ofNat 64 poolDispatchLock).toNat := fun hkf ↦ by
    have hlk0 : WordAt m.dmem (slot F t.lockSlot) 8 (p + BitVec.ofNat 64 poolDispatchLock).toNat := by
      have : LockAt t F p m := hlk
      unfold LockAt at this
      rwa [ite_eq_right (by rintro rfl; cases hkf)] at this
    have hls := t.lockSlot_le
    exact hlk0.of_agree fun i hi ↦ by
      have hfr : InRange (F - 8#64) 176 (slot F t.lockSlot + BitVec.ofNat 64 i) :=
        frame_of_inRange hF (slot_inRange (by omega) hF.hi)
      exact keep _ (.inr (.inr (.inr ⟨hkf, inRange_off0 hi (by decide)⟩))) (slot_not_wakeSt hF hsd (by omega))
        (hnc _ fun h ↦ not_inRange_of_apart hd.frameP hF.noWrap hpb.2 h hfr)
  have hrsp'' : reg m' .rsp = F := hrsp'
  have hrp : reg m' t.rPool = p := (hsv t.rPool (by cases t <;> rfl)).trans hr13c
  have hk : t.isKec = true → reg m' .r13 = BitVec.ofNat 64 closedBit ∧
      reg m' .rbx = p + BitVec.ofNat 64 poolDispatchLock := fun hkt ↦ by
    have ht : t = .kec := by cases t <;> first | rfl | cases hkt
    subst ht
    have : LockAt .kec F p m := hlk
    unfold LockAt at this
    rw [ite_eq_left rfl] at this
    exact ⟨(hsv .r13 rfl).trans (h13 rfl), (hsv .rbx rfl).trans this⟩
  have hpc : Host.addrOf (K0 + t.pOff + t.pRet) = Host.addrOf (K0 + t.jsOff + 0) := by
    rw [Nat.add_zero, Nat.add_assoc, t.jsOff_eq]
  refine Eventually.mono (tbl_join t hcode (st := ⟨m', Host.addrOf (K0 + t.pOff + t.pRet)⟩)
      hpc hrsp'' hdf' hrp hk ⟨hjoin', fun i hi ↦ hkm _ (hd.frameMapped i hi), hF.noWrap, hlk', hd.frameP,
        hd.poolG, hd.frameG⟩)
    fun st' ⟨hpc', hrsp2, hdf2, hjp⟩ ↦ ⟨hpc', hrsp2, hdf2, hjp.kept, fun q hq ↦ hjp.same q fun ⟨i, hi, _, e⟩ ↦
      hq (e ▸ hPi hi), ?_⟩
  -- The `Pool` between two dispatches again.
  have hjw : ∀ q, ¬ InRange p poolBytes q → st'.data.dmem.get? q = m'.dmem.get? q := fun q hq ↦
    hjp.same q fun ⟨i, hi, _, e⟩ ↦ hq (e ▸ hPi hi)
  refine PoolAt.of_join hpool (fun q hq ↦ hjp.kept q (hkm q (hk0 q hq))) (fun i hi hP hJ ↦ ?_)
    (fun q hq ↦ ?_) (fun q hq ↦ ?_) hjp.lock hjp.panicLock hjp.payload
  · rw [hjp.same _ fun ⟨j, hj, hJj, e⟩ ↦ hJ (by
      have e' := congrArg BitVec.toNat e
      rw [toNat_add_ofNat _ _ (by have := hpb.2; unfold NoWrap at this; omega),
        toNat_add_ofNat _ _ (by have := hpb.2; unfold NoWrap at this; omega)] at e'
      rw [show i = j by omega]; exact hJj),
      keepP i hi (by unfold PubOff at hP; omega)]
    exact hpk0 i hi hP
  · have hnp : ¬ InRange p poolBytes q := not_inRange_of_apart hd.poolW hpb.2 (PoolAt.array hpool).2 hq
    rw [hjw q hnp, keep q (.inr (.inl hq)) (hnw q (.inr (.inl hq))) (hnc q hnp)]
    exact harr0 q hq
  · have hnp : ¬ InRange p poolBytes q := fun h ↦ hd.poolS q h hq
    rw [hjw q hnp, keepS q hq]
    exact hst0 q hq

end

end

end ProverX64V3Clmul.Trace.Append
