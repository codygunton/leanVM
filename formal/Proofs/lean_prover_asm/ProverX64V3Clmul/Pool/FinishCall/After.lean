module

public import ProverX64V3Clmul.Pool.FinishCall.Site
public import ProverX64V3Clmul.Pool.FinishCall.Tail
public import ProverX64V3Clmul.Pool.FinishCall.Join

/-!
# The fixups' dispatch in `segments::run`, from `drain`'s return to `L608` (x86-64)

`fixups_join`: from `drain`'s call for the fixups' job (`FixDrain`), with `drain` returned as
`finishFixups_site_env` states (`FinishFixupsPost`), the join (`join_tail`) takes the machine to
`L608` (`3849`), RAX `IN_TASK`'s address, the `Pool` between two dispatches again (`PoolAt`), memory
as `drain` left it but in the `Pool`.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.SegmentsRun

@[expose] public section

/-- The scratch stack below the return slot is the futex wake's stack's shape. -/
theorem scratch_wakeSt {m : MachineData} {R : BitVec 64} {X : Nat} (hrsp : rspOf m = R - 8#64)
    {q : BitVec 64} (h : scratch m X q) : wakeSt R X q := by
  unfold scratch at h
  rw [hrsp] at h
  unfold wakeSt InRange at *
  omega

/-- A byte of the `Pool` at offset `i` outside `[128, 136)` is not the counter. -/
theorem not_counter {p : BitVec 64} (hnw : NoWrap p poolBytes) {i : Nat} (hi : i < poolBytes)
    (h : i < 128 ∨ 136 ≤ i) : ¬ InRange (p + BitVec.ofNat 64 poolCounter) 8 (p + BitVec.ofNat 64 i) := by
  unfold NoWrap poolBytes at *
  unfold InRange poolCounter
  rw [BitVec.toNat_sub, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  have := p.isLt
  rcases h with h | h
  · have : (2 ^ 64 - (p.toNat + 128) + (p.toNat + i)) % 2 ^ 64 = 2 ^ 64 - (128 - i) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    omega
  · have : (2 ^ 64 - (p.toNat + 128) + (p.toNat + i)) % 2 ^ 64 = i - 128 := by
      rw [show 2 ^ 64 - (p.toNat + 128) + (p.toNat + i) = (i - 128) + 2 ^ 64 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    omega

/-- The counter's bytes are the `Pool`'s. -/
theorem counter_pool {p q : BitVec 64}
    (h : InRange (p + BitVec.ofNat 64 poolCounter) 8 q) : InRange p poolBytes q :=
  inRange_sub h (by decide) (by decide)

section
variable [Kraken.Labels]

/-- **A byte `drain` leaves out of its frame**: off the runtime's state, mapped, not the scratch stack
below the return slot, not the counter. -/
theorem not_drainFrame {Sd : Nat} {σ : RtState} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {lines : Nat → BitVec 64 × Nat} {m : MachineData} {R p q : BitVec 64}
    (hrsp : rspOf m = R - 8#64) (hrdi : reg m .rdi = p) (hoff : OffRt σ T tbs off lines q)
    (hmap : (m.dmem.get? q).isSome) (hs : ¬ wakeSt R (Sd + drainFrame) q)
    (hc : ¬ InRange (p + BitVec.ofNat 64 poolCounter) 8 q) : ¬ DrainFrame Sd σ T lines m q := by
  rintro (h | h | h | h | ⟨i, hi, h⟩)
  · exact hs (scratch_wakeSt hrsp h)
  · rw [hrdi] at h; exact hc h
  · exact hoff.1 h
  · rw [Option.isNone_iff_eq_none] at h; rw [h] at hmap; cases hmap
  · exact hoff.2.2 i hi (.inr h)

end

section
variable [Host]

/-- **From `drain`'s return to `L608`** for the fixups' job: the join, the `Pool` between two
dispatches again. -/
theorem fixups_join {k : Nat} (hp : Placed Execute.SegmentsRun.code k) {rt : Runtime} {S Sw Sd : Nat}
    {R it cell base : BitVec 64} {L T w0 : Nat} {σ : RtState} {tbs : Nat → BitVec 64} {off : Nat}
    {lines : Nat → BitVec 64 × Nat} {fx : Nat → List (BitVec 64 × Nat)} {sb : BitVec 64 → Prop}
    {d0 : DataMem} (h : FixSite rt S Sw Sd R it cell base L T w0 σ tbs off lines fx sb d0)
    {p wp : BitVec 64} {st : MachineState}
    (hc : FixDrain k S Sd rt σ R it cell base L T w0 tbs off lines fx sb p wp d0 st) {m' : MachineData}
    (hpost : FinishFixupsPost fx L Sd σ T lines st.data m') (hrsp' : rspOf m' = rspOf st.data + 8#64) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 3849) ∧ reg st'.data .rsp = R ∧
      reg st'.data .rax = it ∧ st'.data.df = false ∧ Kept m'.dmem st'.data.dmem ∧
      SameOutside m'.dmem st'.data.dmem (InRange p poolBytes) ∧ PoolAt p wp T st'.data.dmem)
      ⟨m', Host.addrOf (k + 3776)⟩ := by
  obtain ⟨-, -, hrsp, hrdi, hr13, hrbp, hjoin, -, hla, hit, hk0, hs0, hpk0, harr0, hT, hpp, hppOff, hppFar,
    -⟩ := hc
  obtain ⟨hbytes, ⟨hsv, hkm⟩, hdf'⟩ := hpost
  have hF := h.frame
  have hpre := hpp.pre
  have hpool := hpre.pool
  have hpb := PoolAt.bytes hpool
  set m := st.data with hm
  have hrspm : rspOf m = R - 8#64 := hrsp
  have hsw : Sd + drainFrame ≤ S := h.sd
  -- `drain` keeps a byte off its frame and no count's.
  have keep : ∀ q, OffRt σ T tbs off lines q → (m.dmem.get? q).isSome → ¬ stk R S q →
      ¬ InRange p poolBytes q → (∀ k < L, ¬ segReg fx k q) → m'.dmem.get? q = m.dmem.get? q :=
    fun q hoff hmap hns hnp hseg ↦ (hbytes q (not_drainFrame hrspm hrdi hoff hmap
      (fun hw ↦ hns (wakeSt_stk hF hsw hw)) fun hc ↦ hnp (counter_pool hc))).2 hseg
  -- A pool byte at an offset outside the counter.
  have keepP : ∀ i < poolBytes, (i < 128 ∨ 136 ≤ i) →
      m'.dmem.get? (p + BitVec.ofNat 64 i) = m.dmem.get? (p + BitVec.ofNat 64 i) := fun i hi hic ↦ by
    have hq : InRange p poolBytes (p + BitVec.ofNat 64 i) := inRange_add (by decide) hi
    have hpm : PoolMem p wp T d0 (p + BitVec.ofNat 64 i) := ⟨hT, .inl hq⟩
    refine (hbytes _ (not_drainFrame hrspm hrdi (hppOff _ hpm) (hk0 _ (hpb.1 i hi))
      (fun hw ↦ hpp.lowPool _ hpm (wakeSt_stk hF hsw hw)) (not_counter hpb.2 hi hic))).2 fun k hk hr ↦
      hppFar _ (.inr (.inr (.inr ⟨k, hk, hr⟩))) hpm
  -- A frame byte off the scratch stack.
  have keepF : ∀ {o : Nat}, o < 2448 →
      m'.dmem.get? (R + BitVec.ofNat 64 o) = m.dmem.get? (R + BitVec.ofNat 64 o) := fun {o} ho ↦ by
    have hs : stk R S (R + BitVec.ofNat 64 o) := hF.win_stk (lo := o) (n := 1) (by omega) (by decide)
      (by have := inRange_add (a := R + BitVec.ofNat 64 o) (n := 1) (i := 0) (by decide) (by decide)
          rwa [BitVec.add_zero] at this)
    refine (hbytes _ (not_drainFrame hrspm hrdi (h.rtOff _ (.inl hs)) (hk0 _ (h.lowOk _ hs).1)
      (not_wakeSt_off hF hsw ho) fun hc ↦ hpp.lowPool _ ⟨hT, .inl (counter_pool hc)⟩ hs)).2
      (h.frameSeg _ hs)
  have keepS : ∀ q, Statics q → m'.dmem.get? q = m.dmem.get? q := fun q hq ↦
    keep q (h.statOff q hq) (hk0 q (by
        rcases hq with hq | hq | hq
        · obtain ⟨i, hi, rfl⟩ : ∃ i < topoBytes, q = addrOf topologyLabel + BitVec.ofNat 64 i :=
            ⟨_, hq, (addr_of_sub' _ _).symm⟩
          exact TopologyAt.mapped h.pub.topo i hi
        · obtain ⟨i, hi, rfl⟩ : ∃ i < poolStaticBytes, q = addrOf poolLabel + BitVec.ofNat 64 i :=
            ⟨_, hq, (addr_of_sub' _ _).symm⟩
          exact PoolAt.staticMapped hpool i hi
        · obtain ⟨i, hi, rfl⟩ : ∃ i < 8, q = addrOf globalPanicCountLabel + BitVec.ofNat 64 i :=
            ⟨_, hq, (addr_of_sub' _ _).symm⟩
          exact (PoolAt.noPanic hpool).1 i hi))
      (h.statLow q hq) (fun hp' ↦ hpre.not_statics ⟨hT, .inl hp'⟩ hq) (h.statSeg q hq)
  have hGS : ∀ i < 8, Statics (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inr (inRange_add (by decide) hi))
  -- The join's facts at `drain`'s return.
  have hjoin' : JoinAt p m'.dmem := hjoin.of_agree hkm
    (fun i hi1 hi2 ↦ keepP i hi2 (by unfold poolEntry at hi1; omega))
    (fun i hi ↦ keepS _ (hGS i hi))
  have hwA : ∀ {o v : Nat}, o + 8 ≤ 2448 → WordAt m.dmem (R + BitVec.ofNat 64 o) 8 v →
      WordAt m'.dmem (R + BitVec.ofNat 64 o) 8 v := fun ho hw ↦ hw.of_agree fun i hi ↦ by
    rw [add_ofNat_add_ofNat]; exact keepF (by omega)
  have hfm : Mapped m'.dmem (R - 8#64) 2456 := fun i hi ↦ hkm _ (hk0 _ (h.lowOk _ (hF.frame_stk hi)).1)
  have hPapart : Apart (R - 8#64) 2456 p poolBytes :=
    hF.apart (by decide) fun i hi ↦ hpp.lowPool _ ⟨hT, .inl (inRange_add (by decide) hi)⟩
  have hGapart : Apart (R - 8#64) 2456 (addrOf globalPanicCountLabel) 8 :=
    hF.apart (by decide) fun i hi ↦ h.statLow _ (hGS i hi)
  have hPG : Apart p poolBytes (addrOf globalPanicCountLabel) 8 :=
    ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
      hpre.not_statics ⟨hT, .inl hin⟩ (hGS i hi)
  have hsave : ∀ r, calleeSaved r = true → reg m' r = reg m r := hsv
  have hrspR : reg m' .rsp = R := by
    show rspOf m' = R
    rw [hrsp', hrspm, BitVec.sub_add_cancel]
  refine Eventually.mono (join_tail hp fixJoin hF hjoin' (hwA (o := 80) (by decide) (by simpa using hla))
      (hwA (o := 64) (by decide) (by simpa using hit)) hfm hPapart hGapart hPG rfl hrspR
      ((hsave .rbp rfl).trans hrbp) ((hsave .r13 rfl).trans hr13) rfl)
    fun st' ⟨hpc', hrsp'', hrax', hdf'', hk', hs', hj', hl', hpl', hpay'⟩ ↦
      ⟨hpc', hrsp'', hrax', hdf''.trans hdf', hk', hs', ?_⟩
  -- The pool between two dispatches again, from the cut's.
  have hnoPool : ∀ q, ¬ InRange p poolBytes q → st'.data.dmem.get? q = m'.dmem.get? q := hs'
  refine PoolAt.of_join hpool (fun q hq ↦ hk' q (hkm q (hk0 q hq)))
    (fun i hi hP hJ ↦ (hj' i hi hJ).trans ((keepP i hi (by unfold PubOff at hP; omega)).trans
      (hpk0 i hi hP))) (fun q hq ↦ ?_) (fun q hq ↦ ?_) hl' hpl' hpay'
  · have hpm : PoolMem p wp T d0 q := ⟨hT, .inr (.inl hq)⟩
    have hnp : ¬ InRange p poolBytes q := not_inRange_of_apart hpre.workers hpb.2 (PoolAt.array hpool).2 hq
    rw [hnoPool q hnp, keep q (hppOff q hpm) (hk0 q ((PoolAt.array hpool).1 |> fun hmap ↦ by
        obtain ⟨i, hi, rfl⟩ : ∃ i < workerBytes * T, q = wp + BitVec.ofNat 64 i :=
          ⟨_, hq, (addr_of_sub' _ _).symm⟩
        exact hmap i hi)) (hpp.lowPool q hpm) hnp
      (fun k hk hr ↦ hppFar q (.inr (.inr (.inr ⟨k, hk, hr⟩))) hpm)]
    exact harr0 q hq
  · have hnp : ¬ InRange p poolBytes q := fun hp' ↦ hpre.not_statics ⟨hT, .inl hp'⟩ hq
    rw [hnoPool q hnp, keepS q hq]
    exact hs0 q fun hc ↦ hc.elim (h.statLow q hq) fun hc ↦ hc.elim
      (fun hi ↦ h.pub.itStatics (eq_of_inRange_one hi ▸ hq)) fun hc ↦ hpre.not_statics hc hq

end

end

end ProverX64V3Clmul.Pool.FinishCall
