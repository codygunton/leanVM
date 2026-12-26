module

public import ProverX64V3Clmul.Pool.FinishCall.App
import ProverAsm.Heavy

/-!
# `segments::finish` in `segments::run`, from `L567` to `L752` (x86-64)

`finish_spec`: from `finish`'s first block (`L567`, directive `3625`) to `L752` (`4679`), the
instruction after the counts buffer's `free`, under `FinishPre`: the fixups' dispatch (`fixups_cnt`),
the count pass (`counts_rest`), then `IN_TASK` cleared, the steps loop, the parts, `RowSet::append`
and the frees (`rest_spec`). The machine stops (a panic, a failed allocation), or ends at `L752`
with `FinishPost`.

`FinishPre` is what the trace's caller holds at `L567`, memory `d`: the fixups' dispatch's
precondition (`FixSite`), the count pass's (`CntSite`), the steps `Vec` and the outputs' lanes,
the frame's words `finish` reads, and `RowSet::append`'s precondition (`app`), stated at every call
site that the bytes `finish` leaves alone (`Quiet`) can reach. A byte is `Quiet` when it is mapped,
off the runtime's state, off the stack, `IN_TASK` and the pool's memory, and no segment's and no
count's: neither dispatch nor the runtime changes it before `L731` (`quiet_keep`).

The frame's words (`[R + o]`, `R` the frame, RSP at `L567`): `L` at `16`, the outputs' base at `24`,
`IN_TASK`'s address at `64`, the outputs' end at `104`, the run's state at `120`, `steps` at `272`,
the counts buffer's capacity and address at `528` and `536` (written by the count pass, `3929`,
`3930`), the pair mask at `984`, the `RowSet` at `992`. An output is 584 bytes; its lanes' address
and count at `568` and `576` (`4576`, `4591`); `steps` holds 200-byte elements (`4601`).
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Trace.Append (RowSetAppendSpec InLive)

@[expose] public section


section
variable [Host]

/-- **After `RowSet::append` and the frees** (`L752`) from the steps loop at `L731` (`C`, its
memory `C.d0`): `rest_spec`'s end. -/
def RestOut (rt : Runtime) (C : SCtx) (it : BitVec 64) (Sap Sw Sd : Nat) (tbk bp : BitVec 64)
    (bc nb : Nat) (st : MachineState) : Prop :=
  ∃ (d1 : DataMem) (σ : RtState) (hh : VecHdr) (pp : BitVec 64) (m : MachineData),
    Kept C.d0 d1 ∧ SameOutside C.d0 d1 (InRange it 1) ∧
    SMem rt (C.at d1) (C.at d1).lenE (C.at d1).BE σ hh m.dmem ∧
    (C.L ≠ 0 → PMem rt (C.at d1) σ hh pp C.L m.dmem) ∧
    TailPost rt C.S Sap Sw Sd tbk C.R pp bp σ C.L bc nb m st.data

/-- **`finish`'s end** (`L752`, `4679`), from `L567`'s memory `d`: at `L608` (`s1`) the fixups done
(`FixEnd`: every segment's words as its fixups leave them, every other byte as at `L567` outside the
stack, `IN_TASK`, the pool's memory and the runtime's); at `L731` (`s2`) every pc's counts serial from
`L608`'s (`CountsEnd`) and the count pass's frame (`CntOutAt`, the runtime at `σ2`, the buffer at
`b`); then the steps appended, the parts, `RowSet::append` and the frees (`RestOut`). -/
def FinishPost (k : Nat) (rt : Runtime) (S Sw Sd Sa Sr Sm Sap : Nat) (R it cell base rs tot : BitVec 64)
    (seg : Nat → BitVec 64) (L P T w0 : Nat) (σ : RtState) (tbs : Nat → BitVec 64) (off : Nat)
    (lines : Nat → BitVec 64 × Nat) (fx : Nat → List (BitVec 64 × Nat)) (sv : BitVec 64) (h0 : VecHdr)
    (len0 : Nat) (B0 : List UInt8) (ln : Nat → BitVec 64) (nl : Nat → Nat) (tbk : BitVec 64)
    (d : DataMem) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 4679) ∧ ∃ (s1 s2 : MachineState) (σ1 σ2 : RtState)
    (l1 l2 : Nat → BitVec 64 × Nat) (b : BitVec 64),
    FixEnd k rt S Sw Sd Sa R it cell base rs tot seg L P T w0 σ tbs off lines fx d s1 ∧
    CntSite rt S Sw Sd Sa R it cell base rs tot seg L P T w0 σ1 tbs off l1 s1.data.dmem ∧
    CountsEnd k R it tot seg L P s1.data.dmem s2 ∧
    CntOutAt rt T tbs off R S it cell tot seg L P σ1 l1 s1.data.dmem s2.data.dmem σ2 l2 b ∧
    RestOut rt (finC R sv base L ln nl σ2 h0 s2.data.dmem len0 B0 S Sr Sm) it Sap Sw Sd tbk b L
      (8 * L) st

/-- **`finish`'s contract** (`L567` to `L752`): from `FinishPre`, RSP the frame, the direction flag
clear, the machine stops or reaches `FinishPost`. -/
def FinishSpec (k : Nat) (rt : Runtime) (S Sw Sd Sa Sr Sm Sap Sf : Nat) : Prop :=
  ∀ (R it cell base rs tot : BitVec 64) (seg : Nat → BitVec 64) (L P T w0 : Nat) (σ : RtState)
    (tbs : Nat → BitVec 64) (off : Nat) (lines : Nat → BitVec 64 × Nat)
    (fx : Nat → List (BitVec 64 × Nat)) (sb : BitVec 64 → Prop) (sv : BitVec 64) (h0 : VecHdr)
    (len0 : Nat) (B0 : List UInt8) (ln : Nat → BitVec 64) (nl : Nat → Nat) (tbk rows : BitVec 64)
    (st : MachineState),
    FinishPre rt S Sw Sd Sa Sr Sm Sap Sf R it cell base rs tot seg L P T w0 σ tbs off lines fx sb sv h0
      len0 B0 ln nl tbk rows st.data.dmem →
    st.pc = Host.addrOf (k + 3625) → rspOf st.data = R → st.data.df = false →
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ FinishPost k rt S Sw Sd Sa Sr Sm Sap R it cell
      base rs tot seg L P T w0 σ tbs off lines fx sv h0 len0 B0 ln nl tbk st.data.dmem st') st

end

end

public section

section
variable [Host] {k : Nat}

/-- **`finish` at `L731`**: `RestPre` from `FinishPre` at `L567`, the fixups' end (`FixEnd`'s parts)
and the count pass's (`CntOutAt`). -/
theorem rest_pre {rt : Runtime} {S Sw Sd Sa Sr Sm Sap Sf : Nat} {R it cell base rs tot : BitVec 64}
    {seg : Nat → BitVec 64} {L P T w0 : Nat} {σ : RtState} {tbs : Nat → BitVec 64} {off : Nat}
    {lines : Nat → BitVec 64 × Nat} {fx : Nat → List (BitVec 64 × Nat)} {sb : BitVec 64 → Prop}
    {sv : BitVec 64} {h0 : VecHdr} {len0 : Nat} {B0 : List UInt8} {ln : Nat → BitVec 64}
    {nl : Nat → Nat} {tbk rows : BitVec 64} {d : DataMem}
    (h : FinishPre rt S Sw Sd Sa Sr Sm Sap Sf R it cell base rs tot seg L P T w0 σ tbs off lines fx sb
      sv h0 len0 B0 ln nl tbk rows d)
    {m1 m2 : DataMem} {σ1 σ2 : RtState} {l1 l2 : Nat → BitVec 64 × Nat} {b : BitVec 64}
    (rr1 : RtReach T σ lines d σ1 l1 m1) (hfw1 : FWords finOs R d m1)
    (hc1 : CntSite rt S Sw Sd Sa R it cell base rs tot seg L P T w0 σ1 tbs off l1 m1)
    (hfb : FixupsBytes fx L (FixG R S it T σ lines d) d m1)
    (hpool : 2 ≤ T → ∀ p wp, PPool cntVt S R it cell p wp T σ d → PoolAt p wp T m1 ∧
      ∀ q, InRange wp (workerBytes * T) q → m1.get? q = d.get? q)
    (ho : CntOutAt rt T tbs off R S it cell tot seg L P σ1 l1 m1 m2 σ2 l2 b)
    (hcw : ∀ j < P, ∀ q < L + 1,
      WordAt m2 (countAddr tot seg j q) 4 ((slotNew tot seg L j m1).getD q 0 % 2 ^ 32)) :
    RestPre rt (finC R sv base L ln nl σ2 h0 m2 len0 B0 S Sr Sm) it Sa Sap Sw Sd Sf tbk cell off
      rows b L (8 * L) := by
  obtain ⟨rr2, hrt2, htls2, hs2, hfw2, hcap, hbuf, hbl, hpool2, hbline⟩ := ho
  have hf := h.fix
  have hc := h.cnt
  have hF := hf.frame
  have hLA : LiveApart σ d := hf.rt.2.1
  have hlv : ∀ i < T, 0 < (lines i).2 → lineBlock (lines i) ∈ σ.live := fun i hi h0' ↦ (hf.tls i hi).2.1 h0'
  have R2 : RtReach T σ lines d σ2 l2 m2 := rr1.trans rr2 hLA hlv
  have hfw : FWords finOs R d m2 := hfw1.trans hfw2
  have hpoolC : 2 ≤ T → ∃ p wp, PoolAt p wp T d ∧ PoolAt p wp T m1 ∧
      ∀ q, InRange wp (workerBytes * T) q → m1.get? q = d.get? q := fun hT ↦ by
    obtain ⟨p, wp, hpp, -⟩ := hc.pool hT
    exact ⟨p, wp, hpp.pre.pool, hpool hT p wp hpp⟩
  -- A `Quiet` byte at `L731`: as at `L567`, and not the runtime's.
  have keep : ∀ {q}, Quiet R S it T σ tbs off lines fx L tot seg P d q → m2.get? q = d.get? q :=
    fun hq ↦ quiet_keep hq hpoolC rr1 hfb hs2
  have own : ∀ {q}, Quiet R S it T σ tbs off lines fx L tot seg P d q → ¬ σ2.own q :=
    fun hq ↦ (R2.offRt hq.off hq.m).1
  have wk : ∀ {a : BitVec 64} {n v : Nat}, (∀ i < n, Quiet R S it T σ tbs off lines fx L tot seg P d
      (a + BitVec.ofNat 64 i)) → WordAt d a n v → WordAt m2 a n v :=
    fun hq hw ↦ hw.of_agree fun i hi ↦ keep (hq i hi)
  have oq : ∀ {q}, InRange base (584 * L) q → Quiet R S it T σ tbs off lines fx L tot seg P d q :=
    fun hq ↦ out_quiet hc (fun q hq ↦ h.cntSeg q (.inl hq)) hq
  have hstk : ∀ {q}, stk R S q → (d.get? q).isSome ∧ OffRt σ T tbs off lines q := fun hq ↦
    ⟨(hf.lowOk _ hq).1, hf.rtOff _ (.inl hq)⟩
  -- The frame's words `finish` reads.
  have fw : ∀ {o v : Nat}, o ∈ finOs → WordAt d (R + BitVec.ofNat 64 o) 8 v →
      WordAt m2 (R + BitVec.ofNat 64 o) 8 v := fun ho hw ↦ hfw.word ho hw
  have hitm : (d.get? it).isSome := by have := hc.itm 0 (by decide); rwa [BitVec.add_zero] at this
  have hsvq : ∀ i < 24, Quiet R S it T σ tbs off lines fx L tot seg P d (sv + BitVec.ofNat 64 i) :=
    fun i hi ↦ h.quiet _ (.inl (inRange_add (by decide) hi))
  have hsvq' : ∀ {o : Nat}, o + 8 ≤ 24 → ∀ i < 8,
      Quiet R S it T σ tbs off lines fx L tot seg P d (sv + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun ho i hi ↦ by rw [ProverAsm.Runtime.add_ofNat_add_ofNat]; exact hsvq _ (by omega)
  -- The block's bytes.
  have hblkIn : ∀ i < B0.length, InRegions (h0.block 200) (h0.ptr + BitVec.ofNat 64 i) := by
    intro i hi
    have hle := h.hdr.2.2.2
    have h63 := h.cap63
    have hcap : h0.cap ≠ 0 := fun e ↦ by
      have : h0.cap.toNat = 0 := by rw [e]; rfl
      rw [h.B0len] at hi
      omega
    unfold VecHdr.block
    simp only [hcap, ↓reduceIte]
    exact ⟨_, List.mem_singleton_self _, inRange_add (by omega) (by rw [h.B0len] at hi; simp only; omega)⟩
  -- A `Born` byte at `L731`.
  have hm2 : ∀ {q}, (d.get? q).isSome → (m2.get? q).isSome := fun hq ↦ R2.kept _ hq
  have unm : ∀ {q}, (m2.get? q).isSome → ¬ ((finC R sv base L ln nl σ2 h0 m2 len0 B0 S Sr Sm).d0.get? q).isNone :=
    fun hm h' ↦ by
      have h'' : (m2.get? _).isNone := h'
      rw [Option.isNone_iff_eq_none] at h''
      rw [h''] at hm
      exact absurd hm (by simp)
  have notBorn : ∀ {q}, (d.get? q).isSome → OffRt σ T tbs off lines q → ¬ InRegions (h0.block 200) q →
      ¬ (finC R sv base L ln nl σ2 h0 m2 len0 B0 S Sr Sm).Born q := fun hm ho hb ↦ by
    rintro (h' | h' | h')
    · exact (R2.offRt ho hm).1 h'
    · exact unm (hm2 hm) h'
    · exact hb h'
  have stkSteps : ∀ q, stk R S q → ¬ InRegions (h0.block 200) q := fun q hq hb ↦
    (h.quiet q (.inr (.inl hb))).stk hq
  have hsx : ∀ {j q}, j < L → InRange (ln j) (200 * nl j) q → Quiet R S it T σ tbs off lines fx L tot seg P d q :=
    fun hj hq ↦ h.quiet _ (.inr (.inr ⟨_, hj, hq⟩))
  have hbq : ∀ {q}, InRegions (h0.block 200) q → Quiet R S it T σ tbs off lines fx L tot seg P d q :=
    fun hq ↦ h.quiet _ (.inr (.inl hq))
  have hfix : SFix rt (finC R sv base L ln nl σ2 h0 m2 len0 B0 S Sr Sm) :=
    { frame := hF, sr := h.sr, sm := h.sm
      lowOk := fun q hq ↦ notBorn (hstk hq).1 (hstk hq).2 (stkSteps q hq)
      got := hf.got
      wSv := fw (by decide) h.wSv
      wEnd := fw (o := 104) (by decide) hc.wEnd
      o64 := hc.o64, outNw := hc.outNw
      outOff := fun q hq ↦ by
        have hqq := oq hq
        refine ⟨?_, hqq.stk⟩
        rintro (hb | hb | hb)
        · exact notBorn hqq.m hqq.off (h.outSteps q hq).2 hb
        · exact (h.outSteps q hq).1 hb
        · exact hqq.stk (wakeSt_stk hF le_rfl hb)
      outLn := fun j (hj : j < L) ↦ wk (fun i hi ↦ oq (by
          rw [outA, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
          exact inRange_add hc.o64 (by omega))) (h.outLn j hj)
      outNl := fun j (hj : j < L) ↦ wk (fun i hi ↦ oq (by
          rw [outA, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
          exact inRange_add hc.o64 (by omega))) (h.outNl j hj)
      src := fun j hj ↦ ⟨h.srcNw j hj, fun q hq ↦ by
        have hqq := hsx hj hq
        refine ⟨?_, hqq.stk⟩
        rintro (hb | hb | hb)
        · exact notBorn hqq.m hqq.off (h.srcSteps j hj q hq).2 hb
        · exact (h.srcSteps j hj q hq).1 hb
        · exact hqq.stk (wakeSt_stk hF le_rfl hb)⟩
      svNw := h.svNw
      svOff := fun q hq ↦ ⟨notBorn (h.quiet q (.inl hq)).m (h.quiet q (.inl hq)).off (h.svBlk q hq),
        (h.quiet q (.inl hq)).stk⟩
      svGot := h.svGot, B0len := h.B0len, rt0 := hrt2
      stkM := fun q hq ↦ hm2 (hstk hq).1
      outM := fun i hi ↦ hm2 (hc.outs i hi)
      srcM := fun j hj i hi ↦ hm2 (hsx hj (inRange_add (by have := h.srcNw j hj; unfold NoWrap at this; omega) hi)).m
      blk0 := fun bb hb ↦ by
        obtain ⟨hl, hmp, hnw⟩ := h.blk bb hb
        obtain ⟨hpos, hnl⟩ := h.blkLine bb hb
        exact ⟨R2.keep bb hl hpos hnl, fun i hi ↦ hm2 (hmp i hi), hnw⟩ }
  -- The buffer.
  have hbufRt : L ≠ 0 → ∀ i < 8 * L, RtMem σ T lines d (b + BitVec.ofNat 64 i) := fun hL i hi ↦
    rr1.rtMem ((hbl hL).2 i hi)
  have hEnd : base.toNat + 584 * L < 2 ^ 64 := by have := hf.outs.outLow; omega
  -- `IN_TASK` is none of the bytes the loop needs apart from it.
  have hitNe : ∀ q, (stk R S q ∨ InRange base (584 * L) q ∨ (∃ j < L, InRange (ln j) (200 * nl j) q) ∨
      InRange sv 24 q ∨ (finC R sv base L ln nl σ2 h0 m2 len0 B0 S Sr Sm).Born q) → q ≠ it := by
    intro q hq e
    subst e
    rcases hq with hq | hq | ⟨j, hj, hq⟩ | hq | hq
    · exact hf.itLow hq
    · exact (oq hq).it (inRange_self1 _)
    · exact (hsx hj hq).it (inRange_self1 _)
    · exact (h.quiet _ (.inl hq)).it (inRange_self1 _)
    · rcases hq with hq | hq | hq
      · exact (R2.offRt (hc.rtOff _ (.inr (.inl (inRange_self1 _)))) hitm).1 hq
      · exact unm (hm2 hitm) hq
      · exact (hbq hq).it (inRange_self1 _)
  -- The pool at `L731` from `L567`'s.
  have hpool2' : 2 ≤ T → ∀ p wp, PPool cntVt S R it cell p wp T σ d → PoolAt p wp T m2 ∧
      ∀ q, InRange wp (workerBytes * T) q → m2.get? q = d.get? q := fun hT p wp hpp ↦ by
    obtain ⟨hpa1, harr1⟩ := hpool hT p wp hpp
    obtain ⟨p', wp', hpp', -⟩ := hc1.pool hT
    obtain ⟨e1, e2⟩ := poolAt_unique hpp'.pre.pool hpa1
    rw [e1, e2] at hpp'
    obtain ⟨hpa2, harr2⟩ := hpool2 hT p wp hpp'
    exact ⟨hpa2, fun q hq ↦ (harr2 q hq).trans (harr1 q hq)⟩
  refine { fix := hfix
           pf := ⟨fw (o := 16) (by decide) hc.wL, fw (o := 24) (by decide) hc.wBase,
             fw (by decide) h.wMask, h.L55, hc.sa⟩
           itNe := hitNe
           itM := hm2 hitm, itNw := hc.itNw, itGot := hc.itGot
           hdr := ⟨wk (fun i hi ↦ hsvq i (by omega)) h.hdr.1,
             wk (hsvq' (o := 8) (by decide)) h.hdr.2.1, wk (hsvq' (o := 16) (by decide)) h.hdr.2.2.1,
             h.hdr.2.2.2⟩
           cap63 := h.cap63
           bytes := fun i hi ↦ (keep (hbq (hblkIn i hi))).trans (h.bytes i hi)
           blen := by
             show B0.length ≤ 200 * h0.cap.toNat
             have := h.hdr.2.2.2; rw [h.B0len]; omega
           sap := h.sap, sf := h.sf
           wRows := fw (by decide) h.wRows
           wCap := hcap, wBuf := hbuf, endNw := hEnd
           buf := fun hL ↦ ?_
           bufOff := fun hL q hq hR ↦ ?_
           stkLive := fun q hq ⟨bb, hb, hin⟩ ↦ ?_
           call := fun d1 hk1 hs1 hz1 σ' hh pp m hsm hpm hp8 hrsp hrbx hsl ↦
             app_call h R2 (fun q hq ↦ keep hq) (passed_of hpoolC rr1 hfb hs2 hcw) hrt2 htls2 hpool2'
               (fun hL ↦ ⟨(hbl hL).1, hbufRt hL⟩) hbline hk1 hs1 hz1
               (hfix.at hitNe (hm2 hitm) hc.itGot hk1 hs1) hsm hpm hp8 hrsp hrbx hsl }
  · have hL0 : 0 < 8 * L := by omega
    obtain ⟨hl, -⟩ := hbl hL
    have hb0 : RtMem σ T lines d b := by have := hbufRt hL 0 hL0; rwa [BitVec.add_zero] at this
    have hla2 := hrt2.2.1
    refine ⟨hl, fun hmem ↦ ?_, hL0, ?_⟩
    · have hq := hbq ⟨_, hmem, inRange_first (b := (b, 8 * L)) hL0⟩
      exact not_rtMem hq.off hq.m hb0
    · rintro (h' | h' | h')
      · have := hla2.1 _ hl 0 hL0
        rw [BitVec.add_zero] at this
        exact this h'
      · have := (hla2.2.2 _ hl).1 0 hL0
        rw [BitVec.add_zero] at this
        exact unm this h'
      · have hq := hbq h'
        exact not_rtMem hq.off hq.m hb0
  · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
    have hst := frame_stk' hF hR
    exact not_rtMem (hstk hst).2 (hstk hst).1 (hbufRt hL i hi)
  · by_cases hb0 : bb ∈ σ.live
    · exact h.stkLive q hq ⟨bb, hb0, hin⟩
    · exact not_rtMem (hstk hq).2 (hstk hq).1 (R2.newLive bb hb hb0 q hin)

/-- **`finish`, from `L567` to `L752`**: the fixups' dispatch, the count pass, `IN_TASK` cleared,
the steps loop, the parts, `RowSet::append` and the frees, under the contracts of the runtime, the
pool, both trampolines (placed), `do_reserve_and_handle`, `memcpy` and `RowSet::append`. -/
theorem finish_spec (hp : Placed code k) (hdk : DfKept) {rt : Runtime} {S Sw Sd Sa Sr Sm Sap Sf : Nat}
    (hwake : FutexWakeSpec Sw) {cell : BitVec 64} {off : Nat} (hdr : DrainSpecRaceFree rt Sd cell off)
    {kf kc : Nat} (htrF : Placed Execute.ExecuteRunClosure02.code kf)
    (htrC : Placed Execute.FinishClosure2Closure0.code kc) (hS : 208 ≤ Sd)
    (halloc : RustAllocSpec rt Sa) (hres : ReserveSpecFor coreReserveSym 200 8 true rt Sr)
    (hcpy : MemcpySpec Sm) {tbk : BitVec 64}
    (happ : RowSetAppendSpec rt Sap Sw Sd tbk cell off)
    (hfree : FreeSpec rt Sf) {R it base rs tot : BitVec 64} {seg : Nat → BitVec 64} {L P T w0 : Nat}
    {σ : RtState} {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat}
    {fx : Nat → List (BitVec 64 × Nat)} {sb : BitVec 64 → Prop} {sv : BitVec 64} {h0 : VecHdr}
    {len0 : Nat} {B0 : List UInt8} {ln : Nat → BitVec 64} {nl : Nat → Nat} {rows : BitVec 64}
    {st : MachineState}
    (h : FinishPre rt S Sw Sd Sa Sr Sm Sap Sf R it cell base rs tot seg L P T w0 σ tbs off lines fx sb
      sv h0 len0 B0 ln nl tbk rows st.data.dmem)
    (hpc : st.pc = Host.addrOf (k + 3625)) (hrsp : rspOf st.data = R) (hdf : st.data.df = false) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ FinishPost k rt S Sw Sd Sa Sr Sm Sap R it cell
      base rs tot seg L P T w0 σ tbs off lines fx sv h0 len0 B0 ln nl tbk st.data.dmem st') st := by
  have hcg : CellsGot T tbs off := by
    obtain ⟨_, ha⟩ := h.app
    exact fun i hi ↦ GotApart.of_bytes (ha.cellGot i hi)
  refine Eventually.bind (fixups_cnt hp hwake hdr htrF hS h.fix h.cnt h.apart h.cntSeg h.cellOff h.vtOff
    h.statM hpc hcg hrsp hdf rfl) fun s1 h1 ↦ ?_
  rcases h1 with hs | hfe
  · exact .done _ (.inl hs)
  have hfe' := hfe
  obtain ⟨hpc1, hrsp1, hrax1, hdf1, σ1, l1, hc1, rr1, hfw1, hfb1, hpool1⟩ := hfe'
  refine Eventually.bind (counts_rest hp hdk halloc hwake hdr htrC (by omega) hc1 hcg hpc1 rfl hrsp1 hrax1
    hdf1) fun s2 h2 ↦ ?_
  rcases h2 with hs | ⟨hce, σ2, l2, b, ho⟩
  · exact .done _ (.inl hs)
  have hce' := hce
  obtain ⟨hpc2, hrsp2, hrax2, hdf2, -, hcw⟩ := hce'
  have hrp := rest_pre h rr1 hfw1 hc1 hfb1 hpool1 ho hcw
  exact (rest_spec hp hdk hrp hres hcpy halloc happ hfree hpc2 hrsp2 hrax2 hdf2 rfl).mono fun s3 h3 ↦
    h3.imp id fun ⟨hpc3, hr⟩ ↦ ⟨hpc3, s1, s2, σ1, σ2, l1, l2, b, hfe, hc1, hce, ho, hr⟩

/-- **`FinishSpec` holds** under the contracts. -/
theorem finishSpec (hp : Placed code k) (hdk : DfKept) {rt : Runtime} {S Sw Sd Sa Sr Sm Sap Sf : Nat}
    (hwake : FutexWakeSpec Sw) (hdr : ∀ cell off, DrainSpecRaceFree rt Sd cell off)
    {kf kc : Nat} (htrF : Placed Execute.ExecuteRunClosure02.code kf)
    (htrC : Placed Execute.FinishClosure2Closure0.code kc) (hS : 208 ≤ Sd)
    (halloc : RustAllocSpec rt Sa) (hres : ReserveSpecFor coreReserveSym 200 8 true rt Sr)
    (hcpy : MemcpySpec Sm)
    (happ : ∀ tbk cell off, RowSetAppendSpec rt Sap Sw Sd tbk cell off)
    (hfree : FreeSpec rt Sf) : FinishSpec k rt S Sw Sd Sa Sr Sm Sap Sf :=
  fun _ _ cell _ _ _ _ _ _ _ _ _ _ off _ _ _ _ _ _ _ _ _ tbk _ _ h hpc hrsp hdf ↦
    finish_spec hp hdk hwake (hdr cell off) htrF htrC hS halloc hres hcpy (happ tbk cell off) hfree h hpc hrsp
      hdf

end

end

#guard_axioms ProverX64V3Clmul.Pool.FinishCall.finish_spec
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.finishSpec

end ProverX64V3Clmul.Pool.FinishCall
