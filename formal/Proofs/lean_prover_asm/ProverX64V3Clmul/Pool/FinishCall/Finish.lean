module

public import ProverX64V3Clmul.Pool.FinishCall.CntRest
public import ProverX64V3Clmul.Pool.FinishCall.Rest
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

/-- The steps loop's context at `L731`, memory `d0`, the runtime at `σ0`. -/
def finC (R sv base : BitVec 64) (L : Nat) (ln : Nat → BitVec 64) (nl : Nat → Nat) (σ0 : RtState)
    (h0 : VecHdr) (d0 : DataMem) (len0 : Nat) (B0 : List UInt8) (S Sr Sm : Nat) : SCtx :=
  ⟨R, sv, base, L, ln, nl, σ0, h0, d0, len0, B0, S, Sr, Sm⟩

section
variable [Kraken.Labels]

/-- **A byte `finish` leaves alone until `L731`**, from `L567`'s memory `d`: mapped, off the
runtime's state, off the stack, `IN_TASK` and the pool's memory, and no segment's and no count's. -/
structure Quiet (R : BitVec 64) (S : Nat) (it : BitVec 64) (T : Nat) (σ : RtState)
    (tbs : Nat → BitVec 64) (off : Nat) (lines : Nat → BitVec 64 × Nat)
    (fx : Nat → List (BitVec 64 × Nat)) (L : Nat) (tot : BitVec 64) (seg : Nat → BitVec 64) (P : Nat)
    (d : DataMem) (q : BitVec 64) : Prop where
  m : (d.get? q).isSome
  off : OffRt σ T tbs off lines q
  stk : ¬ stk R S q
  it : ¬ InRange it 1 q
  pool : 2 ≤ T → ∀ p wp, PoolAt p wp T d → ¬ PoolMem p wp T d q
  segs : ∀ k < L, ¬ segReg fx k q
  slots : ∀ j < P, ¬ slotReg tot seg L j q

/-- **What the trace's caller holds at `finish`'s first block** (`L567`), memory `d`, RSP `R`:
- `fix`, `cnt`: the fixups' dispatch's precondition and the count pass's;
- `apart`, `cntSeg`: the segments' words apart (`FixupsApart`), none of them a byte the count pass
  reads (the outputs, the run's state's two words, the statics, `WORKER_ID`, its vtable slot);
- `cellOff`, `vtOff`, `statM`: `WORKER_ID` and the count pass's vtable slot off the runtime's state,
  the statics mapped;
- the stacks: the reserve's `Sr`, `memcpy`'s `Sm`, `RowSet::append`'s `Sap` (and its 232-byte frame),
  `free`'s `Sf` within `S`; `L < 2^55`;
- the frame's words: `steps` at `272`, the pair mask `-2` at `984`, the `RowSet` at `992`;
- `steps` at `sv`: its header (`VecHdrAt`, capacity `h0.cap`, length `len0`), its block live (no
  scratch's line, nonempty) holding `B0` (`200 · len0` bytes), below `2^63` bytes;
- output `j`'s lanes at `ln j`, `nl j` of them (its words at `568` and `576`), not wrapping;
- `steps`' header, block and the lanes `Quiet`, apart from each other and from the outputs; the
  header apart from the runtime's GOT slots;
- `stkLive`: the stack in no live block;
- `app`: `RowSet::append`'s precondition (`AppCall`) at every call site the steps loop and the
  parts can leave, from any memory at `L731` holding the `Quiet` bytes as `d`. -/
structure FinishPre (rt : Runtime) (S Sw Sd Sa Sr Sm Sap Sf : Nat) (R it cell base rs tot : BitVec 64)
    (seg : Nat → BitVec 64) (L P T w0 : Nat) (σ : RtState) (tbs : Nat → BitVec 64) (off : Nat)
    (lines : Nat → BitVec 64 × Nat) (fx : Nat → List (BitVec 64 × Nat)) (sb : BitVec 64 → Prop)
    (sv : BitVec 64) (h0 : VecHdr) (len0 : Nat) (B0 : List UInt8) (ln : Nat → BitVec 64)
    (nl : Nat → Nat) (tbk rows : BitVec 64) (d : DataMem) : Prop where
  fix : FixSite rt S Sw Sd R it cell base L T w0 σ tbs off lines fx sb d
  cnt : CntSite rt S Sw Sd Sa R it cell base rs tot seg L P T w0 σ tbs off lines d
  apart : FixupsApart fx L cell
  cntSeg : ∀ q, InRange base (584 * L) q ∨ InRange (rs + 32#64) 16 q ∨ Statics q ∨ InRange cell 8 q ∨
    InRange cntVtSlot 8 q → ∀ k < L, ¬ segReg fx k q
  cellOff : ∀ i < 8, OffRt σ T tbs off lines (cell + BitVec.ofNat 64 i)
  vtOff : ∀ i < 8, OffRt σ T tbs off lines (cntVtSlot + BitVec.ofNat 64 i)
  statM : ∀ q, Statics q → (d.get? q).isSome
  sr : Sr ≤ S
  sm : Sm ≤ S
  sap : Sap + 232 ≤ S
  sf : Sf + 8 ≤ S
  L55 : L < 2 ^ 55
  wSv : WordAt d (R + 272#64) 8 sv.toNat
  wMask : WordAt d (R + 984#64) 8 (2 ^ 64 - 2)
  wRows : WordAt d (R + BitVec.ofNat 64 992) 8 rows.toNat
  hdr : VecHdrAt d sv h0 len0
  cap63 : 200 * h0.cap.toNat < 2 ^ 63
  bytes : BytesAt d h0.ptr B0
  B0len : B0.length = 200 * len0
  blk : BlocksLive σ d (h0.block 200)
  blkLine : ∀ b ∈ h0.block 200, 0 < b.2 ∧ ∀ i < T, b ≠ lineBlock (lines i)
  outLn : ∀ j < L, WordAt d (outA base j + 568#64) 8 (ln j).toNat
  outNl : ∀ j < L, WordAt d (outA base j + 576#64) 8 (nl j)
  srcNw : ∀ j < L, NoWrap (ln j) (200 * nl j)
  quiet : ∀ q, InRange sv 24 q ∨ InRegions (h0.block 200) q ∨ (∃ j < L, InRange (ln j) (200 * nl j) q) →
    Quiet R S it T σ tbs off lines fx L tot seg P d q
  svNw : NoWrap sv 24
  svGot : GotApart sv 24
  svBlk : ∀ q, InRange sv 24 q → ¬ InRegions (h0.block 200) q
  outSteps : ∀ q, InRange base (584 * L) q → ¬ InRange sv 24 q ∧ ¬ InRegions (h0.block 200) q
  srcSteps : ∀ j < L, ∀ q, InRange (ln j) (200 * nl j) q → ¬ InRange sv 24 q ∧ ¬ InRegions (h0.block 200) q
  stkLive : ∀ q, stk R S q → ¬ InLive σ q
  app : ∀ (σ0 : RtState) (d0 d1 : DataMem) (bp : BitVec 64) (σ' : RtState) (hh : VecHdr) (pp : BitVec 64)
    (m : MachineData), Kept d d0 → (∀ q, Quiet R S it T σ tbs off lines fx L tot seg P d q →
      d0.get? q = d.get? q) → Kept d0 d1 → SameOutside d0 d1 (InRange it 1) →
    SMem rt (finC R sv base L ln nl σ0 h0 d1 len0 B0 S Sr Sm)
      (finC R sv base L ln nl σ0 h0 d1 len0 B0 S Sr Sm).lenE
      (finC R sv base L ln nl σ0 h0 d1 len0 B0 S Sr Sm).BE σ' hh m.dmem →
    (L ≠ 0 → PMem rt (finC R sv base L ln nl σ0 h0 d1 len0 B0 S Sr Sm) σ' hh pp L m.dmem) →
    reg m .rsp = R → reg m .rbx = pp → (∀ q, stk R S q → ¬ InLive σ' q) →
    AppCall rt S Sap Sw Sd tbk R rows pp bp σ' L L (8 * L) m

end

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

/-! ## The bytes `finish` leaves alone -/

section
variable [Kraken.Labels] {R : BitVec 64} {S : Nat} {it : BitVec 64} {T : Nat} {σ σ1 σ2 : RtState}
  {tbs : Nat → BitVec 64} {off : Nat} {lines l1 l2 : Nat → BitVec 64 × Nat}
  {fx : Nat → List (BitVec 64 × Nat)} {L : Nat} {tot : BitVec 64} {seg : Nat → BitVec 64} {P : Nat}
  {d m1 m2 : DataMem}

/-- **A `Quiet` byte at `L731`** is as at `L567`: the fixups leave it (it is no segment's and off
`FixG`), and so does the count pass (off `FixG` at `L608`, the pool there `L567`'s, and no count's). -/
theorem quiet_keep {q : BitVec 64} (hq : Quiet R S it T σ tbs off lines fx L tot seg P d q)
    (hpool : 2 ≤ T → ∃ p wp, PoolAt p wp T d ∧ PoolAt p wp T m1 ∧
      ∀ q, InRange wp (workerBytes * T) q → m1.get? q = d.get? q)
    (rr1 : RtReach T σ lines d σ1 l1 m1) (hfb : FixupsBytes fx L (FixG R S it T σ lines d) d m1)
    (hs2 : SameOutside m1 m2 (fun q ↦ FixG R S it T σ1 l1 m1 q ∨ ∃ j < P, slotReg tot seg L j q)) :
    m2.get? q = d.get? q := by
  have hn0 : ¬ FixG R S it T σ lines d q := by
    rintro (h | h | ⟨hT, p, wp, hpa, hpm⟩ | h)
    · exact hq.stk h
    · exact hq.it h
    · exact hq.pool hT p wp hpa hpm
    · exact not_rtMem hq.off hq.m h
  have h1 : m1.get? q = d.get? q := (hfb q hn0).2 hq.segs
  refine (hs2 q ?_).trans h1
  rintro ((h | h | ⟨hT, p, wp, hpa, hpm⟩ | h) | ⟨j, hj, hr⟩)
  · exact hq.stk h
  · exact hq.it h
  · obtain ⟨p0, wp0, hpa0, hpa1, harr⟩ := hpool hT
    obtain ⟨rfl, rfl⟩ := poolAt_unique hpa1 hpa
    exact hq.pool hT p0 wp0 hpa0 ((poolMem_congr harr q).mp hpm)
  · exact not_rtMem hq.off hq.m (rr1.rtMem h)
  · exact hq.slots j hj hr

omit [Kraken.Labels] in
theorem inRange_self1 (a : BitVec 64) : InRange a 1 a := by
  unfold InRange; simp

end

section
variable [Host] {k : Nat}

/-- **The outputs are `Quiet`.** -/
theorem out_quiet {rt : Runtime} {S Sw Sd Sa : Nat} {R it cell base rs tot : BitVec 64}
    {seg : Nat → BitVec 64} {L P T w0 : Nat} {σ : RtState} {tbs : Nat → BitVec 64} {off : Nat}
    {lines : Nat → BitVec 64 × Nat} {fx : Nat → List (BitVec 64 × Nat)} {d : DataMem}
    (hc : CntSite rt S Sw Sd Sa R it cell base rs tot seg L P T w0 σ tbs off lines d)
    (hseg : ∀ q, InRange base (584 * L) q → ∀ k < L, ¬ segReg fx k q) {q : BitVec 64}
    (hq : InRange base (584 * L) q) : Quiet R S it T σ tbs off lines fx L tot seg P d q := by
  obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
  refine ⟨hc.outs i hi, hc.rtOff _ (.inr (.inr (.inl hq))), (hc.far _ (.inl hq)).1,
    (hc.far _ (.inl hq)).2.1, fun hT p wp hpa hpm ↦ ?_, hseg _ hq, hc.farCnt _ (.inl hq)⟩
  obtain ⟨p', wp', hpp, -, hfar⟩ := hc.pool hT
  obtain ⟨rfl, rfl⟩ := poolAt_unique hpa hpp.pre.pool
  exact hfar _ (.inl hq) hpm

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
    (hfb : FixupsBytes fx L (FixG R S it T σ lines d) d m1)
    (hpool : 2 ≤ T → ∀ p wp, PPool cntVt S R it cell p wp T σ d → PoolAt p wp T m1 ∧
      ∀ q, InRange wp (workerBytes * T) q → m1.get? q = d.get? q)
    (ho : CntOutAt rt T tbs off R S it cell tot seg L P σ1 l1 m1 m2 σ2 l2 b) :
    RestPre rt (finC R sv base L ln nl σ2 h0 m2 len0 B0 S Sr Sm) it Sa Sap Sw Sd Sf tbk rows b L
      (8 * L) := by
  obtain ⟨rr2, hrt2, -, hs2, hfw2, hcap, hbuf, hbl⟩ := ho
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
  refine { fix := hfix
           pf := ⟨fw (o := 16) (by decide) hc.wL, fw (o := 24) (by decide) hc.wBase,
             fw (by decide) h.wMask, h.L55, hc.sa⟩
           itNe := fun q hq e ↦ ?_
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
           call := fun d1 hk1 hs1 σ' hh pp m hsm hpm hrsp hrbx hsl ↦
             h.app σ2 m2 d1 b σ' hh pp m R2.kept (fun q hq ↦ keep hq) hk1 hs1 hsm hpm hrsp hrbx hsl }
  · -- `IN_TASK` is none of the bytes the loop needs apart from it.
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
    (hcpy : MemcpySpec Sm) {tbk : BitVec 64} (happ : RowSetAppendSpec rt Sap Sw Sd tbk)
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
  refine Eventually.bind (fixups_cnt hp hwake hdr htrF hS h.fix h.cnt h.apart h.cntSeg h.cellOff h.vtOff
    h.statM hpc hrsp hdf rfl) fun s1 h1 ↦ ?_
  rcases h1 with hs | hfe
  · exact .done _ (.inl hs)
  have hfe' := hfe
  obtain ⟨hpc1, hrsp1, hrax1, hdf1, σ1, l1, hc1, rr1, hfw1, hfb1, hpool1⟩ := hfe'
  refine Eventually.bind (counts_rest hp hdk halloc hwake hdr htrC (by omega) hc1 hpc1 rfl hrsp1 hrax1
    hdf1) fun s2 h2 ↦ ?_
  rcases h2 with hs | ⟨hce, σ2, l2, b, ho⟩
  · exact .done _ (.inl hs)
  have hce' := hce
  obtain ⟨hpc2, hrsp2, hrax2, hdf2, -⟩ := hce'
  have hrp := rest_pre h rr1 hfw1 hfb1 hpool1 ho
  exact (rest_spec hp hdk hrp hres hcpy halloc happ hfree hpc2 hrsp2 hrax2 hdf2 rfl).mono fun s3 h3 ↦
    h3.imp id fun ⟨hpc3, hr⟩ ↦ ⟨hpc3, s1, s2, σ1, σ2, l1, l2, b, hfe, hc1, hce, ho, hr⟩

/-- **`FinishSpec` holds** under the contracts. -/
theorem finishSpec (hp : Placed code k) (hdk : DfKept) {rt : Runtime} {S Sw Sd Sa Sr Sm Sap Sf : Nat}
    (hwake : FutexWakeSpec Sw) (hdr : ∀ cell off, DrainSpecRaceFree rt Sd cell off)
    {kf kc : Nat} (htrF : Placed Execute.ExecuteRunClosure02.code kf)
    (htrC : Placed Execute.FinishClosure2Closure0.code kc) (hS : 208 ≤ Sd)
    (halloc : RustAllocSpec rt Sa) (hres : ReserveSpecFor coreReserveSym 200 8 true rt Sr)
    (hcpy : MemcpySpec Sm) (happ : ∀ tbk, RowSetAppendSpec rt Sap Sw Sd tbk) (hfree : FreeSpec rt Sf) :
    FinishSpec k rt S Sw Sd Sa Sr Sm Sap Sf :=
  fun _ _ cell _ _ _ _ _ _ _ _ _ _ off _ _ _ _ _ _ _ _ _ tbk _ _ h hpc hrsp hdf ↦
    finish_spec hp hdk hwake (hdr cell off) htrF htrC hS halloc hres hcpy (happ tbk) hfree h hpc hrsp hdf

end

end

#guard_axioms ProverX64V3Clmul.Pool.FinishCall.finish_spec
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.finishSpec

end ProverX64V3Clmul.Pool.FinishCall
