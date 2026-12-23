module

public import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Body.Iter
public import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Contract
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Loop
public import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Start.Setup

/-!
# `walk::<Segment>`'s `DigitDecomposeExp` handler (x86-64), the digit loop as a whole

`put(bb + j, g^digit(j))` for `j < ndigits`, from the head at `j = 0` to the hint loop's next
hint (250), over the handler's context `c` (`PutEach.loop`):

- `LCtx`: the handler's facts the loop keeps, the loop's bounds;
- `HeadAt`: at the head after `j` digits: RSP `R`, RBP `j`, R15 the entry's, the loop's words, the
  hint's `digit_bits`, the frame outside the handler's writes (`fw`) the entry's, the machine
  stepped from the handler's entry to `putEachSeg s1 bb (digitF D) j` (`PutEach.PutStep`);
- `iter_head`: one iteration, its piece over the head's context (`HCtx.at`), to the head at
  `j + 1` or, after the last digit, to 250 with `HandlerNext`;
- `loop_run`: the loop.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx PutStep.of_stepped frIn_of)
open ProverX64V3Clmul.Execute.SegWalk.PutEach (PutStep putEachSeg putEachSeg_own kept)
open ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Body (IterW frame_num kept_word)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells)

@[expose] public section

/-- **The handler's facts the loop keeps**: its code placed, its callees' contracts, its
precondition, the own cells in the pages, the loop's first machine's own ranges, the loop's bounds
(`ndigits` a `u32`, the run below `MAX_CELLS`, `st` a `u32`, `n` a `u128`, `digit_bits ≤ 64`). -/
structure LCtx [Host] (k : Nat) (c : HCtx) (s1 : SegMem GPow) (D : DL) : Prop where
  hp : Placed code k
  hO : OverSpec c.rt c.S
  hG : ProverAsm.Statement.RawVec.GrowOneSpecFor ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
    c.rt c.S
  hSp : SpreadSpec c.rt c.S
  H : HandlerPre c
  hpg : OwnPaged c
  own : s1.seg.own = c.s.seg.own
  nd32 : D.nd < 2 ^ 32
  bbLt : D.bb + D.nd ≤ maxCells
  st32 : D.st < 2 ^ 32
  nlt : D.n < 2 ^ 128
  dbLe : D.db ≤ 64

/-- **At the loop's head after `j` digits**, over the handler's context `c`, the machine `s1` at
the loop's entry. -/
structure HeadAt [Host] (k : Nat) (c : HCtx) (s1 : SegMem GPow) (D : DL) (j : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 4016)
  rsp : rspOf st.data = c.R
  df : st.data.df = false
  rbp : reg st.data .rbp = BitVec.ofNat 64 j
  r15 : reg st.data .r15 = reg c.m0 .r15
  segW : WordAt st.data.dmem c.R 8 c.sa.toNat
  ndW : WordAt st.data.dmem (c.R + 504#64) 8 D.nd
  bbW : WordAt st.data.dmem (c.R + 48#64) 8 D.bb
  stW : WordAt st.data.dmem (c.R + 160#64) 8 D.st
  n0 : WordAt st.data.dmem (c.R + 24#64) 8 (D.n % 2 ^ 64)
  n1 : WordAt st.data.dmem (c.R + 144#64) 8 (D.n / 2 ^ 64)
  maskW : WordAt st.data.dmem (c.R + 784#64) 8 (maskV D.db)
  hintW : WordAt st.data.dmem (c.R + 32#64) 8 c.q.toNat
  c27 : WordAt st.data.dmem (c.R + 96#64) 8 27 ∧ WordAt st.data.dmem (c.R + 104#64) 8 0
  dbW : WordAt st.data.dmem (c.q + 16#64) 4 D.db
  keep : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fw c p →
    st.data.dmem.get? p = c.m0.dmem.get? p
  step : PutStep c s1 D.bb (digitF D) j st.data

end

public section

variable [Host] {k : Nat} {c : HCtx} {s1 : SegMem GPow} {D : DL} {j : Nat}

omit [Host] in
/-- An iteration's writes are the handler's. -/
theorem iterW_fw {p : BitVec 64} (h : IterW c.R p) : fw c p := by
  rcases h with h | h
  · exact .inl h
  · refine .inr ⟨(192, 104), by simp [fwRs], ?_⟩
    show InRange (c.R + BitVec.ofNat 64 192) 104 p
    unfold InRange at h ⊢
    omega

omit [Host] in
/-- The copy's frame writes are the handler's. -/
theorem fr_fw {p : BitVec 64} (h : PutEach.frameW c Put.fr p) : fw c p := by
  rcases h with h | ⟨r, hr, hin⟩
  · exact .inl h
  · simp only [Put.fr, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · refine .inr ⟨(192, 104), by simp [fwRs], ?_⟩
      dsimp only at hin ⊢
      unfold InRange at hin ⊢
      omega
    · exact .inr ⟨(808, 4), by simp [fwRs], hin⟩

omit [Host] in
/-- **A hint word kept** when the hint's bytes are. -/
theorem hint_word {d d' : DataMem} {q : BitVec 64} {o n v : Nat} (hon : o + n ≤ hintBytes)
    (hq : ∀ i < hintBytes, d'.get? (q + BitVec.ofNat 64 i) = d.get? (q + BitVec.ofNat 64 i))
    (hv : WordAt d (q + BitVec.ofNat 64 o) n v) : WordAt d' (q + BitVec.ofNat 64 o) n v :=
  WordAt.of_agree hv fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hq (o + i) (by omega)

/-- **One iteration from the head**: to the head after `j + 1` digits, or after the last to the
hint loop's next hint with `HandlerNext`, or a stop entry. -/
theorem iter_head (L : LCtx k c s1 D) (hj : j < D.nd) {st : MachineState}
    (hA : HeadAt k c s1 D j st) :
    Eventually (step1 Host.exe) (fun st' ↦ (j + 1 < D.nd ∧ HeadAt k c s1 D (j + 1) st') ∨
      (j + 1 = D.nd ∧ st'.pc = Host.addrOf (k + 250) ∧
        HandlerNext c (fw c) kept (putEachSeg s1 D.bb (digitF D) D.nd) st'.data) ∨
      AtStop st') st := by
  have HF := L.H.toHFrame
  obtain ⟨σ', h', tb', hs⟩ := hA.step
  let X : PCtx := ⟨c.at σ' h' (putEachSeg s1 D.bb (digitF D) j) tb' st.data, D.bb + j,
    digitF D j, loopEx D c.q j⟩
  have HX : HFrame X.d := HFrame.at HF hs hA.rsp hA.df
  have hown : (putEachSeg s1 D.bb (digitF D) j).seg.own = c.s.seg.own :=
    (putEachSeg_own j).trans L.own
  have LA : LoopAt X D j :=
    { rbp := hA.rbp, segW := hA.segW, ndW := hA.ndW, bbW := hA.bbW, stW := hA.stW, n0 := hA.n0,
      n1 := hA.n1, maskW := hA.maskW, hintW := hA.hintW, c27 := hA.c27, dbW := hA.dbW,
      hint := hintOk_at HF L.H.hint hs, df := hA.df, jlt := hj, nd32 := L.nd32,
      bbLt := L.bbLt, st32 := L.st32, nlt := L.nlt, dbLe := L.dbLe, t := rfl, v := rfl,
      ex := rfl }
  have hpg : ∀ t, X.d.s.own t = true → t / pageCells < X.d.n := fun t ht ↦
    L.hpg t (by rw [← Start.own_eq hown]; exact ht)
  have hN := frame_num (X := X) HX
  have hst : st = ⟨st.data, Host.addrOf (k + 4016)⟩ := by rw [← hA.pc]
  rw [hst]
  refine (iter_run L.hp L.hO L.hG L.hSp HX LA hpg).bind fun st1 h ↦ ?_
  rcases h with ⟨_, hE⟩ | h
  · refine (exit_next L.hp HX LA hE).mono fun st' hO' ↦ ?_
    unfold IterOut at hO'
    rcases hO' with ⟨hlt, hpc, hrbp, hr', hdf', hstp, hr15, hk, hq⟩ | ⟨heq, hpc, g, hB⟩
    · -- The head again.
      have hstep : PutStep c s1 D.bb (digitF D) (j + 1) st'.data :=
        PutStep.of_stepped HF L.own hs hA.rsp X rfl (frIn_of HX (by decide)) hstp
      have kw := fun {o m v : Nat} (hon : o + m ≤ 2800) (hout : o + m ≤ 192 ∨ 216 ≤ o)
          (hv : WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) m v) ↦
        kept_word hN hk hon hout hv
      refine .inl ⟨hlt,
        { pc := hpc
          rsp := hr'
          df := hdf'
          rbp := hrbp
          r15 := hr15.trans hA.r15
          segW := ?_
          ndW := kw (o := 504) (by decide) (by decide) hA.ndW
          bbW := kw (o := 48) (by decide) (by decide) hA.bbW
          stW := kw (o := 160) (by decide) (by decide) hA.stW
          n0 := kw (o := 24) (by decide) (by decide) hA.n0
          n1 := kw (o := 144) (by decide) (by decide) hA.n1
          maskW := kw (o := 784) (by decide) (by decide) hA.maskW
          hintW := kw (o := 32) (by decide) (by decide) hA.hintW
          c27 := ⟨kw (o := 96) (by decide) (by decide) hA.c27.1,
            kw (o := 104) (by decide) (by decide) hA.c27.2⟩
          dbW := hint_word (o := 16) (by decide) hq hA.dbW
          keep := fun p hp hn ↦ (hk p hp fun h ↦ hn (iterW_fw h)).trans (hA.keep p hp hn)
          step := hstep }⟩
      have := kw (o := 0) (m := 8) (by decide) (by decide)
        (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hA.segW)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    · -- After the last digit: the hint loop's next hint.
      have HE := (ObsKit.next_done (X := X) HX (frIn_of HX (by decide)) (E := fin) rfl rfl rfl
        (by decide) hB).toHandlerEnd
      have hstep : PutStep c s1 D.bb (digitF D) (j + 1) st'.data :=
        PutStep.of_stepped HF L.own hs hA.rsp X rfl (frIn_of HX (by decide)) hB.p.2.2
      refine .inr (.inl ⟨heq, hpc, ⟨⟨HE.rsp, fun r hr ↦ ?_, HE.df,
        fun p hp hn ↦ (HE.keep p hp fun h ↦ hn (fr_fw h)).trans (hA.keep p hp hn)⟩,
        by rw [← heq]; exact hstep⟩⟩)
      refine (HE.saved r hr).trans ?_
      simp only [kept, List.mem_singleton] at hr
      subst hr
      exact hA.r15
  · exact .done _ (.inr (.inr h))

/-- **The loop**, from its head at `j = 0`, `ndigits > 0` digits: at the hint loop's next hint with
`HandlerNext` to `putEachSeg s1 bb (digitF D) ndigits`, or a stop entry. -/
theorem loop_run (L : LCtx k c s1 D) (hn0 : 0 < D.nd) {st : MachineState}
    (h0 : HeadAt k c s1 D 0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 250) ∧
      HandlerNext c (fw c) kept (putEachSeg s1 D.bb (digitF D) D.nd) st'.data) ∨ AtStop st') st :=
  PutEach.loop (n := D.nd) (fun j st ↦ (j < D.nd ∧ HeadAt k c s1 D j st) ∨
      (j = D.nd ∧ st.pc = Host.addrOf (k + 250) ∧
        HandlerNext c (fw c) kept (putEachSeg s1 D.bb (digitF D) D.nd) st.data))
    (fun j hj st hP ↦ by
      rcases hP with ⟨-, hH⟩ | ⟨heq, -⟩
      · exact (iter_head L hj hH).mono fun st' h ↦ by
          rcases h with h | h | h
          · exact .inl (.inl h)
          · exact .inl (.inr h)
          · exact .inr (.inr h)
      · omega)
    (fun st hP ↦ by
      rcases hP with ⟨hlt, -⟩ | ⟨-, hpc, hN⟩
      · omega
      · exact .done _ (.inl ⟨hpc, hN⟩))
    (.inl ⟨hn0, h0⟩)

end

end ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Body
