module

public import ProverX64V3Clmul.Execute.SegWalk.HintRun
public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body.Iter
public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Contract
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Loop

/-!
# `walk::<Segment>`'s `BitDecompose` handler (x86-64), the loop as a whole

The loop `put(bb + j, word_bit(w, j))` for `j < nbits`, from its head at `j = 0` to the hint
loop's next hint (250), over the handler's context `c` (`PutEach.loop`):

- `HeadAt`: at the head after `j` bits: RSP `R`, R13 `j`, R15 the entry's, the loop's words, the
  frame outside the handler's writes (`fw`) the entry's, the machine stepped from the handler's
  entry to `putEachSeg s1 bb (bitF w) j` (`PutEach.PutStep`);
- `iter_head`: one iteration, its piece over the head's context (`PutKit.HCtx.at`), to the head
  at `j + 1` or, after the last bit, to 250 with `HandlerNext`;
- `loop_run`: the loop.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx PutStep.of_stepped frIn_of)
open ProverX64V3Clmul.Execute.SegWalk.PutEach (PutStep putEachSeg kept)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells wordOf wordBit)
open LeanVM.Parameters (E)

@[expose] public section

/-- The loop's word for bit `j` of `w`. -/
def bitF (w : E) (j : Nat) : E := wordOf (wordBit w j)

/-- **At the loop's head after `j` bits**, over the handler's context `c`, the machine `s1` at
the loop's entry. -/
structure HeadAt [Host] (k : Nat) (c : HCtx) (s1 : SegMem GPow) (bb nbits : Nat) (w : E)
    (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2953)
  rsp : rspOf st.data = c.R
  df : st.data.df = false
  r13 : reg st.data .r13 = BitVec.ofNat 64 j
  r15 : reg st.data .r15 = reg c.m0 .r15
  segW : WordAt st.data.dmem c.R 8 c.sa.toNat
  nbW : WordAt st.data.dmem (c.R + 32#64) 8 nbits
  bbW : WordAt st.data.dmem (c.R + 1144#64) 8 bb
  w0 : WordAt st.data.dmem (c.R + 48#64) 8 w.c0.lane.toNat
  w1 : WordAt st.data.dmem (c.R + 56#64) 8 w.c1.lane.toNat
  w2 : WordAt st.data.dmem (c.R + 24#64) 8 w.c2.lane.toNat
  keep : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fw c p →
    st.data.dmem.get? p = c.m0.dmem.get? p
  step : PutStep c s1 bb (bitF w) j st.data

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {s1 : SegMem GPow} {bb nbits : Nat} {w : E} {j : Nat}

omit [Host] in
/-- An iteration's writes are the handler's. -/
theorem iterW_fw {p : BitVec 64} (h : IterW c.R p) : fw c p := by
  rcases h with h | h | h
  · exact .inl h
  · refine .inr ⟨(192, 104), by simp [fwRs], ?_⟩
    show (p - (c.R + 192#64)).toNat < 104
    unfold InRange at h
    omega
  · refine .inr ⟨(528, 88), by simp [fwRs], ?_⟩
    show (p - (c.R + 528#64)).toNat < 88
    unfold InRange at h
    omega

omit [Host] in
/-- **A frame word outside an iteration's writes is kept** by it. -/
theorem kept_word {R : BitVec 64} (hN : 8 ≤ R.toNat ∧ R.toNat + 2800 ≤ 2 ^ 64)
    {d d' : DataMem}
    (hk : ∀ p, InRange (frameReg R).1 (frameReg R).2 p → ¬ IterW R p → d'.get? p = d.get? p)
    {o n v : Nat} (hon : o + n ≤ 2800)
    (hout : o + n ≤ 192 ∨ (216 ≤ o ∧ o + n ≤ 528) ∨ 552 ≤ o)
    (hv : WordAt d (R + BitVec.ofNat 64 o) n v) : WordAt d' (R + BitVec.ofNat 64 o) n v := by
  refine WordAt.of_agree hv fun i hi ↦ ?_
  have eA : ∀ a, a < 2800 → (R + BitVec.ofNat 64 a).toNat = R.toNat + a := fun a ha ↦
    ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
  have e : (R + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = R.toNat + (o + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, eA _ (by omega)]
  have e8 : (R - 8#64).toNat = R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  refine hk _ ?_ ?_
  · show InRange (R - 8#64) 2808 _
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega), e8, e]
    omega
  · rintro (h | h | h)
    · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega), e8, e] at h
      omega
    · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [eA 192 (by omega)]; omega),
        eA 192 (by omega), e] at h
      omega
    · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [eA 528 (by omega)]; omega),
        eA 528 (by omega), e] at h
      omega

/-- **One iteration from the head**: to the head after `j + 1` bits, or after the last to the
hint loop's next hint with `HandlerNext`, or a stop entry. -/
theorem iter_head (hp : On ρ k c) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadE ρ c.rt c.S) (H : PieceCore c) (hsr : SegMem.SameRanges c.s s1) (hr1 : Room ρ s1 1 1)
    (hnb : nbits ≤ 192) (hbb : bb + nbits ≤ maxCells) (hj : j < nbits) {st : MachineState}
    (hA : HeadAt k c s1 bb nbits w j st) :
    Eventually ρ.tr (fun st' ↦ (j + 1 < nbits ∧ HeadAt k c s1 bb nbits w (j + 1) st') ∨
      (j + 1 = nbits ∧ st'.pc = Host.addrOf (k + 250) ∧
        HandlerNext c (fw c) kept (putEachSeg s1 bb (bitF w) nbits) st'.data) ∨ ρ.Stp st') st := by
  have hown := hsr.1
  obtain ⟨σ', h', tb', hs⟩ := hA.step
  have hx := hp.at H.sites hs (hsr.trans (putEachSeg_ranges j)) (hr1.uses (n := 1) (r := 1) (j := 0) (putEachSeg_uses s1 _ (by omega)))
  let X : PCtx := ⟨c.at σ' h' (putEachSeg s1 bb (bitF w) j) tb' st.data, bb + j, bitF w j,
    loopEx nbits bb w j⟩
  have HX : HFrame X.d := HFrame.at H.toHFrame hs hA.rsp hA.df ((PutEach.putEachSeg_own j).trans hown)
  have L : LoopAt X nbits bb w j :=
    { r13 := hA.r13, segW := hA.segW, nbW := hA.nbW, bbW := hA.bbW, w0 := hA.w0, w1 := hA.w1,
      w2 := hA.w2, df := hA.df, jlt := hj, nb := hnb, bbLt := hbb, t := rfl, v := rfl,
      ex := rfl }
  have hst : st = ⟨st.data, Host.addrOf (k + 2953)⟩ := by rw [← hA.pc]
  have hN := frame_num (X := X) HX
  rw [hst]
  refine (iter_run hx hO hG hSp HX L).bindR fun st1 h ↦ ?_
  rcases h with ⟨_, hE⟩ | h
  · refine (exit_next hx (L.bpre HX) L hE).monoR fun st' hO' ↦ ?_
    obtain ⟨hr', hdf', hstp, hr15, hkeep, hcase⟩ := hO'
    have hstep : PutStep c s1 bb (bitF w) (j + 1) st'.data :=
      PutStep.of_stepped H.toHFrame hown hs hA.rsp X rfl (frIn_of HX (by decide)) hstp
    have hk : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ IterW c.R p →
        st'.data.dmem.get? p = st.data.dmem.get? p := hkeep
    have hkeep' : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fw c p →
        st'.data.dmem.get? p = c.m0.dmem.get? p := fun p hp hn ↦
      (hk p hp fun h ↦ hn (iterW_fw h)).trans (hA.keep p hp hn)
    have hr15' : reg st'.data .r15 = reg c.m0 .r15 := hr15.trans hA.r15
    rcases hcase with ⟨hlt, hpc, hr13⟩ | ⟨heq, hpc⟩
    · refine .inl ⟨hlt, ⟨hpc, hr', hdf', hr13, hr15', ?_, kept_word hN hk (o := 32) (by decide)
        (by decide) hA.nbW, kept_word hN hk (o := 1144) (by decide) (by decide) hA.bbW,
        kept_word hN hk (o := 48) (by decide) (by decide) hA.w0,
        kept_word hN hk (o := 56) (by decide) (by decide) hA.w1,
        kept_word hN hk (o := 24) (by decide) (by decide) hA.w2, hkeep', hstep⟩⟩
      have := kept_word hN hk (o := 0) (n := 8) (by decide) (by decide)
        (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hA.segW)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    · refine .inr (.inl ⟨heq, hpc, ⟨⟨hr', fun r hr ↦ ?_, hdf', hkeep'⟩,
        by rw [← heq]; exact hstep⟩⟩)
      simp only [kept, List.mem_singleton] at hr
      subst hr
      exact hr15'
  · exact .done _ (.inr (.inr h))

/-- **The loop**, from its head at `j = 0`, `nbits > 0` bits: at the hint loop's next hint with
`HandlerNext` to `putEachSeg s1 bb (bitF w) nbits`, or a stop entry. -/
theorem loop_run (hp : On ρ k c) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadE ρ c.rt c.S) (H : PieceCore c) (hsr : SegMem.SameRanges c.s s1) (hr1 : Room ρ s1 1 1)
    (hnb : nbits ≤ 192) (hbb : bb + nbits ≤ maxCells) (hn0 : 0 < nbits) {st : MachineState}
    (h0 : HeadAt k c s1 bb nbits w 0 st) :
    Eventually ρ.tr (fun st' ↦ (st'.pc = Host.addrOf (k + 250) ∧
      HandlerNext c (fw c) kept (putEachSeg s1 bb (bitF w) nbits) st'.data) ∨ ρ.Stp st') st :=
  PutEach.loop (n := nbits) (fun j st ↦ (j < nbits ∧ HeadAt k c s1 bb nbits w j st) ∨
      (j = nbits ∧ st.pc = Host.addrOf (k + 250) ∧
        HandlerNext c (fw c) kept (putEachSeg s1 bb (bitF w) nbits) st.data))
    (fun j hj st hP ↦ by
      rcases hP with ⟨-, hH⟩ | ⟨heq, -⟩
      · exact (iter_head hp hO hG hSp H hsr hr1 hnb hbb hj hH).monoR fun st' h ↦ by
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

end ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body
