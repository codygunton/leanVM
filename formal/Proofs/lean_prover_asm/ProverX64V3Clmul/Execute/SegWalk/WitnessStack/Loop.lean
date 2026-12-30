module

public import ProverX64V3Clmul.Execute.SegWalk.HintCert
public import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.Head
public import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.Pop
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `WitnessStack` handler (x86-64), the values' loop as a whole

The loop `put(b + j, vs[j])` for `j < len`, from its head at `j = 0` to the hint loop's next hint
(250), over a context `c` whose entry `c.m0` is the head's machine at `j = 0` (`PutEach.loop`):

- `ValByte`: a byte the loop only reads (data memory, none of the runtime's, of the segment's
  writes, of `TABLE`'s, of the handler's); `ValByte.step`: it stays one across a step;
- `ValsOk`: the values in memory, their bytes `ValByte`s;
- `HeadAt`: at the head after `j` values; `iter_head`: one iteration; `loop_run`: the loop;
- `putRunSeg_eq`: the model's `putRunSeg` is the loop's `putEachSeg`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WitnessStack

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx PutStep.of_stepped frIn_of)
open ProverX64V3Clmul.Execute.SegWalk.PutEach (PutStep putEachSeg putEachSeg_succ putEachSeg_own)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells)
open Witness (putRunSeg)
open LeanVM.Parameters (E)

@[expose] public section

/-- **A byte the loop only reads**, at `c.m0`: data memory, none of the runtime's, of the
segment's writes, of `TABLE`'s, of the handler's. -/
def ValByte [Kraken.Labels] (c : HCtx) (p : BitVec 64) : Prop :=
  (c.m0.dmem.get? p).isSome ∧ ¬ c.σ.own p ∧ ¬ SegW c.sa c.h c.s.seg c.pg c.n p ∧
    ¬ TableMem c.tb p ∧ ¬ c.W p

/-- Value `j`. -/
def valF (vs : List E) (j : Nat) : E := vs.getD j 0

/-- **The values at `ptr`** at `c.m0`: their `24 len` bytes not wrapping, value `j` a word, each
byte a `ValByte`; the run `b + len` within `MAX_CELLS`. -/
structure ValsOk [Kraken.Labels] (c : HCtx) (ptr : BitVec 64) (b : Nat) (vs : List E) : Prop where
  nw : NoWrap ptr (24 * vs.length)
  word : ∀ j < vs.length, WordE c.m0.dmem (valA ptr j) (valF vs j)
  byte : ∀ j < vs.length, ∀ q < 24, ValByte c (valA ptr j + BitVec.ofNat 64 q)
  bLt : b + vs.length ≤ maxCells

/-- **At the loop's head after `j` values**, over the loop's context `c`. -/
structure HeadAt [Host] (Q : LoopCode) (k : Nat) (c : HCtx) (ptr : BitVec 64) (b : Nat)
    (vs : List E) (j : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + Q.i)
  rsp : rspOf st.data = c.R
  df : st.data.df = false
  r13 : reg st.data .r13 = BitVec.ofNat 64 (24 * j)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (b + j)
  r15 : reg st.data .r15 = reg c.m0 .r15
  segW : WordAt st.data.dmem c.R 8 c.sa.toNat
  ptrW : WordAt st.data.dmem (c.R + 24#64) 8 ptr.toNat
  lenW : WordAt st.data.dmem (c.R + 144#64) 8 (24 * vs.length)
  keep : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ IterW c.R p →
    st.data.dmem.get? p = c.m0.dmem.get? p
  step : PutStep c c.s b (valF vs) j st.data

/-- **The loop's end** at `d`, over its context `c`: RSP `R`, the direction flag clear, R15 kept,
the frame kept outside `IterW`, the values put. -/
def LoopEnd [Kraken.Labels] (c : HCtx) (b : Nat) (vs : List E) (d : MachineData) : Prop :=
  rspOf d = c.R ∧ d.df = false ∧ reg d .r15 = reg c.m0 .r15 ∧
    (∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ IterW c.R p →
      d.dmem.get? p = c.m0.dmem.get? p) ∧ PutStep c c.s b (valF vs) vs.length d

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} (Q : LoopCode)

/-! ## The bytes the loop reads -/

/-- **A byte the loop reads is none of the callees' outer memory.** -/
theorem ValByte.not_out (H : HFrame c) {p : BitVec 64} (hv : ValByte c p) : ¬ Out c p := by
  obtain ⟨-, ho, hseg, htb, hW⟩ := hv
  have hT1 := H.on.rt.1.1
  have hT2 := H.on.rt.1.2.1
  rw [H.rsp] at hT1 hT2
  rintro (h | h | h | h | h)
  · exact ho h
  · refine hW (.inl ?_)
    have e1 : (c.R - 8#64 - BitVec.ofNat 64 c.S).toNat = c.R.toNat - 8 - c.S := by
      rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by
          rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)]; omega),
        ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)]
    have e2 : (rspOf c.m0 - BitVec.ofNat 64 (c.S + 8)).toNat = c.R.toNat - (c.S + 8) := by
      rw [H.rsp, ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega)]
    unfold HCtx.below at h
    unfold scratchRet
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1] at h
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e2]; omega), e2]
    omega
  · exact hseg (.inr (.inl h))
  · exact hseg (.inr (.inr h))
  · exact htb h

/-- **A byte the loop reads is kept by a step** not writing it. -/
theorem ValByte.keep {W : BitVec 64 → Prop} {σ' : RtState} {h' : SegHdrs} {s' : SegMem GPow}
    {tb' : Option GPowHdr} {m : MachineData}
    (hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb W σ' h' s' tb'
      c.m0 m) {p : BitVec 64} (hv : ValByte c p) (hW : ¬ W p) :
    m.dmem.get? p = c.m0.dmem.get? p :=
  hs.keeps_entry hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 hW

/-- **A byte the loop reads stays one across a step** that keeps the segment's own ranges and RSP
`R`, over the context at its end. -/
theorem ValByte.step (H : HFrame c) {W : BitVec 64 → Prop} {σ' : RtState} {h' : SegHdrs}
    {s' : SegMem GPow} {tb' : Option GPowHdr} {m : MachineData}
    (hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb W σ' h' s' tb'
      c.m0 m) (hown : s'.seg.own = c.s.seg.own) (hr : rspOf m = c.R) {p : BitVec 64}
    (hv : ValByte c p) : ValByte (c.at σ' h' s' tb' m) p := by
  obtain ⟨hm, ho, hseg, htb, hW⟩ := hv
  refine ⟨hs.frame.1 _ (fun h ↦ h.elim ho fun h ↦ hseg (segW_of_blocks h)) hm, hs.not_own_entry hm ho hseg, ?_, ?_, ?_⟩
  · rintro (h | ⟨b, hb, hin⟩ | h)
    · exact hseg (.inl h)
    · rcases hs.handed b hb with hb' | hd
      · exact hseg (.inr (.inl ⟨b, hb', hin⟩))
      · rcases (handed_byte hd hin).1 with h | h | h
        · exact ho h
        · exact absurd hm (by simpa using h)
        · exact hseg (.inr (.inl h))
    · refine hseg (.inr (.inr ?_))
      obtain ⟨kc, hkc, hown', hin⟩ := h
      refine ⟨kc, hkc, ?_, hin⟩
      simp only [segOwn] at hown' ⊢
      rw [← hown]
      exact hown'
  · rintro (ht | ⟨x, hx, hin⟩)
    · exact htb (.inl ht)
    · change tb' = some x at hx
      cases htb' : c.tb with
      | some y =>
        rw [hs.table (by rw [htb']; rfl), htb'] at hx
        exact htb (.inr ⟨x, by rw [htb', hx], hin⟩)
      | none =>
        obtain ⟨b, hb, hpb⟩ := hin
        have hnew : b ∈ tableNew c.tb tb' := by rw [htb', hx]; exact hb
        rcases (handed_byte (hs.tableHanded b hnew) hpb).1 with ho' | hn | hb'
        · exact ho ho'
        · exact absurd hm (by simpa using hn)
        · exact hseg (segW_of_blocks hb')
  · rintro (h | h)
    · refine hW (.inl ?_)
      unfold scratchRet at h ⊢
      rwa [H.rsp, ← hr]
    · exact hW (.inr h)

/-! ## The model -/

omit [Host] in
theorem putEachSeg_congr {s : SegMem GPow} {b : Nat} {f g : Nat → E} :
    ∀ j, (∀ i < j, f i = g i) → putEachSeg s b f j = putEachSeg s b g j
  | 0, _ => rfl
  | j + 1, h => by
    rw [putEachSeg_succ, putEachSeg_succ, putEachSeg_congr j fun i hi ↦ h i (by omega),
      h j (by omega)]

omit [Host] in
/-- **The model's `putRunSeg` is the loop's `putEachSeg`.** -/
theorem putRunSeg_eq (s : SegMem GPow) (b : Nat) (vs : List E) :
    putRunSeg s b vs = putEachSeg s b (valF vs) vs.length := by
  induction vs using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    have e : putEachSeg s b (valF (l ++ [a])) l.length = putEachSeg s b (valF l) l.length :=
      putEachSeg_congr _ fun i hi ↦ by simp [valF, List.getElem?_append_left hi]
    rw [List.length_append, List.length_singleton, putEachSeg_succ, e, ← ih]
    unfold putRunSeg
    rw [List.zipIdx_append, List.foldl_append]
    simp [valF]

/-! ## One iteration -/

omit [Host] in
/-- **A frame word outside an iteration's writes is kept** by it. -/
theorem kept_word {R : BitVec 64} (hN : 8 ≤ R.toNat ∧ R.toNat + 2800 ≤ 2 ^ 64)
    {d d' : DataMem}
    (hk : ∀ p, InRange (frameReg R).1 (frameReg R).2 p → ¬ IterW R p → d'.get? p = d.get? p)
    {o n v : Nat} (hon : o + n ≤ 2800)
    (hout : o + n ≤ 32 ∨ (56 ≤ o ∧ o + n ≤ 192) ∨ 216 ≤ o)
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
  · rintro (h | h | h | h)
    · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega), e8, e] at h
      omega
    · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [eA 32 (by omega)]; omega),
        eA 32 (by omega), e] at h
      omega
    · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [eA 48 (by omega)]; omega),
        eA 48 (by omega), e] at h
      omega
    · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [eA 192 (by omega)]; omega),
        eA 192 (by omega), e] at h
      omega

/-- **The head's piece**: at the head after `j` values, the loop at `X`'s entry. -/
theorem loopAt_of (H : HFrame c) {ptr : BitVec 64} {b : Nat} {vs : List E} (V : ValsOk c ptr b vs)
    {j : Nat} (hj : j < vs.length) {st : MachineState} (hA : HeadAt Q k c ptr b vs j st)
    {σ' : RtState} {h' : SegHdrs} {tb' : Option GPowHdr}
    (hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ' h'
      (putEachSeg c.s b (valF vs) j) tb' c.m0 st.data) :
    LoopAt ⟨c.at σ' h' (putEachSeg c.s b (valF vs) j) tb' st.data, b + j, valF vs j,
      loopEx vs.length ptr j⟩ vs.length ptr j := by
  have hown := putEachSeg_own (s := c.s) (b := b) (f := valF vs) j
  have hnw := V.nw
  unfold NoWrap at hnw
  have hvnw : NoWrap (valA ptr j) 24 := by
    unfold NoWrap
    rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)]
    omega
  have hB : ∀ q < 24, ValByte (c.at σ' h' (putEachSeg c.s b (valF vs) j) tb' st.data)
      (valA ptr j + BitVec.ofNat 64 q) := fun q hq ↦ ValByte.step H hs hown hA.rsp (V.byte j hj q hq)
  have hnwF : NoWrap (frameReg c.R).1 (frameReg c.R).2 := H.frame.noWrap
  have hnwS : NoWrap c.sa segBytes := H.on.held.disj.1 _ List.mem_cons_self
  have hbl := V.bLt
  unfold maxCells at hbl
  exact
    { r13 := hA.r13, rbx := hA.rbx, segW := hA.segW, ptrW := hA.ptrW, lenW := hA.lenW
      val := wordE_of_agree (V.word j hj) fun q hq ↦ ValByte.keep hs (V.byte j hj q hq)
        (V.byte j hj q hq).2.2.2.2
      valMapped := fun q hq ↦ (hB q hq).1
      valNw := hvnw
      valFrame := apart_of_bytes (x := (valA ptr j, 24)) (b := ((frameReg c.R).1, (frameReg c.R).2))
        hvnw hnwF (Nat.succ_pos _) (Nat.succ_pos _) fun p hp hq ↦ by
          obtain ⟨q, hq', rfl⟩ := byte_of hp
          exact (V.byte j hj q hq').2.2.2.2 (.inr hq)
      valSeg := apart_of_bytes (x := (valA ptr j, 24)) (b := (c.sa, segBytes)) hvnw hnwS
        (Nat.succ_pos _) (Nat.succ_pos _) fun p hp hq ↦ by
          obtain ⟨q, hq', rfl⟩ := byte_of hp
          exact (V.byte j hj q hq').2.2.1 (.inl hq)
      valOut := fun q hq ↦ (hB q hq).not_out (HFrame.at H hs hA.rsp hA.df hown)
      df := hA.df
      jlt := hj
      nLt := by omega
      tlt := show b + j < 2 ^ 28 by omega
      ex := rfl }

/-- **One iteration from the head**: to the head after `j + 1` values, or after the last to the
hint loop's next hint with `LoopEnd`, or a stop entry. -/
theorem iter_head (hp : On ρ k c) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadE ρ c.rt c.S) (H : HFrame c)
    (hf : ∃ P, SitesFoot c P) {ptr : BitVec 64} {b : Nat} {vs : List E} (hv : ∀ j < vs.length, Reads ρ (InRange (valA ptr j) 24)) (V : ValsOk c ptr b vs) {j : Nat} (hj : j < vs.length) {st : MachineState}
    (hA : HeadAt Q k c ptr b vs j st) :
    Eventually ρ.tr (fun st' ↦ (j + 1 < vs.length ∧ HeadAt Q k c ptr b vs (j + 1) st') ∨
      (j + 1 = vs.length ∧ st'.pc = Host.addrOf (k + 250) ∧ LoopEnd c b vs st'.data) ∨
      ρ.Stp st') st := by
  obtain ⟨σ', h', tb', hs⟩ := hA.step
  let X : PCtx := ⟨c.at σ' h' (putEachSeg c.s b (valF vs) j) tb' st.data, b + j, valF vs j,
    loopEx vs.length ptr j⟩
  have HX : HFrame X.d := HFrame.at H hs hA.rsp hA.df (putEachSeg_own j)
  have L : LoopAt X vs.length ptr j := loopAt_of Q H V hj hA hs
  have hpX : On ρ k X.d := hp.at hf hs (putEachSeg_ranges j)
    (hp.hin.room.uses (n := 1) (r := 1) (j := 0) (putEachSeg_uses c.s _ (by have := V.bLt; omega)))
  have hst : st = ⟨st.data, Host.addrOf (k + Q.i)⟩ := by rw [← hA.pc]
  have hN := frame_num (X := X) HX
  rw [hst]
  refine (iter_run Q hpX hO hG hSp HX L (hv j hj)).bindR fun st1 h ↦ ?_
  rcases h with ⟨_, hE⟩ | h
  · refine (exit_next Q hpX HX L hE).monoR fun st' hO' ↦ ?_
    obtain ⟨hr', hdf', hstp, hr15, hkeep, hcase⟩ := hO'
    have hstep : PutStep c c.s b (valF vs) (j + 1) st'.data :=
      PutStep.of_stepped H rfl hs hA.rsp X rfl (frIn_of HX (by decide)) hstp
    have hk : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ IterW c.R p →
        st'.data.dmem.get? p = st.data.dmem.get? p := hkeep
    have hkeep' : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ IterW c.R p →
        st'.data.dmem.get? p = c.m0.dmem.get? p := fun p hp hn ↦
      (hk p hp hn).trans (hA.keep p hp hn)
    have hr15' : reg st'.data .r15 = reg c.m0 .r15 := hr15.trans hA.r15
    rcases hcase with ⟨hlt, hpc, hr13, hrbx⟩ | ⟨heq, hpc⟩
    · refine .inl ⟨hlt, ⟨hpc, hr', hdf', hr13, ?_, hr15', ?_,
        kept_word hN hk (o := 24) (by decide) (by decide) hA.ptrW,
        kept_word hN hk (o := 144) (by decide) (by decide) hA.lenW, hkeep', hstep⟩⟩
      · rw [hrbx]; rfl
      · have := kept_word hN hk (o := 0) (n := 8) (by decide) (by decide)
          (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hA.segW)
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    · exact .inr (.inl ⟨heq, hpc, hr', hdf', hr15', hkeep', by rw [← heq]; exact hstep⟩)
  · exact .done _ (.inr (.inr h))

/-- **The loop**, from its head at `j = 0`, `len > 0` values: at the hint loop's next hint with
`LoopEnd`, or a stop entry. -/
theorem loop_run (hp : On ρ k c) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadE ρ c.rt c.S) (H : HFrame c)
    (hf : ∃ P, SitesFoot c P) {ptr : BitVec 64} {b : Nat} {vs : List E} (hv : ∀ j < vs.length, Reads ρ (InRange (valA ptr j) 24)) (V : ValsOk c ptr b vs) (hn0 : 0 < vs.length) {st : MachineState}
    (h0 : HeadAt Q k c ptr b vs 0 st) :
    Eventually ρ.tr (fun st' ↦ (st'.pc = Host.addrOf (k + 250) ∧
      LoopEnd c b vs st'.data) ∨ ρ.Stp st') st :=
  PutEach.loop (n := vs.length) (fun j st ↦ (j < vs.length ∧ HeadAt Q k c ptr b vs j st) ∨
      (j = vs.length ∧ st.pc = Host.addrOf (k + 250) ∧ LoopEnd c b vs st.data))
    (fun j hj st hP ↦ by
      rcases hP with ⟨-, hH⟩ | ⟨heq, -⟩
      · exact (iter_head Q hp hO hG hSp H hf hv V hj hH).monoR fun st' h ↦ by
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

end ProverX64V3Clmul.Execute.SegWalk.WitnessStack
