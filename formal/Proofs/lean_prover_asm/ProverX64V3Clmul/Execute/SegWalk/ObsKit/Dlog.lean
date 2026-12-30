module

public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.HeapBase
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Dlog.Confined
import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Arith

/-!
# A bit or limb hint's `bounded_dlog` (x86-64)

`BitDecomposeExp` and `DigitDecomposeExp` call `bounded_dlog(out, x, nbits)` (`Hints.DlogSpec`,
on the segment's machine `boundedDlog_seg`) with `out` the 32 bytes at region 0's offset `j` (from
`R + (j - 8)`).

- `resD`, `climD`: the call's memory results (the tag, ghost `27`; the logarithm's lanes, `28`
  and `29`) and ranges (`out`, the segment);
- `PDL`: after the call, the machine unchanged, the ghosts `bounded_dlog`'s result;
- `heapOk_of`: a callee's output (`OutOk`) as `bounded_dlog`'s object (`HeapOk`);
- `wordAt16`: a 16-byte word's two 8-byte halves;
- `dlog_leaf`: the call from a cut of a piece over the frame, the segment and more regions
  (`seg_callWS`), to the cut after it with `PDL`, or a stop entry.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.ObsKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH frameBytes frame_sub toNat_ofNat_lt
  sub8_add word_of_wordAt wordAt_lt)
open ProverX64V3Clmul.Execute.SegWalk.PutKit
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (limCall)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (K)

@[expose] public section

/-- `bounded_dlog`'s result at region 0's offset `j`, memory results: its tag (ghost `27`), the
logarithm's lanes (`28`, `29`) at `16` and `24`. -/
def resD (j : Nat) : List (Nat × Nat × Nat) := [(0, j, 27), (0, j + 16, 28), (0, j + 24, 29)]

/-- `bounded_dlog`'s ranges: its 32-byte result, the segment. -/
def climD (j : Nat) : List (Nat × Nat × Nat) := [(0, j, j + 32), (1, 0, 272)]

/-- **After `bounded_dlog(out, x, nbits)`**: the machine `s'` unchanged; the tag (ghost `27`) `1`
for `Some`, else `0`; the logarithm's lanes (ghosts `28`, `29`) for `Some`. -/
def PDL [Kraken.Labels] (X : PCtx) (fr : List (Nat × Nat)) (s' : SegMem GPow) (x : K)
    (nbits : Nat) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  PF X fr s' (fun _ ↦ True) g m ∧
    (g 27).toNat = (if (ProverAsm.Model.Hints.boundedDlog x nbits).isSome then 1 else 0) ∧
    ∀ n, ProverAsm.Model.Hints.boundedDlog x nbits = some n →
      (g 28).toNat = n % 2 ^ 64 ∧ (g 29).toNat = n / 2 ^ 64

end

public section

/-- **A callee's output as `bounded_dlog`'s object**: its bytes, not the runtime's, apart from
the call's stack. -/
theorem heapOk_of [Kraken.Labels] {σ : RtState} {m : MachineData} {S : Nat} {out : BitVec 64}
    {n : Nat} (h : OutOk σ m S out n) (hst : NoWrap (rspOf m - BitVec.ofNat 64 S) (S + 8)) :
    HeapOk σ m S (out, n) [] := by
  obtain ⟨hm, hnw, hno, hgot, hap⟩ := h
  unfold HeapOk
  refine ⟨fun _ hb ↦ absurd hb List.not_mem_nil, hm, ⟨fun r hr ↦ ?_, ?_⟩, hno, hgot⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hst
    · exact hnw
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    exact hap.symm

/-- **A 16-byte word's halves**: its low and high 8 bytes. -/
theorem wordAt16 {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 16 v) :
    (word d a).toNat = v % 2 ^ 64 ∧ (word d (a + 8#64)).toNat = v / 2 ^ 64 := by
  have hm := h.1
  have ha : WordAt d a 8 (wordOf d a 8) := ⟨fun i hi ↦ hm i (by omega), rfl⟩
  have hb : WordAt d (a + 8#64) 8 (wordOf d (a + 8#64) 8) := ⟨fun i hi ↦ by
    rw [BitVec.add_assoc, show (8#64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    exact hm (8 + i) (by omega), rfl⟩
  have la := wordAt_lt ha
  have lb := wordAt_lt hb
  have e := CellsKit.wordOf_add d a 8 8
  rw [word_of_wordAt ha, word_of_wordAt hb, toNat_ofNat_lt (lt_of_lt_of_le la (by decide)),
    toNat_ofNat_lt (lt_of_lt_of_le lb (by decide)), ← h.2, e,
    show BitVec.ofNat 64 8 = 8#64 from rfl]
  simp only [Nat.reducePow] at la lb ⊢
  omega

/-- `bounded_dlog`'s ghosts beside its results are the leaf's. -/
theorem gC_dl [Kraken.Labels] {σ : List (Nat × Sym)} {E : Env} {d : MachineData} {i j : Nat}
    (h27 : i ≠ 27) (h28 : i ≠ 28) (h29 : i ≠ 29) (hσ : σ.lookup i = none) :
    gC σ [] (resD j) E d i = E.vars i := by
  have e27 : (27 == i) = false := beq_false_of_ne fun h ↦ h27 h.symm
  have e28 : (28 == i) = false := beq_false_of_ne fun h ↦ h28 h.symm
  have e29 : (29 == i) = false := beq_false_of_ne fun h ↦ h29 h.symm
  simp only [gC, List.find?_nil, resD, List.find?_cons, e27, e28, e29, sv, hσ, Option.getD_none]
  rfl

variable [Host] {X : PCtx} {fr : List (Nat × Nat)} {k : Nat} {os : List Nat}

/-- **The call of `bounded_dlog` from a cut of a piece**: from `A` (the frame, the segment, then
`restA`, mapped at the entry; none born), the machine stepped to `s'` (`PF`), the call leaf `S`
writing only the return slot: RDI `out` (region 0's offset `j`, 32 bytes the piece writes), RSI
the word `x`, EDX `nbits`. At `B` (over the frame and the segment, `Shape`) after the call with
`PDL` and the leaf's own facts `R` of its ghosts, or a stop entry in the call. `bounded_dlog`'s
stack is the handler's callees'. -/
theorem dlog_leaf {E : RunCfg} (hR : E.Ok) (hF : E.Full) (hI : HIn E X.d) (hD : BoundedDlogE E X.d.rt X.d.S)
    (H : LPre X fr os) {A B : Cut2} {restA : List (Nat × Nat)} (hArs : A.rs = rs ++ restA)
    (hAb : A.born = []) (hArsp : A.S.reg .rsp = some (.ptr 0 8)) (SB : Shape B [] os)
    (hBa : B.aliases = [])
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A P g st) {s' : SegMem GPow} {Q : SegHdrs → Prop}
    (hP : PF X fr s' Q g st.data) (hso : s'.seg.own = X.d.s.seg.own) (hsr : SegMem.SameRanges X.d.s s')
    (hmapA : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      2 ≤ r → ∀ i < n, (X.d.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    {j : Nat} (hj : 8 ≤ j) (hjn : j + 32 ≤ frameRegBytes) (hjfr : ∃ n, (j - 8, n) ∈ fr ∧ 32 ≤ n)
    {S : SState} {σ : List (Nat × Sym)} (hσ : ∀ i, KeptG i → σ.lookup i = none)
    (hok : callOk2 σ [] (resD j) A B 2 S limCall (climD j) [] = true)
    (hlim : writesWithin S limCall = true)
    (hcov : (A.dirty ++ limCall ++ climD j).all (covered σ (exOf [] (resD j)) A B) = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hrdi : S.reg .rdi = some (.ptr 0 j))
    {ex ey : Sym} (hrsi : S.reg .rsi = some ex) (hrdx : S.reg .rdx = some ey) {x : K}
    {nbits : Nat} (hx : (⟨UInt64.ofBitVec (ex.eval (A.envAt k g st.data))⟩ : K) = x)
    (hn : ((ey.eval (A.envAt k g st.data)).setWidth 32).toNat = nbits)
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call boundedDlogLabel B.i))
    {R : (Nat → BitVec 64) → Prop} (hRg : ∀ d2, R (gC σ [] (resD j) (A.envAt k g st.data) d2)) :
    Eventually E.tr (fun st2 ↦ At2 k X.d.m0 8 (Out X.d) NoH B
      (fun g' m ↦ PDL X fr s' x nbits g' m ∧ R g')
      (gC σ [] (resD j) (A.envAt k g st.data) st2.data) st2 ∨ E.Stp st2) st1 := by
  obtain ⟨hg, hdf, hst⟩ := hP
  have HF := H.toHFrame
  have hT1 := HF.on.rt.1.1
  rw [HF.rsp] at hT1
  set V := A.envAt k g st.data with hV
  have hreg := regions_eq (k := k) (B := A) (rest := restA) hArs hg (d := st.data)
  have hb0 : V.base 0 = X.d.R - 8#64 := Env.base_eq (by rw [hreg]; rfl)
  have hr0 : rspOf st.data = X.d.R := cut_rsp hArs hArsp hA hg
  have hr1 : rspOf st1.data = X.d.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show V.base 0 + BitVec.ofInt 64 0 = _
    rw [hb0]
    exact BitVec.add_zero _
  set out := X.d.R + BitVec.ofNat 64 (j - 8) with hout
  have hrdi1 : reg st1.data .rdi = out := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show V.base 0 + BitVec.ofInt 64 (j : Int) = _
    rw [hb0, show BitVec.ofInt 64 (j : Int) = BitVec.ofNat 64 j from BitVec.ofInt_natCast _ _,
      sub8_add _ j hj]
  have hx1 : (⟨UInt64.ofBitVec (reg st1.data .rsi)⟩ : K) = x := by
    rw [← hx]
    show (⟨UInt64.ofBitVec (st1.data.regs.get64 .rsi)⟩ : K) = _
    rw [hm.regs .rsi _ hrsi]
  have hn1 : ((reg st1.data .rdx).setWidth 32).toNat = nbits := by
    show ((st1.data.regs.get64 .rdx).setWidth 32).toNat = nbits
    rw [hm.regs .rdx _ hrdx]
    exact hn
  have hk01 : Kept X.d.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hfO := frame_sub HF (j := j) (n := 32) hj hjn (by decide)
  have e8 : (X.d.R - 8#64).toNat = X.d.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have e2 : (X.d.R - 8#64 - BitVec.ofNat 64 X.d.S).toNat = X.d.R.toNat - 8 - X.d.S := by
    rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [e8]; omega), e8]
  have hW' : ∀ p, InRange out 32 p → WP X fr p := fun p hp ↦ by
    obtain ⟨n, hn', hle⟩ := hjfr
    refine .inr (.inr ⟨(j - 8, n), hn', ?_⟩)
    show (p - out).toNat < n
    have : (p - out).toNat < 32 := hp
    omega
  have hgOk : ∀ i, KeptG i → i ≠ 27 ∧ i ≠ 28 ∧ i ≠ 29 := by
    rintro i (h | h)
    · simp only [keptGh, List.mem_cons, List.not_mem_nil, or_false] at h
      omega
    · omega
  have hg' : ∀ d2 : MachineData, Gh X (gC σ [] (resD j) V d2) := fun d2 ↦
    hg.of_eq (fun i hi ↦ gC_dl (hgOk i hi).1 (hgOk i hi).2.1 (hgOk i hi).2.2 (hσ i hi)) H.ex
  -- The result's words: the tag at `out`, the logarithm's lanes at `out + 16` and `out + 24`.
  have w27 : ∀ d2 : MachineData, gC σ [] (resD j) V d2 27 = word d2.dmem out := by
    intro d2
    show word d2.dmem (V.base 0 + BitVec.ofNat 64 j) = _
    rw [hb0, sub8_add _ j hj]
  have w28 : ∀ d2 : MachineData, gC σ [] (resD j) V d2 28 = word d2.dmem (out + 16#64) := by
    intro d2
    show word d2.dmem (V.base 0 + BitVec.ofNat 64 (j + 16)) = _
    rw [hb0, sub8_add _ (j + 16) (by omega), hout, BitVec.add_assoc,
      show (16#64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
    congr 3
    omega
  have w29 : ∀ d2 : MachineData,
      gC σ [] (resD j) V d2 29 = word d2.dmem (out + 16#64 + 8#64) := by
    intro d2
    show word d2.dmem (V.base 0 + BitVec.ofNat 64 (j + 24)) = _
    rw [hb0, sub8_add _ (j + 24) (by omega), hout, BitVec.add_assoc, BitVec.add_assoc,
      show (16#64) = BitVec.ofNat 64 16 from rfl, show (8#64) = BitVec.ofNat 64 8 from rfl,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 3
    omega
  refine (seg_callWS hF hI (B := B) (rest := []) HF H.frIn hArs hAb SB.rs H.osOk SB.bounds hA hg hdf
    hmapA hst hr0 hso hm hpc rfl hok hlim hcov hrsp (fun a ha ↦ ?_)
    (W' := InRange out 32) hW' (fun a ha ↦ ?_)
    (fun _ q hq ↦ by rw [hBa] at hq; cases hq)
    (Pc := fun σ2 h2 tb2 m ↦ ((SegCallPre X.d.rt X.d.S σ2 X.d.sa h2 s' X.d.pg X.d.pgt X.d.ga
        X.d.n X.d.gh tb2 m ∧ HeapOk σ2 m X.d.S (reg m .rdi, 32) [] ∧
        OffTable tb2 [(reg m .rdi, 32)] ∧
        (∀ r ∈ segRegions X.d.sa X.d.ga X.d.pgt X.d.n X.d.pg h2 X.d.gh s'.mem.g,
          Apart (reg m .rdi) 32 r.1 r.2) ∧ ∀ c ∈ emptyCtrls h2, Apart (reg m .rdi) 32 c 16) ∧
        SegIn E X.d.S X.d.sa h2 s' X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh m ∧ Owns E (InRange (reg m .rdi) 32)) ∧
      reg m .rdi = out ∧ (⟨UInt64.ofBitVec (reg m .rsi)⟩ : K) = x ∧
      ((reg m .rdx).setWidth 32).toNat = nbits)
    (Qc := fun σ2 h2 tb2 m m' ↦
      SegCallPost X.d.rt X.d.S σ2 X.d.sa h2 s' X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2 s'
        (InRange out 32) (fun h' m' ↦ h' = h2 ∧ DlogOut m'.dmem out
          (ProverAsm.Model.Hints.boundedDlog x nbits)) m m')
    (P' := fun g' m ↦ PDL X fr s' x nbits g' m ∧ R g') ?_ ?_ ?_)
  · -- The segment's bytes: the call's range `(1, 0, 272)`.
    have hnwS : NoWrap X.d.sa segBytes := HF.on.held.disj.1 _ List.mem_cons_self
    obtain ⟨h1, h2⟩ := (ProverX64V3Clmul.Runtime.inRange_iff hnwS).1 ha
    obtain ⟨q, hq, rest⟩ := FrameAddress.inLim_of (E := V) (a := a) (r := 1) (lo := 0)
      (hi := 272) (b := X.d.sa) (sz := 272) (by rw [hreg]; rfl) (by omega)
      (by unfold segBytes at h2; omega)
    exact ⟨q, by rw [List.mem_singleton.1 hq]; simp [climD], rest⟩
  · -- The result's bytes: the call's range `(0, j, j + 32)`.
    rw [ProverX64V3Clmul.Runtime.inRange_iff hfO.1, hfO.2.1] at ha
    obtain ⟨q, hq, rest⟩ := FrameAddress.inLim_of (E := V) (a := a) (r := 0) (lo := j)
      (hi := j + 32) (b := X.d.R - 8#64) (sz := 2808) (by rw [hreg]; rfl)
      (by rw [e8]; omega) (by rw [e8]; omega)
    exact ⟨q, by rw [List.mem_singleton.1 hq]; simp [climD], rest⟩
  · -- `bounded_dlog`'s contract, its arguments the leaf's.
    intro σ2 h2 tb2 m ⟨hpre, hrdim, hxm, hnm⟩
    refine (hD σ2 X.d.sa h2 s' X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2 m
      (by beta_reduce; exact hpre)).monoR fun st hst ↦ hst.imp_left fun ⟨h1, h2', h3⟩ ↦
        ⟨h1, h2', ?_⟩
    dsimp only at h3 ⊢
    rw [hrdim, hxm, hnm] at h3
    exact h3
  · -- The precondition: `out` in the frame, apart from the machine and `TABLE`.
    intro σ2 h2 tb2 _ hs2 hpre _
    rw [hrdi1, hx1, hn1]
    obtain ⟨hO, hseg, htab, hemp⟩ := frame_segOut (j := j) HF hs2 hk01 hr1 hj hjn (by decide)
    refine ⟨⟨⟨hpre, heapOk_of hO ?_, htab, hseg, hemp⟩, hI.segIn hr1 hso hsr.reads hs2.g hs2.empty,
      fun d q hq ↦ hR.stk d q (hI.frame q (hfO.2.2 q hq))⟩, rfl, rfl, rfl⟩
    rw [hr1]
    unfold NoWrap
    rw [e2]
    omega
  · -- After the call: the machine unchanged, the result's words.
    intro σ2 h2 tb2 d2 _ hq
    refine ⟨s', _, hq, fun σ3 h3 tb3 hs3 hret hdf2 ↦ ⟨hg' d2, SB.fresh, ?_, hRg d2⟩⟩
    obtain ⟨-, htag, hval⟩ := hret
    refine ⟨⟨hg' d2, hdf2, σ3, h3, tb3, hs3, trivial⟩, ?_, fun n hn' ↦ ?_⟩
    · rw [w27, word_of_wordAt htag, toNat_ofNat_lt (by split <;> decide)]
    · obtain ⟨hlo, hhi⟩ := wordAt16 (hval n hn')
      exact ⟨(w28 d2).symm ▸ hlo, (w29 d2).symm ▸ hhi⟩

end

end ProverX64V3Clmul.Execute.SegWalk.ObsKit
