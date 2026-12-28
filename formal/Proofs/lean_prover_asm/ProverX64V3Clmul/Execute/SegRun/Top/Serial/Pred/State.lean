module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Kit
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Val
public import ProverX64V3Clmul.Execute.WalkMem.E2.Put
public import ProverX64V3Clmul.Execute.GrowContract

/-!
# `segments::run`'s serial part (x86-64): `predict`'s loop's facts

`LoopD c X o a g d`: the loop's facts of `PredAt704` in the ghosts and the memory; `LoopD.move`: across a step that
leaves the safe bytes and the loop's ghosts alone. `cell2`: iteration 2's cell in memory.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState Cell)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments
open ProverX64V3Clmul.Hints (GPowHdr inRange_off0)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame MemHdrs memBytes)
open ProverX64V3Clmul.Execute.SegRun (CellAt cellAddr cellBytes pageCells)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre)
open ProverX64V3Clmul.Execute.Grow (pageBytes)

@[expose] public section

/-- **The loop's facts** at offset `o` with the arguments `a`, in the ghosts `g` and memory `d`. -/
structure LoopD [Kraken.Labels] (c : Ctx) (X : PredX) (o : Nat) (a : List Arg) (g : Nat → BitVec 64) (d : DataMem) :
    Prop where
  ghosts : PredG c X g
  data : PredD c X g d
  oLt : o < X.f1.length
  g156 : g 156 = BitVec.ofNat 64 o
  g157 : g 157 = g 90 + BitVec.ofNat 64 (32 * o + 28)
  args : predTo X (X.at1 c) (X.at2 c) o = some a
  aLen : g 152 = BitVec.ofNat 64 a.length
  aCap : a.length ≤ (g 150).toNat
  aEl : ArgsEl d (g 151) a
  g153 : WordAt d (c.ma + 736#64) 8 (g 153).toNat
  g154 : WordAt d (c.ma + 8#64) 8 (g 154).toNat
  g155 : WordAt d (c.ma + 16#64) 8 (g 155).toNat

/-- The ghosts that `predict`'s end needs. -/
def endGh : List Nat := [47, 51, 57, 58, 61, 62, 64, 65, 90, 101, 102, 105, 106, 108, 109, 132, 140, 141, 146]

/-- The ghosts of the loop's facts. -/
def loopGh : List Nat := endGh ++ [150, 151, 152, 153, 154, 155]

/-- The own blocks in a template of the loop. -/
abbrev PLoop [Host] (c : Ctx) (X : PredX) (A : Cut2) (σ : RtState) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  PHeld c X.it X.u (c.es0 ++ X.es') X.bl (predOwn X g) X.tb σ A g st

end

public section

variable [Host] {c : Ctx} {X : PredX} {o : Nat} {a : List Arg} {g g' : Nat → BitVec 64} {σ σ' : RtState}
  {st : MachineState} {A : Cut2} {d d' : DataMem} {w : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
  {bl own bs : List Region} {tb : Option GPowHdr}

/-! ## Words across a step -/

/-- A word of a live block off the step's blocks. -/
theorem PCore.word (h : PCore c w es bl own tb σ d) (hs : Same c σ σ' bs d d') {b : BitVec 64} {N : Nat}
    (hb : (b, N) ∈ bl ++ own) (hn : ∀ y ∈ bs, Apart b N y.1 y.2 ∧ y ∈ bl ++ own) {x n v : Nat} (hx : x + n ≤ N)
    (hw : WordAt d (b + BitVec.ofNat 64 x) n v) : WordAt d' (b + BitVec.ofNat 64 x) n v :=
  hw.of_agree fun i hi ↦ by
    have hin : InRange b N (b + BitVec.ofNat 64 x + BitVec.ofNat 64 i) :=
      ProverX64V3Clmul.Hints.inRange_off (by omega)
    refine (hs _ (h.sofar.live_safe (h.sofar.live_of_lv hb) hin) fun ⟨y, hy, hq⟩ ↦ ?_).2
    exact ProverAsm.Commit.X64.not_inRange_of_apart' (hn y hy).1
      (h.sofar.apart.2.2 _ (h.sofar.live_of_lv hb)).2.1 (h.sofar.apart.2.2 _ (h.sofar.live_of_lv (hn y hy).2)).2.1 hin hq

/-- A cell of a live block. -/
theorem PCore.cell (h : PCore c w es bl own tb σ d) (hs : Same c σ σ' bs d d') {b : BitVec 64} {N : Nat}
    (hb : (b, N) ∈ bl ++ own) (hn : ∀ y ∈ bs, Apart b N y.1 y.2 ∧ y ∈ bl ++ own) {x : Nat} (hx : x + 32 ≤ N)
    {k : Cell} (hw : CellAt d (b + BitVec.ofNat 64 x) k) : CellAt d' (b + BitVec.ofNat 64 x) k := by
  have e : ∀ m : Nat, b + BitVec.ofNat 64 x + BitVec.ofNat 64 m = b + BitVec.ofNat 64 (x + m) := fun m ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨h.word hs hb hn (by omega) hw.c0, ?_, ?_, ?_, ?_⟩
  · have := hw.c1; rw [e 8] at this ⊢; exact h.word hs hb hn (by omega) this
  · have := hw.c2; rw [e 16] at this ⊢; exact h.word hs hb hn (by omega) this
  · have := hw.count; rw [e 24] at this ⊢; exact h.word hs hb hn (by omega) this
  · have := hw.state; rw [e 28] at this ⊢; exact h.word hs hb hn (by omega) this

/-- A word of the `Mem`. -/
theorem PCore.maWord (hL : Layout c) (h : PCore c w es bl own tb σ d) (hs : Same c σ σ' bs d d')
    (hn : ∀ y ∈ bs, y ∈ bl ++ own) {x v : Nat} (hx : x + 8 ≤ 768)
    (hw : WordAt d (c.ma + BitVec.ofNat 64 x) 8 v) : WordAt d' (c.ma + BitVec.ofNat 64 x) 8 v :=
  hw.of_agree fun i hi ↦ by
    have hin : InRange c.ma 768 (c.ma + BitVec.ofNat 64 x + BitVec.ofNat 64 i) :=
      ProverX64V3Clmul.Hints.inRange_off (by omega)
    have hm : (c.ma, memBytes) ∈ objRegions c := List.mem_cons_of_mem _ List.mem_cons_self
    refine (hs _ (h.sofar.obj_safe hL hm hin) fun ⟨y, hy, hq⟩ ↦ ?_).2
    have hl := h.sofar.live_of_lv (hn y hy)
    exact ProverAsm.Commit.X64.not_inRange_of_apart' (h.sofar.objsLive _ hm y hl) (hL.objs_noWrap _ hm)
      (h.sofar.apart.2.2 _ hl).2.1 hin hq

omit [Host] in
/-- A `Vec` with an element has its block. -/
theorem vec_mem {v : VecHdr} {n i k : Nat} (hi : i < k) (hk : k ≤ v.cap.toNat) :
    v.block n = [(v.ptr, n * v.cap.toNat)] :=
  block_one (fun h ↦ by rw [h] at hk; simp at hk; omega) n

/-! ## The loop's facts across a step -/

theorem at2_len (c : Ctx) (X : PredX) : (X.at2 c).cursors.length = X.u.2.1.streams.size := by
  simp [PredX.at2, Driver.startOf, execDriver, execInterp, ProverAsm.Model.Execute.interpCursors]

theorem at1_len (c : Ctx) (X : PredX) : (X.at1 c).cursors.length = X.t.2.1.streams.size := by
  simp [PredX.at1, Driver.startOf, execDriver, execInterp, ProverAsm.Model.Execute.interpCursors]

theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Serial.PredG.congr (h : PredG c X g) (hg : ∀ j ∈ endGh, g' j = g j) : PredG c X g' where
  pc := by rw [hg 47 (by decide)]; exact h.pc
  stream := by rw [hg 51 (by decide)]; exact h.stream
  n := by rw [hg 57 (by decide)]; exact h.n
  nf0 := by rw [hg 58 (by decide)]; exact h.nf0
  fp1 := by rw [hg 61 (by decide)]; exact h.fp1
  nf1 := by rw [hg 62 (by decide)]; exact h.nf1
  len1 := by rw [hg 64 (by decide)]; exact h.len1
  flag := by rw [hg 101 (by decide)]; exact h.flag
  f1Len := by rw [hg 102 (by decide)]; exact h.f1Len
  fp2 := by rw [hg 105 (by decide)]; exact h.fp2
  nf2 := by rw [hg 106 (by decide)]; exact h.nf2
  len2 := by rw [hg 108 (by decide)]; exact h.len2
  lenD := by rw [hg 132 (by decide)]; exact h.lenD
  capD := by rw [hg 141 (by decide)]; exact h.capD
  stride := by rw [hg 146 (by decide)]; exact h.stride

omit [Host] in
/-- The own blocks are the ghosts'. -/
theorem predOwn_congr (hg : ∀ j ∈ loopGh, g' j = g j) : predOwn X g' = predOwn X g := by
  unfold predOwn
  rw [hg 108 (by decide), hg 109 (by decide), hg 141 (by decide), hg 140 (by decide), hg 150 (by decide),
    hg 151 (by decide), hg 64 (by decide), hg 65 (by decide), hg 90 (by decide)]

/-- **The cursors, their steps and `frame1`'s cells** across a step off their blocks. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Serial.PredD.move (hG : PredG c X g) (h : PredD c X g d) (hc : PCore c w es bl own tb σ d)
    (hs : Same c σ σ' bs d d') (hC : ∀ b ∈ (⟨g 108, g 109⟩ : VecHdr).block 8 ++ (⟨g 141, g 140⟩ : VecHdr).block 8 ++
      [(g 90, 32 * X.f1.length)], b ∈ bl ++ own ∧ ∀ y ∈ bs, Apart b.1 b.2 y.1 y.2 ∧ y ∈ bl ++ own)
    (hg : ∀ j ∈ [90, 109, 140], g' j = g j) : PredD c X g' d' := by
  have hl2 := at2_len c X
  have hlt : X.u.2.1.streams.size < 2 ^ 64 := by
    by_contra hge
    have := hG.capD
    have := (g 141).isLt
    omega
  have h108 : (g 108).toNat = X.u.2.1.streams.size := by
    rw [hG.len2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [hg 109 (by decide)]
    have hb := vec_mem (v := ⟨g 108, g 109⟩) (n := 8) hi (by show _ ≤ (g 108).toNat; omega)
    obtain ⟨h1, h2⟩ := hC (g 109, 8 * (g 108).toNat) (by rw [hb]; simp)
    exact hc.word hs h1 h2 (by omega) (h.curs i hi)
  · rw [hg 140 (by decide)]
    have hi' : i < X.u.2.1.streams.size := by
      have : i < (List.zipWith (· - ·) (X.at2 c).cursors (X.at1 c).cursors).length := hi
      rw [List.length_zipWith] at this
      omega
    have hb := vec_mem (v := ⟨g 141, g 140⟩) (n := 8) hi' hG.capD
    obtain ⟨h1, h2⟩ := hC (g 140, 8 * (g 141).toNat) (by rw [hb]; simp)
    have := hG.capD
    exact hc.word hs h1 h2 (by omega) (h.steps i hi)
  · rw [hg 90 (by decide)]
    obtain ⟨h1, h2⟩ := hC (g 90, 32 * X.f1.length) (by simp)
    exact hc.cell hs h1 h2 (by omega) (h.cells i hi)

/-- The arguments' elements across a step off their block. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Serial.ArgsEl.move (h : ArgsEl d (g 151) a) (hcap : a.length ≤ (g 150).toNat) (hc : PCore c w es bl own tb σ d)
    (hs : Same c σ σ' bs d d') (hC : ∀ b ∈ (⟨g 150, g 151⟩ : VecHdr).block 48,
      b ∈ bl ++ own ∧ ∀ y ∈ bs, Apart b.1 b.2 y.1 y.2 ∧ y ∈ bl ++ own) : ArgsEl d' (g 151) a := by
  have key : ∀ i < a.length, (g 151, 48 * (g 150).toNat) ∈ bl ++ own ∧
      ∀ y ∈ bs, Apart (g 151) (48 * (g 150).toNat) y.1 y.2 ∧ y ∈ bl ++ own := fun i hi ↦
    hC (g 151, 48 * (g 150).toNat) (by rw [vec_mem (v := ⟨g 150, g 151⟩) (n := 48) hi hcap]; simp)
  exact ⟨fun i hi ↦ hc.cell hs (key i hi).1 (key i hi).2 (by omega) (h.cell i hi),
    fun i hi ↦ hc.word hs (key i hi).1 (key i hi).2 (by omega) (h.off i hi),
    fun i hi ↦ hc.word hs (key i hi).1 (key i hi).2 (by omega) (h.ratio i hi)⟩

/-- **The loop's facts across a leaf** that keeps its ghosts, at the offset `o'` with the same arguments. -/
theorem LoopD.move (hL : Layout c) (h : LoopD c X o a g d)
    (hc : PCore c X.u es bl (predOwn X g) tb σ d) (hs : Same c σ σ' [] d d') (hg : ∀ j ∈ loopGh, g' j = g j)
    {o' : Nat} (ho : o' < X.f1.length) (h156 : g' 156 = BitVec.ofNat 64 o')
    (h157 : g' 157 = g 90 + BitVec.ofNat 64 (32 * o' + 28)) (ha : predTo X (X.at1 c) (X.at2 c) o' = some a) :
    LoopD c X o' a g' d' := by
  have hn : ∀ {b : BitVec 64 × Nat}, ∀ y ∈ ([] : List Region), Apart b.1 b.2 y.1 y.2 ∧ y ∈ bl ++ predOwn X g :=
    fun y hy ↦ absurd hy List.not_mem_nil
  have hnil : ∀ y ∈ ([] : List Region), y ∈ bl ++ predOwn X g := fun y hy ↦ absurd hy List.not_mem_nil
  exact
    { ghosts := h.ghosts.congr fun j hj ↦ hg j (List.mem_append_left _ hj)
      data := h.data.move h.ghosts hc hs (fun b hb ↦ ⟨by
          unfold predOwn
          simp only [List.mem_append] at hb ⊢
          tauto, hn⟩) fun j hj ↦ hg j (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl <;> decide)
      oLt := ho
      g156 := h156
      g157 := by rw [hg 90 (by decide)]; exact h157
      args := ha
      aLen := by rw [hg 152 (by decide)]; exact h.aLen
      aCap := by rw [hg 150 (by decide)]; exact h.aCap
      aEl := by
        rw [hg 151 (by decide)]
        exact h.aEl.move h.aCap hc hs fun b hb ↦ ⟨by
          unfold predOwn
          simp only [List.mem_append] at hb ⊢
          tauto, hn⟩
      g153 := by rw [hg 153 (by decide)]; exact hc.maWord hL hs hnil (x := 736) (by decide) h.g153
      g154 := by rw [hg 154 (by decide)]; exact hc.maWord hL hs hnil (x := 8) (by decide) h.g154
      g155 := by rw [hg 155 (by decide)]; exact hc.maWord hL hs hnil (x := 16) (by decide) h.g155 }

/-! ## Iteration 2's cell -/

/-- **The `Mem` in the loop**: its headers, whose blocks are the objects'. -/
theorem PCore.mem (h : PCore c w es bl own tb σ d) : ∃ hm : MemHdrs, (∀ b ∈ hm.blocks w.1, b ∈ bl) ∧
    WalkMem.MemFullAt d c.ma hm w.1 := by
  obtain ⟨hm, hs, ent, hc, pcs, rh, hk, hM, -, -, -, -, -, -, hbl, -⟩ := h.going.objs
  exact ⟨hm, fun b hb ↦ by rw [hbl]; simp [hb], hM⟩

/-- **A cell below `used`**: its page's slot of the page table and its own 32 bytes, both parts of the objects'
blocks. -/
theorem cell2 {hm : MemHdrs} (hb : ∀ b ∈ hm.blocks w.1, b ∈ bl) (hM : WalkMem.MemFullAt d c.ma hm w.1)
    {k : Nat} (hk : k < w.1.used) : k / pageCells < w.1.pages ∧
      (hm.pt.ptr, 8 * hm.pt.cap.toNat) ∈ bl ∧ 8 * (k / pageCells) + 8 ≤ 8 * hm.pt.cap.toNat ∧
      WordAt d (hm.pt.ptr + BitVec.ofNat 64 (8 * (k / pageCells))) 8 (hm.pg (k / pageCells)).toNat ∧
      (hm.pg (k / pageCells), pageBytes) ∈ bl ∧
      cellBytes * (k % pageCells) + 32 ≤ pageBytes ∧
      CellAt d (cellAddr hm.pg k) (w.1.cells k) := by
  have hP := hM.mem.pages
  have hac : k < pageCells * w.1.pages := Nat.lt_of_lt_of_le hk hM.mem.usedLe
  have hq : k / pageCells < w.1.pages := by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]
    exact hac
  have hle : w.1.pages ≤ hm.pt.cap.toNat := hP.le
  refine ⟨hq, hb _ ?_, by omega, hP.ptr _ hq, hb _ ?_, ?_, hP.cell k hac⟩
  · unfold MemHdrs.blocks
    simp only [List.append_assoc]
    refine List.mem_append_left _ ?_
    rw [vec_mem hq hle]
    exact List.mem_singleton_self _
  · exact (hm.blocks_perm w.1).mem_iff.mpr (List.mem_append_left _ (WalkMem.page_mem hac))
  · have h' : k % 65536 < 65536 := Nat.mod_lt k (by decide)
    show 32 * (k % 65536) + 32 ≤ 2097152
    omega

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred
