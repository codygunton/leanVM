module

public import ProverAsm.Whir.Rec.Zero.TermsMem
public import ProverAsm.Whir.Rec.Zero.ProjectJob
public import ProverAsm.Whir.Rec.Zero.EntryKit
public import ProverAsm.Whir.Rec.Zero.EntryTasks
import ProverAsm.Whir.Rec.Kit.Objects
import ProverAsm.Whir.Open.Calls.Extend
import ProverAsm.Whir.Open.Free
import ProverAsm.Whir.Rec.Rounds.State
import ProverAsm.Runtime.X64.Hrk.Kit
import ProverAsm.Heavy

/-!
# The memory of the projection's job in the recursive prover (x86-64)

- `projLay`: where a claim finds its data: the closures and the sizes in the frame, the buffers of the stack and of the terms in the blocks that the call keeps.
- `ProjMem`: what the code leaves in the frame for it. `proj_objs`, `proj_regs`: each object is there, in the frame, in a kept block or in read-only data.
- `proj_shape`: the sizes are those that the job's code needs. `proj_in`: **the job's premise `JobIn`**.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit
open ProverAsm.Runtime.X64.DispSite
open ProverAsm.Whir.Open (FrLow)
open ProverAsm.Bus.X64 (wordAt_of_usizeAt)
open ProverX64V3Clmul.Whir.Project
open LeanVM.Parameters

set_option linter.unusedSectionVars false

@[expose] public section

/-- **Where a claim of the projection finds its data**: `buf` the output, `T` the number of threads. -/
def projLay (a : RecArgs) (m0 : MachineData) (T : Nat) (buf : BitVec 64) : Lay :=
  let d := m0.dmem
  let t := off a.basis 24
  { e := fr m0 1504, clo := fr m0 1680, bp := fr m0 400, f := fr m0 1168, nrp := fr m0 288, perp := fr m0 752, nbp := fr m0 136, lbp := fr m0 336, lowp := fr m0 256, ntp := fr m0 376, tp := fr m0 3136
    sp := a.stackBuf, gp := ptrAt d t, rgp := ptrAt d (off t 24), pp := ptrAt d (off t 48), rp := ptrAt d (off t 72), repp := ptrAt d (off t 96)
    cps := fun i ↦ ptrAt d (off (off (ptrAt d (off t 48)) (120 * i)) 24)
    wps := fun i ↦ ptrAt d (off (off (ptrAt d (off t 48)) (120 * i)) 72)
    acs := fun i ↦ ptrAt d (off (off (ptrAt d (off t 48)) (120 * i)) 96)
    ehp := ptrAt d (off (ptrAt d (off t 72)) 56), nibp := ptrAt d (off (ptrAt d (off t 72)) 24)
    buf := buf, T := a.B.terms, stack := a.stack.toArray, per := perA T a, nR := partsA T a, n := a.nLanes * partsA T a }

/-- Where the job's data lie: in the frame, off the words that the dispatch and the code's own loop write; in a block that the call keeps; in read-only data. -/
def ProjPlace [Kraken.Labels] (a : RecArgs) (m0 : MachineData) (q : BitVec 64) : Prop :=
  (∃ o, q = fr m0 o ∧ 132 ≤ o ∧ o + 48 < recFrame ∧ (o < 2176 ∨ 2200 ≤ o)) ∨ InRegions (stayBlocks a m0.dmem) q ∨ InRegions readOnly q

/-- **What the code leaves for the job**, at a state `s`. -/
structure ProjMem [Kraken.Labels] (a : RecArgs) (m0 : MachineData) (T : Nat) (buf : BitVec 64) (s : MachineData) : Prop where
  nums : ∀ w ∈ [(288, partsA T a), (752, perA T a), (136, a.B.terms.nBlocks), (336, 2 ^ a.laneVars), (256, a.B.terms.lowVars), (376, a.nTerms)], FrWord m0 w.1 w.2 s
  closure : FrWords m0 1168 [frA m0 288, frA m0 752, frA m0 136, a.stackBuf.toNat, a.stack.length, frA m0 336, frA m0 256, frA m0 3136, frA m0 376] s
  chain : FrWord m0 400 buf.toNat s ∧ FrWords m0 1680 [frA m0 400, frA m0 1168] s ∧ FrWord m0 1504 (frA m0 1680) s
  terms : Commit.Moves m0.dmem s.dmem (off a.basis 24) (fr m0 3136) 136
  same : OwnSame (stayBlocks a m0.dmem) m0.dmem s.dmem
  ro : ∀ q, InRegions readOnly q → s.dmem.get? q = m0.dmem.get? q

end

public section

/-- The constants of the job are tables of the call, with their alignment. -/
theorem consts_sub : ∀ c ∈ consts, (c.1, c.2.1) ∈ recTables ++ calleeTables ∧ c.2.2 ∣ tableAlign c.1 := by decide +kernel

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E} {m0 s : MachineData} {buf : BitVec 64}

/-- An object of words in the frame. -/
theorem fr_obj (hS : recFrame + 8 ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) {o : Nat} {vs : List Nat}
    (h : ∀ i < vs.length, FrWord m0 (o + 8 * i) (vs.getD i 0) s) (ho : o + 8 * vs.length + 48 < recFrame) (hx : 132 ≤ o ∧ (o + 8 * vs.length ≤ 2176 ∨ 2200 ≤ o)) :
    (NoWrap (fr m0 o) (8 * vs.length) ∧ Wds s.dmem (fr m0 o) vs) ∧ ∀ q, InRange (fr m0 o) (8 * vs.length) q → ProjPlace a m0 q := by
  have H := home_of hE hI htb
  have hw := (args_of hE hI).wrap
  have h1 := H.rsp
  have hfr : recFrame = 7816 := rfl
  have hn : ∀ i, i < recFrame → (fr m0 i).toNat = (rspOf m0).toNat - recFrame + i := fun i hi ↦ H.slot_nat hw (by omega) (by omega)
  refine ⟨⟨by unfold NoWrap; rw [hn o (by omega)]; omega, fun i hi ↦ ?_⟩, fun q hq ↦ .inl ?_⟩
  · have := h i hi
    unfold FrWord at this
    rwa [fr_off] at this
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.Hrk.inRange_off hq
    have hi : i < 8 * vs.length := hi
    exact ⟨o + i, (fr_off ..).symm, by omega, by omega, by omega⟩

/-- **The frame's part of the job's data** is none that the dispatch writes. -/
theorem place_low (hS : recFrame + 8 ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) {o : Nat} (h1 : 132 ≤ o) (h2 : o + 48 < recFrame) :
    FrLow m0 recFrame (fr m0 o) ∧ ¬ FrW site54 (rspOf m0 - BitVec.ofNat 64 recFrame) (fr m0 o) := by
  have H := home_of hE hI htb
  have hw := (args_of hE hI).wrap
  have h3 := H.rsp
  have hfr : recFrame = 7816 := rfl
  have hn : ∀ i, i < recFrame → (fr m0 i).toNat = (rspOf m0).toNat - recFrame + i := fun i hi ↦ H.slot_nat hw (by omega) (by omega)
  have hk := hn o (by omega)
  refine ⟨⟨by omega, by omega⟩, fun ⟨x, hx1, hx2⟩ ↦ ?_⟩
  obtain rfl : x = (128, 4) := List.mem_singleton.mp hx1
  have h3 : (rspOf m0 - BitVec.ofNat 64 recFrame + BitVec.ofNat 64 128).toNat = (rspOf m0).toNat - recFrame + 128 := hn 128 (by omega)
  rw [inRange_iff (by rw [h3]; omega), h3] at hx2
  omega

/-- An object of words in the kept blocks. -/
theorem heap_obj (hM : ProjMem a m0 T buf s) {p : BitVec 64} {vs : List Nat} (h : Inside (stayBlocks a m0.dmem) p (8 * vs.length)) (hw : Wds m0.dmem p vs) :
    (NoWrap p (8 * vs.length) ∧ Wds s.dmem p vs) ∧ ∀ q, InRange p (8 * vs.length) q → ProjPlace a m0 q :=
  ⟨⟨h.1, hw.same (h.same hM.same)⟩, fun q hq ↦ .inr (.inl (h.2 q hq))⟩

/-- Bytes in the kept blocks. -/
theorem heap_reg (hM : ProjMem a m0 T buf s) {p : BitVec 64} {bs : List UInt8} {n : Nat} (h : Inside (stayBlocks a m0.dmem) p n) (hn : bs.length = n) (hw : BytesAt m0.dmem p bs) :
    (NoWrap p bs.length ∧ BytesAt s.dmem p bs) ∧ ∀ q, InRange p bs.length q → ProjPlace a m0 q := by
  subst hn
  exact ⟨⟨h.1, fun i hi ↦ (h.same hM.same i hi).trans (hw i hi)⟩, fun q hq ↦ .inr (.inl (h.2 q hq))⟩

theorem stay_terms : ∀ b ∈ termsBlocks m0.dmem (off a.basis 24), b ∈ stayBlocks a m0.dmem := fun _ hb ↦ List.mem_append_right _ hb

theorem word_moved {d d' : DataMem} {p p' : BitVec 64} {v : Nat} (h : Commit.Moves d d' p p' 8) (hw : WordAt d p 8 v) : WordAt d' p' 8 v :=
  ⟨fun i hi ↦ by rw [h i hi]; exact hw.1 i hi, h.word.trans hw.2⟩

theorem one_word {m0 s : MachineData} {o v : Nat} (h : FrWord m0 o v s) : ∀ i < [v].length, FrWord m0 (o + 8 * i) ([v].getD i 0) s := fun i hi ↦ by
  obtain rfl : i = 0 := by simpa using hi
  exact h

/-- The words of a `Vec` after its capacity. -/
theorem two_words {α : Type} {d : DataMem} {x p : BitVec 64} {s al : Nat} {el : BitVec 64 → α → Prop} {xs : List α} (h : VecOfAt d x p s al el xs) : Wds d (off x 8) [p.toNat, xs.length] := by
  obtain ⟨-, h1, h2, -⟩ := vec_in h
  refine wds_cons h1 (wds_cons ?_ wds_nil)
  rwa [off_off]

/-- **The words of the only ring.** -/
theorem ring_objs (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hB : RecShape a) (hM : ProjMem a m0 T buf s) : let y := projLay a m0 T buf
    ((NoWrap (y.rp + BitVec.ofNat 64 32) (8 * 3) ∧ Wds s.dmem (y.rp + BitVec.ofNat 64 32) [y.nibp.toNat, 3072, 128]) ∧ ∀ q, InRange (y.rp + BitVec.ofNat 64 32) (8 * 3) q → ProjPlace a m0 q) ∧
    ((NoWrap (y.rp + BitVec.ofNat 64 64) (8 * 2) ∧ Wds s.dmem (y.rp + BitVec.ofNat 64 64) [y.ehp.toNat, y.T.nBlocks]) ∧ ∀ q, InRange (y.rp + BitVec.ofNat 64 64) (8 * 2) q → ProjPlace a m0 q) ∧
    ((NoWrap (y.rp + BitVec.ofNat 64 112) (8 * 1) ∧ Wds s.dmem (y.rp + BitVec.ofNat 64 112) [y.ring.first]) ∧ ∀ q, InRange (y.rp + BitVec.ofNat 64 112) (8 * 1) q → ProjPlace a m0 q) := by
  obtain ⟨⟨s1, s2, s3, s4, s5, ⟨r, s6, s7, s8, s9⟩, s10⟩, -⟩ := hB
  have hT : TermsAt m0.dmem (off a.basis 24) a.B.terms := hE.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2
  obtain ⟨rg1, rg2, rg3⟩ := ring_in hT s6
  have st := fun b hb ↦ stay_terms (a := a) (m0 := m0) b hb
  obtain ⟨⟨-, ⟨pn, v32, -⟩, u48⟩, ⟨pe, vE⟩, -, -, u112⟩ := id rg1
  rw [s7] at u48
  have hring : (projLay a m0 T buf).ring = r := by show a.B.terms.rings.getD 0 default = r; rw [s6]; rfl
  refine ⟨?_, ?_, ?_⟩
  · have hA := wordAt_of_usizeAt v32.2.1
    have hB := wordAt_of_usizeAt v32.2.2.1
    have hC := wordAt_of_usizeAt u48
    have e1 : 24 * (1024 / 8) = 3072 := by decide
    have e2 : 1024 / 8 = 128 := by decide
    rw [off_off] at hA
    rw [off_off, List.length_replicate, s7, e1] at hB
    rw [e2] at hC
    have h1 : Wds m0.dmem (off (ptrAt m0.dmem (off (off a.basis 24) 72)) 32) [pn.toNat, 3072, 128] := wds_cons hA (wds_cons (by rw [off_off]; exact hB) (wds_cons (by rw [off_off, off_off]; exact hC) wds_nil))
    have h2 := (rg2.part (o := 32) (k := 8 * 3) (by decide) (by decide)).mono st
    have h3 := heap_obj (vs := [pn.toNat, 3072, 128]) hM h2 h1
    have h4 : (projLay a m0 T buf).nibp = pn := (vec_in v32).1
    rw [h4]
    exact h3
  · have h1 := two_words vE
    rw [off_off, Array.length_toList] at h1
    refine heap_obj (vs := [_, _]) hM ((rg2.part (o := 64) (k := 16) (by decide) (by decide)).mono st) ?_
    have e : (projLay a m0 T buf).T.nBlocks = r.eHi.size := s8.symm
    have h4 : (projLay a m0 T buf).ehp = pe := (vec_in vE).1
    rw [h4, e]
    exact h1
  · refine heap_obj (vs := [_]) hM ((rg2.part (o := 112) (k := 8) (by decide) (by decide)).mono st) (wds_cons ?_ wds_nil)
    rw [hring]
    exact wordAt_of_usizeAt u112

/-- **The words of the patterns.** -/
theorem pat_objs (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hB : RecShape a) (hM : ProjMem a m0 T buf s) : ∀ o ∈ (List.range (projLay a m0 T buf).P).flatMap fun i ↦
    [((projLay a m0 T buf).pp + BitVec.ofNat 64 (120 * i + 32), [((projLay a m0 T buf).cps i).toNat, ((projLay a m0 T buf).pat i).claims.length]),
      ((projLay a m0 T buf).pp + BitVec.ofNat 64 (120 * i + 80), [((projLay a m0 T buf).wps i).toNat, 128]),
      ((projLay a m0 T buf).pp + BitVec.ofNat 64 (120 * i + 104), [((projLay a m0 T buf).acs i).toNat, (projLay a m0 T buf).T.nBlocks]), ((projLay a m0 T buf).cps i, ((projLay a m0 T buf).pat i).claims)],
    (NoWrap o.1 (8 * o.2.length) ∧ Wds s.dmem o.1 o.2) ∧ ∀ q, InRange o.1 (8 * o.2.length) q → ProjPlace a m0 q := by
  obtain ⟨⟨s1, s2, s3, s4, -⟩, -⟩ := hB
  have hT : TermsAt m0.dmem (off a.basis 24) a.B.terms := hE.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2
  have st := fun b hb ↦ stay_terms (a := a) (m0 := m0) b hb
  intro o ho
  obtain ⟨i, hi, ho⟩ := List.mem_flatMap.mp ho
  have hi : i < a.B.terms.patterns.length := List.mem_range.mp hi
  obtain ⟨⟨-, ⟨pc, vc⟩, -, ⟨pw, vw, -⟩, ⟨pa, va⟩⟩, q2, q3⟩ := patterns_in hT hi
  have hp : a.B.terms.patterns.getD i default ∈ a.B.terms.patterns := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  obtain ⟨z1, z2, -⟩ := s4 _ hp
  have hc := vec_in vc
  have hw := vec_in vw
  have ha := vec_in va
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl
  · have h1 := two_words vc
    rw [off_off, off_off, ← hc.1] at h1
    have h2 := (q2.part (o := 32) (k := 16) (by decide) (by decide)).mono st
    rw [off_off] at h2
    exact heap_obj (vs := [_, _]) hM h2 h1
  · have h1 := two_words vw
    rw [off_off, off_off, ← hw.1, List.length_replicate, z1] at h1
    have h2 := (q2.part (o := 80) (k := 16) (by decide) (by decide)).mono st
    rw [off_off] at h2
    exact heap_obj (vs := [_, 128]) hM h2 h1
  · have h1 := two_words va
    rw [off_off, off_off, ← ha.1, Array.length_toList, z2] at h1
    have h2 := (q2.part (o := 104) (k := 16) (by decide) (by decide)).mono st
    rw [off_off] at h2
    exact heap_obj (vs := [_, _]) hM h2 h1
  · have h1 := vec_here ⟨_, vc⟩
    exact heap_obj hM ((vec_in h1).2.2.2.mono fun b hb ↦ st b (q3 b (by simp only [patternBlocks, List.mem_append]; exact .inl (.inl (.inl (.inr hb)))))) (usizes_at h1.2.2.2.2.2.2)

/-- **The words that a claim reads.** -/
theorem proj_objs (hS : recFrame + 8 ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hB : RecShape a) (hM : ProjMem a m0 T buf s) :
    ∀ o ∈ (projLay a m0 T buf).objs, (NoWrap o.1 (8 * o.2.length) ∧ Wds s.dmem o.1 o.2) ∧ ∀ q, InRange o.1 (8 * o.2.length) q → ProjPlace a m0 q := by
  have hN := nums hE hB
  obtain ⟨⟨s1, s2, s3, s4, s5, ⟨r, s6, s7, s8, s9⟩, s10⟩, -⟩ := id hB
  have hT : TermsAt m0.dmem (off a.basis 24) a.B.terms := hE.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2
  have vg := vec_here hT.1
  have vr := vec_here hT.2.1
  have vp := vec_here hT.2.2.1
  have vn := vec_here hT.2.2.2.1
  have vb := vec_here hT.2.2.2.2.1
  have tw : ∀ {o : Nat} {vs : List Nat}, o + 8 * vs.length ≤ 136 → Wds m0.dmem (off (off a.basis 24) o) vs → ∀ i < vs.length, FrWord m0 (3136 + o + 8 * i) (vs.getD i 0) s := fun {o vs} ho h i hi ↦ by
    unfold FrWord
    rw [Nat.add_assoc, fr_off]
    have h1 := h i hi
    refine word_moved ?_ h1
    have := hM.terms.sub (o := o + 8 * i) (k := 8) (by omega)
    rwa [← off_off] at this
  have F : ∀ (o : Nat) (vs : List Nat), (∀ i < vs.length, FrWord m0 (o + 8 * i) (vs.getD i 0) s) → (o + 8 * vs.length + 48 < recFrame ∧ 132 ≤ o ∧ (o + 8 * vs.length ≤ 2176 ∨ 2200 ≤ o)) →
      (NoWrap (fr m0 o) (8 * vs.length) ∧ Wds s.dmem (fr m0 o) vs) ∧ ∀ q, InRange (fr m0 o) (8 * vs.length) q → ProjPlace a m0 q := fun o vs h h' ↦ fr_obj hS hE hI htb h h'.1 h'.2
  have n := hM.nums
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at n
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := n
  have k9 : recFrame = 7816 := rfl
  have G : ∀ (o : Nat) (vs : List Nat), Wds m0.dmem (off (off a.basis 24) o) vs → (o + 8 * vs.length ≤ 136) →
      (NoWrap (fr m0 3136 + BitVec.ofNat 64 o) (8 * vs.length) ∧ Wds s.dmem (fr m0 3136 + BitVec.ofNat 64 o) vs) ∧ ∀ q, InRange (fr m0 3136 + BitVec.ofNat 64 o) (8 * vs.length) q → ProjPlace a m0 q := fun o vs h ho ↦ by
    have := F (3136 + o) vs (tw ho h) (by omega)
    rwa [fr_off] at this
  have st := fun b hb ↦ stay_terms (a := a) (m0 := m0) b hb
  intro o ho
  rcases List.mem_append.mp ho with ho | ho
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact F 1504 [_] (one_word hM.chain.2.2) (by show 1504 + 8 * 1 + 48 < 7816 ∧ 132 ≤ 1504 ∧ (1504 + 8 * 1 ≤ 2176 ∨ 2200 ≤ 1504); decide)
    · exact F 1680 [_, _] hM.chain.2.1 (by show 1680 + 8 * 2 + 48 < 7816 ∧ 132 ≤ 1680 ∧ (1680 + 8 * 2 ≤ 2176 ∨ 2200 ≤ 1680); decide)
    · exact F 400 [_] (one_word hM.chain.1) (by show 400 + 8 * 1 + 48 < 7816 ∧ 132 ≤ 400 ∧ (400 + 8 * 1 ≤ 2176 ∨ 2200 ≤ 400); decide)
    · have := F 1168 _ hM.closure (by show 1168 + 8 * 9 + 48 < 7816 ∧ 132 ≤ 1168 ∧ (1168 + 8 * 9 ≤ 2176 ∨ 2200 ≤ 1168); decide)
      show (NoWrap _ (8 * 9) ∧ _) ∧ _
      rw [show (projLay a m0 T buf).stack.size = a.stack.length from List.size_toArray ..]
      exact this
    · exact F 288 [_] (one_word n1) (by show 288 + 8 * 1 + 48 < 7816 ∧ 132 ≤ 288 ∧ (288 + 8 * 1 ≤ 2176 ∨ 2200 ≤ 288); decide)
    · exact F 752 [_] (one_word n2) (by show 752 + 8 * 1 + 48 < 7816 ∧ 132 ≤ 752 ∧ (752 + 8 * 1 ≤ 2176 ∨ 2200 ≤ 752); decide)
    · exact F 136 [_] (one_word n3) (by show 136 + 8 * 1 + 48 < 7816 ∧ 132 ≤ 136 ∧ (136 + 8 * 1 ≤ 2176 ∨ 2200 ≤ 136); decide)
    · have h8 : a.laneVars = a.B.terms.laneVars := hN.laneVars.symm
      rw [h8] at n4
      exact F 336 [_] (one_word n4) (by show 336 + 8 * 1 + 48 < 7816 ∧ 132 ≤ 336 ∧ (336 + 8 * 1 ≤ 2176 ∨ 2200 ≤ 336); decide)
    · exact F 256 [_] (one_word n5) (by show 256 + 8 * 1 + 48 < 7816 ∧ 132 ≤ 256 ∧ (256 + 8 * 1 ≤ 2176 ∨ 2200 ≤ 256); decide)
    · exact F 376 [_] (one_word n6) (by show 376 + 8 * 1 + 48 < 7816 ∧ 132 ≤ 376 ∧ (376 + 8 * 1 ≤ 2176 ∨ 2200 ≤ 376); decide)
    · have := two_words vg
      rw [Array.length_toList] at this
      exact G 8 [_, _] this (by show 8 + 8 * 2 ≤ 136; decide)
    · have := two_words vr
      rw [off_off] at this
      exact G 32 [_, _] this (by show 32 + 8 * 2 ≤ 136; decide)
    · have := two_words vp
      rw [off_off] at this
      exact G 56 [_, _] this (by show 56 + 8 * 2 ≤ 136; decide)
    · have := two_words vn
      rw [off_off, s6] at this
      exact G 80 [_, _] this (by show 80 + 8 * 2 ≤ 136; decide)
    · have := two_words vb
      rw [off_off, Array.length_toList] at this
      exact G 104 [_, _] this (by show 104 + 8 * 2 ≤ 136; decide)
    · refine G 120 [_, _] (wds_cons (wordAt_of_usizeAt hT.2.2.2.2.2.1) (wds_cons ?_ wds_nil)) (by show 120 + 8 * 2 ≤ 136; decide)
      rw [off_off]
      exact wordAt_of_usizeAt hT.2.2.2.2.2.2
    · have hl : (a.B.terms.ranges.flatMap fun r ↦ [r.1, r.2]).length = 2 * a.B.terms.ranges.length := by simp [List.length_flatMap]; omega
      have h3 := (vec_in vr).2.2.2
      refine heap_obj (vs := a.B.terms.ranges.flatMap fun r ↦ [r.1, r.2]) hM ?_ (ranges_at vr.2.2.2.2.2.2)
      rw [hl, ← Nat.mul_assoc]
      exact h3.mono fun b hb ↦ st b (by simp only [termsBlocks, List.mem_append]; exact .inl (.inl (.inl (.inl (.inl (.inr hb))))))
    · exact (ring_objs hE hB hM).1
    · exact (ring_objs hE hB hM).2.1
    · exact (ring_objs hE hB hM).2.2
  · exact pat_objs hE hB hM o ho

/-- **The bytes that a claim reads besides**, and the constants. -/
theorem proj_regs (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hB : RecShape a) (hM : ProjMem a m0 T buf s) :
    ∀ b ∈ (projLay a m0 T buf).regs, (NoWrap b.1 b.2.length ∧ BytesAt s.dmem b.1 b.2) ∧ ∀ q, InRange b.1 b.2.length q → ProjPlace a m0 q := by
  obtain ⟨⟨s1, s2, s3, s4, s5, ⟨r, s6, s7, s8, s9⟩, s10⟩, -⟩ := hB
  have hT : TermsAt m0.dmem (off a.basis 24) a.B.terms := hE.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2
  have hK : VecKAt m0.dmem a.stackVec a.stackBuf a.stack := hE.pre.2.2.2.2.2.2.2.2.2.2.1
  have vg := vec_here hT.1
  have vb := vec_here hT.2.2.2.2.1
  obtain ⟨⟨⟨-, ⟨pn, v32, b32⟩, -⟩, ⟨pe, vE⟩, -⟩, rg2, rg3⟩ := ring_in hT s6
  have hring : (projLay a m0 T buf).ring = r := by show a.B.terms.rings.getD 0 default = r; rw [s6]; rfl
  have st := fun b hb ↦ stay_terms (a := a) (m0 := m0) b hb
  have bl : ∀ bs : List Bool, (Lay.bools bs).length = 1 * bs.length := fun bs ↦ by rw [Lay.bools, List.length_map, Nat.one_mul]
  have el : ∀ xs : List E, (xs.flatMap E.toBytes).length = 24 * xs.length := fun xs ↦ length_flatMap (fun x ↦ by simp [E.toBytes, K_length]) xs
  intro b hb
  rcases List.mem_append.mp hb with hb | hb
  · rcases List.mem_append.mp hb with hb | hb
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl
      · obtain ⟨⟨cap, c1, -, -, c2, -⟩, k1, k2⟩ := hK
        refine heap_reg hM (p := a.stackBuf) (bs := a.stack.flatMap K.toBytes) ⟨k1, fun q hq ↦ ?_⟩ (length_flatMap K_length _) k2
        have hq' : (q - a.stackBuf).toNat < 8 * a.stack.length := hq
        refine ⟨(a.stackBuf, 8 * wordOf m0.dmem a.stackVec 8), List.mem_append_left _ (List.mem_filter.mpr ⟨by simp, ?_⟩), ?_⟩
        · rw [(wordAt_of_usizeAt c1).2]; exact decide_eq_true (show 0 < 8 * cap by omega)
        · rw [(wordAt_of_usizeAt c1).2]; exact Nat.lt_of_lt_of_le hq' (by omega)
      · exact heap_reg hM ((vec_in vg).2.2.2.mono fun b hb ↦ st b (by simp only [termsBlocks, List.mem_append]; exact .inl (.inl (.inl (.inl (.inl (.inl hb))))))) (el _) (ProverAsm.Whir.Open.esBytes_of vg.2.2.2.2.2.2)
      · exact heap_reg hM ((vec_in vb).2.2.2.mono fun b hb ↦ st b (by simp only [termsBlocks, List.mem_append]; exact .inr hb)) (bl _) (bools_at vb.2.2.2.2.2.2)
      · have h1 := vec_here ⟨_, vE⟩
        rw [hring]
        exact heap_reg hM ((vec_in h1).2.2.2.mono fun b hb ↦ st b (rg3 b (by simp only [ringBlocks, List.mem_append]; exact .inl (.inr hb)))) (el _) (ProverAsm.Whir.Open.esBytes_of h1.2.2.2.2.2.2)
      · have h1 := vec_in v32
        rw [hring]
        have h4 : (projLay a m0 T buf).nibp = pn := h1.1
        rw [h4]
        refine heap_reg hM (h1.2.2.2.mono fun b hb ↦ st b (rg3 b (by simp only [ringBlocks, foldBlocks, List.mem_append]; exact .inl (.inl (.inr hb))))) ?_ b32
        rw [nibbles_length, List.length_replicate]
        omega
    · obtain ⟨i, hi, hb⟩ := List.mem_flatMap.mp hb
      have hi : i < a.B.terms.patterns.length := List.mem_range.mp hi
      obtain ⟨⟨-, -, -, ⟨pw, vw, bw⟩, ⟨pa, va⟩⟩, q2, q3⟩ := patterns_in hT hi
      have hw := vec_in vw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · have := heap_reg hM (hw.2.2.2.mono fun b hb ↦ st b (q3 b (by simp only [patternBlocks, List.mem_append]; exact .inl (.inr hb)))) (by rw [pairs8_length, List.length_replicate]) bw
        rw [← hw.1] at this
        exact this
      · have h1 := vec_here ⟨_, va⟩
        exact heap_reg hM ((vec_in h1).2.2.2.mono fun b hb ↦ st b (q3 b (by simp only [patternBlocks, List.mem_append]; exact .inr hb))) (bl _) (bools_at h1.2.2.2.2.2.2)
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
    obtain ⟨-, -, -, -, ⟨-, -, htab, -⟩, -⟩ := hE.pre
    have hc' := (consts_sub c hc).1
    obtain ⟨⟨hb, -⟩, -, h2, -⟩ := htab _ hc'
    have hin : ∀ q, InRange (addrOf c.1) c.2.1.length q → InRegions readOnly q := fun q hq ↦ ⟨(addrOf c.1, c.2.1.length), List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hc', rfl⟩)), hq⟩
    exact ⟨⟨h2, fun i hi ↦ (hM.ro _ (hin _ (inRange_lt' hi))).trans (hb i hi)⟩, fun q hq ↦ .inr (.inr (hin q hq))⟩

end

/-- The cut of a lane's blocks into tasks. -/
theorem per_ok (T nL : Nat) {nB : Nat} (h : 0 < nB) : 0 < perOf T nL nB ∧ perOf T nL nB ≤ nB := by
  unfold perOf
  have := Nat.div_le_self nB ((8 * T + max nL 1 - 1) / max nL 1).nextPowerOfTwo
  omega

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E} {m0 s : MachineData} {buf : BitVec 64}

/-- **The sizes of the job's data.** -/
theorem proj_shape (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hB : RecShape a) : ProverX64V3Clmul.Whir.Project.Shape (projLay a m0 T buf) a.nLanes := by
  have hN := nums hE hB
  obtain ⟨⟨s1, s2, s3, s4, s5, ⟨r, s6, s7, s8, s9⟩, s10⟩, -⟩ := hB
  have hnB : 0 < a.B.terms.nBlocks := Nat.two_pow_pos _
  have hp := per_ok T a.nLanes hnB
  have hring : (projLay a m0 T buf).ring = r := by show a.B.terms.rings.getD 0 default = r; rw [s6]; rfl
  have hl : a.B.terms.laneVars = a.μ - 6 := hN.laneVars
  have h1 := hN.mu
  exact
    { low := s1
      lane := by show 10 ≤ a.B.terms.laneVars ∧ a.B.terms.laneVars < 64; omega
      tasks := rfl
      stack := by show a.stack.toArray.size = _ * 2 ^ a.B.terms.laneVars; rw [List.size_toArray, hl]; exact hN.len
      per := hp
      cuts := cuts_of hnB hp.1 rfl
      pats := s3
      pat := fun i hi ↦ s4 _ (by show a.B.terms.patterns.getD i default ∈ _; have hi : i < a.B.terms.patterns.length := hi; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
      gamma := s5
      rings := hN.rings
      ring := by rw [hring]; exact ⟨s7, s8, s9⟩
      small := s10 }

end

section
variable [Host] {rt : Runtime} {S Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E} {m0 m1 s : MachineData} {buf : BitVec 64}
  {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {kt : Nat}

/-- The bytes of the job: what it reads, and its output. -/
@[expose] def projJ (a : RecArgs) (m0 : MachineData) (T : Nat) (buf q : BitVec 64) : Prop := (projLay a m0 T buf).Rd q ∨ InRange buf (24 * (a.nLanes * partsA T a)) q

/-- Each byte that the job reads is in its place. -/
theorem proj_read (hS : recFrame + 8 ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hB : RecShape a) (hM : ProjMem a m0 T buf s)
    {q : BitVec 64} (hq : (projLay a m0 T buf).Rd q) : ProjPlace a m0 q := by
  rcases hq with ⟨o, ho, hq⟩ | ⟨b, hb, hq⟩
  · exact (proj_objs hS hE hI htb hB hM o ho).2 q hq
  · exact (proj_regs hE hB hM b hb).2 q hq

/-- **The job's memory**, at a state `s`. -/
theorem proj_mem (hS : recFrame + 8 ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hB : RecShape a) (hM : ProjMem a m0 T buf s) :
    (projLay a m0 T buf).In s.dmem := by
  refine ⟨fun o ho ↦ (proj_objs hS hE hI htb hB hM o ho).1, fun b hb ↦ (proj_regs hE hB hM b hb).1, fun c hc ↦ ?_⟩
  obtain ⟨-, -, -, -, ⟨-, -, htab, -⟩, -⟩ := hE.pre
  obtain ⟨h1, h2⟩ := consts_sub c hc
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h2 (Nat.dvd_of_mod_eq_zero (htab _ h1).1.2))

/-- **The job's premise**, at a state `s` after the cut at `m1`. -/
theorem proj_in (hS : recFrame + 8 ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hB : RecShape a) (hM : ProjMem a m0 T buf s)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own m1) (hbuf : (buf, 24 * (a.nLanes * partsA T a)) ∈ own) (hst : ∀ b ∈ stayBlocks a m0.dmem, b ∈ own)
    (hne : (buf, 24 * (a.nLanes * partsA T a)) ∉ stayBlocks a m0.dmem) (ht : Placed ProverX64V3Clmul.Whir.BasisTermsClosure0.code kt) (hroom : frames + rt.budget ≤ Sd) :
    JobIn kt (projLay a m0 T buf) rt Sd (projectJob (projLay a m0 T buf)) (projJ a m0 T buf) s.dmem ∧
      ∀ q, projJ a m0 T buf q → (FrLow m0 recFrame q ∧ ¬ FrW site54 (rspOf m0 - BitVec.ofNat 64 recFrame) q) ∨ InRegions own q ∨ InRegions readOnly q := by
  have H := home_of hE hI htb
  have hfr : recFrame = 7816 := rfl
  have hl := ProverAsm.Whir.Open.own_live hk hbuf
  have hnw : NoWrap buf (24 * (a.nLanes * partsA T a)) := hl.2.1
  have hout : ∀ t < (projLay a m0 T buf).n, ∀ q, InRange ((projLay a m0 T buf).outA t) 24 q → InRange buf (24 * (a.nLanes * partsA T a)) q := fun t ht q hq ↦ by
    have ht : t < a.nLanes * partsA T a := ht
    exact range_part (o := 24 * t) (k := 24) (by omega) hq
  have hpl : ∀ q, ProjPlace a m0 q → ¬ InRange buf (24 * (a.nLanes * partsA T a)) q := fun q hq hq' ↦ by
    rcases hq with ⟨o, rfl, h1, h2, -⟩ | ⟨b, hb, hq⟩ | hq
    · refine hk.own_stk H hbuf hq' (H.stkR.mpr ?_)
      have h3 := (place_low hS hE hI htb h1 h2).1
      unfold FrLow at h3
      omega
    · exact hne (ProverAsm.Whir.Open.own_eq hk hbuf (hst b hb) hq' hq ▸ hb)
    · exact (ro_region (n := 0) H (ro_of hE hI) hk (by decide) (by omega) hq).2.2.2 ⟨_, hbuf, hq'⟩
  have hrd := fun q hq ↦ proj_read hS hE hI htb hB hM (q := q) hq
  refine ⟨⟨rfl, ht.label (j := 0) rfl, rfl, hroom, proj_mem hS hE hI htb hB hM, ⟨_, proj_shape hE hB⟩, hnw,
    fun q hq ↦ ⟨.inl hq, fun t ht h ↦ hpl q (hrd q hq) (hout t ht q h)⟩, fun t ht q hq ↦ ⟨.inr (hout t ht q hq), fun ⟨l, hl, _, hg⟩ ↦ ?_⟩⟩, fun q hq ↦ hq.elim (fun hq ↦ ?_) fun hq ↦ .inr (.inl ⟨_, hbuf, hq⟩)⟩
  · have h1 := hout t ht q hq
    have h2 : Apart (gotAddr l) 8 buf (24 * (a.nLanes * partsA T a)) := ProverAsm.Whir.Open.got_own_apart hk hl hbuf (Nat.le_refl _) (show 0 < 24 * (a.nLanes * partsA T a) by unfold InRange at h1; omega)
    have h3 : NoWrap (gotAddr l) 8 := ((ProverAsm.Whir.Open.got_at hk).1 l hl).2.1
    rw [inRange_iff h3] at hg
    rw [inRange_iff hnw] at h1
    unfold Apart at h2
    omega
  · rcases hrd q hq with ⟨o, rfl, h1, h2, -⟩ | ⟨b, hb, h⟩ | h
    · exact .inl (place_low hS hE hI htb h1 h2)
    · exact .inr (.inl ⟨b, hst b hb, h⟩)
    · exact .inr (.inr h)

end

#guard_axioms proj_in

end

end ProverAsm.Whir.Rec.Zero
