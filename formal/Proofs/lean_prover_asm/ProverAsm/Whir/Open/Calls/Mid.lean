module

public import ProverAsm.Contract.Whir.OpenTerms
public import ProverAsm.Whir.Rec.Kit.Objects
public import ProverAsm.Whir.Open.Terms.Keep
import ProverAsm.Whir.Rec.Kit.Callee
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# The opening's cuts from one state to a later one

- `Same L bs`: what a piece of the code leaves: the frame outside the ranges `L`, the bytes of the blocks `bs`, and the `ProverState`. `Same.trans`, `Same.weaken`.
- `OpenMid.step`: an `OpenMid` after such a piece. The held blocks may be others; only the opening's own, `busy`, may be written, given up or new.
-/

namespace ProverAsm.Whir.Open

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit

@[expose] public section

/-- **What a piece of the code leaves**: the frame and its stack arguments outside `L`, the bytes of the blocks `bs`, the `ProverState` at `ps`. -/
structure Same (m0 : MachineData) (ps : BitVec 64) (L : List (Nat × Nat)) (bs : List (BitVec 64 × Nat)) (d d' : DataMem) : Prop where
  frame : FrSame m0 openFrame (openFrame + 24) L d d'
  held : OwnSame bs d d'
  state : ∀ q, InRange ps proverStateBytes q → d'.get? q = d.get? q

/-- The words of the frame that no piece from 2271 on may write: those of `openLate`, and those that the return reads. -/
def fixedWords : List Nat := [16, 72, 216, 256, 280, 336, 18064, 40, 136, 208, 104, 344, 352]

end

public section

section
variable {m0 : MachineData} {ps : BitVec 64} {L L' : List (Nat × Nat)} {bs bs' : List (BitVec 64 × Nat)} {d d' d'' : DataMem}

theorem Same.trans (h : Same m0 ps L bs d d') (h' : Same m0 ps L' bs' d' d'') (hs : ∀ b ∈ bs, b ∈ bs') : Same m0 ps (L ++ L') bs d d'' :=
  ⟨h.frame.trans h'.frame, h.held.trans (h'.held.sub hs), fun q hq ↦ (h'.state q hq).trans (h.state q hq)⟩

theorem Same.weaken (h : Same m0 ps L bs d d') (hs : ∀ b ∈ bs', b ∈ bs) (hl : (L.all fun r ↦ Nat.ble r.2 r.1 || L'.any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2) = true) : Same m0 ps L' bs' d d' :=
  ⟨h.frame.mono hl, h.held.sub hs, h.state⟩

theorem Same.refl : Same m0 ps [] bs d d := ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- A word of the frame stays. -/
theorem Same.word (h : Same m0 ps L bs d d') {o v : Nat} (hc : clear L o = true) (ho : o + 8 ≤ openFrame + 24) (hw : WordAt d (ofr m0 o) 8 v) : WordAt d' (ofr m0 o) 8 v := h.frame.word hc ho hw

/-- So do the words of a list. -/
theorem Same.words {m m' : MachineData} (h : Same m0 ps L bs m.dmem m'.dmem) {ws : List (Nat × Nat)} (hc : ws.all (fun w ↦ clear L w.1 && Nat.ble (w.1 + 8) (openFrame + 24)) = true)
    (hw : ∀ w ∈ ws, OfrWord m0 w.1 w.2 m) : ∀ w ∈ ws, OfrWord m0 w.1 w.2 m' := fun w hm ↦ by
  have := List.all_eq_true.mp hc w hm
  rw [Bool.and_eq_true, Nat.ble_eq] at this
  exact h.word this.1 this.2 (hw w hm)

end

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m m' : MachineData} {lines lines' : Nat → BitVec 64 × Nat}
  {own own' : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {busy busy' : List (BitVec 64 × Nat)} {more more' : List (Nat × Nat)} {L : List (Nat × Nat)}

omit [Kraken.Labels] in
/-- The powers are not none. -/
theorem openPowers_pos (a : OpenArgs) : 0 < (openPowers a).length := by simp [openPowers, LeanVM.Protocol.Verifier.powers, LeanVM.Protocol.Verifier.powersFrom]

omit [Kraken.Labels] in
theorem freed_mem : e ∈ openFreed e pt pw ct cw ∧ (ct ≠ 0 → pt ∈ openFreed e pt pw ct cw) ∧ (cw ≠ 0 → pw ∈ openFreed e pt pw ct cw) := by
  refine ⟨List.mem_cons_self, fun h ↦ ?_, fun h ↦ ?_⟩ <;> simp [openFreed, h]

/-- **The opening's blocks are none of the others that the cut names.** -/
theorem _root_.ProverAsm.Contract.Whir.OpenMid.apart (h : OpenMid rt S σ T pool wp tb cell sc a m0 σ' own m lines e pt pw ct cw busy more) : ∀ b, b ∈ a.owned ∨ b ∈ openFreed e pt pw ct cw → b ∈ own ∧ b ∉ busy := fun b hb ↦ by
  obtain ⟨sp, bufs, -, -, h3, h4⟩ := h.transcript
  rw [List.nodup_append] at h4
  obtain ⟨-, h5, h6⟩ := h4
  rcases hb with hb | hb
  · exact ⟨h.owned b hb, fun hx ↦ h6 b (List.mem_append_left _ hb) b (List.mem_append_right _ hx) rfl⟩
  · exact ⟨h.frees.held b hb, fun hx ↦ (List.nodup_append.mp h5).2.2 b hb b hx rfl⟩

/-- **The cut's facts after a piece of the code.** -/
theorem _root_.ProverAsm.Contract.Whir.OpenMid.step (h : OpenMid rt S σ T pool wp tb cell sc a m0 σ' own m lines e pt pw ct cw busy more)
    (hk : CallKept rt S σ T pool wp tb cell sc openFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ'' lines' own' m') (hs : Same m0 a.ps L (own.filter (· ∉ busy)) m.dmem m'.dmem)
    (hL : fixedWords.all (fun o ↦ clear L o) = true) (ho : ∀ b ∈ own, b ∉ busy → b ∈ own') (hb : ∀ b ∈ busy', b ∈ own') (hn : busy'.Nodup) (hf : ∀ b ∈ busy', b ∈ busy ∨ b ∉ own)
    (hm : ∀ w ∈ more', OfrWord m0 w.1 w.2 m') : OpenMid rt S σ T pool wp tb cell sc a m0 σ'' own' m' lines' e pt pw ct cw busy' more' := by
  have hap := h.apart
  obtain ⟨sp, bufs, t1, t2, t3, t4⟩ := h.transcript
  have hbufs : ∀ b ∈ bufs.blocks, b ∈ own ∧ b ∉ busy := fun b hb ↦
    ⟨t3 b hb, fun hx ↦ (List.nodup_append.mp t4).2.2 b (List.mem_append_right _ hb) b (List.mem_append_right _ hx) rfl⟩
  have sm : ∀ {b}, b ∈ own ∧ b ∉ busy → ∀ q, InRange b.1 b.2 q → m'.dmem.get? q = m.dmem.get? q := fun {b} hb ↦ hs.held b (List.mem_filter.mpr ⟨hb.1, decide_eq_true hb.2⟩)
  have wd : ∀ {o v : Nat}, o ∈ fixedWords → OfrWord m0 o v m → OfrWord m0 o v m' := fun {o v} ho hw ↦ hs.word (List.all_eq_true.mp hL o ho) (by
    have : ∀ o ∈ fixedWords, o + 8 ≤ openFrame + 24 := by decide
    exact this o ho) hw
  obtain ⟨f1, f2, f3⟩ := freed_mem (e := e) (pt := pt) (pw := pw) (ct := ct) (cw := cw)
  have fe := hap e (.inr f1)
  obtain ⟨r1, r2, r3, r4, r5⟩ := h.room
  have hcw : cw ≠ 0 := by have := openPowers_pos a; omega
  have ek : ∀ {o k : Nat}, o + k ≤ ringWeightBytes → Eqs m.dmem m'.dmem (off e.1 o) k := fun hk ↦ Eqs.sub (n := ringWeightBytes) (fun i hi ↦ sm fe _ (inRange_lt' (by omega))) hk
  have ek0 : ∀ {k : Nat}, k ≤ ringWeightBytes → Eqs m.dmem m'.dmem e.1 k := fun hk i hi ↦ sm fe _ (inRange_lt' (by omega))
  refine
    { kept := hk, words := fun w hw ↦ wd ?_ (h.words w hw), more := hm, owned := fun b hb ↦ ho b (hap b (.inl hb)).1 (hap b (.inl hb)).2, same := fun b hb q hq ↦ (sm (hap b (.inl hb)) q hq).trans (h.same b hb q hq)
      transcript := ⟨sp, bufs, t1, Eqs.proverState (own := bufs.blocks) (fun i hi ↦ hs.state _ (inRange_lt' hi)) (fun b hb q hq ↦ sm (hbufs b hb) q hq) (fun _ h ↦ h) t2,
        fun b hb ↦ ho b (hbufs b hb).1 (hbufs b hb).2, ?_⟩
      held := hb
      frees := ⟨wd (by decide) h.frees.claims, h.frees.cap.imp fun _ hx ↦ ⟨hx.1, wd (by decide) hx.2⟩, h.frees.size, wd (by decide) h.frees.count, ?_, ⟨?_, ?_⟩,
        ⟨wd (by decide) h.frees.powers.1, wd (by decide) h.frees.powers.2⟩, fun b hb ↦ ho b (hap b (.inr hb)).1 (hap b (.inr hb)).2, h.frees.distinct⟩
      room := h.room
      ring := ⟨?_, h.ring.2.1, (ek ?_).es h.ring.2.2⟩
      powers := Eqs.es (fun i hi ↦ sm (hap pw (.inr (f3 hcw))) _ (inRange_lt' (by rw [r5 hcw]; omega))) h.powers }
  · have : ∀ w ∈ openLate a, w.1 ∈ fixedWords := fun w hw ↦ by
      simp only [openLate, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [fixedWords]
    exact this w hw
  · rw [List.nodup_append] at t4 ⊢
    obtain ⟨n1, n2, n3⟩ := t4
    have hfr : ∀ b ∈ busy', ∀ b' ∈ own, b' ∉ busy → b' ≠ b := fun b hb b' hb' hx he ↦ by
      subst he
      exact (hf b' hb).elim hx fun h ↦ h hb'
    refine ⟨n1, List.nodup_append.mpr ⟨(List.nodup_append.mp n2).1, hn, fun b hb b' hb' ↦ hfr b' hb' b (hap b (.inr hb)).1 (hap b (.inr hb)).2⟩, fun b hb b' hb' ↦ ?_⟩
    rcases List.mem_append.mp hb' with hb' | hb'
    · exact n3 b hb b' (List.mem_append_left _ hb')
    · rcases List.mem_append.mp hb with hb | hb
      · exact hfr b' hb' b (hap b (.inl hb)).1 (hap b (.inl hb)).2
      · exact hfr b' hb' b (hbufs b hb).1 (hbufs b hb).2
  · obtain ⟨x, y, hxy, h1, h2⟩ := h.frees.one
    exact ⟨x, y, hxy, wd (by decide) h1, wd (by decide) h2⟩
  · exact (ek0 (k := 8) (by decide)).wordAt h.frees.point.1
  · exact (ek (o := 8) (k := 8) (by decide)).wordAt h.frees.point.2
  · obtain ⟨p, hp⟩ := h.ring.1
    refine ⟨p, hp.keep (ek0 (by decide)) fun i hi hx ↦ eAt_keep ?_ hx⟩
    have hlen : a.point.length ≤ ct := r2
    have hi' : i < a.point.length := hi
    have hct : ct ≠ 0 := by omega
    have hpp : p = pt.1 := BitVec.eq_of_toNat_eq (by
      rw [← hp.words.1]
      exact h.frees.point.2.2)
    subst hpp
    intro j hj
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact sm (hap pt (.inr (f2 hct))) _ (inRange_lt' (by rw [r4 hct]; omega))
  · rw [Array.length_toList, h.ring.2.1]

end

#guard_axioms OpenMid.step

end

end ProverAsm.Whir.Open
