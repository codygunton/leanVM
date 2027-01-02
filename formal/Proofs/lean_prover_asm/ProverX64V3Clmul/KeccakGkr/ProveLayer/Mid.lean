module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Done
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Merge
public import ProverX64V3Clmul.KeccakGkr.Skip.AssemblyClaim
import ProverAsm.Heavy

/-!
# `skip_sums` after its dispatch, on the inline path (x86-64)

`mid_of_done`: at the dispatch's end (`2689`), the inline path's result as the merge reads it (`AtMid`):
the caller's bytes and the frame, the dispatcher's context again, every slot empty or full with its
blocks live and off the caller's bytes, and the slots' total that of the whole loop (`mixedTotals`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.DispKit hiding wBytes
open ProverAsm.Model.KeccakGkr ProverAsm.Model.KeccakGkr.Clmul
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Skip

@[expose] public section

/-- **At the dispatch's end**, from the head's memory `d0`, the slots at `p`: slot `j` is `pl j`, its sums
`tv j`. -/
structure AtMid [Host] (k : Nat) (c : DispCtx) (X : BitVec 64 → Prop) (M : SkipModel) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (d0 : MachineData) (p : BitVec 64) (σ' : RtState)
    (pl : ℕ → Option Place) (tv : ℕ → ℕ → ℕ → BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2689)
  hp : Hp c 16 X (mBlocks pl 0 c.X.T ++ [(p, 128 * c.X.T)]) [(0, 16)] st.data σ' st.data
  head : HeadInv skipK c σ' lines st.data
  same : ∀ q, X q → q ≠ c.X.it → ¬ PoolMem c.X.p c.X.wp c.X.T d0.dmem q →
    (∀ i < c.X.T, ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q) → st.data.dmem.get? q = d0.dmem.get? q
  frame : ∀ j < 74480, OffR [(0, 16), (48, 52), (80, 88)] j →
    st.data.dmem.get? (c.base + BitVec.ofNat 64 j) = d0.dmem.get? (c.base + BitVec.ofNat 64 j)
  hole : HoleKept d0 st.data
  r12 : reg st.data .r12 = reg d0 .r12
  rbp : reg st.data .rbp = reg d0 .rbp
  r13 : reg st.data .r13 = p
  nodup : (mBlocks pl 0 c.X.T ++ [(p, 128 * c.X.T)]).Nodup
  slots : ∀ j < c.X.T, MSlot st.data.dmem (p + BitVec.ofNat 64 (128 * j)) (pl j) (tv j)
  live : ∀ b ∈ σ.live, b ∈ σ'.live
  newB : ∀ b ∈ mBlocks pl 0 c.X.T, b ∉ σ.live
  arr : 2 ≤ c.X.T → ∀ q, InRange c.X.wp (workerBytes * c.X.T) q → st.data.dmem.get? q = d0.dmem.get? q
  threads : SameThreads σ σ'
  total : mTotal pl tv 0 c.X.T (fun _ _ ↦ 0#64) = mixedTotals M.W M.step M.blocks M.ws M.gs

end

public section

/-! ## One full slot -/

theorem mBlocks_one {pl0 : Option Place} {w : ℕ} : ∀ {f i : Nat},
    mBlocks (fun j ↦ if j = w then pl0 else none) i f = if i ≤ w ∧ w < i + f then (pl0.map Place.blocks).getD [] else [] := by
  intro f
  induction f with
  | zero => intro i; rw [ite_eq_right (by omega)]; rfl
  | succ f ih =>
    intro i
    show ((if i = w then pl0 else none).map Place.blocks).getD [] ++ mBlocks _ (i + 1) f = _
    rw [ih]
    by_cases h : i = w
    · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_left (by omega), List.append_nil]
    · rw [ite_eq_right h]
      show [] ++ _ = _
      rw [List.nil_append]
      by_cases h' : i + 1 ≤ w ∧ w < i + 1 + f
      · rw [ite_eq_left h', ite_eq_left (by omega)]
      · rw [ite_eq_right h', ite_eq_right (by omega)]

theorem mTotal_one {pl0 : Option Place} {tv0 : ℕ → ℕ → BitVec 64} {w : ℕ} : ∀ {f i : Nat} {v : ℕ → ℕ → BitVec 64},
    mTotal (fun j ↦ if j = w then pl0 else none) (fun _ ↦ tv0) i f v =
      if pl0.isSome ∧ i ≤ w ∧ w < i + f then xorT v tv0 else v := by
  intro f
  induction f with
  | zero => intro i v; rw [ite_eq_right (by omega)]; rfl
  | succ f ih =>
    intro i v
    show mTotal _ _ (i + 1) f (if (if i = w then pl0 else none).isSome then xorT v tv0 else v) = _
    rw [ih]
    by_cases h : i = w
    · rw [ite_eq_left h, ite_eq_right (by omega)]
      by_cases hs : pl0.isSome
      · rw [ite_eq_left hs, ite_eq_left ⟨hs, by omega, by omega⟩]
      · rw [ite_eq_right hs, ite_eq_right fun h' ↦ hs h'.1]
    · rw [ite_eq_right h, show (if (none : Option Place).isSome then xorT v tv0 else v) = v from rfl]
      by_cases h' : pl0.isSome ∧ i + 1 ≤ w ∧ w < i + 1 + f
      · rw [ite_eq_left h', ite_eq_left ⟨h'.1, by omega, by omega⟩]
      · rw [ite_eq_right h', ite_eq_right fun h2 ↦ h' ⟨h2.1, by omega, by omega⟩]

section
variable [Host] {k : Nat} {c : DispCtx} {X : BitVec 64 → Prop} {M : SkipModel} {WitInv : DataMem → Prop}
  {WitFp : BitVec 64 → Prop} {W R q G p : BitVec 64} {lg Si : Nat} {σ σ1 σ' : RtState}
  {lines lines' : Nat → BitVec 64 × Nat} {m0 : MachineData} {s1 st : MachineState}

/-- **The dispatch's end on the inline path as the merge reads it.** -/
theorem mid_of_done (H : SkipStart c X M WitInv WitFp W R q G lg σ lines m0)
    (S : AtStart k c X M WitInv WitFp W R q G σ lines m0 p σ1 s1)
    (D : AtDoneK skipK k c σ1 lines (InRange (skipE c p W R q G).slots (128 * M.T))
      (SkipVal c.rt (skipE c p W R q G) M Si M.tasks c.X.w0) s1.data σ' lines' st) :
    lines' = lines ∧ ∃ pl tv, AtMid k c X M σ1 lines s1.data p σ' pl tv st := by
  have hI := S.head.inv
  have hf := hI.fr
  have hT : M.T = c.X.T := S.site.threads
  have hslE : (skipE c p W R q G).slots = p := rfl
  have hpl1 : (p, 128 * c.X.T) ∈ σ1.live := by rw [S.live]; exact List.mem_cons_self
  obtain ⟨hpM, hpN, -, -⟩ := S.ls.live hpl1
  have hcell : ∀ i < c.X.T, ∀ x, InRange (scratchCell (c.X.tbs i) c.X.off) scratchCellBytes x → X x := H.cellX
  have hmX : ∀ x, X x → (s1.data.dmem.get? x).isSome ∧ ¬ σ1.own x := fun x hx ↦ (S.ls.keep x hx).2
  have hshX : ∀ x, c.X.Shared lines s1.data.dmem x → X x := fun x hx ↦
    H.shX x ((shared_iff H.shX (fun y hy ↦ (S.ls.keep y hy).1) x).mp hx)
  have hI2 : HeadInv skipK c σ' lines' st.data := headInv_done hI D
    (fun x hx ↦ S.site.slotsOff x hx)
    (fun i hi x hx ↦ ⟨fun h ↦ S.site.cells i hi x hx (.inl h), fun h ↦ S.site.cells i hi x hx (.inr (.inr (.inr (.inl ⟨h.1, h⟩))))⟩)
    (fun i hi x hx ↦ S.ls.off x (hcell i hi x hx))
    (fun i hi ↦ ⟨(hmX _ (H.vtX i hi)).2, fun h ↦ (S.off _ (by rw [hslE, hT] at h; exact h)).1 (H.vtX i hi)⟩) (by decide)
  obtain ⟨m, m', ⟨hle, hval⟩, hoffW, E⟩ := D.eff
  obtain rfl : lines = lines' := hle.symm
  refine ⟨rfl, ?_⟩
  -- the publication's bytes are plain at the head
  have hpubP : ∀ x, PubSet skipK c s1.data x → skipK.Stk c x ∨ X x := by
    rintro x (h | h | h | h)
    · exact .inr (hshX x (shared_it h))
    · exact .inl (hf.frame_stk h)
    · exact .inr (hshX x (.inl (.inl h)))
    · exact .inl (hf.out_stack h).1
  have hpubM : ∀ x, PubSet skipK c s1.data x → (s1.data.dmem.get? x).isSome ∧ ¬ σ1.own x := fun x hx ↦
    (hpubP x hx).elim (fun h ↦ ⟨hI.stkMapped x h, hI.stkOwn x h⟩) (hmX x)
  -- a slot's byte
  have hslB : ∀ x, InRange p (128 * c.X.T) x → ¬ PubSet skipK c s1.data x ∧ (m.dmem.get? x).isSome ∧ ¬ σ1.own x := fun x hx ↦ by
    refine ⟨fun h ↦ (hpubP x h).elim (S.off x hx).2.1 (S.off x hx).1, ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := Skip.eq_add_of_inRange hx
      exact E.k1 _ (hpM i hi)
    · exact (S.ls.live_byte hpl1 hx).2.1
  have hstepOwn := E.step.2.2.2.2.1
  have hXm : ∀ x, X x → (st.data.dmem.get? x).isSome ∧ ¬ σ'.own x := fun x hx ↦ by
    by_cases hl : ∃ i < c.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 x
    · have hs : c.X.Shared lines st.data.dmem x := .inl (.inr (.inr hl))
      exact ⟨hI2.mapped x hs, (hI2.own x hs).1⟩
    · obtain ⟨h1, h2⟩ := hmX x hx
      refine ⟨D.same.1 x ?_ h1, fun h ↦ ?_⟩
      · rintro (h | h | h)
        · exact h2 h
        · exact not_isNone_of_isSome h1 h
        · exact hl h
      · rcases hstepOwn x h with h | h | h
        · exact h2 h
        · exact not_isNone_of_isSome (E.k1 x h1) h
        · exact hl h
  have hstk2 : ∀ x, skipK.Stk c x → (st.data.dmem.get? x).isSome ∧ ¬ σ'.own x ∧ GotApart x 1 := fun x hx ↦
    ⟨hI2.stkMapped x hx, hI2.stkOwn x hx, fun l hl i hi hin ↦ by
      have he : gotAddr l + BitVec.ofNat 64 i = x := by unfold InRange at hin; bv_omega
      exact hI2.stkGot l hl i hi (he ▸ hx)⟩
  have hls : LSt c 16 X [(0, 16)] st.data σ' st.data :=
    ⟨hf, S.ls.off, D.rsp, D.df, rfl, hstk2, hI2.rt, fun x hx ↦ ⟨rfl, hXm x hx⟩, by simp, fun _ _ _ ↦ rfl, HoleKept.refl _⟩
  -- what differs on the two inline returns
  have key : ∃ (pl0 : Option Place) (tv0 : ℕ → ℕ → BitVec 64),
      (∀ j < c.X.T, MSlot st.data.dmem (p + BitVec.ofNat 64 (128 * j)) (if j = c.X.w0 then pl0 else none) tv0) ∧
      (∀ b ∈ σ1.live, b ∈ σ'.live) ∧ HoleKept m m' ∧
      (∀ b ∈ (pl0.map Place.blocks).getD [], b ∈ σ'.live ∧ ∀ x, InRange b.1 b.2 x → σ1.own x ∨ (m.dmem.get? x).isNone) ∧
      ((pl0.map Place.blocks).getD []).Nodup ∧
      (if pl0.isSome then tv0 else fun _ _ ↦ 0#64) = mixedTotals M.W M.step M.blocks M.ws M.gs := by
    have hem : ∀ j < c.X.T, WordAt s1.data.dmem (p + BitVec.ofNat 64 (128 * j) + BitVec.ofNat 64 8) 8 18446744073709551615 := fun j hj ↦ by
      have hNj : 128 * j + 128 ≤ 128 * c.X.T := by omega
      have h := S.site.empty j (hT ▸ hj)
      unfold SlotFull at h
      have h' : wordAt s1.data.dmem (p + BitVec.ofNat 64 (128 * j) + 8#64) = noneCap := not_not.mp h
      refine ⟨fun i hi ↦ ?_, ?_⟩
      · rw [add_add_ofNat, add_add_ofNat]; exact hpM _ (by omega)
      · have h2 := congrArg BitVec.toNat h'
        rw [show wordAt s1.data.dmem (p + BitVec.ofNat 64 (128 * j) + 8#64) =
          BitVec.ofNat 64 (wordOf s1.data.dmem (p + BitVec.ofNat 64 (128 * j) + 8#64) 8) from rfl, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (wordOf_lt8 _ _)] at h2
        exact h2
    have hsl : ∀ x, InRange p (128 * c.X.T) x → m.dmem.get? x = s1.data.dmem.get? x ∧ st.data.dmem.get? x = m'.dmem.get? x := fun x hx ↦
      ⟨E.s1 x (hslB x hx).1, E.s3 x (hslB x hx).1⟩
    rcases hval with ⟨h0, rfl, rfl⟩ | ⟨hn0, hsc, pl0, O⟩
    · refine ⟨none, fun _ _ ↦ 0#64, fun j hj ↦ ?_, fun _ h ↦ h, HoleKept.refl _, fun b hb ↦ (List.not_mem_nil hb).elim, .nil, ?_⟩
      · rw [ite_self]
        refine (hem j hj).of_agree fun i hi ↦ ?_
        have hx : InRange p (128 * c.X.T) (p + BitVec.ofNat 64 (128 * j) + BitVec.ofNat 64 8 + BitVec.ofNat 64 i) := by
          rw [add_add_ofNat, add_add_ofNat]; exact inRange_of_lt _ (by omega)
        rw [(hsl _ hx).2, (hsl _ hx).1]
      · unfold mixedTotals
        rw [show (M.W.rounds M.step).length * M.W.written = 0 from h0]; rfl
    · have hw0 : c.X.w0 < c.X.T := hI.pub.w0
      have hnfm : ¬ SlotFull m.dmem (skipE c p W R q G) c.X.w0 := fun h ↦ S.site.empty c.X.w0 (hT ▸ hw0) (by
        unfold SlotFull at h ⊢
        rwa [wordAt_eq_of_agree fun i hi ↦ (hsl _ (by
          show InRange p _ (p + BitVec.ofNat 64 (128 * c.X.w0) + BitVec.ofNat 64 8 + BitVec.ofNat 64 i)
          rw [add_add_ofNat, add_add_ofNat]; exact inRange_of_lt _ (by omega))).1] at h)
      have hN := (O.slot.resolve_left fun h ↦ hnfm h.1).2
      have hfr : ∀ b ∈ pl0.blocks, ∀ x, InRange b.1 b.2 x → σ1.own x ∨ (m.dmem.get? x).isNone := fun b hb x hx ↦ by
        obtain ⟨i, hi, rfl⟩ := Skip.eq_add_of_inRange hx
        exact hN.fresh b hb i hi
      have hnp : ∀ b ∈ pl0.blocks, ∀ x, InRange b.1 b.2 x → st.data.dmem.get? x = m'.dmem.get? x := fun b hb x hx ↦
        E.s3 x fun h ↦ by
          obtain ⟨h1, h2⟩ := hpubM x h
          exact (hfr b hb x hx).elim h2 (not_isNone_of_isSome (E.k1 x h1))
      refine ⟨some pl0, (claimModel M (slotAbs m.dmem (skipE c p W R q G) c.X.w0) ⟨0, M.tasks, c.X.w0⟩).2, fun j hj ↦ ?_,
        O.live, O.frame.2.2.2.2.2.2.2, fun b hb ↦ ⟨hN.live b hb, hfr b hb⟩, ?_, ?_⟩
      · have hin : ∀ {o i : Nat}, o + i < 128 → InRange p (128 * c.X.T) (p + BitVec.ofNat 64 (128 * j) + BitVec.ofNat 64 (o + i)) := fun h ↦ by
          rw [add_add_ofNat]; exact inRange_of_lt _ (by omega)
        by_cases hj0 : j = c.X.w0
        · subst hj0
          rw [ite_eq_left rfl]
          refine ⟨fun t ht ↦ (hN.slotW t ht).of_agree fun i hi ↦ ?_, fun t ht ↦ (hN.hdr t ht).of_agree fun i hi ↦ ?_,
            fun n hn t ht ↦ (O.tot n hn t ht).of_agree fun i hi ↦ ?_⟩
          · rw [show slotAddr (skipE c p W R q G) c.X.w0 = p + BitVec.ofNat 64 (128 * c.X.w0) from rfl, add_add_ofNat (o := 8 * t)]
            exact (hsl _ (hin (by omega))).2
          · refine hnp (pl0.box, boxBytes) (by simp [Place.blocks]) _ ?_
            show InRange pl0.box 30112 (pl0.box + BitVec.ofNat 64 30016 + BitVec.ofNat 64 (8 * t) + BitVec.ofNat 64 i)
            rw [add_add_ofNat, add_add_ofNat]; exact inRange_of_lt _ (by omega)
          · refine hnp (pl0.buf, totBytes) (by simp [Place.blocks]) _ ?_
            rw [add_add_ofNat]; exact inRange_of_lt _ (show 56 * n + 8 * t + i < 3640 by omega)
        · rw [ite_eq_right hj0]
          refine (hem j hj).of_agree fun i hi ↦ ?_
          rw [add_add_ofNat (o := 8)]
          have hx := hin (o := 8) (i := i) (by omega)
          rw [(hsl _ hx).2, ← (hsl _ hx).1]
          obtain ⟨-, h2, h3⟩ := hslB _ hx
          refine O.frame.2.2.2.1 _ ?_
          have hfb : ∀ b ∈ pl0.blocks, ¬ InRange b.1 b.2 (p + BitVec.ofNat 64 (128 * j) + BitVec.ofNat 64 (8 + i)) := fun b hb h ↦
            (hfr b hb _ h).elim h3 (not_isNone_of_isSome h2)
          rintro (h | (h | h | h | ⟨-, h | ⟨b, hb, h⟩⟩) | h | h)
          · exact h3 h
          · exact hsc _ h (by rw [hslE, hT]; exact hx)
          · exact hfb (pl0.box, boxBytes) (by simp [Place.blocks]) (by unfold InRange at h ⊢; exact Nat.lt_trans h (show (30016 : Nat) < 30112 by decide))
          · exact hfb (pl0.buf, totBytes) (by simp [Place.blocks]) h
          · have hN' : NoWrap p (128 * c.X.T) := hpN
            unfold NoWrap at hN'
            have h' : InRange (p + BitVec.ofNat 64 (128 * c.X.w0)) 32 (p + BitVec.ofNat 64 (128 * j) + BitVec.ofNat 64 (8 + i)) := h
            rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), add_add_ofNat,
              toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at h'
            omega
          · exact hfb b hb h
          · exact h
          · exact not_isNone_of_isSome h2 h
      · show pl0.blocks.Nodup
        refine List.Pairwise.imp_of_mem (R := fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) (fun {a b} ha hb hab he ↦ ?_) hN.apart
        subst he
        have hpos : 0 < a.2 := by
          simp only [Place.blocks, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl <;> exact Nat.succ_pos _
        unfold Apart at hab
        omega
      · show (claimModel M _ _).2 = _
        rw [slotAbs_empty hnfm]
        unfold claimModel mixedTotals
        rw [Nat.sub_zero, ← List.range_eq_range']
        rfl
  obtain ⟨pl0, tv0, k1, k2, k3, k4, k5, k6⟩ := key
  have hw0 : c.X.w0 < c.X.T := hI.pub.w0
  have hmb : mBlocks (fun j ↦ if j = c.X.w0 then pl0 else none) 0 c.X.T = (pl0.map Place.blocks).getD [] := by
    rw [mBlocks_one, ite_eq_left (by omega)]
  have hnewX : ∀ b ∈ (pl0.map Place.blocks).getD [], ∀ x, InRange b.1 b.2 x → ¬ X x := fun b hb x hx hX ↦ by
    obtain ⟨h1, h2⟩ := hmX x hX
    exact ((k4 b hb).2 x hx).elim h2 (not_isNone_of_isSome (E.k1 x h1))
  have hnewS : ∀ b ∈ (pl0.map Place.blocks).getD [], ∀ x, InRange b.1 b.2 x → ¬ skipK.Stk c x := fun b hb x hx hX ↦
    ((k4 b hb).2 x hx).elim (hI.stkOwn x hX) (not_isNone_of_isSome (E.k1 x (hI.stkMapped x hX)))
  have hnewP : (p, 128 * c.X.T) ∉ (pl0.map Place.blocks).getD [] := fun h ↦ by
    have hx : InRange p (128 * c.X.T) p := by unfold InRange; simp; omega
    exact ((k4 _ h).2 p hx).elim (hslB p hx).2.2 (not_isNone_of_isSome (hslB p hx).2.1)
  have hbl : ∀ b ∈ (pl0.map Place.blocks).getD [] ++ [(p, 128 * c.X.T)], b ∈ σ'.live ∧
      ∀ x, InRange b.1 b.2 x → ¬ X x ∧ ¬ skipK.Stk c x := fun b hb ↦ by
    rcases List.mem_append.mp hb with hb | hb
    · exact ⟨(k4 b hb).1, fun x hx ↦ ⟨hnewX b hb x hx, hnewS b hb x hx⟩⟩
    · rw [List.mem_singleton] at hb; subst hb
      exact ⟨k2 _ hpl1, fun x hx ↦ ⟨(S.off x hx).1, (S.off x hx).2.1⟩⟩
  refine ⟨fun j ↦ if j = c.X.w0 then pl0 else none, fun _ ↦ tv0,
    { pc := D.pc, hp := ⟨⟨hf, ?_, D.rsp, D.df, rfl, hstk2, hI2.rt, ?_, by simp, fun _ _ _ ↦ rfl, HoleKept.refl _⟩, ?_, ?_⟩
      head := hI2
      same := fun x hx h1 h2 h3 ↦ D.same.2 x ?_
      frame := fun j hj ho ↦ D.same.2 _ ?_
      hole := ?_, r12 := D.regs (.r12, .kept .r12) (by simp [skipK]), rbp := D.regs (.rbp, .kept .rbp) (by simp [skipK]), r13 := ?_, nodup := ?_, slots := k1, live := k2, newB := ?_, arr := E.arr
      threads := E.step.2.2.2.2.2.2, total := ?_ }⟩
  · rw [hmb]
    rintro x (hx | ⟨b, hb, hx⟩)
    · exact S.ls.off x hx
    · exact ((hbl b hb).2 x hx).2
  · rw [hmb]
    rintro x (hx | ⟨b, hb, hx⟩)
    · exact ⟨rfl, hXm x hx⟩
    · obtain ⟨h1, h2, -⟩ := hls.live_byte (hbl b hb).1 hx
      exact ⟨rfl, h1, h2⟩
  · rw [hmb]; exact fun b hb ↦ (hbl b hb).1
  · rw [hmb]; exact fun b hb x hx ↦ ((hbl b hb).2 x hx).1
  · obtain ⟨h4, h5⟩ := hmX x hx
    rintro (h | h | h | h | h)
    · rcases dispW_cases hf h with h | ⟨h, -⟩ | h
      · exact h1 h
      · exact S.ls.off x hx h
      · exact h2 h
    · exact (S.off x (by rw [hslE, hT] at h; exact h)).1 hx
    · exact h5 h
    · exact not_isNone_of_isSome h4 h
    · obtain ⟨i, hi, h⟩ := h
      exact h3 i hi h
  · have hs := hf.frame_stack (o := j) (show j < 74480 from hj)
    have hba : ∀ {o n : Nat}, o + n ≤ 74480 → InRange (c.base + BitVec.ofNat 64 o) n (c.base + BitVec.ofNat 64 j) → o ≤ j ∧ j < o + n :=
      fun {o n} h1 h2 ↦ by
        obtain ⟨i, hi, he⟩ := Skip.eq_add_of_inRange h2
        rw [add_add_ofNat] at he
        have := congrArg BitVec.toNat he
        rw [hf.base_add (o := j) hj, hf.base_add (o := o + i) (show _ < 74480 by omega)] at this
        omega
    have ho' := fun ab hab ↦ ho ab hab
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at ho'
    rintro (h | h | h | h | h)
    · rcases h with h | h | ⟨s, hs', h⟩ | h | h
      · exact S.ls.off _ (hshX _ (shared_it rfl)) (h ▸ hs)
      · have := hba (o := 0) (n := 16) (by decide) (by rw [BitVec.add_zero]; exact h)
        omega
      · simp only [skipK, List.mem_cons, List.not_mem_nil, or_false] at hs'
        rcases hs' with rfl | rfl
        · have := hba (o := 80) (n := 8) (by decide) h; omega
        · have := hba (o := 48) (n := 4) (by decide) h; omega
      · exact S.ls.off _ (hshX _ (.inl (.inl h))) hs
      · have h2 := (hf.out_stack h).2
        rw [hf.base_add (o := j) hj] at h2
        omega
    · exact (S.off _ (by rw [hslE, hT] at h; exact h)).2.1 hs
    · exact hI.stkOwn _ hs h
    · exact not_isNone_of_isSome (hI.stkMapped _ hs) h
    · exact hI.stackX _ hs (.inl (.inr (.inr h)))
  · intro x hx hn
    have hnp : ¬ PubSet skipK c s1.data x := fun h ↦ not_isNone_of_isSome (hpubM x h).1 hn
    rw [E.s3 x hnp]
    exact k3 x hx (by rw [E.s1 x hnp]; exact hn)
  · refine (D.regs (.r13, .word 208) (by simp [skipK])).trans ?_
    show BitVec.ofNat 64 (wordOf s1.data.dmem (c.base + BitVec.ofNat 64 208) 8) = p
    rw [S.ptr.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [hmb]
    exact List.nodup_append.mpr ⟨k5, List.nodup_singleton _, fun a ha b hb he ↦ by
      rw [List.mem_singleton] at hb; subst hb; exact hnewP (he ▸ ha)⟩
  · rw [hmb]
    intro b hb hl
    have hpos : 0 < b.2 := (S.ls.rt.2.1.2.2 b hl).2.2.2.2.1
    obtain ⟨h1, h2, -⟩ := S.ls.live_byte hl (inRange_of_lt b.1 hpos)
    exact ((k4 b hb).2 _ (inRange_of_lt b.1 hpos)).elim h2 (not_isNone_of_isSome (E.k1 _ h1))
  · rw [mTotal_one]
    by_cases hs : pl0.isSome
    · rw [ite_eq_left ⟨hs, by omega, by omega⟩]
      rw [ite_eq_left hs] at k6
      rw [← k6]
      funext n t
      exact BitVec.zero_xor
    · rw [ite_eq_right fun h ↦ hs h.1]
      rwa [ite_eq_right hs] at k6

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer
