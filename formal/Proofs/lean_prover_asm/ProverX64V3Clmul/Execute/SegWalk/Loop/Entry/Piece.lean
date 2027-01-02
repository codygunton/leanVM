module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Entry.Words
public import ProverX64V3Clmul.Execute.SegWalk.Loop.EnvIn
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s prologue (x86-64)

`entry_piece : EntryOk E K LK rt S k`: from `SegWalkPre`, the call's bytes the run's (`WalkIn`), the prologue (`wEntry`, directives 0 to
122) reaches the loop's head with the start's steps, in `LoopInv`: the objects (`Held`,
`Opened.held_leaf`), the segment's machine on its segment (`Opened.leaf_segOn`), the fixed locals
the prologue writes (`Slots`), the run since the entry (`Acc`: the frame and the run written,
nothing given), the model's part (`modelOk_entry`). It needs the heap's laws (`HeapLaws`) and the
shared reads' (`SharedLaws`) to open the abstract objects.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Plan WalkState)
open ProverAsm.Model.Segments (SegOut)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.Ends (writesWords)
open ProverX64V3Clmul.Execute.WalkMem (PlanAt)
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt)

public section

/-! ## The stop -/

theorem stopAt_at {d : DataMem} {a : BitVec 64} {stop : ProverAsm.Model.Segments.Stop}
    (h : StopAt d a stop) : ∃ p q k, stop = .at p q k :=
  match stop, h with
  | .at p q k, _ => ⟨p, q, k, rfl⟩

/-! ## Membership of the walk's words -/

theorem ew (i : Nat) (h : i < entryWords.length) : entryWords[i] ∈ entryWords := List.getElem_mem h

theorem rows_lo {w : Nat} (hw : w < 20) :
    ((0, 1160 + 8 * w, 8, .load 2 (48 + 8 * w) 8) : Nat × Nat × Nat × Sym) ∈ entryRows :=
  List.mem_append_left _ (List.mem_map.2 ⟨w, List.mem_range.2 hw, rfl⟩)

theorem rows_hi {j : Nat} (hj : j < 4) :
    ((0, 1432 + 8 * j, 8, .load 2 (208 + 8 * j) 8) : Nat × Nat × Nat × Sym) ∈ entryRows :=
  List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)

/-! ## The prologue's leaf -/

section
variable [Kraken.Labels] {K : WalkKit GPow} {LK : LoopKit} {rt : Runtime} {S : Nat} {σ : RtState}
  {plan : Plan} {x : WalkState GPow × SegOut} {stop : ProverAsm.Model.Segments.Stop}
  {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {bl : List Region} {m : MachineData}
  (E : Opened K LK S σ plan x pg pgt ga n bl m)
  (P : SegWalkPre K rt S σ plan x stop pg pgt ga n bl m) (hS : walkFrame + 8 ≤ S)
  {m' : MachineData} (hm : Match (E.env rt stop) wEntry.S0 m')

local notation "cE" => E.c rt stop

omit [Kraken.Labels] in
theorem add_zero' (a : BitVec 64) : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a

include hm in
/-- A frame slot the leaf wrote, by index. -/
theorem Opened.sl {o k : Nat} {v : Sym} (hq : ((0, o + 8, k, v) : Nat × Nat × Nat × Sym) ∈ entryWords)
    (hle : o + 8 + k ≤ frameRegBytes) {val : Nat}
    (hv : (v.eval (E.env rt stop)).toNat % 256 ^ k = val) : WordAt m'.dmem ((cE).slot o) k val :=
  E.leaf_slot hm entry_words.1 hq hle hv

/-- A pointer into region `j`, at its base. -/
theorem Opened.ev_ptr0 {j : Nat} {b : BitVec 64} {sz : Nat}
    (hj : (E.env rt stop).regions[j]? = some (b, sz)) :
    ((Sym.ptr j 0).eval (E.env rt stop)).toNat % 256 ^ 8 = b.toNat := by
  have := E.ev_ptr hj 0
  rw [add_zero'] at this
  exact this

/-- A load from the stop (region `6`), its value. -/
theorem Opened.ev_stop_eq {o k val : Nat} (h : WordAt m.dmem (reg m .r9 + BitVec.ofNat 64 o) k val) :
    (Sym.load 6 o k).eval (E.env rt stop) = BitVec.ofNat 64 val :=
  LoopEnv.load_of_wordAt (Env.base_eq (E.env_regions (rt := rt) (stop := stop)).2.2.2.2.2.2.1) h

/-- A load from the run (region `2`), its value. -/
theorem Opened.ev_run_eq {o k val : Nat} (h : WordAt m.dmem (reg m .rcx + BitVec.ofNat 64 o) k val) :
    (Sym.load 2 o k).eval (E.env rt stop) = BitVec.ofNat 64 val :=
  LoopEnv.load_of_wordAt (Env.base_eq (E.env_regions (rt := rt) (stop := stop)).2.2.1) h

omit [Kraken.Labels] in
/-- A word at an address as a word at it plus `0`. -/
theorem w0 {d : DataMem} {a : BitVec 64} {k v : Nat} (h : WordAt d a k v) :
    WordAt d (a + BitVec.ofNat 64 0) k v := by rw [add_zero']; exact h

omit [Kraken.Labels] in
theorem wsh {d : DataMem} {a : BitVec 64} {x y k v : Nat}
    (h : WordAt d (a + BitVec.ofNat 64 x + BitVec.ofNat 64 y) k v) :
    WordAt d (a + BitVec.ofNat 64 (x + y)) k v := by rw [← add_off]; exact h

omit [Kraken.Labels] in
theorem toNat_ofNat_lt {v k : Nat} (h : v < 256 ^ k) (hk : k ≤ 8) :
    (BitVec.ofNat 64 v).toNat % 256 ^ k = v := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := v) (b := 2 ^ 64) (by have := pow_le64 hk; omega),
    Nat.mod_eq_of_lt h]

include hm in
/-- **The fixed locals at the leaf.** -/
theorem Opened.leaf_slots : (∀ w ∈ slotWords (cE) E.s, WordAt m'.dmem ((cE).slot w.1) w.2.1 w.2.2) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := E.env_regions (rt := rt) (stop := stop)
  have R := E.run
  have PA := E.planAt
  have hsl : ∀ {o v : Nat} (i : Nat) (hi : i < entryWords.length),
      entryWords[i] = (0, o + 8, 8, entryWords[i].2.2.2) → o + 16 ≤ frameRegBytes →
      (entryWords[i].2.2.2.eval (E.env rt stop)).toNat % 256 ^ 8 = v →
      WordAt m'.dmem ((cE).slot o) 8 v := fun i hi he hle hv ↦
    E.sl hm (he ▸ ew i hi) (by omega) hv
  simp only [slotWords, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨hsl 0 (by decide) rfl (by decide) (E.ev_ptr0 h3),
    hsl 1 (by decide) rfl (by decide) (E.ev_ptr0 h1),
    hsl 2 (by decide) rfl (by decide) (E.ev_plan PA.program),
    E.sl hm (ew 3 (by decide)) (by decide) (by
      show (endS.eval (E.env rt stop)).toNat % 256 ^ 4 = _
      rw [E.ev_end]
      exact toNat_ofNat_lt (by have := PA.fits; norm_num; omega) (by decide)),
    hsl 4 (by decide) rfl (by decide) (E.ev_run (w0 R.streams.1) (le_refl _)),
    hsl 5 (by decide) rfl (by decide) (E.ev_run R.streams.2.1 (le_refl _)),
    hsl 6 (by decide) rfl (by decide) (E.ev_run R.streams.2.2.1 (le_refl _)),
    hsl 7 (by decide) rfl (by decide) (E.ev_run R.counts.1 (le_refl _)),
    hsl 8 (by decide) rfl (by decide) (E.ev_run (wsh (x := 24) (y := 8) R.counts.2.1) (le_refl _)),
    hsl 9 (by decide) rfl (by decide) (E.ev_run (wsh (x := 24) (y := 16) R.counts.2.2.1) (le_refl _)),
    hsl 10 (by decide) rfl (by decide) (E.ev_run E.parts.prof (le_refl _)),
    hsl 11 (by decide) rfl (by decide) (E.ev_plan PA.atPtr),
    hsl 12 (by decide) rfl (by decide) (E.ev_plan PA.atLen),
    hsl 13 (by decide) rfl (by decide) (E.ev_plan PA.listsPtr),
    hsl 14 (by decide) rfl (by decide) (E.ev_plan PA.listsLen),
    hsl 15 (by decide) rfl (by decide) (E.ev_plan PA.streamsPtr),
    hsl 16 (by decide) rfl (by decide) (E.ev_plan PA.streamsLen),
    hsl 17 (by decide) rfl (by decide) (eval_lit (by norm_num) (le_refl _)),
    hsl 18 (by decide) rfl (by decide) (E.ev_ptr0 h2),
    hsl 19 (by decide) rfl (by decide) (E.ev_ptr h2 48),
    hsl 20 (by decide) rfl (by decide) (E.ev_ptr h4 192),
    hsl 21 (by decide) rfl (by decide) (E.ev_ptr h4 48),
    hsl 22 (by decide) rfl (by decide) (E.ev_ptr h4 24),
    hsl 23 (by decide) rfl (by decide) (E.ev_ptr0 h4)⟩

include hm in
/-- A frame word the leaf wrote, by its index in `entryWords`. -/
theorem Opened.slw {o k val : Nat} (i : Nat) (hi : i < entryWords.length)
    (he : entryWords[i] = (0, o + 8, k, entryWords[i].2.2.2)) (hle : o + 8 + k ≤ frameRegBytes)
    (hv : (entryWords[i].2.2.2.eval (E.env rt stop)).toNat % 256 ^ k = val) :
    WordAt m'.dmem ((cE).slot o) k val :=
  E.sl hm (he ▸ ew i hi) hle hv

include hm in
/-- A run word the leaf wrote, a literal of `entryPlaces`. -/
theorem Opened.plw {o v : Nat} (hq : ((2, o, 8, .lit v) : Nat × Nat × Nat × Sym) ∈ entryPlaces)
    (ho : o + 8 ≤ runBytes) (hv : v < 2 ^ 64) : WordAt m'.dmem (reg m .rcx + BitVec.ofNat 64 o) 8 v :=
  E.leaf_run hm entry_words.2.2 hq ho (eval_lit (by simpa using hv) (le_refl _))

include P hm in
/-- **The stop's fields at the leaf.** -/
theorem Opened.leaf_stop : StopSlots (cE) E.s m'.dmem := by
  obtain ⟨p, q, k, hs⟩ := stopAt_at P.stop
  have hst : StopAt m.dmem (reg m .r9) (.at p q k) := hs ▸ P.stop
  obtain ⟨t0, t4, t8, t16⟩ := hst
  have hq := lt_of_wordAt4 t8
  refine ⟨?_, p, q, k,
    E.slw hm 28 (by decide) rfl (by decide) (E.eval_stop t4 (by decide)),
    E.slw hm 30 (by decide) rfl (by decide) (by
      show ((Sym.load 6 8 4).eval (E.env rt stop)).toNat % 256 ^ 8 = q
      rw [E.ev_stop_eq t8]; exact toNat_ofNat_lt (by omega) (le_refl _)),
    E.slw hm 29 (by decide) rfl (by decide) (E.eval_stop t16 (le_refl _)),
    E.slw hm 31 (by decide) rfl (by decide) ?_, hq, fun p' q' n' h ↦ by
      injection hs.symm.trans h with e1 e2 e3
      exact ⟨e1, e2, e3⟩⟩
  · show WordAt _ _ 4 (stopTag stop)
    rw [hs]
    exact E.slw hm 27 (by decide) rfl (by decide) (E.eval_stop (w0 t0) (by decide))
  show (stopStreamS.eval (E.env rt stop)).toNat % 256 ^ 8 = _
  rw [eval_word8]
  congr 1
  show BinOp.apply .add .W64 ((Sym.load 2 8 8).eval (E.env rt stop))
    (BinOp.apply .mul .W64 (BinOp.apply .add .W64 ((Sym.load 6 8 4).eval (E.env rt stop))
      (BinOp.apply .mul .W64 ((Sym.load 6 8 4).eval (E.env rt stop)) (BitVec.ofNat 64 4)))
      (BitVec.ofNat 64 8)) = _
  rw [E.ev_run_eq E.run.streams.2.1, E.ev_stop_eq t8]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
  congr 2
  ring

include P hS hm in
/-- **The return address at the leaf**, in the frame's last slot. -/
theorem Opened.leaf_ret : WordAt m'.dmem ((cE).slot 2792) 8 (retOf m).toBitVec.toNat := by
  have hN := pre_stackN P
  have hRn := E.R_toNat (rt := rt) (stop := stop) P hS
  have e : (cE).slot 2792 = rspOf m := BitVec.sub_add_cancel _ _
  have hsc : ∀ i < 8, scratchRet m S (rspOf m + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [KeccakGkr.scratchRet_iff (by omega) hN.2, toNat_add_of_lt (by omega)]
    omega
  have hmap : Mapped m.dmem (rspOf m) 8 := fun i hi ↦ (pre_scratch_ok P (hsc i hi)).1
  rw [e]
  have hwf := E.env_wf (rt := rt) (stop := stop) P hS
  obtain ⟨h0, -, h2, -⟩ := E.env_regions (rt := rt) (stop := stop)
  have hs := hm.sameOutside_within hwf entry_regs.2.2.2.2.2
  refine (Ends.wordAt_retOf hmap).of_agree fun i hi ↦ hs _ ?_
  have hq : (rspOf m + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + i := toNat_add_of_lt (by omega)
  rintro ⟨w, hw, b, sz, hb, hlo, hhi⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · dsimp only at hb hlo hhi
    rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    have h8 : ((cE).R - 8#64).toNat = (cE).R.toNat - 8 :=
      KeccakGkr.toNat_sub_of_le (by rw [hRn]; omega)
    have hb : ((cE).R - 8#64).toNat + 2800 = (rspOf m).toNat := by
      rw [h8, hRn]; have := hN.1; simp only [walkFrame] at hS ⊢; omega
    omega
  · dsimp only at hb hlo hhi
    rw [h2, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    have hnw := (pre_objs_disj P).1 (reg m .rcx, runBytes) (by simp)
    unfold NoWrap at hnw
    have hin : InRange (reg m .rcx) runBytes (rspOf m + BitVec.ofNat 64 i) := by
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnw]; simp only [runBytes] at hnw hhi ⊢; omega
    exact (pre_obj_ok P ⟨(reg m .rcx, runBytes), by simp, hin⟩).2.1 (hsc i hi)

include P hS hm in
/-- **The saved registers and the return address at the leaf.** -/
theorem Opened.leaf_saved : SavedSlots (cE) m'.dmem :=
  ⟨E.slw hm 32 (by decide) rfl (by decide) (E.ev_reg _),
    E.slw hm 33 (by decide) rfl (by decide) (E.ev_reg _),
    E.slw hm 34 (by decide) rfl (by decide) (E.ev_reg _),
    E.slw hm 35 (by decide) rfl (by decide) (E.ev_reg _),
    E.slw hm 36 (by decide) rfl (by decide) (E.ev_reg _),
    E.slw hm 37 (by decide) rfl (by decide) (E.ev_reg _), E.leaf_ret P hS hm⟩

/-! ## The rows -/

omit [Kraken.Labels] in
/-- **32 bytes copied**, word by word. -/
theorem copy32 {d d' : DataMem} {a a' : BitVec 64}
    (hw : ∀ j < 4, ∃ v, WordAt d (a + BitVec.ofNat 64 (8 * j)) 8 v ∧
      WordAt d' (a' + BitVec.ofNat 64 (8 * j)) 8 v) :
    ∀ i < 32, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i) := by
  intro i hi
  obtain ⟨v, h, h'⟩ := hw (i / 8) (by omega)
  have e : ∀ b : BitVec 64, b + BitVec.ofNat 64 i =
      b + BitVec.ofNat 64 (8 * (i / 8)) + BitVec.ofNat 64 (i % 8) := fun b ↦ by
    rw [add_off]; congr 2; omega
  rw [e a, e a']
  exact bytes_of_words h h' _ (Nat.mod_lt _ (by decide))

omit [Kraken.Labels] in
/-- Table `t`'s frame offset. -/
theorem rowsOff_cases {t : Nat} (ht : t < 6) :
    (t < 5 ∧ rowsOff t = 1152 + 32 * t) ∨ (t = 5 ∧ rowsOff t = 1424) := by
  interval_cases t <;> decide

include hm in
/-- **A word of table `t` copied** from the run to the frame. -/
theorem Opened.row_word {t j v : Nat} (ht : t < 6) (hj : j < 4)
    (h : WordAt m.dmem (reg m .rcx + BitVec.ofNat 64 (48 + 32 * t) + BitVec.ofNat 64 (8 * j)) 8 v) :
    WordAt m'.dmem ((cE).R + BitVec.ofNat 64 (rowsOff t) + BitVec.ofNat 64 (8 * j)) 8 v := by
  rw [add_off] at h ⊢
  have hv : ((Sym.load 2 (48 + 32 * t + 8 * j) 8).eval (E.env rt stop)).toNat % 256 ^ 8 = v := by
    rw [E.ev_run_eq h]; exact toNat_ofNat_lt (LoopEnv.lt_of_wordAt h) (le_refl _)
  have hro := rowsOff_cases ht
  have hmem : ((0, rowsOff t + 8 * j + 8, 8, .load 2 (48 + 32 * t + 8 * j) 8) :
      Nat × Nat × Nat × Sym) ∈ entryRows := by
    rcases hro with ⟨ht5, hr⟩ | ⟨rfl, hr⟩
    · rw [hr, show 1152 + 32 * t + 8 * j + 8 = 1160 + 8 * (4 * t + j) by omega,
        show 48 + 32 * t + 8 * j = 48 + 8 * (4 * t + j) by omega]
      exact rows_lo (by omega)
    · rw [hr, show 1424 + 8 * j + 8 = 1432 + 8 * j by omega,
        show 48 + 32 * 5 + 8 * j = 208 + 8 * j by omega]
      exact rows_hi hj
  exact E.leaf_slot hm entry_words.2.1 hmem (by simp only [frameRegBytes]; omega) hv

include P hS hm in
/-- **The rows' tables at the leaf**, moved from the run to the frame. -/
theorem Opened.leaf_rows :
    ∀ t < 6, RowTableAl m'.dmem ((cE).R + BitVec.ofNat 64 (rowsOff t)) (E.rs t) := by
  intro t ht
  have h := E.parts.rows t ht
  have hw0 : ∀ {j v}, j < 4 →
      WordAt m.dmem (reg m .rcx + BitVec.ofNat 64 (48 + 32 * t) + BitVec.ofNat 64 (8 * j)) 8 v →
      ∃ v', WordAt m.dmem (reg m .rcx + BitVec.ofNat 64 (48 + 32 * t) + BitVec.ofNat 64 (8 * j)) 8 v' ∧
        WordAt m'.dmem ((cE).R + BitVec.ofNat 64 (rowsOff t) + BitVec.ofNat 64 (8 * j)) 8 v' :=
    fun hj hv ↦ ⟨_, hv, E.row_word hm ht hj hv⟩
  refine ⟨rowTableAt_move h (copy32 fun j hj ↦ ?_) fun p ⟨r, hr, hin⟩ ↦
    (E.leaf_agree P hS hm).2 p (E.blocks_eoff P ⟨r, List.mem_append_left _
      (List.mem_append_right _ (mem_rowBlocks ht (List.mem_append_left _ hr))), hin⟩), E.rowsAl t ht⟩
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj' with rfl | rfl | rfl | rfl
  · exact hw0 hj (w0 h.outer.1)
  · exact hw0 hj h.outer.2.1
  · exact hw0 hj h.outer.2.2.1
  · exact hw0 hj h.count

include hm in
/-- **The run's placeholders at the leaf.** -/
theorem Opened.leaf_places :
    WordAt m'.dmem (reg m .rcx) 8 0 ∧ WordAt m'.dmem (reg m .rcx + 8#64) 8 8 ∧
      WordAt m'.dmem (reg m .rcx + 16#64) 8 0 ∧ WordAt m'.dmem (reg m .rcx + 24#64) 8 0 ∧
      WordAt m'.dmem (reg m .rcx + 32#64) 8 4 ∧ WordAt m'.dmem (reg m .rcx + 40#64) 8 0 ∧
      (∀ t < 6, RowTableAt m'.dmem (reg m .rcx + BitVec.ofNat 64 (48 + 32 * t)) emptyRowTable) ∧
      WordAt m'.dmem (reg m .rcx + 240#64) 8 (2 ^ 64 - 1) := by
  have hl : ∀ i (hi : i < 7), ∀ {o v : Nat},
      (entryPlaces[i]'(by simp [entryPlaces]; omega)) = (2, o, 8, .lit v) → o + 8 ≤ runBytes →
      v < 2 ^ 64 → WordAt m'.dmem (reg m .rcx + BitVec.ofNat 64 o) 8 v :=
    fun i hi _ _ he ho hv ↦ E.plw hm (he ▸ List.getElem_mem _) ho hv
  refine ⟨?_, hl 1 (by decide) rfl (by decide) (by decide), hl 2 (by decide) rfl (by decide) (by decide),
    hl 3 (by decide) rfl (by decide) (by decide), hl 4 (by decide) rfl (by decide) (by decide),
    hl 5 (by decide) rfl (by decide) (by decide), fun t ht ↦ ?_,
    hl 6 (by decide) rfl (by decide) (by decide)⟩
  · have := hl 0 (by decide) rfl (by decide) (by decide)
    rwa [add_zero'] at this
  · have hm' : ∀ {j v : Nat}, j < 4 →
        ((2, 48 + 32 * t + 8 * j, 8, .lit v) : Nat × Nat × Nat × Sym) ∈
          [(2, 48 + 32 * t, 8, .lit 0), (2, 56 + 32 * t, 8, .lit 8), (2, 64 + 32 * t, 8, .lit 0),
            (2, 72 + 32 * t, 8, .lit 0)] → v < 2 ^ 64 →
        WordAt m'.dmem (reg m .rcx + BitVec.ofNat 64 (48 + 32 * t) + BitVec.ofNat 64 (8 * j)) 8 v :=
      fun hj hq hv ↦ by
        rw [add_off]
        exact E.plw hm (List.mem_append_right _ (List.mem_flatMap.2 ⟨t, List.mem_range.2 ht, hq⟩))
          (by simp only [runBytes]; omega) hv
    have e1 : 48 + 32 * t + 8 * 1 = 56 + 32 * t := by omega
    have e2 : 48 + 32 * t + 8 * 2 = 64 + 32 * t := by omega
    have e3 : 48 + 32 * t + 8 * 3 = 72 + 32 * t := by omega
    refine rowTableAt_empty ?_ (hm' (j := 1) (by decide) (by rw [e1]; simp) (by decide))
      (hm' (j := 2) (by decide) (by rw [e2]; simp) (by decide))
      (hm' (j := 3) (by decide) (by rw [e3]; simp) (by decide))
    have := hm' (j := 0) (v := 0) (by decide) (by simp) (by decide)
    rwa [add_zero'] at this

include P hS hm in
/-- **The plan at the leaf**: its bytes are shared reads, which the prologue keeps. -/
theorem Opened.leaf_plan : PlanAt LK.HintAt LK.OpAt m'.dmem (reg m .rsi) E.ph plan :=
  planAt_agree (c := cE) E.planAt (E.lists_of_plan E.planAt) (E.planReads (cE) rfl rfl rfl rfl)
    fun q hq ↦ (E.leaf_agree P hS hm).2 q
      (eoff_of (pre_reads_ok P hq).2.2.1 fun hw ↦ (P.wOk q hw).2.2.1 hq)

omit [Kraken.Labels] in
theorem tableNew_self (t : Option GPowHdr) : tableNew t t = [] := by cases t <;> rfl

include P hS hm in
/-- **The loop's head at the leaf**: `LoopInv` of the entry's state, EBP the pc, R10 the segment,
EAX `fp`, the branch's test `pc < ending_pc`. -/
theorem Opened.leaf_inv (hcache : x.2.2.1.cache = fun _ ↦ none) :
    LoopInv (cE) ⟨σ, x, bl, E.tb⟩ E.s m' ∧ (reg m' .rbp).toNat % 2 ^ 32 = x.2.1.pc ∧
      reg m' .r10 = (cE).sa ∧ (reg m' .rax).toNat % 2 ^ 32 = x.2.1.fp ∧
      entryC.eval (E.env rt stop) = decide (x.2.1.pc < plan.prog.size - 1) := by
  have hR := E.run
  have PA := E.planAt
  obtain ⟨h0, -, -, -, h4, -, -, -, h8⟩ := E.env_regions (rt := rt) (stop := stop)
  obtain ⟨rsp, rbp, rax, r10, r15, -⟩ := entry_regs
  have hrsp : rspOf m' = (cE).R := by
    show reg m' .rsp = _
    rw [show reg m' .rsp = _ from hm.regs _ _ rsp]
    exact (E.env_ptr h0 8).trans (BitVec.sub_add_cancel _ _)
  have hpc := lt_of_wordAt4 hR.pc
  have hfp := lt_of_wordAt4 hR.fp
  have hk := E.leaf_agree P hS hm
  have hRn := E.R_toNat (rt := rt) (stop := stop) P hS
  have hN := pre_stackN P
  have H := E.held_leaf P hS hk.1 hk.2
    (E.slw hm 24 (by decide) rfl (by decide) (E.eval_run hR.fp (by decide)))
    (E.slw hm 25 (by decide) rfl (by decide) (E.eval_run hR.nextFree (by decide)))
    (E.slw hm 26 (by decide) rfl (by decide) (E.eval_run hR.steps (le_refl _)))
    (E.leaf_rows P hS hm) (E.leaf_places hm) (E.leaf_plan P hS hm)
  have hgot := (P.rt.2.2.2.2.1.1 "free" (by simp [runtimeSyms])).1
  have hon : On (cE) E.s m' := by
    refine ⟨hrsp, ?_, hm.df.trans P.df, E.leaf_segOn P hS hm hrsp, H,
      ⟨E.leaf_slots hm, E.leaf_stop P hm, E.leaf_saved P hS hm⟩, ?_⟩
    · rw [hRn]; have := P.align; have := hN.1; simp only [walkFrame] at hS ⊢; omega
    · rw [show reg m' .r15 = _ from hm.regs _ _ r15]
      show (E.env rt stop).load 8 0 8 = _
      rw [LoopEnv.load_of_wordAt (Env.base_eq h8) (w0 hgot), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hacc : Acc (cE) ⟨σ, x, bl, E.tb⟩ E.s [] m' := by
    have hbl : ∀ b, b ∈ heldBlocks ⟨σ, x, bl, E.tb⟩ E.s [] ↔ b ∈ bl := fun b ↦ by
      show b ∈ E.h.blocks ++ E.s.blocks ++ [] ++ tableNew E.tb E.tb ↔ _
      rw [tableNew_self, List.append_nil, List.append_nil, List.mem_append, E.mem_bl]
    refine ⟨⟨P.rt.2.2.1, P.live, P.rt.1, hS, E.table.1⟩,
      (E.leaf_frame P hS hm).mono (fun p hp ↦ .inl (Or.elim hp
        (fun h ↦ ⟨frameReg (cE).R, List.mem_cons_self, h⟩)
        fun h ↦ ⟨((cE).ra, runBytes), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          List.mem_cons_self), h⟩)) fun _ h ↦ h.elim,
      fun _ ↦ rfl, fun b ↦ ?_, fun b hb ↦ .inl ((hbl b).1 hb), E.emptyCtrls_eq P,
      ProverX64V3Clmul.Hints.holeKept_of_match (E.env_wf (rt := rt) (stop := stop) P hS) rfl hm, rfl, fun q hq ↦ by
        obtain ⟨prog, hprogW, -, hsitesF⟩ := P.sites
        obtain rfl : prog = E.ph.program.toNat := LoopEnv.wordAt_unique hprogW PA.program
        exact sitesFoot_of_agree (fun q hq ↦ hk.2 q (eoff_of (hsitesF q hq).2.2.2.2 fun hw ↦ (hsitesF q hq).2.1 (.inl hw))) hq,
      ⟨_, _, _, hR⟩, fun i hi j hj ↦ hk.2 _ (E.blocks_eoff P (LoopEnv.inRegions_mono (fun _ ↦ LS.hs_blocks) (LoopEnv.VecHdr.inBlock (size := 40) hi (by omega))))⟩
    rw [hbl]
    constructor
    · intro hb
      by_cases h : b ∈ bl
      · exact .inr h
      · exact .inl ⟨hb, h⟩
    · rintro (⟨hb, -⟩ | hb)
      · exact hb
      · exact (P.live b hb).1
  have haccR : AccR (cE) ⟨σ, x, bl, E.tb⟩ E.s E.s m' :=
    ⟨hacc, fun _ _ ↦ ⟨[], fun _ h ↦ h, .nil fun t ht ↦
      (hon.held.rows.counts t ht).trans (congrFun P.fresh.1 t)⟩, fun n hn ↦
      LoopEnv.wordAt_unique (by
        have h1 := hR.counts.2.2.1
        rw [BitVec.add_assoc] at h1
        exact h1) hn⟩
  refine ⟨⟨hon, haccR, modelOk_entry rfl rfl rfl P.fresh P.countsLe P.countsRoom hcache E.inv hR P.ownPaged⟩, ?_, ?_, ?_, ?_⟩
  · rw [show reg m' .rbp = _ from hm.regs _ _ rbp, E.ev_run_eq hR.pc, BitVec.toNat_ofNat]
    omega
  · rw [show reg m' .r10 = _ from hm.regs _ _ r10]
    exact (E.env_ptr h4 0).trans (add_zero' _)
  · rw [show reg m' .rax = _ from hm.regs _ _ rax, E.ev_run_eq hR.fp, BitVec.toNat_ofNat]
    omega
  · show CmpOp.apply .ult .W32 (pcS.eval (E.env rt stop)) (endS.eval (E.env rt stop)) = _
    rw [E.ev_run_eq hR.pc, E.ev_end]
    exact ult32_eval hpc (by have := PA.fits; omega)

end

/-! ## The prologue -/

/-- **The prologue**: from `SegWalkPre`, it reaches the loop's head in `LoopInv`, with
the start's steps, given the heap's and the shared reads' laws. -/
theorem entry_goes [Host] {Er : RunCfg} {K : WalkKit GPow} {LK : LoopKit} {rt : Runtime} {S k : Nat}
    (hR : Er.Ok) (HL : HeapLaws K LK) (SL : SharedLaws K LK) (hpl : NativeRustcX64.Placed SegmentsSegment.code k) (hS : walkFrame + 8 ≤ S)
    {σ plan x stop pg pgt ga n bl m} (P : SegWalkPre K rt S σ plan x stop pg pgt ga n bl m) (hW : WalkIn Er K rt S x pg pgt ga n m) (hM : WalkModel plan stop x)
    (hroom : AnyStop Er ∨ ProverAsm.Model.Segments.WalkRoom plan x) :
    Eventually Er.tr (fun st ↦ ∃ (c : Ctx) (tb : Option GPowHdr),
      c.Is K LK rt S ∧ c.m0 = m ∧ c.plan = plan ∧ c.stop = stop ∧ c.pg = pg ∧ c.pgt = pgt ∧
      c.ga = ga ∧ c.n = n ∧ CallIn Er c ⟨σ, x, bl, tb⟩ ∧ HeadSt k c ⟨σ, x, bl, tb⟩ x.2.1.steps st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨E⟩ := Opened.exists_of P HL SL
  have hwf := E.env_wf (rt := rt) (stop := stop) P hS
  have hCI : CallIn Er (E.c rt stop) ⟨σ, x, bl, E.tb⟩ := ⟨hW, E.planAt.program, E.gBlocks, P.ownPaged, hM, hroom⟩
  have hsh : ∀ {b : BitVec 64} {w : Nat}, (∀ i < w, K.reads (b + BitVec.ofNat 64 i)) → ∀ q, InRange b w q → Er.Rd m.dmem q := fun {b w} h q hq ↦ by
    have e : q = b + BitVec.ofNat 64 (q - b).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    rw [e]; exact hW.shared _ _ (h _ hq)
  refine (hCI.fixed hR P.rt.1 hS).walkX hR (ex := entryEx m E.ph) (ro := entryRo) (ret := 0) (m := m) (st := ⟨m, Host.addrOf k⟩) (fun e he ↦ ?_) (fun j e hj hn ↦ ?_) hpl
    entry_leaves hwf ⟨trivial, trivial, trivial⟩ rfl (E.entry_match (rt := rt) (stop := stop))
    ⟨fun st' ⟨hm', ⟨hc, _⟩, hpc'⟩ ↦ ?_, fun st' ⟨hm', ⟨hc, _⟩, hpc'⟩ ↦ ?_, trivial⟩
  · simp only [entryEx, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact hsh (E.planReads' (rt := rt) (stop := stop) _ (.inl rfl)).2
    · exact hW.stop _
    · exact hsh (E.prog16 rt stop).2
    · exact hR.got _ "free" (by simp [runtimeSyms]) (by decide)
  · have hj4 : j < 4 := (List.getElem?_eq_some_iff.mp hj).1
    exact absurd (by simp only [entryRo, List.mem_cons, List.not_mem_nil, or_false]; omega) hn
  · obtain ⟨I, hrbp, hr10, -, hC⟩ := E.leaf_inv P hS hm' hM.cache
    have hlt : x.2.1.pc < plan.prog.size - 1 := by simpa using hC.symm.trans hc
    exact .done _ (⟨E.c rt stop, E.tb, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hCI,
      E.s, I, rfl, hrbp, hr10, .inr ⟨hpc', hlt⟩⟩)
  · obtain ⟨I, hrbp, hr10, hrax, hC⟩ := E.leaf_inv P hS hm' hM.cache
    have hge : ¬ x.2.1.pc < plan.prog.size - 1 := by simpa using hC.symm.trans hc
    exact .done _ (⟨E.c rt stop, E.tb, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hCI,
      E.s, I, rfl, hrbp, hr10, .inl ⟨hpc', by show plan.prog.size - 1 ≤ x.2.1.pc; omega, hrax⟩⟩)

/-- **`Pieces.entry`**. -/
theorem entry_piece [Host] {Er : RunCfg} {K : WalkKit GPow} {LK : LoopKit} {rt : Runtime} {S k : Nat}
    (hR : Er.Ok) (HL : HeapLaws K LK) (SL : SharedLaws K LK) (hpl : NativeRustcX64.Placed SegmentsSegment.code k) :
    EntryOk Er K LK rt S k := fun hS _ _ _ _ _ _ _ _ _ _ P hW hM hroom ↦ (entry_goes hR HL SL hpl hS P hW hM hroom).monoR fun _ ↦ .inr

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.entry_piece

end ProverX64V3Clmul.Execute.SegWalk.Loop
