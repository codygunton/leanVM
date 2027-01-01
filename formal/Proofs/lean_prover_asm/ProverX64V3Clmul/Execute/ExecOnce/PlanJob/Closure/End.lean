module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure.Head
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `Plan::new::{closure#0}` (x86-64): a task's end

- `Cm.called`: the task's state after a call.
- `EndF`, `P_end`: at the task's end (100): the numbering in the names' `Vec`, the ids, the flag; the `FastMap` freed.
- `mask_eval`, `sizeOk_eval`, `block_eval`: the table's block, as the code finds it. `end_facts`: what the last leaf writes.
- `go_freed`: from that leaf to 100, `free` between them if the table has a block.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint numberStep numberTask noMark listsPerTask)
open ProverAsm.Model.End (StrRefAt ReadsIn)
open ProverX64V3Clmul.Shim (emptyTableLabel emptyGroupLabel)
open ProverX64V3Clmul.Execute.ExecutePlanClosure0 (code jumpTargets)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next (gOf_lt inRange_sub word_agree nameIn_agree load_word load_wordAt' toNat_of_ofNat
  wordAt_of_bytes bytes_of_wordAt iterAt_agree word_write eval_not eval_cmpEq eval_isZero edgeOk2_within callOk2_within)

@[expose] public section

/-- **The task's part**: the names in `hn`, the numbers in `ih`, the flag in ghost 49. -/
structure EndF (c : CC) (g : Nat → BitVec 64) (d : DataMem) (t : Nat) (hn ih : VecHdr) : Prop where
  hdr : VecHdrAt d (c.base + BitVec.ofNat 64 200) hn (numberTask (taskHints c.ls t)).1.length
  capN : 24 * hn.cap.toNat < 2 ^ 63
  names : ∀ i (hi : i < (numberTask (taskHints c.ls t)).1.length),
    NameIn c.N d (hn.ptr + BitVec.ofNat 64 (24 * i)) (numberTask (taskHints c.ls t)).1[i].1 ∧
      WordAt d (hn.ptr + BitVec.ofNat 64 (24 * i) + 16#64) 8 (numberTask (taskHints c.ls t)).1[i].2
  g44 : g 44 = ih.cap
  ptr : WordAt d (c.base + BitVec.ofNat 64 16) 8 ih.ptr.toNat
  len : WordAt d (c.base + BitVec.ofNat 64 24) 8 (numberTask (taskHints c.ls t)).2.1.length
  le : (numberTask (taskHints c.ls t)).2.1.length ≤ ih.cap.toNat
  capI : 4 * ih.cap.toNat < 2 ^ 63
  ids : ∀ i (hi : i < (numberTask (taskHints c.ls t)).2.1.length),
    WordAt d (ih.ptr + BitVec.ofNat 64 (4 * i)) 4 (numberTask (taskHints c.ls t)).2.1[i]
  flag : (g 49).toNat % 256 = (numberTask (taskHints c.ls t)).2.2.toNat

/-- At the task's end. -/
def P_end [Kraken.Labels] (c : CC) (t : Nat) (cur : List Region) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ hs hn ih, Cm c cur g d t hs (hn.block 24 ++ ih.block 4) ∧ g 29 = c.e.slots ∧ EndF c g d.dmem t hn ih

end

public section

theorem add64 (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by simp only [BinOp.apply, low_W64, ext_W64]

theorem sub64 (x y : BitVec 64) : BinOp.apply .sub .W64 x y = x - y := by simp only [BinOp.apply, low_W64, ext_W64]

/-- Rounding down to 16, by the mask `2 ^ 64 - 16`. -/
theorem and16_nat {x : Nat} (hx : x < 2 ^ 64) : x &&& 18446744073709551600 = x / 16 * 16 := by
  rw [show (18446744073709551600 : Nat) = (2 ^ 60 - 1) <<< 4 by decide,
    show x / 16 * 16 = x >>> 4 <<< 4 by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
  by_cases h4 : 4 ≤ i
  · rw [Nat.add_sub_cancel' h4]
    by_cases h64 : i < 64
    · simp [h4, show i - 4 < 60 by omega]
    · have : x.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this]
  · simp [h4]

section
variable [Kraken.Labels] {c : CC} {cur : List Region} {g g' : Nat → BitVec 64} {t : Nat} {hs : Nat → PartHdr} {own own' : List Region}

/-- **The task's state after a call** that leaves the blocks `cs'` with `rest`. -/
theorem Cm.called {m m' : MachineData} (h : Cm c cur g m t hs own) (he : c.Entry) {cur' : List Region}
    (hperm : cur'.Perm (own' ++ prevBlocks hs c.start t)) (hheld : c.x.Held cur' m'.dmem) (hdf : m'.df = false)
    (hg : ∀ j < 22, g' j = g j) (h22 : g' 22 = g 22) (h32 : g' 32 = g 32) (h33 : g' 33 = g 33)
    (h1 : ∀ q, c.R q ∨ HeapGot q → m'.dmem.get? q = m.dmem.get? q) (h2 : ∀ q, c.W q → m'.dmem.get? q = m.dmem.get? q)
    (h3 : ∀ q, InWords (prevBlocks hs c.start t) q → m'.dmem.get? q = m.dmem.get? q) : Cm c cur' g' m' t hs own' :=
  ⟨hdf, h.bg.keep hg, h22.trans h.g22, h32.trans h.g32, h33.trans h.g33, h.lo, h.hi, hperm, hheld,
    fun q hq ↦ (h1 q hq).trans (h.ro q hq), fun t' a b ↦ PartIn.agree (h.parts t' a b)
      (fun b' hb' ↦ (h.held.own b' (h.perm.mem_iff.mpr (List.mem_append_right _ (mem_prevBlocks.mpr ⟨t', a, b, hb'⟩)))).2.1)
      (fun q hq ↦ h2 q ((slot_num he a (Nat.lt_trans b h.hi)).2.2 q hq)) (fun q hq ↦ h1 q (.inl (he.names q hq)))
      fun q ⟨b', hb', hq⟩ ↦ h3 q ⟨b', mem_prevBlocks.mpr ⟨t', a, b, hb'⟩, hq⟩⟩

omit [Kraken.Labels] in
/-- The part's facts stay while its bytes do. -/
theorem EndF.agree {d d' : DataMem} {hn ih : VecHdr} (h : EndF c g d t hn ih) (h44 : g' 44 = g 44) (h49 : g' 49 = g 49)
    (hnw : ∀ b ∈ hn.block 24 ++ ih.block 4, NoWrap b.1 b.2)
    (h1 : ∀ a n, (a, n) ∈ [(16, 8), (24, 8), (200, 24)] → ∀ q, InRange (c.base + BitVec.ofNat 64 a) n q → d'.get? q = d.get? q)
    (h2 : ∀ q, c.N q → d'.get? q = d.get? q) (h3 : ∀ q, InWords (hn.block 24 ++ ih.block 4) q → d'.get? q = d.get? q) : EndF c g' d' t hn ih := by
  obtain ⟨⟨w0, w1, w2, hl⟩, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := h
  have k : ∀ {o v : Nat}, o + 8 ≤ 24 → WordAt d (c.base + BitVec.ofNat 64 200 + BitVec.ofNat 64 o) 8 v →
      WordAt d' (c.base + BitVec.ofNat 64 200 + BitVec.ofNat 64 o) 8 v :=
    fun ho hw ↦ word_agree hw fun q hq ↦ h1 200 24 (by simp) q (inRange_sub hq ho (by decide))
  have nb : ∀ {i o n : Nat} {q : BitVec 64}, i < (numberTask (taskHints c.ls t)).1.length → o + n ≤ 24 →
      InRange (hn.ptr + BitVec.ofNat 64 (24 * i + o)) n q → d'.get? q = d.get? q := fun hi ho hq ↦
    h3 _ (Next.elem_in (by omega) (fun b hb ↦ hnw b (List.mem_append_left _ hb)) hq ho).left
  refine ⟨⟨?_, k (o := 8) (by decide) w1, k (o := 16) (by decide) w2, hl⟩, e2, fun i hi ↦ ⟨nameIn_agree (e3 i hi).1
    (fun q hq ↦ nb (o := 0) hi (by decide) hq) h2, word_agree (e3 i hi).2 fun q hq ↦ nb (o := 16) (n := 8) hi (by decide) ?_⟩, h44.trans e4,
    word_agree e5 (h1 16 8 (by simp)), word_agree e6 (h1 24 8 (by simp)), e7, e8, fun i hi ↦ word_agree (e9 i hi) fun q hq ↦ ?_, by rw [h49]; exact e10⟩
  · have := k (o := 0) (by decide) (by rw [BitVec.add_zero]; exact w0)
    rwa [BitVec.add_zero] at this
  · rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact hq
  · have h0 : ih.cap ≠ 0 := fun h ↦ by rw [h] at e7; exact absurd (Nat.lt_of_lt_of_le hi e7) (Nat.not_lt_zero _)
    have hb : (ih.ptr, 4 * ih.cap.toNat) ∈ ih.block 4 := by
      simp only [VecHdr.block, h0, ↓reduceIte]
      exact List.mem_singleton_self _
    have hw := hnw _ (List.mem_append_right _ hb)
    unfold NoWrap at hw
    simp only at hw
    exact h3 q ⟨_, List.mem_append_right _ hb, inRange_sub (N := 4 * ih.cap.toNat) hq (by omega) (by omega)⟩

/-! ## The table's block -/

theorem mask_eval {E : Env} {m : Nat} (h : (Sym.load 0 176 8).eval E = BitVec.ofNat 64 m) (hm : m < 2 ^ 64) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 176 8) (.load 0 176 8)) (.lit 0)).eval E = decide (m = 0) := by
  rw [eval_isZero, h]
  refine decide_eq_decide.mpr ⟨fun h ↦ (toNat_of_ofNat rfl hm).symm.trans (toNat_of_ofNat h (by decide)), fun h ↦ by rw [h]⟩

/-- `24 mask` rounded down. -/
theorem align_val {E : Env} {m : Nat} (h : (Sym.load 0 176 8).eval E = BitVec.ofNat 64 m) (hm : 24 * m < 2 ^ 64) :
    (alignT.eval E).toNat = 24 * m / 16 * 16 := by
  have hx : (BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 m) (BitVec.ofNat 64 8))
      (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 m) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2))) = BitVec.ofNat 64 (24 * m) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, show m * 8 + m * 8 * 2 = 24 * m by omega]
  show (BinOp.apply .and .W64 (BinOp.apply .add .W64 (BinOp.apply .mul .W64 ((Sym.load 0 176 8).eval E) (BitVec.ofNat 64 8))
    (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 ((Sym.load 0 176 8).eval E) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)))
    (BitVec.ofNat 64 18446744073709551600)).toNat = _
  rw [h, hx]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.toNat_and, toNat_of_ofNat rfl hm, toNat_of_ofNat rfl (by decide), and16_nat hm]

omit [Kraken.Labels] in
/-- The free's size is not `-49`. -/
theorem size_ne {m : Nat} (hm : 25 * m + 42 ≤ 2 ^ 64) (h4 : (m + 1) % 4 = 0) : (24 * m / 16 * 16 + m) % 2 ^ 64 ≠ 18446744073709551567 := by
  obtain ⟨q, rfl⟩ : ∃ q, m = 4 * q + 3 := ⟨m / 4, by omega⟩
  have e : 24 * (4 * q + 3) / 16 * 16 + (4 * q + 3) = 100 * q + 67 := by omega
  rw [e, Nat.mod_eq_of_lt (by omega)]
  omega

theorem size_eval {E : Env} {m : Nat} (h : (Sym.load 0 176 8).eval E = BitVec.ofNat 64 m) (hm : 25 * m + 42 ≤ 2 ^ 64)
    (h4 : (m + 1) % 4 = 0) : (SBool.cmp .eq .W64 (.bin .add .W64 alignT (.load 0 176 8)) (.lit 18446744073709551567)).eval E = false := by
  have h1 := align_val h (by omega)
  have hx : BinOp.apply .add .W64 (alignT.eval E) (BitVec.ofNat 64 m) ≠ BitVec.ofNat 64 18446744073709551567 := fun he ↦ by
    rw [add64] at he
    exact size_ne hm h4 (by rw [← h1, ← toNat_of_ofNat (x := BitVec.ofNat 64 m) rfl (by omega), ← BitVec.toNat_add, he]; rfl)
  rw [eval_cmpEq]
  refine decide_eq_false fun he ↦ hx ?_
  rw [← h]
  exact he

/-- **The table's block's address.** -/
theorem block_eval {E : Env} {m : Nat} {ctrl : BitVec 64} (h : (Sym.load 0 176 8).eval E = BitVec.ofNat 64 m)
    (hc : (Sym.load 0 168 8).eval E = ctrl) (h4 : (m + 1) % 4 = 0) (hle : 24 * (m + 1) ≤ ctrl.toNat) :
    blockT.eval E = (tblBlk ctrl m).1 := by
  have := ctrl.isLt
  have h1 := align_val h (by omega)
  show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) (BinOp.apply .sub .W64 ((Sym.load 0 168 8).eval E) (alignT.eval E)) = _
  rw [hc, sub64, add64]
  apply BitVec.eq_of_toNat_eq
  rw [show (tblBlk ctrl m).1 = ctrl - BitVec.ofNat 64 (24 * (m + 1)) from rfl, toNat_sub_ofNat hle, BitVec.toNat_add, BitVec.toNat_sub, h1,
    toNat_of_ofNat rfl (by decide)]
  omega

end

section
variable [Host] {c : CC} {k : Nat} {rt : Runtime} {tb : BitVec 64} {stop : MachineState → Prop} {cur : List Region} {g : Nat → BitVec 64}
  {st st' : MachineState} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {t : Nat} {hs : Nat → PartHdr} {h : NumHeap} {ih : VecHdr}
  {names : List (String × Nat)} {ids : List Nat} {pr : Bool} {p : IterPos} {o : Nat}

/-- **The part, written by the last leaf** from the numbering's state. -/
theorem end_facts (he : c.Entry) (hA : c.x.At k cur A P g st) (hrs : A.rs = baseRs ++ []) (hbg : BaseG c g) {S : SState} {d' : MachineData}
    (hm : Match (A.envAt k g st.data) S d') (hw : writesWithin S lim0 = true) (hC : Cm c cur g st.data t hs (h.blocks ++ ih.block 4))
    (hN : NumS c st.data.dmem o h names pr p) (hr : p.rem c.ls = []) (hP : Prog c t p names ids pr)
    (hv : wordsAt 200 [.load 0 48 8, .load 0 56 8, .load 0 64 8] S.mem = true) (hptr : WordAt d'.dmem (c.base + BitVec.ofNat 64 16) 8 ih.ptr.toNat)
    (hlen : WordAt d'.dmem (c.base + BitVec.ofNat 64 24) 8 ids.length) (hle : ids.length ≤ ih.cap.toNat) (hcap : 4 * ih.cap.toNat < 2 ^ 63)
    (hids : ∀ i (hi : i < ids.length), WordAt d'.dmem (ih.ptr + BitVec.ofNat 64 (4 * i)) 4 ids[i]) {g' : Nat → BitVec 64} (h44 : g' 44 = ih.cap)
    (h49 : g' 49 = flagT.eval (A.envAt k g st.data)) : EndF c g' d'.dmem t h.hn ih := by
  obtain ⟨hb1, hb2⟩ := hP.inv he
  have hnl := hb2.names
  simp only at hnl
  obtain ⟨dn, h1, h2⟩ := hP
  rw [hr, List.append_nil] at h1
  subst h1
  obtain ⟨⟨w0, w1, w2, hl⟩, n2, n3, -, -, n6, -⟩ := hN.num
  have b0 := base0 hrs hbg k st.data
  have hb0 := base_at hrs hbg k st.data (r := 0) (by decide) rfl
  have l0 : (Sym.load 0 48 8).eval (A.envAt k g st.data) = h.hn.cap := load_wordAt' (by rw [b0]; exact w0)
  have l1 : (Sym.load 0 56 8).eval (A.envAt k g st.data) = h.hn.ptr := load_wordAt' (by rw [b0, ← addr_add c.base 48 8]; exact w1)
  have l2 : (Sym.load 0 64 8).eval (A.envAt k g st.data) = BitVec.ofNat 64 names.length := load_word (by rw [b0, ← addr_add c.base 48 16]; exact w2)
  have lf : (Sym.load 0 15 1).eval (A.envAt k g st.data) = BitVec.ofNat 64 pr.toNat := load_word (by rw [b0]; exact n6)
  have v0 := words_at hm hb0 hv (i := 0) (by decide) (by decide) l0
  have v1 := words_at hm hb0 hv (i := 1) (by decide) (by decide) l1
  have v2 := words_at hm hb0 hv (i := 2) (by decide) (by decide) l2
  rw [toNat_of_ofNat rfl (by omega)] at v2
  have hoff : ∀ q, ¬ InRange c.base (frameSize + 8) q → d'.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    frame_same hA hrs hbg hm hw (by decide) hq
  have nb : ∀ {i o n : Nat} {q : BitVec 64}, i < names.length → o + n ≤ 24 → InRange (h.hn.ptr + BitVec.ofNat 64 (24 * i + o)) n q →
      d'.dmem.get? q = st.data.dmem.get? q := fun hi ho hq ↦ by
    have hin := Next.elem_in (hn := h.hn) (by omega) (fun b hb ↦ (hC.held.own b (hC.perm.mem_iff.mpr (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ hb))))).2.1) hq ho
    exact hoff _ (off_frame he hC.held (.inr (.inr (hin.left.left.left.perm hC.perm.symm))))
  rw [show c.base + BitVec.ofNat 64 (200 + 8 * 1) = c.base + BitVec.ofNat 64 200 + BitVec.ofNat 64 8 from (addr_add _ _ _).symm] at v1
  rw [show c.base + BitVec.ofNat 64 (200 + 8 * 2) = c.base + BitVec.ofNat 64 200 + BitVec.ofNat 64 16 from (addr_add _ _ _).symm] at v2
  constructor
  · rw [h2]
    exact ⟨v0, v1, v2, hl⟩
  · omega
  · rw [h2]
    refine fun i hi ↦ ⟨nameIn_agree (n3 i hi).1 (fun q hq ↦ nb (o := 0) hi (by decide) hq) fun q hq ↦ hoff q (off_frame he hC.held
      (.inl (.inl (he.names q hq)))), word_agree (n3 i hi).2 fun q hq ↦ nb (o := 16) (n := 8) hi (by decide) ?_⟩
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact hq
  · exact h44
  · exact hptr
  · rw [h2]; exact hlen
  · rw [h2]; exact hle
  · exact hcap
  · rw [h2]; exact hids
  · rw [h49, h2]
    have hp : pr.toNat < 2 := by cases pr <;> decide
    have hz := Next.zext_eval (E := A.envAt k g st.data) lf (Nat.lt_trans hp (by decide))
    rw [show flagT.eval (A.envAt k g st.data) = _ from hz, toNat_of_ofNat rfl (by omega)]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hp (by decide))

/-- **A table's facts**, for its `free`. -/
theorem tbl_num {own : List Region} (hC : Cm c cur g st.data t hs (h.blocks ++ own)) (hN : NumS c st.data.dmem o h names pr p) : h.t.mask < 2 ^ 64 ∧
    (h.t.mask ≠ 0 → 25 * h.t.mask + 42 ≤ 2 ^ 64 ∧ (h.t.mask + 1) % 4 = 0 ∧ 24 * (h.t.mask + 1) ≤ h.ctrl.toNat ∧ HashTable.block 24 h.ctrl h.t.mask = [tblBlk h.ctrl h.t.mask] ∧
      tblBlk h.ctrl h.t.mask ∈ cur) := by
  have hr := hN.num.2.2.2.2.1
  by_cases h0 : h.t.mask = 0
  · exact ⟨by rw [h0]; decide, fun h ↦ absurd h0 h⟩
  · have h3 := hr.small.resolve_left h0
    have hb := block_eq (ctrl := h.ctrl) hr.pow2 h3
    have hm : tblBlk h.ctrl h.t.mask ∈ cur := hC.perm.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (by rw [hb]; exact List.mem_singleton_self _))))
    have hN := blkN_of (hC.held.own _ hm).2.1
    have h1 := hN.le
    have h2 := h.ctrl.isLt
    have h5 := hN.hi
    have h6 : 24 * (h.t.mask + 1) ≠ h.ctrl.toNat := fun he ↦ (hC.held.pos _ hm).1 (BitVec.eq_of_toNat_eq (by
      rw [show (tblBlk h.ctrl h.t.mask).1 = h.ctrl - BitVec.ofNat 64 (24 * (h.t.mask + 1)) from rfl, toNat_sub_ofNat h1, he, Nat.sub_self]; rfl))
    obtain ⟨n, hn⟩ := hr.pow2
    have h2' : 2 ≤ n := Classical.byContradiction fun h ↦ by
      have : 2 ^ n ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact ⟨by omega, fun _ ↦ ⟨by omega, by rw [hn, show n = 2 + (n - 2) by omega, Nat.pow_add, Nat.mul_mod_right], h1, hb, hm⟩⟩

/-- **`free` of the table's block**, to the task's end. -/
theorem go_free (he : c.Entry) (hbud : rt.budget ≤ c.S) (hA : c.x.At k cur A P g st) (hrsA : A.rs = baseRs) (hbg : BaseG c g) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Kraken.label! "free") (hret : retOf st'.data = Host.addrOf (k + freed.i))
    {σ : List (Nat × Sym)} (hok : callOk2 σ [] [] A freed 6 S lim0 limR [] = true) (hσ : ∀ j < 44, gOf σ (A.envAt k g st.data) j = g j)
    {b : Region} (hsp : rspOf st'.data = c.base) (harg : reg st'.data .rdi = b.1) (hC : Cm c cur g st'.data t hs (h.hn.block 24 ++ [b] ++ ih.block 4))
    (hE : EndF c (gOf σ (A.envAt k g st.data)) st'.data.dmem t h.hn ih) (h29 : g 29 = c.e.slots) {n : Nat}
    (ih' : ∀ cur' g' st2, c.x.At k cur' freed (P_end c t cur') g' st2 → GO rt tb stop c n cur' st2) : GO rt tb stop c (n + 1) cur st' := by
  have hk1 : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.at2.wf
  have hmem : b ∈ cur := hC.perm.mem_iff.mpr (by simp)
  have hp : cur.Perm ([b] ++ cur.erase b) := List.perm_cons_erase hmem
  have hheld := hC.held.perm hp
  refine go_call (.free (hA.heap (CC.ok he) (show 0 < frameSize by decide) hbud hk1 hsp (by call_rule hC.df)) hpc hmem harg fun st2 hb ↦
    ih' _ (gC σ [] [] (A.envAt k g st.data) st2.data) st2 ?_)
  have hLent : c.x.Lent (fun _ ↦ False) := fun _ h ↦ h.elim
  obtain ⟨-, hsr⟩ := (CC.ok he).stack hsp (show 0 < frameSize by decide) fun q hq hmq ↦ hk1 _ (hA.mapped hq hmq)
  have hf : Framed (c.x.S + c.x.F) c.x.R c.x.W c.x.m0 (cur.erase b) c.x.S (fun _ ↦ False) st'.data st'.data.dmem [] st2.data.dmem :=
    hb.framed (fun _ h ↦ h) fun q ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil
  obtain ⟨f1, f2, f3, f4, f5⟩ := hheld.after (CC.ok he) hsp hsr hLent hf (fun _ h ↦ absurd h List.not_mem_nil) .nil
  rw [List.nil_append] at f1
  have hpr : (cur.erase b).Perm (h.hn.block 24 ++ ih.block 4 ++ prevBlocks hs c.start t) := by
    have h1 : cur.Perm (b :: (h.hn.block 24 ++ ih.block 4 ++ prevBlocks hs c.start t)) := hC.perm.trans (by
      simp only [List.append_assoc, List.singleton_append]
      exact List.perm_middle)
    have := h1.erase b
    rwa [List.erase_cons_head] at this
  have hg : ∀ j, gC σ [] [] (A.envAt k g st.data) st2.data j = gOf σ (A.envAt k g st.data) j := fun _ ↦ rfl
  have hC2 : Cm c (cur.erase b) (gC σ [] [] (A.envAt k g st.data) st2.data) st2.data t hs (h.hn.block 24 ++ ih.block 4) :=
    hC.called he hpr f1 hb.df (fun j hj ↦ hσ j (by omega)) (hσ _ (by decide)) (hσ _ (by decide)) (hσ _ (by decide)) f2 (fun q hq ↦ f3 q hq id)
      fun q hq ↦ f5 q ((InWords.right hq).perm hpr.symm)
  have hE2 : EndF c (gC σ [] [] (A.envAt k g st.data) st2.data) st2.data.dmem t h.hn ih := hE.agree (hg 44) (hg 49)
    (fun b' hb' ↦ (hC2.held.own b' (hC2.perm.mem_iff.mpr (List.mem_append_left _ hb'))).2.1) (fun a n ha q hq ↦ by
      have h8 : 8 ≤ a ∧ a + n ≤ 328 := by
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ha
        rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      obtain ⟨i, hi, rfl⟩ := at_off hq
      rw [addr_add]
      exact f4 (a + i) (by omega) (by show a + i < 320 + 8; omega) id)
    (fun q hq ↦ f2 q (.inl (he.names q hq))) fun q hq ↦ f5 q ((InWords.left hq).perm hpr.symm)
  exact hA.call (cur := cur) (CC.ok he) hm rfl hok (hb.pc.trans hret) hsp hb.rsp hb.regs hf (fun _ h ↦ h.elim) hrsA hbg.base rfl (show ∀ r < 6, r ∈ freed.ro ↔ r ∈ baseRo by decide)
    hC2.bg.base (fun q hq ↦ by cases hq) (fun q hq ↦ align_ok he (base_at (B := freed) (more := []) rfl hC2.bg k _ (r := 0) (by decide) rfl) q hq)
    ⟨hs, h.hn, ih, hC2, (hσ _ (by decide)).trans h29, hE2⟩

/-- **To the task's end** with no block to free. -/
theorem at_freed (he : c.Entry) (hA : c.x.At k cur A P g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + freed.i)) {σ : List (Nat × Sym)}
    (hok : edgeOk2 σ A freed 6 S lim0 = true) (hσ : ∀ j < 44, gOf σ (A.envAt k g st.data) j = g j)
    {hn : VecHdr} (hC : Cm c cur g st'.data t hs (hn.block 24 ++ ih.block 4))
    (hE : EndF c (gOf σ (A.envAt k g st.data)) st'.data.dmem t hn ih) (h29 : g 29 = c.e.slots) :
    c.x.At k cur freed (P_end c t cur) (gOf σ (A.envAt k g st.data)) st' := by
  have hC2 := hC.frame he (g' := gOf σ (A.envAt k g st.data)) rfl (fun _ h ↦ h) (fun j hj ↦ hσ j (by omega)) (hσ _ (by decide)) (hσ _ (by decide)) (hσ _ (by decide))
    fun _ _ ↦ rfl
  exact step0 (B := freed) he rfl (by decide) rfl rfl hA hm hpc hok hC2.bg hC2.held.own ⟨hs, hn, ih, hC2, (hσ _ (by decide)).trans h29, hE⟩

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure
