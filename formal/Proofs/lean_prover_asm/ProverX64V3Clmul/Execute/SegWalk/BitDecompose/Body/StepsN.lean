module

public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body.Eval
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Leaves

/-!
# `walk::<Segment>`'s `BitDecompose` handler (x86-64), the loop: from the head to the slot's cell

- `head_lane`: the bit's lane (`j = 192` is no leaf: `j < nbits ≤ 192`);
- `lane_ens`: the bit, the cell `t = bb + j`, the value at `528(%rsp)`, `ensure(t)`;
- `ens_next`: the own test, the page table's bound, then the own cell's page slot (`pg_leaf`,
  `pgSlot_cell`) or `Segment::over` (`over_leaf`), to the slot's cell (`cell`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.PutKit
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (below_eval atLeast_eval inRange_eval outFlag_low
  own_false own_true1 own_true2 load_word mapped_sub noWrap_sub apart_sub inRange_add inRange_sub)
open ProverX64V3Clmul.Execute.SegWalk.Arith (slot_own slot_over_eq)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells wordOf wordBit)
open LeanVM.Parameters (E)

@[expose] public section

/-- The frame words the loop's cuts state 16-aligned: `48(%rsp)`, `192(%rsp)`. -/
def alOs : List Nat := [56, 200]

/-- **An iteration's piece's facts**: the kit's (`LPre`: the handler's frame at the head, the
loop's own ghosts, the cell below `2^28`), the bit's word's zero lanes. -/
structure BPre [Kraken.Labels] (X : PCtx) : Prop extends LPre X fr alOs where
  v1 : X.v.c1.lane.toNat = 0
  v2 : X.v.c2.lane.toNat = 0

/-- At `lane`: the head's facts, the bit's lane `j / 64` (ghost 49). -/
def PLn [Kraken.Labels] (X : PCtx) (j : Nat) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  PH X g m ∧ g 49 = BitVec.ofNat 64 (j / 64)

end

public section

variable [Host] {k : Nat} {X : PCtx} {nbits bb : Nat} {w : E} {j : Nat}

theorem LoopAt.bpre (H : HFrame X.d) (L : LoopAt X nbits bb w j) : BPre X where
  toHFrame := H
  ex := L.exOk
  tlt := by
    have := L.bbLt; have := L.jlt; rw [L.t]
    unfold maxCells at *; omega
  frIn := frIn_of H (by decide)
  osOk := by decide
  v1 := by rw [L.v]; exact (bitOf_lanes w j).2.1
  v2 := by rw [L.v]; exact (bitOf_lanes w j).2.2

/-- A ghost that `σ` does not give is as it was. -/
theorem gOf_none {σ : List (Nat × Sym)} {i : Nat} (h : σ.lookup i = none) {B : Cut2}
    {g : Nat → BitVec 64} {d : MachineData} : gOf σ (B.envAt k g d) i = g i := by
  simp only [gOf, sv, h, Option.getD_none]
  rfl

/-- **The bit's lane**: from the head, `j = 192` panics, else the lane `j / 64` (`lane`). -/
theorem head_lane (hp : Placed code k) (H : BPre X) (L : LoopAt X nbits bb w j)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH head (PH X) g st) :
    Eventually (step1 Host.exe) (AtP k X lane (PLn X j)) st := by
  obtain ⟨hg, hdf, hst⟩ := hA.p
  have hl := L.lgh hg
  have hj : j < 192 := by have := L.jlt; have := L.nb; omega
  have e192 : (SBool.cmp .eq .W64 (.var 50) (.lit 192)).eval (head.envAt k g st.data) = false := by
    show CmpOp.apply .eq .W64 (g 50) (BitVec.ofNat 64 192) = false
    rw [hl.j, Arith.Put.eq64 (by omega) (by decide)]
    exact decide_eq_false (by omega)
  refine hA.walk hp wH ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩ <;>
    intro st' ⟨hm, hcd, hpc⟩
  · exfalso
    have h : (SBool.cmp .eq .W64 (.var 50) (.lit 192)).eval (head.envAt k g st.data) = true :=
      hcd.1
    rw [e192] at h
    exact Bool.false_ne_true h
  · have hreg := regions_eq (k := k) (B := head) (rest := []) rfl hg (d := st.data)
    have hσ := lookup_none (σ := σH wH.S0) (ks := [49]) rfl (by decide)
    have hg' : Gh X (gOf (σH wH.S0) (head.envAt k g st.data)) := hg.over H.ex hσ
    have h49 : gOf (σH wH.S0) (head.envAt k g st.data) 49 = BitVec.ofNat 64 (j / 64) := by
      show (rg wH.S0 .rdi).eval _ = _
      rw [ok_H_rdi]
      exact laneIdx_eval hl.j (by omega)
    -- The walk wrote the value's copy at `192(%rsp)`.
    have hW := hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim ok_HL.1)
    have hstep : Stepped X fr X.d.s (fun _ ↦ True) st'.data :=
      stepped_frame H.toHFrame hst (cut_rsp (B := head) (rest := []) rfl rfl hA hg)
        (hm.kept_ro hA.wf) hW (fun p ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ by
          rw [hreg] at hb
          simp only [limH, List.mem_singleton] at hq
          subst hq
          simp only [List.map_nil, List.getElem?_cons_zero, Option.some.injEq,
            Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          obtain ⟨hr, hf⟩ := lim0_in H.toHFrame (lo := 200) (hi := 224) (by decide) (by decide) h1 h2
          exact ⟨hf, .inr (.inr ⟨(192, 24), by simp [fr], hr⟩)⟩
        ) rfl
    refine .done _ ⟨_, hA.next (B := lane) (P' := PLn X j) (H' := NoH) hm hpc ok_HL.1
      (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (fun q hq ↦ ?_)
      (fun a ha ↦ .inl (covered_all (σ := σH wH.S0) (ex := []) (fun _ _ ↦ rfl) ok_HL.2
        (ha.elim id False.elim))) ⟨⟨hg', hm.df.trans hdf, hstep⟩, h49⟩⟩
    simp only [lane, mkCut, List.mem_cons] at hq
    rcases hq with rfl | hq
    · show (gOf (σH wH.S0) (head.envAt k g st.data) 49).toNat < 3
      rw [h49, FrameAddress.toNat_ofNat_lt (by omega)]
      omega
    · exact bounds_ok H.align (by
        rw [(base_rs (k := k) (B := lane) (rest := []) rfl).1]; exact hg'.base)
        (os := [56, 200]) (by decide) q hq

/-- **The bit's lane's word**: the indexed load of the value's copy at `192(%rsp)`. -/
theorem lane_word (L : LoopAt X nbits bb w j) {g : Nat → BitVec 64} {st : MachineState}
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH lane P g st) (hg : Gh X g)
    (h49 : g 49 = BitVec.ofNat 64 (j / 64)) :
    (Sym.loadx 0 200 (.bin .mul .W64 (.var 49) (.lit 8)) 8).eval (lane.envAt k g st.data) =
      ([w.c0, w.c1, w.c2].getD (j / 64) 0).lane.toBitVec := by
  have hl := L.lgh hg
  have hj : j < 192 := by have := L.jlt; have := L.nb; omega
  have hb0 : (lane.envAt k g st.data).base 0 = X.d.R - 8#64 := by
    rw [(base_rs (k := k) (B := lane) (rest := []) rfl).1, hg.base]
  -- The copy's three words.
  have hc : ∀ (o v : Nat) (x : UInt64), (⟨0, o, 8, .var v⟩ : Write) ∈ lane.words →
      g v = x.toBitVec → (Sym.load 0 o 8).eval (lane.envAt k g st.data) = x.toBitVec := by
    intro o v x hw hv
    have := cut_word hA hw (x := x.toNat) (by show (g v).toNat = _; rw [hv]; rfl)
      (by have := x.toBitVec.isLt; exact this)
    rw [load_word (b := (lane.envAt k g st.data).base 0) rfl this, Arith.Put.lane_eval]
  have hmul : ((Sym.bin .mul .W64 (.var 49) (.lit 8)).eval (lane.envAt k g st.data)).toNat =
      8 * (j / 64) := by
    show (BinOp.apply .mul .W64 (g 49) (BitVec.ofNat 64 8)).toNat = _
    rw [h49]
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_mul,
      BitVec.toNat_ofNat]
    omega
  show (lane.envAt k g st.data).load 0 (200 + _) 8 = _
  rw [hmul]
  rcases (show j / 64 = 0 ∨ j / 64 = 1 ∨ j / 64 = 2 by omega) with hq | hq | hq <;> rw [hq]
  · exact hc 200 53 _ (by simp [lane, mkCut, copyWords]) hl.w0
  · exact hc 208 54 _ (by simp [lane, mkCut, copyWords]) hl.w1
  · exact hc 216 55 _ (by simp [lane, mkCut, copyWords]) hl.w2

/-- **The bit and the cell; `ensure(t)`**: from `lane` to `ens`, the word `wordOf (word_bit(w, j))`
at `528(%rsp)`, `used` stored. -/
theorem lane_ens (hp : Placed code k) (H : BPre X) (L : LoopAt X nbits bb w j)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH lane (PLn X j) g st) :
    Eventually (step1 Host.exe) (AtP k X ens (PN X fr)) st := by
  obtain ⟨⟨hg, -, -⟩, h49⟩ := hA.p
  have hl := L.lgh hg
  have hj : j < 192 := by have := L.jlt; have := L.nb; omega
  have hc : X.t < 2 ^ 28 := H.tlt
  have htj : X.t = bb + j := L.t
  refine hA.walk hp wLn ⟨trivial, trivial⟩ ⟨fun st' hl' ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl'
  -- The new ghosts: the bit's word's lanes, the cell, `used`.
  have e : ∀ i, gOf (σE wLn.S0) (lane.envAt k g st.data) i =
      (sv [(30, bitT), (31, .lit 0), (32, .lit 0), (33, cellT), (47, usedT)] i).eval
        (lane.envAt k g st.data) := fun i ↦ by rw [gOf, ok_E_vals]
  have hu : X.d.s.seg.used < 2 ^ 64 := FrameAddress.wordAt_lt H.on.held.full.seg.used
  have h30 : gOf (σE wLn.S0) (lane.envAt k g st.data) 30 = X.v.c0.lane.toBitVec := by
    rw [e]
    simp only [sv, List.lookup, show (30 == 30) = true from rfl, Option.getD_some, bitT]
    rw [bit_eval hl.j (lane_word L hA hg h49), L.v]
    apply BitVec.eq_of_toNat_eq
    rw [show (wordOf (wordBit w j)).c0.lane.toBitVec.toNat = (wordOf (wordBit w j)).c0.lane.toNat
      from rfl, (bitOf_lanes w j).1, FrameAddress.toNat_ofNat_lt (by
        have : wordBit w j < 2 := by unfold wordBit; exact Nat.mod_lt _ (by decide)
        omega)]
    unfold wordBit
    rcases (show j / 64 = 0 ∨ j / 64 = 1 ∨ j / 64 = 2 by omega) with hq | hq | hq <;>
      simp [hq]
  have h31 : gOf (σE wLn.S0) (lane.envAt k g st.data) 31 = X.v.c1.lane.toBitVec := by
    rw [e]; apply BitVec.eq_of_toNat_eq; rw [show X.v.c1.lane.toBitVec.toNat = X.v.c1.lane.toNat
      from rfl, H.v1]; rfl
  have h32 : gOf (σE wLn.S0) (lane.envAt k g st.data) 32 = X.v.c2.lane.toBitVec := by
    rw [e]; apply BitVec.eq_of_toNat_eq; rw [show X.v.c2.lane.toBitVec.toNat = X.v.c2.lane.toNat
      from rfl, H.v2]; rfl
  have h33 : gOf (σE wLn.S0) (lane.envAt k g st.data) 33 = BitVec.ofNat 64 X.t := by
    rw [e, htj]; exact cell_eval hl.bb hl.j
  have h47 : gOf (σE wLn.S0) (lane.envAt k g st.data) 47 =
      BitVec.ofNat 64 (max X.d.s.seg.used (X.t + 1)) := by
    rw [e, htj]; exact usedT_eval hl.bb hl.j hg.used (by omega) hu
  have hg' : Gh X (gOf (σE wLn.S0) (lane.envAt k g st.data)) := by
    refine hg.of_eq (fun i hi ↦ ?_) H.ex
    by_cases h3 : i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33
    · rcases h3 with rfl | rfl | rfl | rfl
      · exact h30.trans hg.v0.symm
      · exact h31.trans hg.v1.symm
      · exact h32.trans hg.v2.symm
      · exact h33.trans hg.t.symm
    · have h47' : i ≠ 47 := by
        rcases (show i ∈ keptGh ∨ 50 ≤ i from hi) with hi | hi
        · intro h; subst h; simp [keptGh] at hi
        · omega
      rw [e]
      simp only [sv, List.lookup, beq_eq_false_iff_ne.2 (show i ≠ 30 by omega),
        beq_eq_false_iff_ne.2 (show i ≠ 31 by omega), beq_eq_false_iff_ne.2 (show i ≠ 32 by omega),
        beq_eq_false_iff_ne.2 (show i ≠ 33 by omega), beq_eq_false_iff_ne.2 h47', Option.getD_none]
      rfl
  exact .done _ (ens_leaf H.toLPre (A := lane) (B := ens) (limF := [(0, 536, 560)]) rfl rfl
    ⟨rfl, rfl, rfl⟩ rfl
    (by simp [ens, mkCut, usedW]) hA (fun h ↦ h.1) ok_LE.1 ok_LE.2 (by decide) hg' h47 hm hpc)

end

end ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body
