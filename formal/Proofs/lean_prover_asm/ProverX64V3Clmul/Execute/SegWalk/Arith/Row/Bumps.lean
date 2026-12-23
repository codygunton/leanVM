module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Leaf

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: `bump`'s values and writes

- `add32_1`, `add8_1`, `trunc32`, `cntS_eval`, `countsS_eval`, `nbumpS_eval`: the values the
  bump's leaves store, as numbers;
- `inLim_range`: a byte of a leaf's write range as an address range;
- `patch_*`: memory halfway through a leaf, its last byte's write undone (`patch`), so that two
  writes to the segment apply one after the other;
- `SegHeld.bumpOwn`: an own cell's count, `counts` and `nbump` raised in one leaf.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads (low32_ofNat ult32 eq32)
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

/-! ## Values -/

theorem add32_1 {a : Nat} (ha : a + 1 < 2 ^ 32) :
    BinOp.apply .add .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (a + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, Sym.low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

theorem add8_1 {a : Nat} (ha : a + 1 < 2 ^ 8) :
    BinOp.apply .add .W8 (BitVec.ofNat 64 a) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (a + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, Sym.low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

theorem trunc32 {a : Nat} (ha : a < 2 ^ 32) :
    UnOp.apply .trunc .W32 (BitVec.ofNat 64 a) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, Sym.low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

variable [Kraken.Labels]

/-- The cell's count plus one (`u32`). -/
theorem cntS_eval {env : Env} {x : Nat} (hx : (Sym.load 3 24 4).eval env = BitVec.ofNat 64 x)
    (h1 : x + 1 < 2 ^ 32) : cntS.eval env = BitVec.ofNat 64 (x + 1) := by
  have hx' : env.load 3 24 4 = BitVec.ofNat 64 x := hx
  simp only [cntS, Sym.eval, hx', add32_1 h1]

/-- `counts = max(counts, count + 1)` (`u32`). -/
theorem countsS_eval {env : Env} {x c : Nat} (hx : (Sym.load 3 24 4).eval env = BitVec.ofNat 64 x)
    (hc : (Sym.load 1 260 4).eval env = BitVec.ofNat 64 c) (h1 : x + 1 < 2 ^ 32) (hcl : c < 2 ^ 32) :
    (Sym.un .trunc .W32 countsS).eval env = BitVec.ofNat 64 (max c (x + 1)) := by
  have hc' : env.load 1 260 4 = BitVec.ofNat 64 c := hc
  have hcnt := cntS_eval hx h1
  simp only [countsS, Sym.eval, SBool.eval, hcnt, hc',
    ult32 (low32_ofNat _) (low32_ofNat _) h1 hcl, eq32 (low32_ofNat _) (low32_ofNat _) h1 hcl]
  split
  · next h =>
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    simp only [decide_eq_false_iff_not] at h
    rw [Nat.max_eq_right (by omega), trunc32 h1]
  · next h =>
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    simp only [decide_eq_false_iff_not, not_and, Decidable.not_not] at h
    rw [Nat.max_eq_left (by omega), trunc32 hcl]

/-- `nbump + 1` (`u8`). -/
theorem nbumpS_eval {env : Env} {b : Nat} (hb : (Sym.load 1 265 1).eval env = BitVec.ofNat 64 b)
    (h1 : b + 1 < 2 ^ 8) : nbumpW.v.eval env = BitVec.ofNat 64 (b + 1) := by
  have hb' : env.load 1 265 1 = BitVec.ofNat 64 b := hb
  simp only [nbumpW, Sym.eval, hb', add8_1 h1]

omit [Kraken.Labels] in
/-- **A byte of a leaf's write range**, as an address range of its region. -/
theorem inLim_range {env : Env} {l : List (Nat × Nat × Nat)} {a : BitVec 64}
    (ha : InLim env l a) :
    ∃ q ∈ l, InRange (env.base q.1 + BitVec.ofNat 64 q.2.1) (q.2.2 - q.2.1) a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  refine ⟨q, hq, ?_⟩
  rw [Env.base_eq hb]
  have e : (b + BitVec.ofNat 64 q.2.1).toNat = b.toNat + q.2.1 :=
    toNat_add_of_lt (by have := a.isLt; omega)
  unfold InRange
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, e]; omega), e]
  omega

/-! ## Memory halfway through a leaf -/

omit [Kraken.Labels] in
theorem patch_in {d d' : DataMem} {a p : BitVec 64} {n : Nat} (hp : InRange a n p) :
    (SegWalk.patch d d' a n).get? p = d.get? p := by
  rw [SegWalk.patch_get]; simp [hp]

omit [Kraken.Labels] in
theorem patch_out {d d' : DataMem} {a p : BitVec 64} {n : Nat} (hp : ¬ InRange a n p) :
    (SegWalk.patch d d' a n).get? p = d'.get? p :=
  SegWalk.patch_off hp

omit [Kraken.Labels] in
theorem patch_kept {d d' : DataMem} {a : BitVec 64} {n : Nat} (hk : Kept d d') :
    Kept d (SegWalk.patch d d' a n) ∧ Kept (SegWalk.patch d d' a n) d' := by
  constructor
  · intro p hp
    by_cases h : InRange a n p
    · rw [patch_in h]; exact hp
    · rw [patch_out h]; exact hk p hp
  · intro p hp
    by_cases h : InRange a n p
    · rw [patch_in h] at hp; exact hk p hp
    · rw [patch_out h] at hp; exact hp

variable {σ : RtState} {d d' : DataMem} {sa : BitVec 64} {h : SegHdrs} {s : SegMem GPow}
  {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr} {tb : Option GPowHdr}

/-- **An own cell's count, `counts` and `nbump` raised** in one run: memory changed on the
footprint only in those bytes, which hold the new values. -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.SegHeld.bumpOwn (H : SegHeld σ d sa h s pg pgt ga n gh tb) (hk : Kept d d') {c : Nat}
    (hc : s.own c = true) (hcn : c < pageCells * n)
    (hag : ∀ p, Foot sa h s pg pgt ga n gh tb p → ¬ InRange (cellAddr pg c + 24#64) 4 p →
      ¬ InRange (sa + 260#64) 4 p → ¬ InRange (sa + 265#64) 1 p → d'.get? p = d.get? p)
    (hcnt : WordAt d' (cellAddr pg c + 24#64) 4 ((s.mem.cells c).count + 1))
    (hcts : WordAt d' (sa + 260#64) 4 (max s.seg.counts ((s.mem.cells c).count + 1)))
    (hnb : WordAt d' (sa + 265#64) 1 (s.seg.nbump + 1)) :
    SegHeld σ d' sa h
      { s with
        mem := s.mem.setCell c { s.mem.cells c with count := (s.mem.cells c).count + 1 }
        seg.counts := max s.seg.counts ((s.mem.cells c).count + 1)
        seg.nbump := s.seg.nbump + 1 } pg pgt ga n gh tb := by
  have hnwS : NoWrap sa segBytes := H.disj.1 _ List.mem_cons_self
  -- The cell's count and `counts` lie apart from `nbump`'s byte.
  have hcS : ∀ p, InRange (sa + 260#64) 4 p → ¬ InRange (sa + 265#64) 1 p := fun p h1 h2 ↦ by
    have e1 := (nw_sub (o := 260) (len := 4) hnwS (by decide) (by decide)).2
    have e2 := (nw_sub (o := 265) (len := 1) hnwS (by decide) (by decide)).2
    have n1 := (nw_sub (o := 260) (len := 4) hnwS (by decide) (by decide)).1
    have n2 := (nw_sub (o := 265) (len := 1) hnwS (by decide) (by decide)).1
    rw [inRange_toNat n1] at h1; rw [inRange_toNat n2] at h2
    rw [e1] at h1; rw [e2] at h2
    omega
  obtain ⟨-, -, hj⟩ := cellAddr_toNat H hcn
  have hpm := page_mem (sa := sa) (ga := ga) (pgt := pgt) (pg := pg) (h := h) (gh := gh) hj s.mem.g
  have hpm' := (List.mem_cons.mp hpm).resolve_left fun e ↦ by
    have : cellBytes * pageCells = segBytes := congrArg Prod.snd e
    exact absurd this (by decide)
  have hapP : Apart sa segBytes (pg (c / pageCells)) (cellBytes * pageCells) :=
    (List.pairwise_cons.mp H.disj.2).1 _ hpm'
  have hnwP : NoWrap (pg (c / pageCells)) (cellBytes * pageCells) := H.disj.1 _ hpm
  have hm := Nat.mod_lt c (show 0 < pageCells by decide)
  -- The cell's count is not `nbump`'s byte.
  have hcN : ∀ p, InRange (cellAddr pg c + 24#64) 4 p → ¬ InRange (sa + 265#64) 1 p :=
    fun p h1 h2 ↦ by
      have hc1 : InRange (pg (c / pageCells)) (cellBytes * pageCells) p := by
        have e : cellAddr pg c + 24#64 =
            pg (c / pageCells) + BitVec.ofNat 64 (cellBytes * (c % pageCells) + 24) := by
          rw [BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
        rw [e] at h1
        exact inRange_of_off hnwP (by unfold cellBytes pageCells at *; omega) h1
      exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnwS hnwP hapP
        (inRange_of_off (o := 265) (k := 1) hnwS (by decide) h2) hc1
  set dm := SegWalk.patch d d' (sa + 265#64) 1
  obtain ⟨hk1, hk2⟩ := patch_kept (a := sa + 265#64) (n := 1) hk
  have H1 := H.countOwn hk1 hc hcn
    (fun p hf hn1 hn2 ↦ by
      by_cases hin : InRange (sa + 265#64) 1 p
      · exact patch_in hin
      · rw [patch_out hin]; exact hag p hf hn1 hn2 hin)
    (hcnt.of_agree fun i hi ↦ patch_out (hcN _ (inRange_off0 hi)))
    (hcts.of_agree fun i hi ↦ patch_out (hcS _ (inRange_off0 hi)))
  exact H1.nbumpInc hk2 (fun p hp ↦ (patch_out hp).symm) hnb

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Row
