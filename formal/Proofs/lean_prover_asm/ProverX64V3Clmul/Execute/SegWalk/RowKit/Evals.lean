module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Call
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Arith
public import ProverX64V3Clmul.Execute.SegWalk.Callee.ReadK.SetOver
public import ProverX64V3Clmul.Pool.Fixups.Common
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Bump
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Model
import ProverAsm.Model.Segments.MemInv

/-!
# An opcode handler's row piece (x86-64): values and facts for any row piece

The values the row's leaves store as numbers (`trunc32`, `mul8_ofNat`, `cntS_eval`, `usedS_eval`,
...), a leaf's write ranges as address ranges (`inLim_range`, `inLim_one`), memory halfway through
a leaf (`patch_*`), the own and page tests (`own_evals`), and `Segment::over`'s model and overlay
cell (`over_*`, `OverAt`), shared by the bump (`RowKit.Bump`) and the drain and push.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads (SegLoads low32_ofNat ult32 eq32 below_eval past_eval page_eval add1_64 ult64
  eq64)
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- No facts on the tables. -/
def anyE : RtState → SegHdrs → Option GPowHdr → Prop := fun _ _ _ ↦ True

/-- An overlay bucket of the tables `h` holds cell `c`, its cell at `x`. -/
def OverAt (h : SegHdrs) (c : Nat) (x : BitVec 64) : Prop :=
  ∃ i ≤ h.x.over.mask, (h.x.over.ctrl i).toNat < 0x80 ∧ h.x.over.key i = c ∧
    x = bucketAt h.x.overCtrl i + 8#64

end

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

theorem mul8_ofNat (j : Nat) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (8 * j) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, Sym.low, Width.bits, BitVec.setWidth_eq, BitVec.toNat_mul,
    BitVec.toNat_ofNat]
  omega

theorem mul1_ofNat (j : Nat) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 1) = BitVec.ofNat 64 j := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, Sym.low, Width.bits, BitVec.setWidth_eq, BitVec.toNat_mul,
    BitVec.toNat_ofNat]
  omega

/-! ## Write ranges and memory halfway through a leaf -/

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

/-- **A write range of a region** as an address range. -/
theorem inLim_one {env : Env} {j lo hi sz : Nat} {b : BitVec 64}
    (hb : env.regions[j]? = some (b, sz)) (hnw : NoWrap b sz) (hhi : hi ≤ sz) {a : BitVec 64}
    (ha : InLim env [(j, lo, hi)] a) : InRange (b + BitVec.ofNat 64 lo) (hi - lo) a := by
  obtain ⟨q, hq, b', sz', hb', h1, h2⟩ := ha
  rw [List.mem_singleton] at hq
  subst hq
  rw [hb] at hb'
  simp only [Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  dsimp only at h1 h2
  have e : (b + BitVec.ofNat 64 lo).toNat = b.toNat + lo := by
    unfold NoWrap at hnw
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by unfold NoWrap at *; rw [e]; omega), e]
  omega

theorem patch_in {d d' : DataMem} {a p : BitVec 64} {n : Nat} (hp : InRange a n p) :
    (SegWalk.patch d d' a n).get? p = d.get? p := by
  rw [SegWalk.patch_get]; simp [hp]

theorem patch_out {d d' : DataMem} {a p : BitVec 64} {n : Nat} (hp : ¬ InRange a n p) :
    (SegWalk.patch d d' a n).get? p = d'.get? p :=
  SegWalk.patch_off hp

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

/-! ## The model -/

theorem over_segOwn {T : Type} (s : SegMem T) (c : Nat) : (s.over c).2.seg.own = s.seg.own := by
  unfold SegMem.over
  cases s.foreign c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    split <;> rfl

theorem over_seg_pending {T : Type} (s : SegMem T) (c : Nat) :
    (s.over c).2.seg.pending = s.seg.pending ∧ (s.over c).2.seg.nbump = s.seg.nbump ∧
      (s.over c).2.mem = s.mem := by
  unfold SegMem.over
  cases s.foreign c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;>
    exact ⟨rfl, rfl, rfl⟩

theorem over_ensure_fst {T : Type} (s : SegMem T) {c : Nat} (h : s.own c = false) (i : Nat) :
    ((s.ensure i).over c).1 = (s.over c).1 := by
  rw [SegMem.over_fst _ (show (s.ensure i).own c = false from h), SegMem.over_fst _ h]
  rfl

/-- The pending counts' block, with room: a block of the tables. -/
theorem pend_block {hc : SegHdrs} {n : Nat} (hlt : n < hc.x.pending.cap.toNat) :
    (hc.x.pending.ptr, 8 * hc.x.pending.cap.toNat) ∈ hc.blocks := by
  have hcap : hc.x.pending.cap ≠ 0#64 := fun e ↦ by rw [e] at hlt; simp at hlt
  rw [SegVec.blocks_split .pending hc]
  simp [SegVec.hdr, SegVec.size, VecHdr.block, hcap]

section

variable [Kraken.Labels]

/-- `nbump`'s byte, `trunc8 (zext8 nbump)`. -/
theorem nbByte_eval {env : Env} {b : Nat} (h37 : env.vars 37 = BitVec.ofNat 64 b) (hb : b < 2 ^ 8) :
    (Sym.un .trunc .W8 (.un (.zext .W8) .W32 (.var 37))).eval env = BitVec.ofNat 64 b := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sym.eval, h37, UnOp.apply, ext, Sym.low, Width.bits, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  omega

/-- `len + 1` at 64 bits. -/
theorem len1_eval {env : Env} {a : Nat} (h36 : env.vars 36 = BitVec.ofNat 64 a) :
    (Sym.bin .add .W64 (.var 36) (.lit 1)).eval env = BitVec.ofNat 64 (a + 1) := by
  simp only [Sym.eval, h36]; exact add1_64 a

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

/-- **A write of the cell's count plus one** (`u32`), as `cntS` or a code's other form of it. -/
@[expose] def CntOk (v : Sym) : Prop :=
  ∀ (env : Env) (x : Nat), (Sym.load 3 24 4).eval env = BitVec.ofNat 64 x → x + 1 < 2 ^ 32 →
    v.eval env = BitVec.ofNat 64 (x + 1)

/-- **A write of `counts = max(counts, count + 1)`** (`u32`), as `trunc32 countsS` or a code's
other form of it. -/
@[expose] def CountsOk (v : Sym) : Prop :=
  ∀ (env : Env) (x c : Nat), (Sym.load 3 24 4).eval env = BitVec.ofNat 64 x →
    (Sym.load 1 260 4).eval env = BitVec.ofNat 64 c → x + 1 < 2 ^ 32 → c < 2 ^ 32 →
    v.eval env = BitVec.ofNat 64 (max c (x + 1))

theorem cntS_ok : CntOk cntS := fun _ _ hx h1 ↦ cntS_eval hx h1

theorem countsS_ok : CountsOk (.un .trunc .W32 countsS) := fun _ _ _ hx hc h1 hcl ↦
  countsS_eval hx hc h1 hcl

/-- `nbump + 1` (`u8`). -/
theorem nbumpS_eval {env : Env} {b : Nat} (hb : (Sym.load 1 265 1).eval env = BitVec.ofNat 64 b)
    (h1 : b + 1 < 2 ^ 8) : nbumpW.v.eval env = BitVec.ofNat 64 (b + 1) := by
  have hb' : env.load 1 265 1 = BitVec.ofNat 64 b := hb
  simp only [nbumpW, Sym.eval, hb', add8_1 h1]

/-- The cell's `u32`, `trunc32 ac`. -/
theorem acByte_eval {env : Env} {a : Nat} (h30 : env.vars 30 = BitVec.ofNat 64 a) (ha : a < 2 ^ 32) :
    (Sym.un .trunc .W32 (.var 30)).eval env = BitVec.ofNat 64 a := by
  simp only [Sym.eval, h30]; exact trunc32 ha

/-- The cell's `u32`, `trunc32 x`, of a value `x` whose low 32 bits are the cell (a 4-byte frame
slot's 8-byte load). -/
theorem trunc_eval_of {env : Env} {x : Sym} {a : Nat}
    (hx : NativeRustcX64.Sym.low .W32 (x.eval env) = BitVec.ofNat 32 a) (ha : a < 2 ^ 32) :
    (Sym.un .trunc .W32 x).eval env = BitVec.ofNat 64 a := by
  have h2 := congrArg BitVec.toNat hx
  simp only [Sym.low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h2
  apply BitVec.eq_of_toNat_eq
  simp only [Sym.eval, UnOp.apply, ext, Sym.low, Width.bits, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  omega

/-- `used = max(used, ac + 1)`, as `cmova` forms it. -/
theorem usedS_eval {env : Env} {u ac : Nat} (h30 : env.vars 30 = BitVec.ofNat 64 ac)
    (hu : (Sym.load 1 248 8).eval env = BitVec.ofNat 64 u) (hul : u < 2 ^ 64)
    (hac : ac + 1 < 2 ^ 64) : usedS.eval env = BitVec.ofNat 64 (max u (ac + 1)) := by
  have h1 : ac1S.eval env = BitVec.ofNat 64 (ac + 1) := by
    simp only [ac1S, Sym.eval, h30]; exact add1_64 ac
  have hu' : env.load 1 248 8 = BitVec.ofNat 64 u := hu
  simp only [usedS, Sym.eval, SBool.eval, h1, hu', ult64 hac hul, eq64 hac hul]
  split
  · next hc =>
    simp at hc
    rw [Nat.max_eq_right (by omega)]
  · next hc =>
    simp at hc
    rw [Nat.max_eq_left (by omega)]

/-- **The own test's conditions**, as numbers, the code's `u32` of the cell `x` (`ESI`): its low
32 bits the cell. `x` is ghost 30 where the code loads the cell from an 8-byte slot, or the 8-byte
load of a slot whose low 4 bytes alone are the cell. -/
theorem own_evals_of {env : Env} {hc : SegHdrs} {sc : SegMem GPow} {pgt : BitVec 64} {n ac : Nat}
    (L : SegLoads env hc sc pgt n) {x : Sym}
    (hx : NativeRustcX64.Sym.low .W32 (x.eval env) = BitVec.ofNat 32 ac) (hac : ac < 2 ^ 32) :
    (SBool.and (.not (.cmp .ult .W32 (.load 1 224 4) x))
        (.not (.cmp .eq .W32 (.load 1 224 4) x))).eval env = decide (ac < sc.seg.own.1.1) ∧
      (SBool.cmp .ult .W32 x (.load 1 228 4)).eval env = decide (ac < sc.seg.own.1.2) ∧
      (SBool.and (.not (.cmp .ult .W32 (.load 1 232 4) x))
        (.not (.cmp .eq .W32 (.load 1 232 4) x))).eval env = decide (ac < sc.seg.own.2.1) ∧
      (SBool.not (.cmp .ult .W32 x (.load 1 236 4))).eval env = decide (sc.seg.own.2.2 ≤ ac) := by
  obtain ⟨l1, l2, l3, l4, -, -, -, -, -, -, -, -, b1, b2, b3, b4, -, -⟩ := L
  refine ⟨below_eval l1 hx b1 hac, ?_, below_eval l3 hx b3 hac, past_eval l4 hx b4 hac⟩
  simp only [SBool.eval]
  exact ult32 hx (by rw [l2]; exact low32_ofNat _) hac b2

/-- **The own test's conditions and the page test**, as numbers, the cell in ghost 30. -/
theorem own_evals {env : Env} {hc : SegHdrs} {sc : SegMem GPow} {pgt : BitVec 64} {n ac : Nat}
    (L : SegLoads env hc sc pgt n) (h30 : env.vars 30 = BitVec.ofNat 64 ac) (hac : ac < 2 ^ 32) :
    (SBool.and (.not (.cmp .ult .W32 (.load 1 224 4) (.var 30)))
        (.not (.cmp .eq .W32 (.load 1 224 4) (.var 30)))).eval env = decide (ac < sc.seg.own.1.1) ∧
      (SBool.cmp .ult .W32 (.var 30) (.load 1 228 4)).eval env = decide (ac < sc.seg.own.1.2) ∧
      (SBool.and (.not (.cmp .ult .W32 (.load 1 232 4) (.var 30)))
        (.not (.cmp .eq .W32 (.load 1 232 4) (.var 30)))).eval env = decide (ac < sc.seg.own.2.1) ∧
      (SBool.not (.cmp .ult .W32 (.var 30) (.load 1 236 4))).eval env =
        decide (sc.seg.own.2.2 ≤ ac) ∧
      (SBool.not (.cmp .ult .W64 (.bin .shr .W32 (.var 30) (.lit 16)) (.load 1 80 8))).eval env =
        !decide (ac / pageCells < n) := by
  have he : NativeRustcX64.Sym.low .W32 ((Sym.var 30).eval env) = BitVec.ofNat 32 ac := by
    show NativeRustcX64.Sym.low .W32 (env.vars 30) = _
    rw [h30]; exact low32_ofNat ac
  obtain ⟨o1, o2, o3, o4⟩ := own_evals_of L he hac
  obtain ⟨-, -, -, -, -, l6, -, -, -, -, -, -, -, -, -, -, b5, -⟩ := L
  refine ⟨o1, o2, o3, o4, ?_⟩
  · have hp := page_eval (e := .var 30) h30 l6 hac b5
    simp only [SBool.eval] at hp ⊢
    rw [hp]

variable {σ : RtState} {d d' : DataMem} {sa : BitVec 64} {h : SegHdrs} {s : SegMem GPow}
  {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr} {tb : Option GPowHdr}

/-- **A full overlay bucket's cell lies in the overlay's block**: bucket `i`'s cell (its `8` to
`40`) at `o` of a block of the tables. -/
theorem over_cell_in (H : SegHeld σ d sa h s pg pgt ga n gh tb) {i : Nat}
    (hi : i ≤ h.x.over.mask) (hf : (h.x.over.ctrl i).toNat < 0x80) :
    ∃ b ∈ h.blocks, ∃ o, o + 32 ≤ b.2 ∧ bucketAt h.x.overCtrl i + 8#64 = b.1 + BitVec.ofNat 64 o := by
  obtain ⟨g, -, hgm, -, hgc, -, -, mp, hrep, -⟩ := H.full.overGen
  have hm0 : h.x.over.mask ≠ 0 := fun h0 ↦ by
    have e := (hrep.empty (by rw [hgm]; exact h0)).2.2 i (by omega)
    rw [hgc] at e
    rw [e] at hf
    exact absurd hf (by decide)
  have hblk := block_of_dvd (ctrl := h.x.overCtrl) (show 48 % 16 = 0 by decide) hm0
  have hqB : (h.x.overCtrl - BitVec.ofNat 64 (48 * (h.x.over.mask + 1)),
      48 * (h.x.over.mask + 1) + h.x.over.mask + 1 + 16) ∈ h.blocks := by
    rw [blocks_over h]
    show _ ∈ overBefore h ++ HashTable.block 48 h.x.overCtrl h.x.over.mask ++ overAfter h
    rw [hblk]
    simp
  exact ⟨_, hqB, 48 * (h.x.over.mask - i) + 8, by dsimp only; omega, bucket_off hi 8⟩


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

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
