module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Next
public import ProverX64V3Clmul.Pool.Basic
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Arith

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `reads`: the code's arithmetic

The values the reads' walks compute, as numbers: the segment's words they load (`SegLoads`), the
`u32` and `u64` comparisons, the own test's byte (`ownT_apply`), a cell's page (`shr16`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Reads

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (toNat_ofNat_lt wordAt_lt)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

/-! ## Bits -/

theorem low8_replaceLow (x : BitVec 64) (y : BitVec 8) : low .W8 (x.replaceLow y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi8 : i < 8 := hi
  simp only [low, BitVec.replaceLow, BitVec.getLsbD_setWidth]
  change (decide (i < 8) && (decide (i < 64) && ((x.drop 8) ++ y).getLsbD i)) = _
  rw [BitVec.getLsbD_append]
  simp [hi8, show i < 64 by omega]

/-- **The own test's byte**: `setbe` and `setb` merged into bytes, anded, tested. -/
theorem ownT_apply (X Y : BitVec 64) (b1 b2 : Bool) :
    (!(CmpOp.apply .eq .W8 (BinOp.apply .and .W8
      (BinOp.apply .merge .W8 X (if b1 = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
      (BinOp.apply .merge .W8 Y (if b2 = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))
      (BitVec.ofNat 64 0))) = (b1 && b2) := by
  cases b1 <;> cases b2 <;>
    simp only [BinOp.apply, CmpOp.apply, low8_replaceLow, Bool.false_eq_true, ↓reduceIte] <;>
    decide

theorem low32_ofNat (a : Nat) : low .W32 (BitVec.ofNat 64 a) = BitVec.ofNat 32 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- A `u32` comparison of two numbers. -/
theorem ult32 {x y : BitVec 64} {a b : Nat} (hx : low .W32 x = BitVec.ofNat 32 a)
    (hy : low .W32 y = BitVec.ofNat 32 b) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    CmpOp.apply .ult .W32 x y = decide (a < b) := by
  simp only [CmpOp.apply, hx, hy, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb]

theorem eq32 {x y : BitVec 64} {a b : Nat} (hx : low .W32 x = BitVec.ofNat 32 a)
    (hy : low .W32 y = BitVec.ofNat 32 b) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    CmpOp.apply .eq .W32 x y = decide (a = b) := by
  simp only [CmpOp.apply, hx, hy]
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 32 a ≠ BitVec.ofNat 32 b := fun e ↦ h (by
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat] at this
      omega)
    simp [h, this]

/-- A `u64` comparison of two numbers. -/
theorem ult64 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult, toNat_ofNat_lt ha,
    toNat_ofNat_lt hb]

theorem eq64 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e ↦ h (by
      have := congrArg BitVec.toNat e
      rwa [toNat_ofNat_lt ha, toNat_ofNat_lt hb] at this)
    simp [h, this]

/-- **A cell's page**, `c >> 16` at 32 bits. -/
theorem shr16 {a : Nat} (ha : a < 2 ^ 32) :
    BinOp.apply .shr .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 16) =
      BitVec.ofNat 64 (a / pageCells) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, low, Width.bits, shiftCount, shiftMask, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, pageCells]
  norm_num
  omega

/-- `c + 1` at 64 bits. -/
theorem add1_64 (a : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (a + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

/-! ## Loads -/

variable [Kraken.Labels] {env : Env}

/-- **A load of a word in memory.** -/
theorem load_of {r off n v : Nat} {b : BitVec 64} (hb : env.base r = b)
    (hw : WordAt env.mem0 (b + BitVec.ofNat 64 off) n v) :
    (Sym.load r off n).eval env = BitVec.ofNat 64 v := by
  show env.load r off n = _
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb, hw.2]

variable {σ : RtState} {sa : BitVec 64} {h : SegHdrs} {s : SegMem GPow} {pg : Nat → BitVec 64}
  {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr} {tb : Option GPowHdr}

/-- **The segment's words the reads load**, the segment region 1 of `env`. -/
structure SegLoads (env : Env) (h : SegHdrs) (s : SegMem GPow) (pgt : BitVec 64) (n : Nat) :
    Prop where
  lo1 : (Sym.load 1 224 4).eval env = BitVec.ofNat 64 s.seg.own.1.1
  hi1 : (Sym.load 1 228 4).eval env = BitVec.ofNat 64 s.seg.own.1.2
  lo2 : (Sym.load 1 232 4).eval env = BitVec.ofNat 64 s.seg.own.2.1
  hi2 : (Sym.load 1 236 4).eval env = BitVec.ofNat 64 s.seg.own.2.2
  pgt : (Sym.load 1 72 8).eval env = BitVec.ofNat 64 pgt.toNat
  pages : (Sym.load 1 80 8).eval env = BitVec.ofNat 64 n
  used : (Sym.load 1 248 8).eval env = BitVec.ofNat 64 s.seg.used
  counts : (Sym.load 1 260 4).eval env = BitVec.ofNat 64 s.seg.counts
  nbump : (Sym.load 1 265 1).eval env = BitVec.ofNat 64 s.seg.nbump
  pcap : (Sym.load 1 48 8).eval env = BitVec.ofNat 64 h.x.pending.cap.toNat
  pptr : (Sym.load 1 56 8).eval env = BitVec.ofNat 64 h.x.pending.ptr.toNat
  plen : (Sym.load 1 64 8).eval env = BitVec.ofNat 64 s.seg.pending.size
  /-- The bounds the code's widths keep. -/
  lt : s.seg.own.1.1 < 2 ^ 32 ∧ s.seg.own.1.2 < 2 ^ 32 ∧ s.seg.own.2.1 < 2 ^ 32 ∧
    s.seg.own.2.2 < 2 ^ 32 ∧ n < 2 ^ 64 ∧ s.seg.used < 2 ^ 64 ∧ s.seg.counts < 2 ^ 32 ∧
    s.seg.nbump < 2 ^ 8 ∧ s.seg.pending.size ≤ h.x.pending.cap.toNat

theorem segLoads (H : SegHeld σ env.mem0 sa h s pg pgt ga n gh tb) (hb : env.base 1 = sa) :
    SegLoads env h s pgt n := by
  have F := H.full
  have A := F.seg
  have w := fun {off k v : Nat} (hw : WordAt env.mem0 (sa + BitVec.ofNat 64 off) k v) ↦
    load_of (r := 1) hb hw
  obtain ⟨hcap, hptr, hlen, hle⟩ := A.pending
  have e56 : sa + 48#64 + 8#64 = sa + 56#64 := by rw [BitVec.add_assoc]; rfl
  have e64 : sa + 48#64 + 16#64 = sa + 64#64 := by rw [BitVec.add_assoc]; rfl
  rw [e56] at hptr
  rw [e64] at hlen
  exact ⟨w A.own.1, w A.own.2.1, w A.own.2.2.1, w A.own.2.2.2, w F.pages.1, w F.pages.2, w A.used,
    w A.counts, w F.nbump, w hcap, w hptr, w hlen,
    ⟨by simpa using wordAt_lt A.own.1, by simpa using wordAt_lt A.own.2.1,
      by simpa using wordAt_lt A.own.2.2.1, by simpa using wordAt_lt A.own.2.2.2,
      by simpa using wordAt_lt F.pages.2, by simpa using wordAt_lt A.used,
      by simpa using wordAt_lt A.counts, by simpa using wordAt_lt F.nbump, hle⟩⟩

/-! ## The reads' tests -/

variable {a b e : Sym} {lo hi c : Nat}

/-- **The own test**: `lo ≤ c` (`setbe`) and `c < hi` (`setb`), merged into bytes and anded. -/
theorem ownT_eval (x y : Sym) (ha : a.eval env = BitVec.ofNat 64 lo)
    (hb : b.eval env = BitVec.ofNat 64 hi) (he : low .W32 (e.eval env) = BitVec.ofNat 32 c)
    (hlo : lo < 2 ^ 32) (hhi : hi < 2 ^ 32) (hc : c < 2 ^ 32) :
    (SBool.not (.cmp .eq .W8 (.bin .and .W8
      (.bin .merge .W8 x (.ite (.or (.cmp .ult .W32 a e) (.cmp .eq .W32 a e)) (.lit 1) (.lit 0)))
      (.bin .merge .W8 y (.ite (.cmp .ult .W32 e b) (.lit 1) (.lit 0)))) (.lit 0))).eval env =
      (decide (lo ≤ c) && decide (c < hi)) := by
  have hla : low .W32 (a.eval env) = BitVec.ofNat 32 lo := by rw [ha]; exact low32_ofNat lo
  have hlb : low .W32 (b.eval env) = BitVec.ofNat 32 hi := by rw [hb]; exact low32_ofNat hi
  have e1 := ult32 hla he hlo hc
  have e2 := eq32 hla he hlo hc
  have e3 := ult32 he hlb hc hhi
  simp only [SBool.eval, Sym.eval, e1, e2, e3]
  rw [ownT_apply]
  by_cases h1 : lo < c <;> by_cases h2 : lo = c <;> by_cases h3 : c < hi <;>
    simp [h1, h2, h3] <;> omega

/-- **`c` below a range** that starts at `lo`: `lo > c`. -/
theorem below_eval (ha : a.eval env = BitVec.ofNat 64 lo)
    (he : low .W32 (e.eval env) = BitVec.ofNat 32 c) (hlo : lo < 2 ^ 32) (hc : c < 2 ^ 32) :
    (SBool.and (.not (.cmp .ult .W32 a e)) (.not (.cmp .eq .W32 a e))).eval env =
      decide (c < lo) := by
  simp only [SBool.eval]
  rw [ult32 (by rw [ha]; exact low32_ofNat lo) he hlo hc,
    eq32 (by rw [ha]; exact low32_ofNat lo) he hlo hc]
  by_cases h1 : lo < c <;> by_cases h2 : lo = c <;> simp [h1, h2] <;> omega

/-- **`c` past a range** that ends at `hi`. -/
theorem past_eval (hb : b.eval env = BitVec.ofNat 64 hi)
    (he : low .W32 (e.eval env) = BitVec.ofNat 32 c) (hhi : hi < 2 ^ 32) (hc : c < 2 ^ 32) :
    (SBool.not (.cmp .ult .W32 e b)).eval env = decide (hi ≤ c) := by
  simp only [SBool.eval]
  rw [ult32 he (by rw [hb]; exact low32_ofNat hi) hc hhi]
  by_cases h : c < hi
  · simp [h]
  · simp [h]; omega

/-- **The page test**, `c >> 16 < n`. -/
theorem page_eval (hv : e.eval env = BitVec.ofNat 64 c) (ha : a.eval env = BitVec.ofNat 64 n)
    (hc : c < 2 ^ 32) (hn : n < 2 ^ 64) :
    (SBool.cmp .ult .W64 (.bin .shr .W32 e (.lit 16)) a).eval env = decide (c / pageCells < n) := by
  simp only [SBool.eval, Sym.eval, hv, ha]
  rw [shr16 hc, ult64 (by unfold pageCells; omega) hn]

/-- **`used = max(used, c + 1)`**, as `cmova` computes it. -/
theorem usedS_eval {v u : Nat} (hv : env.vars v = BitVec.ofNat 64 c)
    (hu : (Sym.load 1 248 8).eval env = BitVec.ofNat 64 u) (hc : c + 1 < 2 ^ 64) (hu' : u < 2 ^ 64) :
    (usedS v).eval env = BitVec.ofNat 64 (max u (c + 1)) := by
  have h1 : (a1 v).eval env = BitVec.ofNat 64 (c + 1) := by
    simp only [a1, Sym.eval, hv]; exact add1_64 c
  have hu2 : env.load 1 248 8 = BitVec.ofNat 64 u := hu
  simp only [usedS, Sym.eval, SBool.eval, h1, hu2, ult64 hc hu', eq64 hc hu']
  by_cases h : c + 1 < u <;> by_cases h' : c + 1 = u <;> simp [h, h'] <;> (congr 1; omega)

/-- **The page table's slot of `c`'s page**, `pgt + 8 (c >> 16)`. -/
theorem slotA_eval {v : Nat} {pgt : BitVec 64} (hv : env.vars v = BitVec.ofNat 64 c)
    (hp : (Sym.load 1 72 8).eval env = BitVec.ofNat 64 pgt.toNat) (hc : c < 2 ^ 32) :
    (slotA v).eval env = pgt + BitVec.ofNat 64 (8 * (c / pageCells)) := by
  have hq : c / pageCells < 2 ^ 32 := by unfold pageCells; omega
  have hp2 : env.load 1 72 8 = BitVec.ofNat 64 pgt.toNat := hp
  simp only [slotA, eval_mkAdd64, eval_mkBin, hiS, Sym.eval, hv, hp2, shr16 hc]
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have : BinOp.apply .mul .W64 (BitVec.ofNat 64 (c / pageCells)) (BitVec.ofNat 64 8) =
      BitVec.ofNat 64 (8 * (c / pageCells)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq, BitVec.toNat_mul,
      BitVec.toNat_ofNat]
    omega
  rw [this, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- **A cell's offset in its page**, `32 (c % 2^16)`. -/
theorem offS_eval {v : Nat} (hv : env.vars v = BitVec.ofNat 64 c) :
    (offS v).eval env = BitVec.ofNat 64 (cellBytes * (c % pageCells)) := by
  apply BitVec.eq_of_toNat_eq
  have hm := Nat.mod_lt c (show 0 < 65536 by decide)
  simp only [offS, Sym.eval, hv, UnOp.apply, BinOp.apply, Sym.bytesOf, ext, low, Width.bits,
    shiftCount, shiftMask, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
    cellBytes, pageCells]
  norm_num
  omega

/-- **An own cell's address**: its page's pointer plus its offset. -/
theorem cellS_eval {v : Nat} {pg : Nat → BitVec 64} (hv : env.vars v = BitVec.ofNat 64 c)
    (hp : (Sym.load 3 0 8).eval env = pg (c / pageCells)) :
    (cellS v).eval env = cellAddr pg c := by
  simp only [cellS, Sym.eval]
  rw [show env.load 3 0 8 = pg (c / pageCells) from hp, offS_eval hv]
  rfl

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Reads
