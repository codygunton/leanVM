module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.ReadK.Terms
public import ProverX64V3Clmul.Execute.SegWalk.Callee.ReadK.SetOver
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.Arith
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Arith
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Model
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Plan
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Shared
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Bump
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Evals
public import ProverX64V3Clmul.Execute.SegWalk.Ranges
public import ProverX64V3Clmul.Execute.LoopEnv

/-!
# `walk::<Segment>::{closure#17}` (x86-64): values and the pending count

The comparisons, page numbers and limbs that the closure's walks compute, `used` raised, the word's `in_k` test, and the machine with
a pending count pushed (`pushed`, `SegHeld.pushBump`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.ReadK

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Execute.SegWalk ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads (cntOver)
open ProverAsm.Model.Execute (Cell CellState inK)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegMem inRange)

@[expose] public section

/-- The machine with the pending count `(nbump, c)` pushed, then `nbump` raised if `bump`. -/
def pushed (T : SegMem GPow) (c : Nat) (bump : Bool) : SegMem GPow :=
  if bump then
    { T with seg.pending := T.seg.pending.push (T.seg.nbump, c), seg.nbump := T.seg.nbump + 1 }
  else { T with seg.pending := T.seg.pending.push (T.seg.nbump, c) }

end

public section

theorem trunc32_toNat (v : BitVec 64) : (UnOp.apply .trunc .W32 v).toNat = v.toNat % 2 ^ 32 := by
  simp only [UnOp.apply, toNat_ext, toNat_low, Width.bits]

theorem toNat_ofNat_toNat (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem ult32_l {a : Nat} (ha : a < 2 ^ 32) (x : BitVec 64) :
    CmpOp.apply .ult .W32 (BitVec.ofNat 64 a) x = decide (a < x.toNat % 2 ^ 32) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt ha]

theorem ult32_r {a : Nat} (ha : a < 2 ^ 32) (x : BitVec 64) :
    CmpOp.apply .ult .W32 x (BitVec.ofNat 64 a) = decide (x.toNat % 2 ^ 32 < a) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt ha]

theorem eq32_l {a : Nat} (ha : a < 2 ^ 32) (x : BitVec 64) :
    CmpOp.apply .eq .W32 (BitVec.ofNat 64 a) x = decide (a = x.toNat % 2 ^ 32) := by
  simp only [CmpOp.apply, low, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt ha]

/-- **Below a range's start** (`seta`): `¬ (a < x) ∧ ¬ (a = x)`. -/
theorem below32 {a : Nat} (ha : a < 2 ^ 32) (x : BitVec 64) :
    ((!CmpOp.apply .ult .W32 (BitVec.ofNat 64 a) x) && !CmpOp.apply .eq .W32 (BitVec.ofNat 64 a) x)
      = decide (x.toNat % 2 ^ 32 < a) := by
  rw [ult32_l ha, eq32_l ha, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

/-- **At or past a range's end** (`setae`). -/
theorem past32 {a : Nat} (ha : a < 2 ^ 32) (x : BitVec 64) :
    (!CmpOp.apply .ult .W32 x (BitVec.ofNat 64 a)) = decide (a ≤ x.toNat % 2 ^ 32) := by
  rw [ult32_r ha, Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

/-- A range's test, `inRange`. -/
theorem inRange_iff (r : Nat × Nat) (c : Nat) :
    inRange r c = (decide (r.1 ≤ c) && decide (c < r.2)) := by
  rw [Bool.eq_iff_iff]
  simp [inRange, Nat.ble_eq, Nat.blt_eq]

/-- A `u32` word is below `2 ^ 32`. -/
theorem lt_of_wordAt4 {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 4 v) : v < 2 ^ 32 :=
  lt_of_lt_of_eq (LoopEnv.lt_of_wordAt h) (by norm_num)

theorem shr16_eq {c : Nat} (hc : c < 2 ^ 32) :
    BinOp.apply .shr .W32 (BitVec.ofNat 64 c) (BitVec.ofNat 64 16) = BitVec.ofNat 64 (c / 65536) := by
  apply BitVec.eq_of_toNat_eq
  have h16 : shiftCount .W32 (BitVec.ofNat 64 16) = 16 := by decide
  simp only [BinOp.apply, h16]
  simp [ext, low, Nat.shiftRight_eq_div_pow]
  omega

theorem mul8_eq (i : Nat) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (8 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq, BitVec.toNat_mul,
    BitVec.toNat_ofNat]
  omega

theorem off32_eq (c : Nat) :
    BinOp.apply .shl .W32 (UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 c)) (BitVec.ofNat 64 5) =
      BitVec.ofNat 64 (32 * (c % 65536)) := by
  apply BitVec.eq_of_toNat_eq
  have h5 : shiftCount .W32 (BitVec.ofNat 64 5) = 5 := by decide
  simp only [BinOp.apply, UnOp.apply, h5]
  simp [ext, low, Nat.shiftLeft_eq]
  omega

theorem ofNat_lane (u : UInt64) : BitVec.ofNat 64 u.toNat = u.toBitVec := by
  apply BitVec.eq_of_toNat_eq; simp

theorem low32_reg (x : BitVec 64) : x.toNat % 2 ^ 32 = (x.setWidth 32).toNat := by
  simp [BitVec.toNat_setWidth]

/-- A `K` is zero exactly where its lane is. -/
theorem k_eq_zero {a : K} : a = 0 ↔ a.lane.toBitVec = 0#64 := by
  cases a with
  | ofLane l =>
    constructor
    · intro h
      have : l = 0 := K.ofLane.inj h
      subst this
      rfl
    · intro h
      have : l = 0 := UInt64.toBitVec_inj.mp h
      subst this
      rfl

/-- **The word in `K`**: the `or` of its upper limbs zero. -/
theorem or_zero_iff (v : E) :
    (v.c2.lane.toBitVec ||| v.c1.lane.toBitVec) = 0#64 ↔ v.c1 = 0 ∧ v.c2 = 0 := by
  rw [k_eq_zero, k_eq_zero]
  constructor
  · intro h
    constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      have := congrArg (·.getLsbD i) h <;> simp_all
  · rintro ⟨h1, h2⟩; rw [h1, h2]; rfl

theorem inK_ok {v : E} (h : v.c1 = 0 ∧ v.c2 = 0) : inK v = .ok v.c0 := by
  unfold inK; simp only [h, and_self, ↓reduceIte]; rfl

theorem inK_err {v : E} (h : ¬ (v.c1 = 0 ∧ v.c2 = 0)) : inK v = .error (.notInK v) := by
  unfold inK; simp only [h, ↓reduceIte]; rfl

/-- The word's `in_k` test: its upper limbs' `or` zero. -/
theorem k_test (v : E) :
    CmpOp.apply .eq .W64 (BinOp.apply .or .W64 v.c2.lane.toBitVec v.c1.lane.toBitVec)
      (BitVec.ofNat 64 0) = decide (v.c1 = 0 ∧ v.c2 = 0) := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  exact or_zero_iff v

theorem setSlot_g (s : SegMem GPow) (x : Nat) (v : Cell) : (s.setSlot x v).mem.g = s.mem.g := by
  unfold SegMem.setSlot; split <;> rfl

/-- An own cell, by its ranges. -/
theorem own_iff (s : SegMem GPow) (x : Nat) : s.own x = true ↔
    (s.seg.own.1.1 ≤ x ∧ x < s.seg.own.1.2) ∨ (s.seg.own.2.1 ≤ x ∧ x < s.seg.own.2.2) := by
  simp only [SegMem.own, inRange_iff,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

theorem ofNat_low32 (x : UInt32) : (BitVec.ofNat 64 x.toNat).toNat % 2 ^ 32 = x.toNat := by
  have := x.toNat_lt
  rw [BitVec.toNat_ofNat]; omega

section
variable [Kraken.Labels] {env : Env} {x : UInt32}

/-- A register's low 32 bits. -/
theorem eval_t32 {r : Reg64} (h : (env.regs r).toNat % 2 ^ 32 = x.toNat) :
    (t32 r).eval env = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  show (UnOp.apply .trunc .W32 (env.regs r)).toNat = _
  have := x.toNat_lt
  rw [trunc32_toNat, h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **`used` raised.** -/
theorem eval_maxS {t : Sym} {u : Nat} (ht : t.eval env = BitVec.ofNat 64 x.toNat)
    (hu : env.load 1 248 8 = BitVec.ofNat 64 u) (hlt : u < 2 ^ 64) :
    ((maxS t).eval env).toNat = max u (x.toNat + 1) := by
  have hx := x.toNat_lt
  have h1 : (Sym.bin .add .W64 t (.lit 1)).eval env = BitVec.ofNat 64 (x.toNat + 1) := by
    show BinOp.apply .add .W64 (t.eval env) (BitVec.ofNat 64 1) = _
    rw [ht]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add]
  have hc : SBool.eval env (.and
      (.not (.cmp .ult .W64 (.bin .add .W64 t (.lit 1)) (.load 1 248 8)))
      (.not (.cmp .eq .W64 (.bin .add .W64 t (.lit 1)) (.load 1 248 8)))) =
      decide (u < x.toNat + 1) := by
    show ((!CmpOp.apply .ult .W64 ((Sym.bin .add .W64 t (.lit 1)).eval env) (env.load 1 248 8)) &&
      !CmpOp.apply .eq .W64 ((Sym.bin .add .W64 t (.lit 1)).eval env) (env.load 1 248 8)) = _
    rw [h1, hu, LoopEnv.ult_eval (by omega) hlt, LoopEnv.eq_eval (by omega) hlt, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    omega
  show (if SBool.eval env _ then (Sym.bin .add .W64 t (.lit 1)).eval env
    else env.load 1 248 8).toNat = _
  rw [hc, h1, hu]
  by_cases h : u < x.toNat + 1
  · simp only [h, decide_true, ↓reduceIte, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hlt]; omega

/-- **A cell's limbs and state byte** in a walk's region at its address. -/
theorem cell_loads {env : Env} {r : Nat} {a : BitVec 64} {x : Cell} (hb : env.base r = a)
    (hx : CellAt env.mem0 a x) :
    env.load r 0 8 = x.word.c0.lane.toBitVec ∧ env.load r 8 8 = x.word.c1.lane.toBitVec ∧
      env.load r 16 8 = x.word.c2.lane.toBitVec ∧
      env.load r 28 1 = BitVec.ofNat 64 (stateCode x.state) := by
  have h0 : WordAt env.mem0 (a + BitVec.ofNat 64 0) 8 x.word.c0.lane.toNat := by
    rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a]
    exact hx.c0
  refine ⟨?_, ?_, ?_, LoopEnv.load_of_wordAt hb hx.state⟩
  · rw [LoopEnv.load_of_wordAt hb h0, ofNat_lane]
  · rw [LoopEnv.load_of_wordAt hb hx.c1, ofNat_lane]
  · rw [LoopEnv.load_of_wordAt hb hx.c2, ofNat_lane]

end

/-- `readOver` from the overlay cell's count raised. -/
theorem readOver_eq (s : SegMem GPow) (c : Nat) :
    readOver s c = pushed (cntOver (afterOver s c) c) c true := by
  unfold pushed cntOver
  rw [ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.afterOver_over]
  rfl

/-- The overlay cell's count raised keeps `nbump`. -/
theorem cntOver_nbump (s : SegMem GPow) (c : Nat) :
    (cntOver (afterOver s c) c).seg.nbump = s.seg.nbump := by
  obtain ⟨-, -, -, -, -, -, hn, -⟩ := over_fields (s.ensure c) c
  have hA : (afterOver s c).seg.nbump = s.seg.nbump := by
    unfold afterOver; dsimp only; split <;> exact hn
  unfold cntOver SegMem.setSlot
  split <;> exact hA

/-- `read`'s count adds no pending count before the push. -/
theorem cntOver_pending (s : SegMem GPow) (c : Nat) :
    (cntOver (afterOver s c) c).seg.pending = s.seg.pending := by
  obtain ⟨-, -, -, -, -, hn, -⟩ := over_fields (s.ensure c) c
  have hA : (afterOver s c).seg.pending = s.seg.pending := by
    unfold afterOver; dsimp only; split <;> exact hn
  unfold cntOver SegMem.setSlot
  split <;> exact hA

variable [Kraken.Labels] {σ : RtState} {d d' : DataMem} {sa : BitVec 64} {h : SegHdrs}
  {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr}

/-- **The pending count pushed and `nbump` raised**: memory changed on the footprint only in the
length, the new element and `nbump`. -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.SegHeld.pushBump (H : SegHeld σ d sa h s pg pgt ga n gh tb) (hk : Kept d d') {c : Nat}
    (hlt : s.seg.pending.size < h.x.pending.cap.toNat)
    (hag : ∀ p, Foot sa h s pg pgt ga n gh tb p → ¬ InRange (sa + 64#64) 8 p →
      ¬ InRange (h.x.pending.ptr + BitVec.ofNat 64 (8 * s.seg.pending.size)) 8 p →
      ¬ InRange (sa + 265#64) 1 p → d'.get? p = d.get? p)
    (hlen : WordAt d' (sa + 64#64) 8 (s.seg.pending.size + 1))
    (hnb : WordAt d' (h.x.pending.ptr + BitVec.ofNat 64 (8 * s.seg.pending.size)) 1 s.seg.nbump)
    (hcell : WordAt d' (h.x.pending.ptr + BitVec.ofNat 64 (8 * s.seg.pending.size + 4)) 4 c)
    (h1 : WordAt d' (sa + 265#64) 1 (s.seg.nbump + 1)) :
    SegHeld σ d' sa h (pushed s c true) pg pgt ga n gh tb := by
  -- The pending counts' block, apart from the segment.
  have hcap : h.x.pending.cap ≠ 0 := fun e0 ↦ by rw [e0] at hlt; simp at hlt
  have hb := SegVec.blocks_split .pending h
  rw [show (SegVec.pending.hdr h.x).block SegVec.pending.size =
      [(h.x.pending.ptr, 8 * h.x.pending.cap.toNat)] by
    simp only [SegVec.hdr, SegVec.size, VecHdr.block, hcap, ↓reduceIte]] at hb
  have hmem : (h.x.pending.ptr, 8 * h.x.pending.cap.toNat) ∈ h.blocks := by rw [hb]; simp
  have hnwq : NoWrap h.x.pending.ptr (8 * h.x.pending.cap.toNat) :=
    H.disj.1 _ (List.mem_append_left _ (List.mem_append_right _ hmem))
  have hnwS : NoWrap sa segBytes := H.disj.1 _ List.mem_cons_self
  have hap : Apart sa segBytes h.x.pending.ptr (8 * h.x.pending.cap.toNat) :=
    (List.pairwise_cons.mp H.disj.2).1 _ (List.mem_append_left _ (List.mem_append_right _ hmem))
  have nlen : ∀ p, InRange (sa + 64#64) 8 p → ¬ InRange (sa + 265#64) 1 p := fun p hp ↦
    not_both_off hnwS (o := 64) (k := 8) (o' := 265) (k' := 1) (by decide) (by decide)
      (.inl (by decide)) hp
  have nslot : ∀ p, InRange (h.x.pending.ptr + BitVec.ofNat 64 (8 * s.seg.pending.size)) 8 p →
      ¬ InRange (sa + 265#64) 1 p := fun p h1 h2 ↦
    not_inRange_of_apart' hnwS hnwq hap (inRange_of_off (o := 265) (k := 1) hnwS (by decide) h2)
      (inRange_of_off (o := 8 * s.seg.pending.size) (k := 8) hnwq (by omega) h1)
  -- The intermediate memory: `d'` with `nbump` as in `d`.
  have hg := patch_get d d' (sa + 265#64) 1
  have hk1 : Kept d (patch d d' (sa + 265#64) 1) := fun p hp ↦ by
    rw [hg]; split
    · exact hp
    · exact hk p hp
  have e4 : h.x.pending.ptr + BitVec.ofNat 64 (8 * s.seg.pending.size + 4) =
      h.x.pending.ptr + BitVec.ofNat 64 (8 * s.seg.pending.size) + BitVec.ofNat 64 4 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have H1 := H.pendPush (c := c) hk1 hlt
    (fun p hp hn1 hn2 ↦ by
      rw [hg]; split
      · rfl
      · next hq => exact hag p hp hn1 hn2 hq)
    (hlen.of_agree fun i hi ↦ by rw [patch_off (nlen _ (inRange_of_lt _ hi))])
    (hnb.of_agree fun i hi ↦ by rw [patch_off (nslot _ (inRange_of_lt _ (by omega)))])
    (hcell.of_agree fun i hi ↦ by
      rw [patch_off (nslot _ (by
        rw [e4, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact inRange_of_lt _ (by omega)))])
  exact H1.nbumpInc (fun p hp ↦ by
      rw [hg] at hp; split at hp
      · exact hk p hp
      · exact hp)
    (fun p hp ↦ (patch_off hp).symm) h1

end

end ProverX64V3Clmul.Execute.SegWalk.ReadK
