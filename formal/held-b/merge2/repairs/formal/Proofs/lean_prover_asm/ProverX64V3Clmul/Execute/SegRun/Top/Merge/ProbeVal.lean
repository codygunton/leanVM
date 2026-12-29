module

public import ProverX64V3Clmul.Pool.Fixups.GroupScan
public import ProverX64V3Clmul.Pool.Fixups.Probe
public import ProverX64V3Clmul.Execute.SegRun.Args.Values
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsWin
public import ProverX64V3Clmul.Execute.SegRun.Worker.GroupMask
public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainBits
public import ProverX64V3Clmul.Execute.SegWalk.GLog.CacheModel
public import ProverX64V3Clmul.Pool.Fixups.ProbeValues

/-!
# `merge`'s table probes in `segments::run` (x86-64): the walks' terms on numbers

`held_wrong_or_missing` probes the overlay's table (48-byte buckets) and the arguments' (40-byte
buckets) inline, with hashbrown's code for a `u32` key. The registers are the cuts' ghosts, so the
terms are `Pool.Fixups`' with ghosts for registers:

- `eval_foldS`: the key's hash (`foldHash`); `h2S_bytes`, `byteV_h2`: the broadcast's
  bytes are its `h2`;
- `mask_bits`, `noEmpty_iff`: a group's matching and `EMPTY` bytes (`BitInv`'s and `HasEmpty`'s);
- `eval_idxS`: the bucket of the lowest matching byte; `eval_clrS`, `eval_moreS`: the lowest
  matching byte cleared, and whether one is left;
- `eval_offO`, `over_bkt`, `eval_offA`, `args_bkt`: the bucket from the negated scaled index;
- `and_pos`, `next_pos`, `next_stride`: the probe sequence.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym

open ProverAsm.Model.Segments (foldHash)

open ProverAsm.Runtime.HashTable (RawTable h2)

open ProverX64V3Clmul.Execute.SegRun.Args (foldK eval_mulK eval_mulhiK hash_halves)

open ProverX64V3Clmul.Execute.SegWalk.GLog (HasEmpty)

open ProverX64V3Clmul.Execute.WalkMem.Spread (onesL byteV_onesL grpL)

open ProverX64V3Clmul.Pool.Fixups (byteV movmsk_cmpeq_getLsbD uint8_beq_toNat bucketIdxOf zBOf
  clrLowOf eval_bucketIdxOf eval_zBOf eval_clrLowOf rep8bv_byte h2_eq foldC ofNat_mul48 neg48
  bucket_alias)

@[expose] public section

/-- The hash of the `u32` key `x`, as the code computes it. -/
def foldS (x : Sym) : Sym := .bin .xor .W64 (.bin .mulhi .W64 foldK x) (.bin .mul .W64 foldK x)

/-- The hash's top seven bits in every byte. -/
def h2S (x : Sym) : Sym :=
  rep8 (.un .trunc .W8 (.un .trunc .W32 (.bin .shr .W64 (.bin .mul .W64 foldK x) (.lit 57))))

/-- The lowest matching byte's bucket, the position `p`, the matches `R`, the mask `m`. -/
def idxS (p R m : Sym) : Sym := .bin .and .W64 (.bin .add .W64 p (.un .ctz .W32 R)) m

/-- The matches (ghost `v`) without the lowest. -/
def clrS (v : Nat) : Sym :=
  .un .trunc .W32 (.bin .merge .W16
    (.un .trunc .W32 (.bin .add .W64 (.var v) (.lit 18446744073709551615)))
    (.bin .and .W16 (.un .trunc .W32 (.bin .add .W64 (.var v) (.lit 18446744073709551615)))
      (.var v)))

/-- A match is left past the lowest. -/
def moreS (v : Nat) : SBool :=
  .not (.cmp .eq .W16
    (.bin .and .W16 (.un .trunc .W32 (.bin .add .W64 (.var v) (.lit 18446744073709551615)))
      (.var v)) (.lit 0))

/-- The overlay's bucket's end from the control bytes, bucket `X`: `-(3 X) << 4`. -/
def offO (X : Sym) : Sym :=
  .bin .shl .W64 (.bin .add .W64 (.un .neg .W64 X) (.bin .mul .W64 (.un .neg .W64 X) (.lit 2)))
    (.lit 4)

/-- The arguments' bucket's end from the control bytes, over `8`, bucket `X`: `-(5 X)`. -/
def offA (X : Sym) : Sym :=
  .bin .add .W64 (.un .neg .W64 X) (.bin .mul .W64 (.un .neg .W64 X) (.lit 4))

/-- The group's bytes (region `14`) equal to the ghost `v`'s. -/
def hitS (v : Nat) : Sym := movmskB 16 (cmpeqBLanes 2 (grpL 14) [.var v, .var v])

/-- The `EMPTY` bytes of the group (region `14`), or of the ghosts `106`, `107`. -/
def emptyS : Sym := movmskB 16 (cmpeqBLanes 2 (grpL 14) onesL)

def emptyV : Sym := movmskB 16 (cmpeqBLanes 2 [.var 106, .var 107] onesL)

/-- `k`'s `h2` in every byte of a word. -/
def H2W (a : BitVec 64) (k : Nat) : Prop :=
  ∀ q < 8, a.toNat / 2 ^ (8 * q) % 256 = (h2 (foldHash k)).toNat

end

public section

variable [Kraken.Labels] {E : Env}

theorem eval_foldS {s : Sym} {x : Nat} (hs : s.eval E = BitVec.ofNat 64 x) (hx : x < 2 ^ 32) :
    (foldS s).eval E = BitVec.ofNat 64 (foldHash x) := by
  show BinOp.apply .xor .W64 ((Sym.bin .mulhi .W64 foldK s).eval E)
    ((Sym.bin .mul .W64 foldK s).eval E) = _
  rw [eval_mulK E hs hx, eval_mulhiK E hs hx]
  simp only [BinOp.apply, low_W64, ext_W64]
  exact hash_halves hx

/-- **The word `a` holds `k`'s `h2` in every byte.** -/
theorem h2S_bytes {s : Sym} {x : Nat} (hs : s.eval E = BitVec.ofNat 64 x) (hx : x < 2 ^ 32) :
    H2W ((h2S s).eval E) x := fun q hq ↦ by
  have hr : h2S s = rep8 (mkUn .trunc .W8 (.un .trunc .W32
      (.bin .shr .W64 (.bin .mul .W64 foldK s) (.lit 57)))) := rfl
  rw [hr, eval_rep8, rep8bv_byte _ hq]
  show _ = (ProverAsm.Model.Segments.h2 (foldHash x)).toNat
  rw [h2_eq hx, toNat_low]
  have hm := eval_mulK E hs hx
  have hu : (Sym.un .trunc .W32 (.bin .shr .W64 (.bin .mul .W64 foldK s) (.lit 57))).eval E =
      ext .W32 (low .W32 (ext .W64 ((low .W64 (BitVec.ofNat 64 (foldC.toNat * x % 2 ^ 64))).ushiftRight
        (shiftCount .W64 (BitVec.ofNat 64 57))))) := by
    rw [← hm]
    rfl
  rw [hu, toNat_ext, toNat_low, low_W64, ext_W64,
    show shiftCount .W64 (BitVec.ofNat 64 57) = 57 from rfl,
    ProverX64V3Clmul.Pool.Fixups.toNat_ushiftRight', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  simp only [Width.bits]
  have : foldC.toNat * x % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  omega

/-- A byte of two lanes. -/
theorem byteV_pair (x y : Sym) {q : Nat} (hq : q < 16) :
    byteV E [x, y] q =
      (if q / 8 = 0 then x.eval E else y.eval E).toNat / 2 ^ (8 * (q % 8)) % 256 := by
  unfold byteV
  rcases (by omega : q / 8 = 0 ∨ q / 8 = 1) with h | h <;> simp [vlaneAt, h]

/-- The bytes of the broadcast's two lanes (ghost `v`). -/
theorem byteV_h2 {v x : Nat} (h : H2W (E.vars v) x) {q : Nat} (hq : q < 16) :
    byteV E [.var v, .var v] q = (h2 (foldHash x)).toNat := by
  rw [byteV_pair _ _ hq]
  have := h (q % 8) (Nat.mod_lt _ (by decide))
  split <;> exact this

/-- **A group's matching bytes**, bit by bit. -/
theorem mask_bits {K V : Type} {t : RawTable K V} {pos : Nat} {a b : List Sym} {h : UInt8}
    (ha : ∀ j < 16, byteV E a j = (t.ctrl (pos + j)).toNat)
    (hb : ∀ j < 16, byteV E b j = h.toNat) (j : Nat) :
    ((movmskB 16 (cmpeqBLanes 2 a b)).eval E).toNat.testBit j =
      (decide (j < 16) && t.ctrl (pos + j) == h) := by
  rw [← BitVec.getLsbD, movmsk_cmpeq_getLsbD]
  by_cases hj : j < 16
  · rw [ha j hj, hb j hj, uint8_beq_toNat]
  · simp [hj]

/-- **A group's `EMPTY` bytes**: none exactly when their mask is zero. -/
theorem noEmpty_iff {K V : Type} {t : RawTable K V} {pos : Nat} {a : List Sym}
    (ha : ∀ j < 16, byteV E a j = (t.ctrl (pos + j)).toNat) :
    ((movmskB 16 (cmpeqBLanes 2 a onesL)).eval E).toNat = 0 ↔ ¬ HasEmpty t pos := by
  have hbits := mask_bits (E := E) (b := onesL) (h := ProverAsm.Runtime.HashTable.ctrlEmpty) ha
    fun j hj ↦ (byteV_onesL hj).trans rfl
  constructor
  · rintro h ⟨j, hj, he⟩
    have := hbits j
    rw [h, Nat.zero_testBit, he] at this
    simp [hj] at this
  · intro h
    refine Nat.eq_of_testBit_eq fun j ↦ ?_
    rw [hbits j, Nat.zero_testBit]
    by_cases hj : j < 16
    · have hne : t.ctrl (pos + j) ≠ ProverAsm.Runtime.HashTable.ctrlEmpty := fun he ↦ h ⟨j, hj, he⟩
      simp [hne]
    · simp [hj]

/-- Registers holding three values, to read `Pool.Fixups`' register lemmas at ghosts. -/
private def regs3 (x y z : BitVec 64) : Reg64 → BitVec 64
  | .r8 => x
  | .r9 => y
  | _ => z

theorem eval_idxS {p R m : Sym} {pos r mask : Nat} (hp : p.eval E = BitVec.ofNat 64 pos)
    (hR : R.eval E = BitVec.ofNat 64 r) (hm : m.eval E = BitVec.ofNat 64 mask)
    (hmask : mask < 2 ^ 64) :
    (idxS p R m).eval E = BitVec.ofNat 64 ((pos + (BitVec.ofNat 32 r).ctz.toNat) &&& mask) :=
  eval_bucketIdxOf (env := { E with regs := regs3 (p.eval E) (R.eval E) (m.eval E) }) (p := .r8)
    (b := .r9) (m := .rax) hp hR hm hmask

theorem eval_clrS {v R : Nat} (h : E.vars v = BitVec.ofNat 64 R) (h1 : 1 ≤ R) (hR : R < 2 ^ 16) :
    (clrS v).eval E = BitVec.ofNat 64 (R &&& (R - 1)) :=
  eval_clrLowOf (env := { E with regs := fun _ ↦ E.vars v }) (b := .r8) h h1 hR

theorem eval_moreS {v R : Nat} (h : E.vars v = BitVec.ofNat 64 R) (h1 : 1 ≤ R) (hR : R < 2 ^ 16) :
    (moreS v).eval E = !decide (R &&& (R - 1) = 0) :=
  eval_zBOf (env := { E with regs := fun _ ↦ E.vars v }) (b := .r8) h h1 hR

/-- **The overlay's bucket's offset** from the lowest matching byte's bucket. -/
theorem eval_offO {X : Sym} {I : Nat} (h : X.eval E = BitVec.ofNat 64 I) :
    (offO X).eval E = 0 - BitVec.ofNat 64 (48 * I) := by
  simp only [offO, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, h]
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl, ofNat_mul48]
  exact neg48 _

/-- **The arguments' bucket's offset**, over `8`. -/
theorem eval_offA {X : Sym} {I : Nat} (h : X.eval E = BitVec.ofNat 64 I) :
    (offA X).eval E = -(BitVec.ofNat 64 I * 5#64) := by
  show BinOp.apply .add .W64 (UnOp.apply .neg .W64 (X.eval E))
    (BinOp.apply .mul .W64 (UnOp.apply .neg .W64 (X.eval E)) (BitVec.ofNat 64 4)) = _
  rw [h]
  exact Worker.step79_apply _

omit [Kraken.Labels] in
/-- The overlay's bucket, `48` below its end. -/
theorem over_bkt (ctrl : BitVec 64) (I : Nat) :
    ctrl + (0 - BitVec.ofNat 64 (48 * I)) =
      ctrl - BitVec.ofNat 64 (48 * (I + 1)) + BitVec.ofInt 64 48 := bucket_alias ctrl I

omit [Kraken.Labels] in
/-- The arguments' bucket, `40` below its end. -/
theorem args_bkt (ctrl : BitVec 64) (I : Nat) :
    BinOp.apply .add .W64 ctrl (BinOp.apply .mul .W64 (-(BitVec.ofNat 64 I * 5#64))
      (BitVec.ofNat 64 8)) =
      ctrl - BitVec.ofNat 64 (40 * (I + 1)) + BitVec.ofInt 64 40 := by
  rw [Worker.end_apply, show 40 * (I + 1) = 40 * I + 40 by omega, BitVec.ofNat_add,
    show BitVec.ofInt 64 40 = BitVec.ofNat 64 40 from rfl]
  generalize BitVec.ofNat 64 (40 * I) = x
  bv_omega

/-! ## Numbers -/

omit [Kraken.Labels] in
/-- A `u32` truncated. -/
theorem trunc32_apply {k : Nat} (hk : k < 2 ^ 32) :
    UnOp.apply .trunc .W32 (BitVec.ofNat 64 k) = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, toNat_ext, toNat_low, BitVec.toNat_ofNat, Width.bits]
  omega

omit [Kraken.Labels] in
/-- The group's position, masked. -/
theorem and_pos {a b : BitVec 64} {mask pos : Nat} (hb : b = BitVec.ofNat 64 mask)
    (hm : mask < 2 ^ 64) (h : a.toNat &&& mask = pos) :
    BinOp.apply .and .W64 a b = BitVec.ofNat 64 pos := by
  have hp : pos < 2 ^ 64 := by
    rw [← h]
    exact Nat.lt_of_le_of_lt Nat.and_le_right hm
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.toNat_and, hb, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm,
    Nat.mod_eq_of_lt hp, h]

omit [Kraken.Labels] in
/-- The next group's position, not yet masked. -/
theorem next_pos {a b : BitVec 64} {mask pos stride : Nat} (ha : a = BitVec.ofNat 64 pos)
    (hb : b.toNat = stride % 2 ^ 64) (hm : mask < 2 ^ 64) :
    (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (BinOp.apply .add .W64 b a)).toNat &&& mask =
      (pos + stride + 16) &&& mask := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [ha, BitVec.toNat_add, BitVec.toNat_add, hb, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    ← ProverX64V3Clmul.Pool.Fixups.and_mask_mod (x := pos + stride + 16) hm]
  refine congrArg (· &&& mask) ?_
  omega

omit [Kraken.Labels] in
/-- The next stride. -/
theorem next_stride {b : BitVec 64} {stride : Nat} (hb : b.toNat = stride % 2 ^ 64) :
    (BinOp.apply .add .W64 (BitVec.ofNat 64 16) b).toNat = (stride + 16) % 2 ^ 64 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.toNat_add, hb, BitVec.toNat_ofNat]
  omega

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
