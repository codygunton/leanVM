module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsWin
public import ProverX64V3Clmul.Execute.SegRun.Args.Values
public import ProverX64V3Clmul.Execute.SegWalk.GLog.CacheModel
public import ProverX64V3Clmul.Pool.Fixups.ProbeValues

/-!
# `merge`'s table probes in `segments::run` (x86-64): the walks' terms on numbers

`held_wrong_or_missing` probes the overlay's table (48-byte buckets) and the arguments' (40-byte
buckets) inline, with hashbrown's code for a `u32` key. The registers are the cuts' ghosts, so the
terms are `Pool.Fixups`' with ghosts for registers:

- `eval_foldS`: the key's hash (`foldHash`); `byteV_h2S`: the broadcast's bytes are its `h2`;
- `mask_bits`, `noEmpty_iff`: a group's matching and `EMPTY` bytes (`BitInv`'s and `HasEmpty`'s);
- `eval_idxS`: the bucket of the lowest matching byte; `eval_clrS`, `eval_moreS`: the lowest
  matching byte cleared, and whether one is left;
- `over_end`, `args_end`: the bucket's end from the negated scaled index.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Model.Segments (foldHash)
open ProverAsm.Runtime.HashTable (RawTable h2)
open ProverX64V3Clmul.Execute.SegRun.Args (foldK eval_mulK eval_mulhiK hash_halves)
open ProverX64V3Clmul.Execute.SegWalk.GLog (HasEmpty)
open ProverX64V3Clmul.Execute.WalkMem.Spread (onesL byteV_onesL)
open ProverX64V3Clmul.Pool.Fixups (byteV movmsk_cmpeq_getLsbD uint8_beq_toNat bucketIdxOf zBOf
  clrLowOf eval_bucketIdxOf eval_zBOf eval_clrLowOf rep8bv_byte h2_eq foldC)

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

/-- The broadcast's bytes: the key's `h2`. -/
theorem byteV_h2S {s : Sym} {x : Nat} (hs : s.eval E = BitVec.ofNat 64 x) (hx : x < 2 ^ 32)
    {a : BitVec 64} (ha : a = (h2S s).eval E) {ls : List Sym} {E' : Env}
    (hl : ∀ i < 2, (vlaneAt ls i).eval E' = a) {q : Nat} (hq : q < 16) :
    byteV E' ls q = (h2 (foldHash x)).toNat := by
  unfold byteV
  have hr : h2S s = rep8 (mkUn .trunc .W8 (.un .trunc .W32
      (.bin .shr .W64 (.bin .mul .W64 foldK s) (.lit 57)))) := rfl
  rw [hl _ (by omega), ha, hr, eval_rep8, rep8bv_byte _ (Nat.mod_lt _ (by decide))]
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

omit [Kraken.Labels] in
/-- **The overlay's bucket** (48 bytes) from the negated scaled index: `-(3 I) << 4` past the
control bytes is its end. -/
theorem over_end (ctrl : BitVec 64) (I : Nat) :
    ctrl + ((-BitVec.ofNat 64 I + -BitVec.ofNat 64 I * 2#64) <<< 4) - 48#64 =
      ctrl - BitVec.ofNat 64 (48 * (I + 1)) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 4 = 16#64 from rfl,
    show 48 * (I + 1) = 48 * I + 48 by omega, BitVec.ofNat_add, BitVec.ofNat_mul]
  generalize BitVec.ofNat 64 I = x
  rw [show (BitVec.ofNat 64 48 : BitVec 64) = 48#64 from rfl]
  have e : (-x + -x * 2#64) * 16#64 = -(48#64 * x) := by
    have h2 : (2#64 : BitVec 64) = 2 := rfl
    have h16 : (16#64 : BitVec 64) = 16 := rfl
    have h48 : (48#64 : BitVec 64) = 48 := rfl
    rw [h2, h16, h48]
    ring
  rw [e]
  abel

omit [Kraken.Labels] in
/-- **The arguments' bucket** (40 bytes): `-(5 I) * 8` past the control bytes is its end. -/
theorem args_end (ctrl : BitVec 64) (I : Nat) :
    ctrl + (-BitVec.ofNat 64 I + -BitVec.ofNat 64 I * 4#64) * 8#64 - 40#64 =
      ctrl - BitVec.ofNat 64 (40 * (I + 1)) := by
  rw [show 40 * (I + 1) = 40 * I + 40 by omega, BitVec.ofNat_add, BitVec.ofNat_mul]
  generalize BitVec.ofNat 64 I = x
  rw [show (BitVec.ofNat 64 40 : BitVec 64) = 40#64 from rfl]
  have e : (-x + -x * 4#64) * 8#64 = -(40#64 * x) := by
    have h4 : (4#64 : BitVec 64) = 4 := rfl
    have h8 : (8#64 : BitVec 64) = 8 := rfl
    have h40 : (40#64 : BitVec 64) = 40 := rfl
    rw [h4, h8, h40]
    ring
  rw [e]
  abel

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
