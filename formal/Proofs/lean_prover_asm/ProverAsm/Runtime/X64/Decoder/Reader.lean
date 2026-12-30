module

public import ProverAsm.Runtime.X64.Decoder.Rd
public import ProverAsm.Runtime.X64.WordFast
import ProverAsm.Heavy

/-!
# The reader on a file's tree

`win t n`, `winAt t o k`: the reader of the first `n` bytes, or of the `k` bytes from `o`. `rdW x o k r`: the reader `r` with those bytes from the number `x`,
so that the kernel looks into the tree one time for an instruction. `codeAt`: where a range of addresses is in the file, if it can be executed and not written.

Each is equal to the bridge's reads, for a file with the table `FileTab f C`: `slice_rd` (`winAt` is `Rd.of` of the file's bytes), `rdW_eq` (`rdW` is `winAt`),
`codeAt_ok` (`isExecNonWritable` and `vaddrToSlice`). Nothing here runs on a file: that a function's bytes are its code stays to be proved.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64
open ParseFast (Rd rdOf rd_of)

@[expose] public section

/-- `f n`, with `n` a number when `f` begins. -/
def force {α : Type} (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

@[simp] theorem force_eq {α : Type} (n : Nat) (f : Nat → α) : force n f = f n := by
  cases n <;> rfl

namespace ParseFast

/-- The reader of the tree's first `n` bytes. -/
def win (t : NatTree) (n : Nat) : Rd := rdOf n fun i => bif Nat.blt i n then some (imgByte t i) else none

theorem img_rd (t : NatTree) (n : Nat) : Rd.of (img t n) = win t n := by
  rw [rd_of, img_size]
  unfold win
  congr 1
  funext i
  by_cases h : i < n
  · rw [read8 h, Nat.blt_eq.mpr h]
    rfl
  · rw [readU8_out (by rw [img_size]; exact h), Bool.eq_false_iff.mpr fun e => h (Nat.blt_eq.mp e)]
    rfl

end ParseFast

/-- Where the `k` bytes from `a` are in the file, in a segment that can be executed and not written. -/
def codeAt (C : Ctx) (a k : Nat) : Option Nat :=
  match C.frm.segs.find? fun s ↦ Nat.ble s.lo a && Nat.ble (a + k) s.hi with
  | some s => bif s.ex && s.ro && Nat.ble (s.off + (a - s.lo) + k) C.n then some (s.off + (a - s.lo)) else none
  | none => none

variable {f : File} {C : Ctx} {t : NatTree}

/-- **The range is executable, and the slice is the bytes from `o`.** -/
theorem codeAt_ok (h : FileTab f C) {a k o : Nat} (hc : codeAt C a k = some o) :
    f.isExecNonWritable a k = true ∧ f.vaddrToSlice a k = some (f.bytes.extract o (o + k)) ∧ o + k ≤ C.n := by
  unfold codeAt at hc
  have hs : C.frm.segs = f.loadSegments.map segOf := by rw [← h.frame]; rfl
  rw [hs, List.find?_map] at hc
  have hg : ((fun s : Seg ↦ Nat.ble s.lo a && Nat.ble (a + k) s.hi) ∘ segOf) =
      fun p : Phdr ↦ decide (p.pVaddr ≤ a) && decide (a + k ≤ p.pVaddr + p.pFilesz) := by
    funext p
    simp only [Function.comp_apply, segOf, ← Nat.ble_eq, Bool.decide_eq_true]
  rw [hg] at hc
  cases e : f.loadSegments.find? fun p ↦ decide (p.pVaddr ≤ a) && decide (a + k ≤ p.pVaddr + p.pFilesz) with
  | none =>
    rw [e] at hc
    cases hc
  | some p =>
    rw [e] at hc
    dsimp only [Option.map_some] at hc
    cases hb : (segOf p).ex && (segOf p).ro && Nat.ble ((segOf p).off + (a - (segOf p).lo) + k) C.n with
    | false =>
      rw [hb] at hc
      cases hc
    | true =>
      rw [hb, Bool.cond_true] at hc
      obtain rfl := Option.some.inj hc
      simp only [segOf, Bool.and_eq_true, Nat.ble_eq] at hb ⊢
      have hf : f.findLoadSegment a k = some p := by
        unfold File.findLoadSegment
        rw [List.find?_eq_some_iff_append] at e ⊢
        obtain ⟨e1, as, cs, e2, e3⟩ := e
        refine ⟨?_, as, cs, e2, fun x hx ↦ ?_⟩
        · rw [e1, Bool.true_and, h.size_eq]
          exact decide_eq_true hb.2
        · have := e3 x hx
          rw [Bool.not_eq_true'] at this ⊢
          rw [this, Bool.false_and]
      refine ⟨?_, ?_, hb.2⟩
      · unfold File.isExecNonWritable File.vaddrFlags
        rw [hf]
        exact Bool.and_eq_true_iff.mpr hb.1
      · unfold File.vaddrToSlice sliceBytes
        rw [hf]
        exact ite_eq_left (by rw [h.size_eq]; exact hb.2)

theorem byte_num (o : Nat) : (imgByte t o).toNat = numN t o 1 := by
  rw [imgByte_toNat, num_word t o (by decide), wordF, wordF, Nat.mul_zero, Nat.add_zero]

/-- The reader of the `k` bytes from `o`. -/
def winAt (t : NatTree) (o k : Nat) : Rd := rdOf k fun i ↦ bif Nat.blt i k then some (imgByte t (o + i)) else none

theorem slice_rd (h : FileTab f C) {o k : Nat} (hn : o + k ≤ C.n) : Rd.of (f.bytes.extract o (o + k)) = winAt C.t o k := by
  have hz : (f.bytes.extract o (o + k)).size = k := by
    rw [ByteArray.size_extract, h.size_eq]
    omega
  rw [rd_of, hz]
  unfold winAt
  congr 1
  funext i
  by_cases hi : i < k
  · have e := congrArg (·[i]?) (h.extract_eq hn)
    simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, Array.getElem?_toList] at e
    rw [ParseFast.readU8_in (by rw [hz]; exact hi), Nat.blt_eq.mpr hi]
    exact (getElem?_pos (f.bytes.extract o (o + k)).data i (by rw [← hz] at hi; exact hi)).symm.trans e
  · rw [ParseFast.readU8_out (by rw [hz]; exact hi), Bool.eq_false_iff.mpr fun e ↦ hi (Nat.blt_eq.mp e)]
    rfl

/-! ## The bytes of an instruction as one number -/

/-- The reader `r`, with the `k` bytes at `o` from the number `x`. -/
def rdW (x o k : Nat) (r : Rd) : Rd where
  size := r.size
  u8 i := bif Nat.ble o i && Nat.blt i (o + k) then some (UInt8.ofNat ((x >>> (8 * (i - o))) % 256)) else r.u8 i
  u16 := r.u16
  u32 i := bif Nat.ble o i && Nat.ble (i + 4) (o + k) then some (UInt32.ofNat ((x >>> (8 * (i - o))) % 4294967296)) else r.u32 i
  u64 := r.u64
  get := r.get
  bang := r.bang

theorem num_shift (t : NatTree) (o : Nat) {j m k : Nat} (h : j + m ≤ k) (hk : k ≤ 1024) :
    (numN t o k >>> (8 * j)) % 256 ^ m = numN t (o + j) m := by
  rw [num_field t o h hk, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

variable {a z : Nat}

theorem winAt_u8 {i : Nat} (h : i < z) : (winAt t a z).u8 i = some (imgByte t (a + i)) := by
  show (bif Nat.blt i z then some (imgByte t (a + i)) else none) = _
  rw [Nat.blt_eq.mpr h]
  rfl

theorem winAt_u32 {i : Nat} (h : i + 4 ≤ z) : (winAt t a z).u32 i = some (UInt32.ofNat (numN t (a + i) 4)) := by
  obtain ⟨v, h1, h2⟩ := read32 (t := t) (n := a + z) (o := a + i) (by omega)
  rw [← h2, UInt32.ofNat_toNat, ← h1, ParseFast.u32_eq]
  show ParseFast.u32Of (winAt t a z).u8 i = _
  unfold ParseFast.u32Of
  rw [winAt_u8 (i := i) (by omega), winAt_u8 (i := i + 1) (by omega), winAt_u8 (i := i + 2) (by omega), winAt_u8 (i := i + 3) (by omega),
    read8 (o := a + i) (by omega), read8 (o := a + i + 1) (by omega), read8 (o := a + i + 2) (by omega), read8 (o := a + i + 3) (by omega)]
  rfl

theorem rdW_eq {x o k : Nat} (hx : x = numN t (a + o) k) (hk : k ≤ 1024) (h : o + k ≤ z) : rdW x o k (winAt t a z) = winAt t a z := by
  subst hx
  have e8 : (rdW (numN t (a + o) k) o k (winAt t a z)).u8 = (winAt t a z).u8 := by
    funext i
    show (bif _ then _ else _) = _
    cases e : Nat.ble o i && Nat.blt i (o + k) with
    | false => rfl
    | true =>
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at e
      rw [Bool.cond_true, winAt_u8 (by omega), show 256 = 256 ^ 1 from rfl, num_shift t _ (by omega) hk, ← byte_num, UInt8.ofNat_toNat,
        show a + o + (i - o) = a + i by omega]
  have e4 : (rdW (numN t (a + o) k) o k (winAt t a z)).u32 = (winAt t a z).u32 := by
    funext i
    show (bif _ then _ else _) = _
    cases e : Nat.ble o i && Nat.ble (i + 4) (o + k) with
    | false => rfl
    | true =>
      simp only [Bool.and_eq_true, Nat.ble_eq] at e
      rw [Bool.cond_true, winAt_u32 (by omega), show 4294967296 = 256 ^ 4 from rfl, num_shift t _ (by omega) hk,
        show a + o + (i - o) = a + i by omega]
  generalize hr : winAt t a z = r at e8 e4 ⊢
  show Rd.mk r.size (rdW _ o k r).u8 r.u16 (rdW _ o k r).u32 r.u64 r.get r.bang = r
  rw [e8, e4]

end

#guard_axioms slice_rd
#guard_axioms codeAt_ok
#guard_axioms rdW_eq

end ProverAsm.Runtime.X64
