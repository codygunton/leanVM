module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.PopProbe
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Entry

/-!
# `Mem::spread` (x86-64): addresses of the erase

The erase writes the links' control bytes (in the table's block, `tableBlk`), the `Mem`'s
`growth_left` and `items` and the frame's slots of the moved `Vec`; it reads the bucket. Their
addresses are offsets in those three regions:

- `ctrl_eq_base`, `bucket_eq_base`: a control byte and a bucket as offsets in the table's block;
- `not_written`: a byte no write of a leaf covers;
- `apart_sub`: a part of a range apart from another;
- `SInv.table_vapart`: the table's bytes apart from `v`;
- `eval_shl2`: `4 n` (`shlq $2`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegWalk (sub_eq_base_add eq_base_add)
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt)

public section

/-- A control byte, `o` on from the control bytes, as an offset in the table's block. -/
theorem ctrl_eq_base (h : MemHdrs) (o : Nat) :
    h.ctrl + BitVec.ofNat 64 o = (tableBlk h).1 + BitVec.ofNat 64 (32 * (h.t.mask + 1) + o) := by
  simp only [tableBlk]
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← eq_base_add]

/-- A bucket as an offset in the table's block. -/
theorem bucket_eq_base (h : MemHdrs) {I : Nat} (hI : I ≤ h.t.mask) :
    bucketA h.ctrl I = (tableBlk h).1 + BitVec.ofNat 64 (32 * (h.t.mask + 1) - 32 * (I + 1)) :=
  sub_eq_base_add h.ctrl (by omega)

/-- **A byte no write of a leaf covers**: each write's bytes miss it. -/
theorem not_written [Kraken.Labels] {env : Env} {S : SState} {a : BitVec 64}
    (h : ∀ w ∈ S.mem, ∀ b sz, env.regions[w.r]? = some (b, sz) →
      ¬ InRange (b + BitVec.ofNat 64 w.off) w.n a) : ¬ Written env S a :=
  fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ h w hw b sz hb (inRange_add h1 h2)

/-- **A part of a range** apart from another. -/
theorem apart_sub {a b : BitVec 64} {n m o k : Nat} (h : Apart a n b m) (hnw : NoWrap b m)
    (hk : o + k ≤ m) (hk0 : 0 < k) : Apart a n (b + BitVec.ofNat 64 o) k := by
  unfold Apart NoWrap at *
  rw [toNat_add_of_lt (by omega)]
  omega

/-- `4 n` (`shlq $2`). -/
theorem eval_shl2 (n : Nat) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 2) = BitVec.ofNat 64 (4 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp [BinOp.apply, low, ext, Width.bits, shiftCount, shiftMask, Nat.shiftLeft_eq]
  omega

/-- **Two parts of a range** at separate offsets are apart. -/
theorem apart_offs {b : BitVec 64} {m o k o' k' : Nat} (hnw : NoWrap b m) (h1 : o + k ≤ m)
    (h2 : o' + k' ≤ m) (hk : 0 < k) (hk' : 0 < k') (hs : o + k ≤ o' ∨ o' + k' ≤ o) :
    Apart (b + BitVec.ofNat 64 o) k (b + BitVec.ofNat 64 o') k' := by
  unfold Apart NoWrap at *
  rw [toNat_add_of_lt (by omega), toNat_add_of_lt (by omega)]
  omega

variable [Kraken.Labels] {c : SCtx} {s : St} {tmp : List Region} {m : MachineData}

/-- **The table's bytes apart from `v`.** -/
theorem SInv.table_vapart (h : SInv c s tmp m) (hP : c.Pre) (hm0 : s.hm.t.mask ≠ 0) {o k : Nat}
    (hk : o + k ≤ 32 * (s.hm.t.mask + 1) + s.hm.t.mask + 17) (hk0 : 0 < k) :
    Apart c.vp 24 ((tableBlk s.hm).1 + BitVec.ofNat 64 o) k := by
  have hb := List.mem_append_left tmp (tableBlk_mem (s := s) hm0)
  have hO := h.off_held hP hb
  have hap := h.apart hP hb (by simp only [tableBlk]; omega) (by decide) hP.v_ext
  exact apart_sub hap hO.2.1 (by simp only [tableBlk]; omega) hk0

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
