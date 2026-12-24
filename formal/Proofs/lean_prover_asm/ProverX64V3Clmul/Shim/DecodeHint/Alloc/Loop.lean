module

public import ProverX64V3Clmul.Shim.DecodeHint.Alloc.Edges
public import ProverX64V3Clmul.Shim.DecodeHint.Alloc.Free
public meta import ProverX64V3Clmul.Shim.DecodeHint.Cuts
public meta import Elf.X64.Sym.WalkCmd

/-!
# `decode_hint`'s arm `AllocArm`: the sizes' loop

Past the copy (`vwCp`, `CpP`): for `n = 0` words `2` and `3` are checked and the hint goes to
`chk` (`BAD_INPUT` at `err108` otherwise); else the loop starts at index `0`. Each turn of the loop
(`szLoop`, `SzP`) reads size `i` (region `8`): not below `2^32`, `err108`; else it stores its `u32`
in the block's slot `i` (region `9`) and the length `i + 1`; at the last size words `2` and `3`
are checked as for `n = 0`, else the next turn (`sz_final`, by the sizes left). The call of
`grow_one` is dead: the length `i` is below the capacity `n`.
-/

namespace ProverX64V3Clmul.Shim.DecodeHint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Callees (FPre Out Ent objAddrs frameRs NoH RtAt okq)
open ProverX64V3Clmul.Shim.Start (DecodeHintPre StatusRHintAt)
open ProverAsm.Model.End (fieldOf)
open ProverAsm.Model.Shim (Consumes badInput)
open ProverX64V3Clmul.Shim.DecodeOp (u32At u64At digit_eq toNat_trunc32 toNat_shr32 eval_eq0 eval_not)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub inRange_nat unm_of_kept)
open ProverX64V3Clmul.Prove.LeanvmProverPinDecodeHint (code)

set_option Elab.async false

@[expose] public section

sym_walk wCp := run code (jumpTable code) cuts vwCp.i vwCp.S
sym_walk wSz := run code (jumpTable code) cuts szLoop.i szLoop.S

/-- `AllocArm`'s ghosts at `chk`: the `Vec`'s pointer in RAX (its halves), words `2` and `3`, RSI
as it is, the capacity's halves, the offset `40`, the tag `4`, the length (XMM0's lane `lane`). -/
def σChk (lane : Sym) : List (Nat × Sym) :=
  [(22, .bin .or .W64 (.un .trunc .W32 (.load 0 40 8))
      (.bin .shl .W64 (.bin .shr .W64 (.load 0 40 8) (.lit 32)) (.lit 32))),
    (23, .load 3 16 8), (24, .load 3 24 8), (25, .reg .rsi), (26, .load 0 32 4), (27, .load 0 36 4),
    (28, .lit 40), (29, .lit 4), (30, lane)] ++ (List.range 7).map fun i ↦ (31 + i, .lit 0)

/-- The loop's ghosts at its start: R15 `8 n`, RBP `0`, region `8` at the sizes, region `9` at the
`Vec`'s pointer. -/
def σSz0 : List (Nat × Sym) :=
  [(45, .bin .shl .W64 (.var 45) (.lit 3)), (46, .var 46), (47, .lit 0), (51, .var 46),
    (52, .load 0 40 8)]

/-- The loop's ghosts at its next turn: RBP `8` more, regions `8` and `9` one size on. -/
def σSzS : List (Nat × Sym) :=
  [(45, .var 45), (46, .var 46), (47, .bin .add .W64 (.lit 8) (.var 47)),
    (51, .bin .add .W64 (.var 46) (.bin .add .W64 (.lit 8) (.var 47))),
    (52, .bin .add .W64 (.load 0 40 8) (.bin .mul .W64 (.bin .add .W64 (.load 0 48 8) (.lit 1)) (.lit 4)))]

end

public section

/-! ## Words -/

theorem toNat_shl3 [Kraken.Labels] (E : Env) (x : Sym) :
    ((Sym.bin .shl .W64 x (.lit 3)).eval E).toNat = (x.eval E).toNat * 8 % 2 ^ 64 := by
  show (BinOp.apply .shl .W64 (x.eval E) (BitVec.ofNat 64 3)).toNat = _
  have hs : shiftCount .W64 (BitVec.ofNat 64 3) = 3 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, hs, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rfl

/-- A `u32` from a 4-byte write of `v` at `o` in region `r`. -/
theorem u32_reg [Kraken.Labels] {env : Env} {Sy : SState} {d : MachineData} (hm : Match env Sy d)
    {r : Nat} {b : BitVec 64} {n : Nat} (hr : env.regions[r]? = some (b, n)) {o : Nat}
    (ho : o + 4 ≤ n) {v : Sym} (hf : ∀ i < 4, findWrite r (o + i) Sy.mem = some (v, i)) :
    wordOf d.dmem (b + BitVec.ofNat 64 o) 4 = (v.eval env).toNat % 2 ^ 32 := by
  refine (ProverAsm.Runtime.wordAt_of_digits (Nat.mod_lt _ (by decide)) fun i hi ↦ ?_).2
  rw [addr_add, hm.mem r b n hr (o + i) (by omega)]
  unfold memByte
  rw [hf i hi]
  congr 1
  unfold byteOf
  apply UInt8.toNat.inj
  simp only [UInt8.toNat_ofNat']
  have := digit_eq (v.eval env).toNat 0 i hi
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.zero_add] at this
  rw [← this, show 2 ^ (8 * i) = 256 ^ i by rw [Nat.pow_mul]]

/-- The word `x` below `2^32` as BitVec equality from its value. -/
theorem ofNat_toNat_eq {x : BitVec 64} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 64 n := by
  rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {names : List String} {arms : List Nat}
  {m0 : MachineData} {k Sf : Nat}

/-- A size of the first `n`, in `arms.take n`. -/
theorem getD_mem_take {i n : Nat} (hi : i < n) (hn : n ≤ arms.length) :
    arms.getD i 0 ∈ arms.take n := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have h := List.getElem_mem (l := arms.take n) (n := i) (by rw [List.length_take]; omega)
  rwa [List.getElem_take] at h

/-- The first `n` sizes below `2^32`, each of them. -/
theorem take_lt {n : Nat} (hn : n ≤ arms.length) (h : ∀ j < n, arms.getD j 0 < 2 ^ 32) :
    ∀ x ∈ arms.take n, x < 2 ^ 32 := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  rw [List.length_take] at hj
  have := h j (by omega)
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
    ← List.getElem_take (h := by rw [List.length_take]; omega)] at this

end

end

end ProverX64V3Clmul.Shim.DecodeHint
