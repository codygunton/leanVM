import Elf.X64.Sym.Walk
import Elf.X64.Sym.WalkCmd
import Bridge.ProverX64V3Clmul.Code.Isa.HashKeccakHash
import Native.Keccak.Lanes
import Bridge.ProverAsm.Statement.Keccak.Spec
import Bridge.ProverAsm.Statement.Transcript.Layout
import ProverAsm.Model.Keccak.Sponge.Many
import ProverAsm.Commit.X64.Merkle.Bits
import ProverAsm.Heavy
import ProverX64V3Clmul.Shim.ProgramNew.Contract
import ProverAsm.Bus.X64.LayoutTables.ContractCallees
import ProverAsm.Bus.X64.LayoutTables.Kit
import ProverX64V3Clmul.Runtime.Common
import NativeRustcX64.Hasher.FinalizeInv
import ProverAsm.Bus.X64.LayoutTables.VerifierKeccakF
import ProverAsm.Commit.X64.Mem

-- FILE Cuts




/-!
# `keccak_hash`'s cuts (x86-64)

`keccak_hash(out, data, len)` (RDI, RSI, RDX), ingested as `ProverX64V3Clmul.Isa.HashKeccakHash`. Its
frame is the 536 bytes from 528 below the entry's RSP: its calls' return slot (offset 0), the state
(8 to 207), the last block (216 to 351), copies of the state's lanes 0 to 13 (360 to 471), the five
pushed registers (488 to 527) and its return address (528). After the prologue RSP is the frame's
offset 8.

| symbolic state | directives | what |
|---|---|---|
| `entryS` | `0` to `38` or the call at `79` | the prologue, the whole blocks' count, the zero state |
| `loopS` | `38` to the call at `55` | a block (region 1, at R12) XORed into the rate, `keccak_f` |
| `backS` | `56` to `38` or the call at `79` | the next block; at the end the lanes' copies, `memcpy` |
| `padS` | `80` | the byte after the tail (region 0): `PAD_FIRST` |
| `lastS` | `81` | the block's last byte (region 0): `PAD_LAST` |
| `finS` | `82` to the call at `101` | the last block XORed into the rate, `keccak_f` |
| `outS` | `102` to `ret` | the digest at `out` (region 1), the epilogue |

The byte after the tail is at an index, which the executor places as a region of its own: each `xorb`
is a walk of one directive from a state whose only region is the byte it changes.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.KeccakHash

open NativeRustcX64 NativeRustcX64.Sym

section

/-- `memcpy`'s GOT slot (region 1) and its word. -/
def withMemcpy (rsp : Nat) : SState :=
  (init [536, 8] [(.rsp, .ptr 0 rsp)]
    (aliases := [(.label "memcpy@GOTPCREL", 1, 0)])).withKnownBytes 1 0 8 (.label "memcpy")

/-- At the entry. -/
def entryS : SState := withMemcpy 528

/-- At the loop's head, the block at region 1. -/
def loopS : SState := init [536, 136] [(.rsp, .ptr 0 8), (.r12, .ptr 1 0)]

/-- After a block's `keccak_f`. -/
def backS : SState := withMemcpy 8

/-- The address `208(%rsp,%r14)`. -/
def padAddr : Sym := .bin .add .W64 (.bin .add .W64 (.reg .rsp) (.reg .r14)) (.lit 208)

/-- After `memcpy`: the byte after the tail (region 0). -/
def padS : SState := init [1] [] (aliases := [(padAddr, (0, 0))])

/-- The address `343(%rsp)`. -/
def lastAddr : Sym := .bin .add .W64 (.reg .rsp) (.lit 343)

/-- After `PAD_FIRST`: the block's last byte (region 0). -/
def lastS : SState := init [1] [] (aliases := [(lastAddr, (0, 0))])

/-- After `PAD_LAST`. -/
def finS : SState := init [536] [(.rsp, .ptr 0 8)]

/-- After the last `keccak_f`, `out` at region 1. -/
def outS : SState := init [536, 32] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]

/-- The prologue's slots in the frame. -/
def slots : List (Nat × Reg64) := [(520, .r15), (512, .r14), (504, .r13), (496, .r12), (488, .rbx)]

end

end ProverX64V3Clmul.Shim.ProgramNew.KeccakHash

namespace ProverX64V3Clmul.Shim.ProgramNew.KeccakHash
open NativeRustcX64 ProverAsm.Runtime
def KeccakHashPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (bs : List UInt8) (m : MachineData) :
    Prop :=
  let out := reg m .rdi; let src := reg m .rsi
  RtPre rt S σ m ∧ m.df = false ∧ (reg m .rdx).toNat = bs.length ∧ BytesAt m.dmem src bs ∧
    CallerObjs σ m S [(out, 32), (src, bs.length)] ∧ Apart out 32 src bs.length ∧ GotApart out 32 ∧
    ConstsOk σ m S [(out, 32), (src, bs.length)]
def KeccakHashSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ bs, Spec (Kraken.label! keccakHashLabel) (KeccakHashPre rt S σ bs) (KeccakHashPost rt S σ bs)
end ProverX64V3Clmul.Shim.ProgramNew.KeccakHash

-- FILE Walk









/-!
# `keccak_hash`'s walks (x86-64)

The seven walks of `Cuts.lean`'s table (`wEntry`, `wLoop`, `wBack`, `wPad`, `wLast`, `wFin`, `wOut`)
and what their writes give, by the newest write of each byte of the frame (`findWrite`): checks on the
literal states, in their own module.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.KeccakHash

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Isa.HashKeccakHash (code jumpTargets)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

section

sym_walk wEntry := run code jumpTargets [38] 0 entryS
sym_walk wLoop := run code jumpTargets [] 38 loopS
sym_walk wBack := run code jumpTargets [38] 56 backS
sym_walk wPad := run code jumpTargets [81] 80 padS
sym_walk wLast := run code jumpTargets [82] 81 lastS
sym_walk wFin := run code jumpTargets [] 82 finS
sym_walk wOut := run code jumpTargets [] 102 outS

/-- The bytes of the code's copies of lanes 0 to 13, from the state's in `ws`' start memory. -/
def Copies (ws : List Write) : Prop :=
  (∀ j < 32, findWrite 0 (392 + j) ws = some (.load 0 (8 + 8 * (j / 8)) 8, j % 8)) ∧
    (∀ j < 32, findWrite 0 (360 + j) ws = some (.load 0 (40 + 8 * (j / 8)) 8, j % 8)) ∧
    (∀ j < 32, findWrite 0 (424 + j) ws = some (.load 0 (72 + 8 * (j / 8)) 8, j % 8)) ∧
    ∀ j < 16, findWrite 0 (456 + j) ws = some (.load 0 (104 + 8 * (j / 8)) 8, j % 8)

instance (ws : List Write) : Decidable (Copies ws) := by unfold Copies; infer_instance

/-- The copy of the lane at `o` that the last block's XOR reads: lanes 0 to 3 from 392, 4 to 7 from
360, 8 to 13 from 424; the lanes past them from the state. -/
def copyOff (o : Nat) : Nat :=
  if o < 32 then 392 + o else if o < 64 then 360 + (o - 32) else if o < 112 then 424 + (o - 64)
  else 8 + o

/-- Lane `i` of the state as the last block's XOR reads it, lane 14 in R12. -/
def laneS (i : Nat) : Sym := if i = 14 then .reg .r12 else .load 0 (copyOff (8 * i)) 8

end

section

/-! ## The writes -/

theorem entry_low : (∀ w ∈ wEntry.S0.mem, w.r = 0 ∧ w.off + w.n ≤ 528) ∧
    ∀ w ∈ wEntry.S1.mem, w.r = 0 ∧ w.off + w.n ≤ 528 := by decide +kernel

theorem entry_slots : ∀ p ∈ slots, ∀ i < 8,
    findWrite 0 (p.1 + i) wEntry.S0.mem = some (.reg p.2, i) ∧
      findWrite 0 (p.1 + i) wEntry.S1.mem = some (.reg p.2, i) := by decide +kernel

theorem entry_zero : (∀ j < 200, findWrite 0 (8 + j) wEntry.S0.mem = some (.lit 0, j % 8)) ∧
    ∀ j < 200, findWrite 0 (8 + j) wEntry.S1.mem = some (.lit 0, j % 8) := by decide +kernel

/-- The last block and the copies, zero when there is no whole block. -/
theorem entry_tail : ∀ j < 264, findWrite 0 (216 + j) wEntry.S1.mem =
    if 136 ≤ j ∧ j < 144 then none else some (.lit 0, j % 8) := by decide +kernel

theorem loop_low : ∀ w ∈ wLoop.S0.mem, w.r = 0 ∧ w.off + w.n ≤ 488 := by decide +kernel

theorem loop_state : ∀ j < 200, findWrite 0 (8 + j) wLoop.S0.mem =
    if j < 136 then
      some (.bin .xor .W64 (.load 0 (8 + 8 * (j / 8)) 8) (.load 1 (8 * (j / 8)) 8), j % 8)
    else none := by decide +kernel

theorem back_low : (∀ w ∈ wBack.S0.mem, w.r = 0 ∧ w.off + w.n ≤ 488) ∧
    ∀ w ∈ wBack.S1.mem, w.r = 0 ∧ w.off + w.n ≤ 488 := by decide +kernel

theorem back_state : (∀ j < 200, findWrite 0 (8 + j) wBack.S0.mem = none) ∧
    ∀ j < 200, findWrite 0 (8 + j) wBack.S1.mem = none := by decide +kernel

theorem back_copies : Copies wBack.S1.mem := by decide +kernel

theorem back_blk : ∀ j < 136, findWrite 0 (216 + j) wBack.S1.mem = some (.lit 0, j % 8) := by
  decide +kernel

theorem fin_low : ∀ w ∈ wFin.S0.mem, w.r = 0 ∧ w.off + w.n ≤ 488 := by decide +kernel

theorem fin_state : ∀ j < 200, findWrite 0 (8 + j) wFin.S0.mem =
    if j < 136 then
      some (.bin .xor .W64 (laneS (j / 8)) (.load 0 (216 + 8 * (j / 8)) 8), j % 8)
    else none := by decide +kernel

theorem out_mem : ∀ w ∈ wOut.S0.mem, w.r = 1 ∧ w.off + w.n ≤ 32 := by decide +kernel

theorem out_digest : ∀ j < 32, findWrite 1 j wOut.S0.mem =
    some (.load 0 (8 + 8 * (j / 8)) 8, j % 8) := by decide +kernel

end

end ProverX64V3Clmul.Shim.ProgramNew.KeccakHash

-- FILE Model









/-!
# `keccak_hash`'s values

`keccak_hash` (`crates/verifier/src/hash.rs`) is the sponge of the Rust-shaped model
(`ProverAsm.Model.Keccak.Sponge`): `len / 136` whole blocks absorbed from the zero state (`stN`), the
tail padded, the first four lanes' bytes (`digest_eq`). Its code keeps the state as bytes in its frame,
so the steps are stated on bytes: a block XORed into the rate byte by byte (`lanesOf_absorb`), the
digest's bytes the state's first 32 (`getD_digestOf`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.KeccakHash

open LeanVM.Semantics LeanVM.Protocol.KeccakHash ProverAsm.Model.Keccak.Sponge
open ProverAsm.Statement.Keccak (lanesOf)
open ProverAsm.Statement.Transcript (lanesBytes)

section

/-- The state after `n` whole blocks of `bs`. -/
def stN (bs : List UInt8) (n : Nat) : KeccakState :=
  absorbBlocks keccakF1600 bs n (Vector.replicate 25 0)

/-- The tail: the bytes past the whole blocks. -/
def tailOf (bs : List UInt8) : List UInt8 := bs.drop (136 * (bs.length / 136))

end

section

theorem stN_succ (bs : List UInt8) (n : Nat) :
    stN bs (n + 1) = keccakF1600 (xorRate (stN bs n) (blockOf bs (136 * n))) := by
  rw [stN, absorbBlocks_succ_last, show n * rate = 136 * n from Nat.mul_comm n 136]
  rfl

theorem length_tailOf (bs : List UInt8) : (tailOf bs).length = bs.length % 136 := by
  rw [tailOf, List.length_drop]
  omega

/-- **The digest**: the tail padded and absorbed after the whole blocks, the first four lanes. -/
theorem digest_eq (bs : List UInt8) :
    digestOf (keccakF1600 (xorRate (stN bs (bs.length / 136)) (blockOf (padBlock (tailOf bs)) 0))) =
      digestBytes (keccak256 bs) := by
  rw [← hash_eq, ProverAsm.Model.Keccak.Sponge.hash, hashFromState, keccakF_eq, tailOf, Nat.mul_comm 136]
  rfl

/-- A lane of a state's bytes. -/
theorem lane_lanesBytes (A : KeccakState) {i : Nat} (hi : i < 25) :
    littleEndianLane (lanesBytes A) i = A[i] := by
  refine (Native.Keccak.Proof.littleEndianLane_wordsBytes A.toList i).trans ?_
  rw [List.getD_eq_getElem?_getD, Vector.getElem?_toList, Vector.getElem?_eq_getElem hi]
  rfl

theorem length_lanesBytes (A : KeccakState) : (lanesBytes A).length = 200 := by
  show (Native.Keccak.wordsBytes A.toList).length = 200
  rw [Native.Keccak.Proof.length_wordsBytes, Vector.length_toList]

/-- The zero state's bytes. -/
theorem getD_lanesBytes_zero (j : Nat) :
    (lanesBytes (Vector.replicate 25 0)).getD j 0 = 0 := by
  rw [show lanesBytes (Vector.replicate 25 0) = List.replicate 200 0 by decide,
    List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

/-- **A block absorbed, byte by byte**: bytes that are the state's, XOR those of `D` from `off` in the
rate, are the lanes of `xorRate`. -/
theorem lanesOf_absorb {b D : List UInt8} {A : KeccakState} {off : Nat}
    (h : ∀ j < 200, b.getD j 0 = if j < 136 then (lanesBytes A).getD j 0 ^^^ D.getD (off + j) 0
      else (lanesBytes A).getD j 0) : lanesOf b = xorRate A (blockOf D off) := by
  apply Vector.ext
  intro i hi
  have hA := lane_lanesBytes A hi
  rw [littleEndianLane_eq] at hA
  simp only [lanesOf, xorRate, Vector.getElem_ofFn, littleEndianLane_eq]
  by_cases h17 : i < 17
  · have hD : (blockOf D off)[i] = laneOf fun k ↦ D.getD (off + 8 * i + k) 0 := by
      simp only [blockOf, Vector.getElem_ofFn, fromLeBytes]
    simp only [h17, ↓reduceDIte, hD]
    show _ = A[i] ^^^ _
    rw [← hA, ← laneOf_xor]
    refine laneOf_congr fun k hk ↦ ?_
    rw [h _ (by omega), show off + (8 * i + k) = off + 8 * i + k by omega]
    simp only [show 8 * i + k < 136 by omega, ↓reduceIte]
  · simp only [h17, ↓reduceDIte]
    show _ = A[i]
    rw [← hA]
    refine laneOf_congr fun k hk ↦ ?_
    rw [h _ (by omega)]
    simp only [show ¬8 * i + k < 136 by omega, ↓reduceIte]

/-- **The digest's bytes** are the state's first 32. -/
theorem getD_digestOf (A : KeccakState) {j : Nat} (hj : j < 32) :
    (digestOf A).getD j 0 = (lanesBytes A).getD j 0 := by
  have hl : ∀ i, (hi : i < 25) → A.toList.getD i 0 = A[i] := fun i hi ↦ by
    rw [List.getD_eq_getElem?_getD, Vector.getElem?_toList, Vector.getElem?_eq_getElem hi]
    rfl
  show (Native.Keccak.wordsBytes [A[0], A[1], A[2], A[3]]).getD j 0 =
    (Native.Keccak.wordsBytes A.toList).getD j 0
  rw [Native.Keccak.Proof.getD_wordsBytes, Native.Keccak.Proof.getD_wordsBytes]
  have h4 : j / 8 = 0 ∨ j / 8 = 1 ∨ j / 8 = 2 ∨ j / 8 = 3 := by omega
  rcases h4 with h | h | h | h <;> rw [h, hl _ (by decide)] <;> rfl

theorem length_digest (bs : List UInt8) : (digestBytes (keccak256 bs)).length = 32 := by
  simp [digestBytes, wordBytes]

/-- **The padded block's bytes**, from the tail over zeros. -/
theorem getD_pad (bs : List UInt8) {j : Nat} (hj : j < 136) :
    (padBlock (tailOf bs)).getD j 0 =
      ((if j < bs.length % 136 then bs.getD (136 * (bs.length / 136) + j) 0 else 0) ^^^
        (if j = bs.length % 136 then 1 else 0)) ^^^ (if j = 135 then 0x80 else 0) := by
  have hlt : bs.length % 136 < 136 := Nat.mod_lt _ (by decide)
  rw [getD_padBlock _ (by rw [length_tailOf]; exact hlt) hj, length_tailOf]
  congr 2
  split
  · rw [tailOf, getD_drop]
  · exact getD_of_length_le _ (by rw [length_tailOf]; omega)

/-! ## The whole blocks' count -/

/-- The multiply-high by `0xF0F0F0F0F0F0F0F1` holds the quotient by 136 from bit 7. -/
theorem mulhi136 {x : Nat} (hx : x < 2 ^ 64) : x * 17361641481138401521 / 2 ^ 64 / 2 ^ 7 = x / 136 :=
  ProverAsm.Commit.X64.Merkle.div136 hx

/-- A 64-bit number with its low 7 bits cleared. -/
theorem and_neg128 {x : Nat} (hx : x < 2 ^ 64) : x &&& (2 ^ 64 - 2 ^ 7) = x / 2 ^ 7 * 2 ^ 7 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow,
    show 2 ^ 64 - 2 ^ 7 = (2 ^ 57 - 1) * 2 ^ 7 by decide, Nat.testBit_mul_two_pow,
    Nat.testBit_two_pow_sub_one]
  by_cases h7 : 7 ≤ i
  · rw [Nat.sub_add_cancel h7]
    by_cases h64 : i < 64
    · simp [h7, show i - 7 < 57 by omega]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp
  · simp [h7]

end

#guard_axioms digest_eq
#guard_axioms lanesOf_absorb
#guard_axioms getD_digestOf

end ProverX64V3Clmul.Shim.ProgramNew.KeccakHash

-- FILE Facts










/-!
# `keccak_hash`: where things are, what its states keep

From the entry state `m0` (`KeccakHashPre`): its addresses as numbers (`Geo`, `geo_of`); the frame at
`frAt m0`, 528 bytes below the entry's RSP, its bytes `fb`; what every state between two walks keeps
(`Fr`: RSP, `out` in RBX, RBP, the pushed registers in their slots, memory as at the entry but in the
`S` bytes below RSP, the direction flag clear) and how a step keeps it (`Fr.step`); the input, the
round constants and `memcpy`'s GOT slot as at the entry; the state's bytes in the frame (`St`) and
`keccak_f` on them (`kf_pre`, `kf_post`); a walk's bytes in the frame (`walk_fb`) and outside its
writes (`walk_low`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.KeccakHash

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Hasher ProverAsm.Runtime
open LeanVM.Semantics LeanVM.Protocol.KeccakHash ProverAsm.Model.Keccak.Sponge
open ProverAsm.Statement.Keccak (lanesOf keccakFTables)
open ProverAsm.Statement.Transcript (lanesBytes)
open ProverAsm.Bus.X64.LayoutTables (rsp_sub VerifierKeccakFPre VerifierKeccakFPost
  verifierKeccakFStack tablesAt_below)

section

/-- The frame's address: 528 below the entry's RSP. -/
def frAt (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 528

/-- The frame's byte `o` in `d`. -/
def fb (m0 d : MachineData) (o : Nat) : UInt8 := (d.dmem.get? (frAt m0 + BitVec.ofNat 64 o)).getD 0

/-- `KeccakHashPre`'s addresses as numbers, `n` the input's length. -/
structure Geo (S : Nat) (m0 : MachineData) (n : Nat) : Prop where
  hS : 1008 ≤ S
  s : S ≤ (rspOf m0).toNat
  s8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64
  o : (reg m0 .rdi).toNat + 32 ≤ 2 ^ 64
  os : (reg m0 .rdi).toNat + 32 ≤ (rspOf m0).toNat - S ∨ (rspOf m0).toNat + 8 ≤ (reg m0 .rdi).toNat
  d : (reg m0 .rsi).toNat + n ≤ 2 ^ 64
  ds : 0 < n → (reg m0 .rsi).toNat + n ≤ (rspOf m0).toNat - S ∨
    (rspOf m0).toNat + 8 ≤ (reg m0 .rsi).toNat

/-- **What every state between two walks keeps**, RSP `o` bytes into the frame. -/
structure Fr (S : Nat) (m0 : MachineData) (o : Nat) (d : MachineData) : Prop where
  rsp : reg d .rsp = frAt m0 + BitVec.ofNat 64 o
  rbx : reg d .rbx = reg m0 .rdi
  rbp : reg d .rbp = reg m0 .rbp
  slots : ∀ p ∈ slots, ∀ i < 8,
    d.dmem.get? (frAt m0 + BitVec.ofNat 64 (p.1 + i)) = some (byteOf (reg m0 p.2) i)
  same : ∀ p : BitVec 64, ¬((rspOf m0).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat) →
    d.dmem.get? p = m0.dmem.get? p
  kept : Kept m0.dmem d.dmem
  df : d.df = false

/-- **The sponge's state in the frame** holds the lanes `A`. -/
def St (m0 d : MachineData) (A : KeccakState) : Prop :=
  ∀ j < 200, fb m0 d (8 + j) = (lanesBytes A).getD j 0

end

section

/-! ## Addresses -/

/-- A range none of whose bytes is in `[lo, hi)` lies on one side of it. -/
theorem side_of_bytes {a : BitVec 64} {n lo hi : Nat} (hnw : a.toNat + n ≤ 2 ^ 64) (hn : 0 < n)
    (hlh : lo < hi) (h : ∀ i < n, ¬(lo ≤ (a + BitVec.ofNat 64 i).toNat ∧
      (a + BitVec.ofNat 64 i).toNat < hi)) : a.toNat + n ≤ lo ∨ hi ≤ a.toNat := by
  by_cases h1 : a.toNat + n ≤ lo
  · exact .inl h1
  · refine .inr (Nat.le_of_not_lt fun h2 ↦ ?_)
    by_cases h3 : lo ≤ a.toNat
    · refine h 0 hn ⟨?_, ?_⟩ <;> rw [toNat_add_ofNat _ _ (by omega)] <;> omega
    · refine h (lo - a.toNat) (by omega) ⟨?_, ?_⟩ <;> rw [toNat_add_ofNat _ _ (by omega)] <;> omega

theorem scratchRet_iff {m : MachineData} {S : Nat} (hs : S ≤ (rspOf m).toNat)
    (hs8 : (rspOf m).toNat + 8 ≤ 2 ^ 64) {p : BitVec 64} :
    scratchRet m S p ↔ (rspOf m).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m).toNat + 8 := by
  unfold scratchRet
  rw [NativeRustcX64.Sym.inRange_iff (by rw [rsp_sub hs]; omega), rsp_sub hs]
  omega

theorem scratch_iff {m : MachineData} {S : Nat} (hs : S ≤ (rspOf m).toNat) {p : BitVec 64} :
    scratch m S p ↔ (rspOf m).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m).toNat := by
  have := (rspOf m).isLt
  unfold scratch
  rw [NativeRustcX64.Sym.inRange_iff (by rw [rsp_sub hs]; omega), rsp_sub hs]
  omega

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {bs : List UInt8} {m0 : MachineData}

theorem geo_of (hpre : KeccakHashPre rt S σ bs m0) (hS : 1008 ≤ S) : Geo S m0 bs.length := by
  obtain ⟨⟨⟨hs, hs8, -⟩, -⟩, -, -, -, hobj, -⟩ := hpre
  obtain ⟨-, hno, hso⟩ := hobj _ (List.mem_cons_self ..)
  obtain ⟨-, hnd, hsd⟩ := hobj (reg m0 .rsi, bs.length) (by simp)
  refine ⟨hS, hs, hs8, hno, ?_, hnd, fun hn ↦ ?_⟩
  · exact side_of_bytes hno (by decide) (by omega) fun i hi h ↦
      (hso i hi).2 ((scratchRet_iff hs hs8).mpr h)
  · exact side_of_bytes hnd hn (by omega) fun i hi h ↦
      (hsd i hi).2 ((scratchRet_iff hs hs8).mpr h)

/-- A byte of the call's stack is data memory at the entry. -/
theorem stack_mapped (hpre : KeccakHashPre rt S σ bs m0) {p : BitVec 64}
    (h1 : (rspOf m0).toNat - S ≤ p.toNat) (h2 : p.toNat < (rspOf m0).toNat + 8) :
    (m0.dmem.get? p).isSome := by
  obtain ⟨hs, hs8, hmap⟩ := hpre.1.1
  have := hmap (p.toNat - ((rspOf m0).toNat - S)) (by omega)
  rwa [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (p.toNat - ((rspOf m0).toNat - S)) = p by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [rsp_sub hs]; have := p.isLt; omega), rsp_sub hs]
    omega] at this

end

section
variable {S n : Nat} {m0 : MachineData}

theorem frAt_toNat (g : Geo S m0 n) : (frAt m0).toNat = (rspOf m0).toNat - 528 :=
  rsp_sub (by have := g.s; have := g.hS; omega)

theorem frAt_add (g : Geo S m0 n) {o : Nat} (ho : o < 536) :
    (frAt m0 + BitVec.ofNat 64 o).toNat = (rspOf m0).toNat - 528 + o := by
  have := g.s; have := g.hS; have := g.s8
  rw [toNat_add_ofNat _ _ (by rw [frAt_toNat g]; omega), frAt_toNat g]

theorem frAt_528 (m0 : MachineData) (i : Nat) :
    frAt m0 + BitVec.ofNat 64 (528 + i) = rspOf m0 + BitVec.ofNat 64 i := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, frAt, BitVec.sub_add_cancel]

/-- Input byte `i` as an address. -/
theorem src_add (g : Geo S m0 n) {i : Nat} (hi : i < n) :
    (reg m0 .rsi + BitVec.ofNat 64 i).toNat = (reg m0 .rsi).toNat + i :=
  toNat_add_ofNat _ _ (by have := g.d; omega)

/-! ## A step -/

/-- The pushed registers' slots are the frame's bytes 488 to 527. -/
theorem slots_bound : ∀ p ∈ slots, 488 ≤ p.1 ∧ p.1 + 8 ≤ 528 := by decide

/-- **A step keeps `Fr`**: RBX and RBP kept, memory changed only below the pushed registers. -/
theorem Fr.step (g : Geo S m0 n) {o o' : Nat} {d d' : MachineData} (h : Fr S m0 o d)
    (hrsp : reg d' .rsp = frAt m0 + BitVec.ofNat 64 o') (hrbx : reg d' .rbx = reg d .rbx)
    (hrbp : reg d' .rbp = reg d .rbp)
    (hs : ∀ p : BitVec 64, ¬((rspOf m0).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - 40) →
      d'.dmem.get? p = d.dmem.get? p) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df) :
    Fr S m0 o' d' where
  rsp := hrsp
  rbx := hrbx.trans h.rbx
  rbp := hrbp.trans h.rbp
  slots p hp i hi := by
    have hb := slots_bound p hp
    have := g.s; have := g.hS
    rw [hs _ (by rw [frAt_add g (by omega)]; omega)]
    exact h.slots p hp i hi
  same p hp := (hs p (by omega)).trans (h.same p hp)
  kept p hp := hk p (h.kept p hp)
  df := hdf.trans h.df

variable [Kraken.Labels]

/-- **The bytes a walk leaves**: outside the frame's first 488 bytes, where its writes lie, memory is
the walk's start's. -/
theorem walk_low (g : Geo S m0 n) {env : Env} {S' : SState} {d' : MachineData} (hm : Match env S' d')
    (hwf : env.WFRo) (h0 : env.regions[0]? = some (frAt m0, 536))
    (hw : ∀ w ∈ S'.mem, w.r = 0 ∧ w.off + w.n ≤ 488) (p : BitVec 64)
    (hp : ¬((rspOf m0).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - 40)) :
    d'.dmem.get? p = env.mem0.get? p := by
  refine hm.get?_mem0_ro hwf fun ⟨w, hw', b, sz, hb, h1, h2⟩ ↦ hp ?_
  obtain ⟨hr, hle⟩ := hw w hw'
  rw [hr, h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  rw [frAt_toNat g] at h1 h2
  have := g.s; have := g.hS
  omega

/-- **A frame byte after a walk**: the newest write's, else the start's. -/
theorem walk_fb {env : Env} {S' : SState} {d' : MachineData} (hm : Match env S' d')
    (h0 : env.regions[0]? = some (frAt m0, 536)) {o : Nat} (ho : o < 536) :
    fb m0 d' o = ((findWrite 0 o S'.mem).map fun vt ↦ byteOf (vt.1.eval env) vt.2).getD
      ((env.mem0.get? (frAt m0 + BitVec.ofNat 64 o)).getD 0) := by
  rw [fb, hm.mem 0 _ 536 h0 o ho]
  unfold memByte
  cases findWrite 0 o S'.mem <;> rfl

omit [Kraken.Labels] in
/-- **A byte of a word loaded from the frame.** -/
theorem byteOf_frame {d : MachineData} {rs : List (BitVec 64 × Nat)} {vs : Nat → BitVec 64}
    {ret : BitVec 64} {o t : Nat} (ht : t < 8) :
    byteOf ((Env.ofMachine d ((frAt m0, 536) :: rs) vs ret).load 0 o 8) t = fb m0 d (o + t) := by
  rw [byteOf_load ht (by omega)]
  rfl

end

/-! ## Read-only data -/

section
variable [Kraken.Labels] {rt : Runtime} {S o : Nat} {σ : RtState} {bs : List UInt8}
  {m0 d : MachineData}

/-- **The input is as at the entry.** -/
theorem Fr.src (hpre : KeccakHashPre rt S σ bs m0) (g : Geo S m0 bs.length) (h : Fr S m0 o d) {i : Nat}
    (hi : i < bs.length) :
    d.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 i) = some (bs.getD i 0) := by
  have := g.ds (by omega)
  rw [h.same _ (by rw [src_add g hi]; omega), hpre.2.2.2.1 i hi, List.getD_eq_getElem _ _ hi]

/-- **`memcpy`'s slot is as at the entry.** -/
theorem Fr.got (hpre : KeccakHashPre rt S σ bs m0) (g : Geo S m0 bs.length) (h : Fr S m0 o d) {i : Nat}
    (hi : i < 8) : d.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 i) =
      some (byteOf (Kraken.Labels.label! "memcpy").toBitVec i) := by
  have hn := hpre.1.2.2.2.2.2 "memcpy" (by decide) i hi
  rw [scratchRet_iff g.s g.s8] at hn
  rw [h.same _ (by omega)]
  exact ProverAsm.Bus.X64.LayoutTables.GotSlots.byte hpre.1.2.2.2.2.1 (by decide) hi

/-- `memcpy`'s slot is apart from the frame. -/
theorem got_side (hpre : KeccakHashPre rt S σ bs m0) (g : Geo S m0 bs.length) :
    (gotAddr "memcpy").toNat + 8 ≤ 2 ^ 64 ∧ ((gotAddr "memcpy").toNat + 8 ≤ (rspOf m0).toNat - S ∨
      (rspOf m0).toNat + 8 ≤ (gotAddr "memcpy").toNat) := by
  have hnw : (gotAddr "memcpy").toNat + 8 ≤ 2 ^ 64 := (hpre.1.2.2.2.2.1.1 "memcpy" (by decide)).2.1
  exact ⟨hnw, side_of_bytes hnw (by decide) (by have := g.hS; have := g.s; omega) fun i hi h ↦
    hpre.1.2.2.2.2.2 "memcpy" (by decide) i hi ((scratchRet_iff g.s g.s8).mpr h)⟩

/-- The frame is data memory. -/
theorem Fr.mapped (hpre : KeccakHashPre rt S σ bs m0) (g : Geo S m0 bs.length) (h : Fr S m0 o d) :
    Mapped d.dmem (frAt m0) 536 := fun i hi ↦
  h.kept _ (stack_mapped hpre (by rw [frAt_add g hi]; have := g.hS; omega)
    (by rw [frAt_add g hi]; have := g.hS; have := g.s; omega))

/-- The environment of the frame alone is well formed. -/
theorem Fr.wf (hpre : KeccakHashPre rt S σ bs m0) (g : Geo S m0 bs.length) (h : Fr S m0 o d)
    {vs : Nat → BitVec 64} {ret : BitVec 64} : (Env.ofMachine d [(frAt m0, 536)] vs ret).WFRo :=
  (Env.wf_of (env := Env.ofMachine d [(frAt m0, 536)] vs ret) ⟨⟨h.mapped hpre g, by
    show (frAt m0).toNat + 536 ≤ 2 ^ 64
    rw [frAt_toNat g]; have := g.s8; have := g.s; have := g.hS; omega⟩, trivial⟩
    (List.pairwise_singleton _ _)).toWFRo

/-- The environment of the frame and another region off the stack is well formed. -/
theorem Fr.wf2 (hpre : KeccakHashPre rt S σ bs m0) (g : Geo S m0 bs.length) (h : Fr S m0 o d)
    {b : BitVec 64} {c : Nat} (hmap : Mapped d.dmem b c) (hnw : b.toNat + c ≤ 2 ^ 64)
    (hs : b.toNat + c ≤ (rspOf m0).toNat - S ∨ (rspOf m0).toNat + 8 ≤ b.toNat)
    {vs : Nat → BitVec 64} {ret : BitVec 64} :
    (Env.ofMachine d [(frAt m0, 536), (b, c)] vs ret).WFRo :=
  (Env.wf_of (env := Env.ofMachine d [(frAt m0, 536), (b, c)] vs ret) ⟨⟨h.mapped hpre g, by
    show (frAt m0).toNat + 536 ≤ 2 ^ 64
    rw [frAt_toNat g]; have := g.s8; have := g.s; have := g.hS; omega⟩, ⟨hmap, hnw⟩, trivial⟩
    (List.pairwise_pair.mpr (by
      show (frAt m0).toNat + 536 ≤ b.toNat ∨ b.toNat + c ≤ (frAt m0).toNat
      rw [frAt_toNat g]; have := g.s; have := g.hS; omega))).toWFRo

/-! ## `keccak_f` on the frame's state -/

/-- **`keccak_f`'s precondition**, entered with RSP at the frame's base on the frame's state. -/
theorem kf_pre (hpre : KeccakHashPre rt S σ bs m0) (g : Geo S m0 bs.length) (h : Fr S m0 0 d)
    (hrdi : reg d .rdi = frAt m0 + BitVec.ofNat 64 8) : VerifierKeccakFPre d := by
  have hS := g.hS; have hs := g.s; have hs8 := g.s8
  have hrsp : rspOf d = frAt m0 := h.rsp.trans (BitVec.add_zero _)
  have hF := frAt_toNat g
  have hF8 := frAt_add g (o := 8) (by omega)
  have hb : (rspOf d - BitVec.ofNat 64 480).toNat = (rspOf m0).toNat - 1008 := by
    rw [hrsp, rsp_sub (by omega), hF]; omega
  have htab := (hpre.2.2.2.2.2.2.2 keccakFTables (by simp)).1
  have hst : verifierKeccakFStack = 480 := rfl
  have hoff : ∀ t ∈ keccakFTables, (Kraken.label! t.1).toBitVec.toNat + t.2.length ≤ 2 ^ 64 ∧
      ((Kraken.label! t.1).toBitVec.toNat + t.2.length ≤ (rspOf m0).toNat - S ∨
        (rspOf m0).toNat + 8 ≤ (Kraken.label! t.1).toBitVec.toNat) := fun t ht ↦ by
    obtain ⟨-, -, hnw, hap⟩ := htab t ht
    unfold Apart ProverAsm.Statement.stackOf at hap
    rw [rsp_sub hs] at hap
    exact ⟨hnw, by omega⟩
  refine ⟨h.df, ⟨?_, ?_, fun i hi ↦ ?_⟩, ?_, ⟨fun i hi ↦ ?_, ?_, ?_⟩, fun t ht ↦ ?_⟩
  · rw [hrsp, hF, hst]; omega
  · rw [hrsp, hF]; omega
  · rw [hst] at hi ⊢
    have hi' := toNat_add_ofNat (rspOf d - BitVec.ofNat 64 480) i (by rw [hb]; omega)
    rw [hb] at hi'
    exact h.kept _ (stack_mapped hpre (by omega) (by omega))
  · refine tablesAt_below (n := 528) htab hs (by rw [hst]; omega) (by rw [hrsp, frAt]) fun t ht i hi ↦ ?_
    obtain ⟨h1, h2⟩ := hoff t ht
    exact h.same _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
  · rw [hrdi, Hasher.add_ofNat_add]
    exact h.mapped hpre g _ (by omega)
  · show (reg d .rdi).toNat + 200 ≤ 2 ^ 64
    rw [hrdi, hF8]; omega
  · show (reg d .rdi).toNat + 200 ≤ (rspOf d - BitVec.ofNat 64 480).toNat ∨
      (rspOf d - BitVec.ofNat 64 480).toNat + (480 + 8) ≤ (reg d .rdi).toNat
    rw [hrdi, hF8, hb]; omega
  · obtain ⟨-, h2⟩ := hoff t ht
    show (reg d .rdi).toNat + 200 ≤ _ ∨ _ ≤ (reg d .rdi).toNat
    rw [hrdi, hF8]; omega

omit [Kraken.Labels] in
/-- **After `keccak_f`**: RSP 8 into the frame, the state permuted, the callee-saved registers kept,
memory changed only below the frame's byte 208. -/
theorem kf_post (g : Geo S m0 bs.length) (h : Fr S m0 0 d)
    (hrdi : reg d .rdi = frAt m0 + BitVec.ofNat 64 8) {A : KeccakState}
    (hA : lanesOf (NativeRustcX64.bytesOf d.dmem (frAt m0 + BitVec.ofNat 64 8) 200) = A)
    {d' : MachineData} (hrsp : rspOf d' = rspOf d + 8#64) (hpost : VerifierKeccakFPost d d') :
    Fr S m0 8 d' ∧ St m0 d' (keccakF1600 A) ∧
      ∀ r, calleeSaved r = true → reg d' r = reg d r := by
  have hS := g.hS; have hs := g.s; have hs8 := g.s8
  have hrsp0 : rspOf d = frAt m0 := h.rsp.trans (BitVec.add_zero _)
  have hF := frAt_toNat g
  have hF8 := frAt_add g (o := 8) (by omega)
  obtain ⟨hbytes, ⟨hsame, hsaved⟩, hdf⟩ := hpost
  rw [hrdi, hA] at hbytes
  refine ⟨h.step g (by show rspOf d' = _; rw [hrsp, hrsp0]) (hsaved.1 _ rfl) (hsaved.1 _ rfl)
    (fun p hp ↦ hsame p fun hr ↦ hp ?_) hsaved.2 (hdf.trans h.df.symm), fun j hj ↦ ?_, hsaved.1⟩
  · rcases hr with hr | hr
    · rw [hrdi, NativeRustcX64.Sym.inRange_iff (by rw [hF8]; omega), hF8] at hr
      omega
    · unfold ProverAsm.Statement.stackOf at hr
      rw [show verifierKeccakFStack = 480 from rfl, hrsp0,
        NativeRustcX64.Sym.inRange_iff (by rw [rsp_sub (by omega), hF]; omega), rsp_sub (by omega),
        hF] at hr
      omega
  · have := hbytes j (by rw [length_lanesBytes]; exact hj)
    rw [Hasher.add_ofNat_add] at this
    rw [fb, this, Option.getD_some, List.getD_eq_getElem _ _ (by rw [length_lanesBytes]; exact hj)]

end

end

end ProverX64V3Clmul.Shim.ProgramNew.KeccakHash

-- FILE Tail







/-!
# `keccak_hash`: the last block

From `memcpy`'s call the frame holds `Md`: the state, the copies the code made of its lanes 0 to 13
and lane 14 in R12, and the last block. `memcpy_step` copies the tail over the zero block, `pad_step`
XORs `PAD_FIRST` after it and `PAD_LAST` into its last byte (each `xorb` a walk of one directive,
`xorb_step`), and `fin_step` XORs the block into the rate and calls `keccak_f`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.KeccakHash

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Hasher ProverAsm.Runtime
open LeanVM.Semantics LeanVM.Protocol.KeccakHash ProverAsm.Model.Keccak.Sponge
open ProverAsm.Statement.Transcript (lanesBytes)
open ProverAsm.Bus.X64.LayoutTables (rsp_sub VerifierKeccakFSpec verifierKeccakFLabel)
open ProverX64V3Clmul.Isa.HashKeccakHash (code jumpTargets)

section

/-- **The last block's stage**: `Fr`; R14 the tail's length `t`; the state `A` in the frame, the
code's copies of its lanes 0 to 13, lane 14 in R12; the block's bytes `P`. -/
structure Md (S : Nat) (m0 : MachineData) (o : Nat) (A : KeccakState) (t : Nat) (P : Nat → UInt8)
    (d : MachineData) : Prop where
  fr : Fr S m0 o d
  r12 : ∀ i < 8, byteOf (reg d .r12) i = fb m0 d (120 + i)
  r14 : reg d .r14 = BitVec.ofNat 64 t
  c0 : ∀ j < 32, fb m0 d (392 + j) = fb m0 d (8 + j)
  c1 : ∀ j < 32, fb m0 d (360 + j) = fb m0 d (40 + j)
  c2 : ∀ j < 32, fb m0 d (424 + j) = fb m0 d (72 + j)
  c3 : ∀ j < 16, fb m0 d (456 + j) = fb m0 d (104 + j)
  st : St m0 d A
  blk : ∀ j < 136, fb m0 d (216 + j) = P j

end

section

variable {S n t : Nat} {m0 : MachineData} {A : KeccakState} {P P' : Nat → UInt8}

/-- **A step that changes only the last block** keeps the stage. -/
theorem Md.step {o o' : Nat} {d d' : MachineData} (h : Md S m0 o A t P d)
    (hfr : Fr S m0 o' d') (h12 : reg d' .r12 = reg d .r12) (h14 : reg d' .r14 = reg d .r14)
    (hs : ∀ i < 536, 8 ≤ i → ¬(216 ≤ i ∧ i < 352) → fb m0 d' i = fb m0 d i)
    (hb : ∀ j < 136, fb m0 d' (216 + j) = P' j) : Md S m0 o' A t P' d' where
  fr := hfr
  r12 i hi := by rw [h12, h.r12 i hi, hs _ (by omega) (by omega) (by omega)]
  r14 := h14.trans h.r14
  c0 j hj := by rw [hs _ (by omega) (by omega) (by omega), h.c0 j hj, hs _ (by omega) (by omega) (by omega)]
  c1 j hj := by rw [hs _ (by omega) (by omega) (by omega), h.c1 j hj, hs _ (by omega) (by omega) (by omega)]
  c2 j hj := by rw [hs _ (by omega) (by omega) (by omega), h.c2 j hj, hs _ (by omega) (by omega) (by omega)]
  c3 j hj := by rw [hs _ (by omega) (by omega) (by omega), h.c3 j hj, hs _ (by omega) (by omega) (by omega)]
  st j hj := by rw [hs _ (by omega) (by omega) (by omega)]; exact h.st j hj
  blk := hb

variable [Host] {k : Nat}

/-! ## `xorb` -/

/-- **`xorb $c, x`**: a walk of one directive from the state whose only region is the byte at `x`. -/
theorem xorb_step (hp : Placed code k) {i c : Nat} {a : Sym} {b : UInt8} {S1 : SState}
    (hw : run code jumpTargets [i + 1] i (init [1] [] (aliases := [(a, (0, 0))])) =
      some [⟨[], S1, .at (i + 1)⟩])
    (hmem : S1.mem = [⟨0, 0, 1, .bin .xor .W8 (.load 0 0 1) (.lit c)⟩])
    (hregs : ∀ r, S1.reg r = some (.reg r)) (hb : byteOf (BitVec.ofNat 64 c) 0 = b)
    {d : MachineData} {x : BitVec 64} (hx : a.eval (Env.ofMachine d [(x, 1)]) = x)
    (hmap : (d.dmem.get? x).isSome) {R : MachineState → Prop}
    (cont : ∀ d' : MachineData, (∀ r, reg d' r = reg d r) →
      (∀ p, p ≠ x → d'.dmem.get? p = d.dmem.get? p) →
      d'.dmem.get? x = some ((d.dmem.get? x).getD 0 ^^^ b) → Kept d.dmem d'.dmem → d'.df = d.df →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + (i + 1))⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + i)⟩ := by
  have hwf : (Env.ofMachine d [(x, 1)]).WFRo :=
    (Env.wf_of (env := Env.ofMachine d [(x, 1)]) ⟨⟨fun j hj ↦ by
        obtain rfl : j = 0 := by omega
        rw [show x + BitVec.ofNat 64 0 = x from BitVec.add_zero x]
        exact hmap, by
        show x.toNat + 1 ≤ 2 ^ 64
        have := x.isLt
        omega⟩, trivial⟩ (List.pairwise_singleton _ _)).toWFRo
  have hm : Match (Env.ofMachine d [(x, 1)]) (init [1] [] (aliases := [(a, (0, 0))])) d :=
    match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial
      ⟨by
        show a.eval (Env.ofMachine d [(x, 1)]) = x + BitVec.ofInt 64 0
        rw [hx]
        exact (BitVec.add_zero _).symm, trivial⟩
  refine walk_then hp hw hwf ⟨trivial, trivial⟩ rfl hm ⟨fun st ⟨hm', _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨d', pc⟩ := st
  obtain rfl : pc = Host.addrOf (k + (i + 1)) := hpc
  have hm' : Match (Env.ofMachine d [(x, 1)]) S1 d' := hm'
  refine cont d' (fun r ↦ hm'.regs r _ (hregs r)) (fun p hne ↦ ?_) ?_ (hm'.kept_ro hwf) hm'.df
  · refine hm'.get?_mem0_ro hwf fun ⟨w, hw', b', sz, hb', h1, h2⟩ ↦ hne ?_
    rw [hmem, List.mem_singleton] at hw'
    subst hw'
    simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    have h1' : x.toNat + 0 ≤ p.toNat := h1
    have h2' : p.toNat < x.toNat + 0 + 1 := h2
    exact BitVec.eq_of_toNat_eq (by omega)
  · have := hm'.mem 0 x 1 rfl 0 (by decide)
    rw [show x + BitVec.ofNat 64 0 = x from BitVec.add_zero x] at this
    rw [this, hmem]
    show some (byteOf (BinOp.apply .xor .W8 ((Env.ofMachine d [(x, 1)]).load 0 0 1)
      (BitVec.ofNat 64 c)) 0) = _
    rw [NativeRustcX64.Hasher.Finalize.byteOf_xorW8, byteOf_load (by decide) (by decide), hb]
    show some ((d.dmem.get? (x + BitVec.ofNat 64 0)).getD 0 ^^^ b) = _
    rw [show x + BitVec.ofNat 64 0 = x from BitVec.add_zero x]

omit [Host] in
/-- **An `xorb` on the block's byte `j`** keeps the stage. -/
theorem pad_step (g : Geo S m0 n) {j : Nat} (hj : j < 136) {b : UInt8} {d d' : MachineData}
    (h : Md S m0 8 A t P d) (hr : ∀ r, reg d' r = reg d r)
    (hs : ∀ p, p ≠ frAt m0 + BitVec.ofNat 64 (216 + j) → d'.dmem.get? p = d.dmem.get? p)
    (hx : d'.dmem.get? (frAt m0 + BitVec.ofNat 64 (216 + j)) =
      some ((d.dmem.get? (frAt m0 + BitVec.ofNat 64 (216 + j))).getD 0 ^^^ b))
    (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df) :
    Md S m0 8 A t (fun i ↦ P i ^^^ (if i = j then b else 0)) d' := by
  have hxN := frAt_add g (o := 216 + j) (by omega)
  have := g.hS; have := g.s
  have hne : ∀ i < 536, i ≠ 216 + j → fb m0 d' i = fb m0 d i := fun i hi hij ↦ by
    rw [fb, fb, hs _ fun he ↦ hij ?_]
    have h1 := congrArg BitVec.toNat he
    rw [frAt_add g hi, hxN] at h1
    omega
  refine h.step (h.fr.step g ((hr _).trans h.fr.rsp) (hr _) (hr _) (fun p hp ↦ hs p fun he ↦ hp ?_)
    hk hdf) (hr _) (hr _) (fun i hi _ hb ↦ hne i hi (by omega)) fun i hi ↦ ?_
  · rw [he, hxN]; omega
  · show fb m0 d' (216 + i) = P i ^^^ (if i = j then b else 0)
    by_cases hij : i = j
    · subst hij
      rw [ite_pos' rfl, ← h.blk i hi, fb, hx, Option.getD_some, fb]
    · rw [ite_neg' hij, hne _ (by omega) (by omega), h.blk i hi, UInt8.xor_zero]

/-! ## `memcpy` -/

/-- **`memcpy` of the tail** over the zero block. -/
theorem memcpy_step {rt : Runtime} {σ : RtState} {bs : List UInt8} {Sm : Nat} (hmc : MemcpySpec Sm)
    (hSm : Sm + 528 ≤ S) (hpre : KeccakHashPre rt S σ bs m0) (g : Geo S m0 bs.length)
    {st : MachineState} (hpc : st.pc = Kraken.Labels.label! "memcpy") {pc' : Int64}
    (hret : retOf st.data = pc')
    (h : Md S m0 0 A (bs.length % 136) (fun _ ↦ 0) st.data)
    (hrdi : reg st.data .rdi = frAt m0 + BitVec.ofNat 64 216)
    (hrsi : reg st.data .rsi = reg m0 .rsi + BitVec.ofNat 64 (136 * (bs.length / 136)))
    (hrdx : reg st.data .rdx = BitVec.ofNat 64 (bs.length % 136)) {R : MachineState → Prop}
    (cont : ∀ d, Md S m0 8 A (bs.length % 136)
        (fun j ↦ if j < bs.length % 136 then bs.getD (136 * (bs.length / 136) + j) 0 else 0) d →
      Eventually (step1 Host.exe) R ⟨d, pc'⟩) : Eventually (step1 Host.exe) R st := by
  have hS := g.hS; have hs := g.s; have hs8 := g.s8
  have hF := frAt_toNat g
  have hrsp0 : rspOf st.data = frAt m0 := h.fr.rsp.trans (BitVec.add_zero _)
  have hD := frAt_add g (o := 216) (by omega)
  -- The tail's place, as numbers.
  have hqt : 136 * (bs.length / 136) + bs.length % 136 = bs.length := Nat.div_add_mod _ _
  have ht : bs.length % 136 < 136 := Nat.mod_lt _ (by decide)
  generalize 136 * (bs.length / 136) = q at hrsi hqt cont
  generalize bs.length % 136 = t at h hrdx hqt ht cont
  have hN : (reg st.data .rdx).toNat = t := by
    rw [hrdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsrc : ∀ i, reg m0 .rsi + BitVec.ofNat 64 q + BitVec.ofNat 64 i =
      reg m0 .rsi + BitVec.ofNat 64 (q + i) := fun i ↦ Hasher.add_ofNat_add _ _ _
  have hQ : 0 < t → (reg m0 .rsi + BitVec.ofNat 64 q).toNat = (reg m0 .rsi).toNat + q :=
    fun h0 ↦ src_add g (by omega)
  have hQlt := (reg m0 .rsi + BitVec.ofNat 64 q).isLt
  have hd := g.d
  have hmpre : MemcpyPre st.data ∧ StackOk st.data Sm ∧ st.data.df = false := by
    refine ⟨⟨⟨Nat.zero_le _, by rw [hrsp0, hF]; omega, fun i hi ↦ ?_⟩, fun i hi ↦ ?_, fun i hi ↦ ?_,
      ?_, ?_, ?_, ?_⟩, ⟨by rw [hrsp0, hF]; omega, by rw [hrsp0, hF]; omega, fun i hi ↦ ?_⟩, h.fr.df⟩
    · rw [hrsp0, show frAt m0 - BitVec.ofNat 64 0 = frAt m0 from BitVec.sub_zero _]
      exact h.fr.mapped hpre g i (by omega)
    · rw [hN] at hi
      rw [hrdi, Hasher.add_ofNat_add]
      exact h.fr.mapped hpre g _ (by omega)
    · rw [hN] at hi
      rw [hrsi, hsrc, h.fr.src hpre g (by omega)]
      rfl
    · show (reg st.data .rdi).toNat + (reg st.data .rdx).toNat ≤ 2 ^ 64
      rw [hrdi, hN, hD]; omega
    · show (reg st.data .rsi).toNat + (reg st.data .rdx).toNat ≤ 2 ^ 64
      rw [hrsi, hN]
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · omega
      · rw [hQ h0]; omega
    · show (reg st.data .rdi).toNat + (reg st.data .rdx).toNat ≤ (reg st.data .rsi).toNat ∨
        (reg st.data .rsi).toNat + (reg st.data .rdx).toNat ≤ (reg st.data .rdi).toNat
      rw [hrdi, hrsi, hN, hD]
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · omega
      · have := g.ds (by omega)
        rw [hQ h0]; omega
    · show (reg st.data .rdi).toNat + (reg st.data .rdx).toNat ≤ (rspOf st.data).toNat ∨
        (rspOf st.data).toNat + 8 ≤ (reg st.data .rdi).toNat
      rw [hrdi, hN, hD, hrsp0, hF]; omega
    · have hb : (rspOf st.data - BitVec.ofNat 64 Sm).toNat = (rspOf m0).toNat - 528 - Sm := by
        rw [hrsp0, rsp_sub (by omega), hF]
      have hi' := toNat_add_ofNat (rspOf st.data - BitVec.ofNat 64 Sm) i (by rw [hb]; omega)
      rw [hb] at hi'
      exact h.fr.kept _ (stack_mapped hpre (by omega) (by omega))
  refine Eventually.bind (Spec.apply hmc hpc hmpre) fun st' ⟨hpc', hrsp', hpost, hdf⟩ ↦ ?_
  obtain ⟨⟨d2, ⟨-, hby, hso, hsv⟩, hscr⟩, hk⟩ := hpost
  obtain ⟨d', pc⟩ := st'
  obtain rfl : pc = pc' := hpc'.trans hret
  rw [hrdi, hrsi, hN] at hby
  rw [hrdi, hN] at hso
  have hrsp2 : rspOf d' = rspOf st.data + 8#64 := hrsp'
  have hscr' : SameOutside d2 d'.dmem (scratch st.data Sm) := hscr
  have hsv' : ∀ r, calleeSaved r = true → reg d' r = reg st.data r := hsv.1
  have hby' : BytesAt d2 (frAt m0 + BitVec.ofNat 64 216)
      (NativeRustcX64.bytesOf st.data.dmem (reg m0 .rsi + BitVec.ofNat 64 q) t) := hby
  have hso' : SameOutside st.data.dmem d2 (InRange (frAt m0 + BitVec.ofNat 64 216) t) := hso
  -- The scratch stack is below the frame.
  have hsc : ∀ p : BitVec 64, scratch st.data Sm p →
      (rspOf m0).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - 528 := fun p hp ↦ by
    rw [scratch_iff (by rw [hrsp0, hF]; omega), hrsp0, hF] at hp
    omega
  have hin : ∀ p : BitVec 64, InRange (frAt m0 + BitVec.ofNat 64 216) t p →
      (rspOf m0).toNat - 312 ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - 312 + t := fun p hp ↦ by
    rw [NativeRustcX64.Sym.inRange_iff (by rw [hD]; omega), hD] at hp
    omega
  have hout : ∀ i < 536, ¬(216 ≤ i ∧ i < 216 + t) → fb m0 d' i = fb m0 st.data i := fun i hi hb ↦ by
    have hiN := frAt_add g hi
    rw [fb, fb, hscr' _ fun hp ↦ by have := hsc _ hp; omega,
      hso' _ fun hp ↦ by have := hin _ hp; omega]
  refine cont d' (h.step (h.fr.step g ?_ (hsv' _ rfl) (hsv' _ rfl) (fun p hp ↦ ?_) hk
    (hdf.trans h.fr.df.symm)) (hsv' _ rfl) (hsv' _ rfl) (fun i hi _ hb ↦ hout i hi (by omega))
    fun j hj ↦ ?_)
  · show rspOf d' = _
    rw [hrsp2, hrsp0]
  · rw [hscr' _ fun hs ↦ hp (by have := hsc _ hs; omega), hso' _ fun hi ↦ hp (by have := hin _ hi; omega)]
  · show fb m0 d' (216 + j) = if j < t then bs.getD (q + j) 0 else 0
    by_cases hjt : j < t
    · have h1 := hby' j (by rw [length_bytesOf]; exact hjt)
      rw [Hasher.add_ofNat_add] at h1
      have h2 : fb m0 d' (216 + j) = (NativeRustcX64.bytesOf st.data.dmem
          (reg m0 .rsi + BitVec.ofNat 64 q) t).getD j 0 := by
        have hiN := frAt_add g (o := 216 + j) (by omega)
        rw [fb, hscr' _ fun hp ↦ by have := hsc _ hp; omega, h1, Option.getD_some, getElem_eq_getD]
      rw [h2, getD_bytesOf _ _ hjt, hsrc, h.fr.src hpre g (by omega),
        Option.getD_some, ite_pos' hjt]
    · rw [hout _ (by omega) (by omega), h.blk j hj, ite_neg' hjt]

/-! ## The last `keccak_f` -/

omit [Host] in
/-- **A lane as the last block's XOR reads it** is the state's: from its copy, from R12 or from the
state. -/
theorem lane_byte [Kraken.Labels] {o j : Nat} {d : MachineData} (h : Md S m0 o A t P d) (hj : j < 136)
    {rs : List (BitVec 64 × Nat)} {vs : Nat → BitVec 64} {ret : BitVec 64} :
    byteOf ((laneS (j / 8)).eval (Env.ofMachine d ((frAt m0, 536) :: rs) vs ret)) (j % 8) =
      fb m0 d (8 + j) := by
  by_cases h14 : j / 8 = 14
  · rw [laneS, ite_pos' h14]
    show byteOf (reg d .r12) (j % 8) = _
    rw [h.r12 _ (by omega), show 120 + j % 8 = 8 + j by omega]
  · rw [laneS, ite_neg' h14]
    show byteOf ((Env.ofMachine d ((frAt m0, 536) :: rs) vs ret).load 0 (copyOff (8 * (j / 8))) 8)
      (j % 8) = _
    rw [byteOf_frame (by omega), copyOff]
    by_cases h0 : j < 32
    · rw [ite_pos' (by omega), show 392 + 8 * (j / 8) + j % 8 = 392 + j by omega, h.c0 j h0]
    · rw [ite_neg' (by omega)]
      by_cases h1 : j < 64
      · rw [ite_pos' (by omega), show 360 + (8 * (j / 8) - 32) + j % 8 = 360 + (j - 32) by omega,
          h.c1 (j - 32) (by omega), show 40 + (j - 32) = 8 + j by omega]
      · rw [ite_neg' (by omega)]
        by_cases h2 : j < 112
        · rw [ite_pos' (by omega), show 424 + (8 * (j / 8) - 64) + j % 8 = 424 + (j - 64) by omega]
          by_cases h3 : j < 96
          · rw [h.c2 (j - 64) (by omega), show 72 + (j - 64) = 8 + j by omega]
          · rw [show 424 + (j - 64) = 456 + (j - 96) by omega, h.c3 (j - 96) (by omega),
              show 104 + (j - 96) = 8 + j by omega]
        · rw [ite_neg' (by omega), show 8 + 8 * (j / 8) + j % 8 = 8 + j by omega]

/-- **The last block absorbed**, its bytes `D`'s: XORed into the rate, then `keccak_f`. -/
theorem fin_step (hp : Placed code k) (hkf : VerifierKeccakFSpec) {rt : Runtime} {σ : RtState}
    {bs D : List UInt8} (hpre : KeccakHashPre rt S σ bs m0) (g : Geo S m0 bs.length) {d : MachineData}
    (h : Md S m0 8 A t (fun j ↦ D.getD j 0) d) {R : MachineState → Prop}
    (cont : ∀ d', Fr S m0 8 d' → St m0 d' (keccakF1600 (xorRate A (blockOf D 0))) →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + 102)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + 82)⟩ := by
  have hwf : (Env.ofMachine d [(frAt m0, 536)] (fun _ ↦ 0) (Host.addrOf (k + 102)).toBitVec).WFRo :=
    h.fr.wf hpre g
  have hm : Match (Env.ofMachine d [(frAt m0, 536)] (fun _ ↦ 0) (Host.addrOf (k + 102)).toBitVec)
      finS d :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨h.fr.rsp, trivial⟩ trivial trivial trivial
  refine walk_then hp wFin hwf ⟨rfl, trivial⟩ rfl hm ⟨fun st ⟨hm1, _, hpc⟩ ↦ ?_, trivial⟩
  have hfr1 : Fr S m0 0 st.data := h.fr.step g
    ((hm1.regs .rsp (.ptr 0 0) rfl).trans (eval_ptr rfl 0)) (hm1.regs .rbx (.reg .rbx) rfl)
    (hm1.regs .rbp (.reg .rbp) rfl) (walk_low g hm1 hwf rfl fin_low) (hm1.kept_ro hwf) hm1.df
  have hrdi : reg st.data .rdi = frAt m0 + BitVec.ofNat 64 8 :=
    (hm1.regs .rdi (.ptr 0 8) rfl).trans (eval_ptr rfl 8)
  have hA : ProverAsm.Statement.Keccak.lanesOf
      (NativeRustcX64.bytesOf st.data.dmem (frAt m0 + BitVec.ofNat 64 8) 200) =
        xorRate A (blockOf D 0) := lanesOf_absorb fun j hj ↦ by
    rw [getD_bytesOf _ _ hj, Hasher.add_ofNat_add]
    show fb m0 st.data (8 + j) = _
    rw [walk_fb hm1 rfl (by omega), fin_state j hj]
    by_cases h136 : j < 136
    · rw [ite_pos' h136, ite_pos' h136]
      simp only [Option.map_some, Option.getD_some]
      rw [show ∀ (env : Env) (a b : Sym), (Sym.bin .xor .W64 a b).eval env = a.eval env ^^^ b.eval env
        from fun env a b ↦ by simp only [Sym.eval, BinOp.apply, low_W64, ext_W64], byteOf_xor,
        lane_byte h h136, h.st j hj]
      show _ ^^^ byteOf ((Env.ofMachine d [(frAt m0, 536)] (fun _ ↦ 0)
        (Host.addrOf (k + 102)).toBitVec).load 0 (216 + 8 * (j / 8)) 8) (j % 8) = _
      rw [byteOf_frame (by omega), show 216 + 8 * (j / 8) + j % 8 = 216 + j by omega, h.blk j h136,
        Nat.zero_add]
    · rw [ite_neg' h136, ite_neg' h136]
      exact h.st j hj
  refine call_leaf hpc hkf (kf_pre hpre g hfr1 hrdi) fun st2 hpc2 hrsp2 hpost ↦ ?_
  obtain ⟨hfr2, hst2, -⟩ := kf_post g hfr1 hrdi hA hrsp2 hpost
  obtain ⟨d2, pc2⟩ := st2
  obtain rfl : pc2 = Host.addrOf (k + 102) := hpc2
  exact cont d2 hfr2 hst2

end

end ProverX64V3Clmul.Shim.ProgramNew.KeccakHash

-- FILE Blocks





/-!
# `keccak_hash`: the whole blocks

`entry_step`: the prologue zeroes the state and splits the length by `136` with a multiply-high
(`blocks_eval`); with a whole block it enters the loop, else it goes on to `memcpy`'s call. `loop_step`
absorbs block `i`, `back_step` goes back to the loop's head or, after the last block, copies the state's
lanes for the last block's XOR and calls `memcpy`. `blocks_run` chains them: from the entry to
`memcpy`'s call (`Cp`), the state all whole blocks absorbed.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.KeccakHash

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Hasher ProverAsm.Runtime
open LeanVM.Semantics LeanVM.Protocol.KeccakHash ProverAsm.Model.Keccak.Sponge
open ProverAsm.Bus.X64.LayoutTables (rsp_sub VerifierKeccakFSpec)
open ProverX64V3Clmul.Isa.HashKeccakHash (code jumpTargets)

section

/-- **At the loop's cuts**, block `i` at R12, `s` blocks absorbed. -/
structure Lp (S : Nat) (m0 : MachineData) (bs : List UInt8) (i s : Nat) (d : MachineData) : Prop where
  fr : Fr S m0 8 d
  r12 : reg d .r12 = reg m0 .rsi + BitVec.ofNat 64 (136 * i)
  r13 : reg d .r13 = frAt m0 + BitVec.ofNat 64 8
  r14 : reg d .r14 = BitVec.ofNat 64 (bs.length % 136)
  r15 : reg d .r15 = reg m0 .rsi + BitVec.ofNat 64 (136 * (bs.length / 136))
  st : St m0 d (stN bs s)

/-- **At `memcpy`'s call**: the whole blocks absorbed, the last block zero, the arguments. -/
structure Cp [Host] (k S : Nat) (m0 : MachineData) (bs : List UInt8) (st : MachineState) : Prop where
  pc : st.pc = Kraken.Labels.label! "memcpy"
  ret : retOf st.data = Host.addrOf (k + 80)
  md : Md S m0 0 (stN bs (bs.length / 136)) (bs.length % 136) (fun _ ↦ 0) st.data
  rdi : reg st.data .rdi = frAt m0 + BitVec.ofNat 64 216
  rsi : reg st.data .rsi = reg m0 .rsi + BitVec.ofNat 64 (136 * (bs.length / 136))
  rdx : reg st.data .rdx = BitVec.ofNat 64 (bs.length % 136)

/-- The multiply-high of the length. -/
def mulS : Sym := .bin .mulhi .W64 (.reg .rdx) (.lit 17361641481138401521)

/-- The whole blocks' bytes, as the prologue computes them. -/
def blocksS : Sym :=
  .bin .add .W64 (.bin .and .W64 mulS (.lit 18446744073709551488))
    (.bin .mul .W64 (.bin .shr .W64 mulS (.lit 7)) (.lit 8))

/-- There is a whole block, as the prologue tests it. -/
def blocksC : SBool := .not (.cmp .eq .W64 (.bin .and .W64 blocksS blocksS) (.lit 0))

end

section

theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun he ↦ h (by
  have := congrArg BitVec.toNat he
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this)

section
variable [Kraken.Labels] {env : Env}

theorem mul_eval : (mulS.eval env).toNat =
    (env.regs .rdx).toNat * 17361641481138401521 / 2 ^ 64 := by
  have hx := (env.regs .rdx).isLt
  simp only [mulS, Sym.eval, BinOp.apply, low_W64, ext_W64, Width.bits, BitVec.unsigned]
  rw [show ((env.regs .rdx).toNat : Int) * ((BitVec.ofNat 64 17361641481138401521).toNat : Int) =
    (((env.regs .rdx).toNat * 17361641481138401521 : Nat) : Int) by simp,
    ← Int.natCast_shiftRight, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)]
    exact Nat.mul_lt_mul_of_lt_of_le hx (by decide) (by decide))

/-- **The whole blocks' bytes**: `136 (len / 136)`. -/
theorem blocks_eval : blocksS.eval env =
    BitVec.ofNat 64 (136 * ((env.regs .rdx).toNat / 136)) := by
  have hx := (env.regs .rdx).isLt
  have hm := mul_eval (env := env)
  have e : blocksS.eval env = (mulS.eval env &&& BitVec.ofNat 64 18446744073709551488) +
      (mulS.eval env >>> 7) * BitVec.ofNat 64 8 := by
    simp only [blocksS, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rfl
  have hq := mulhi136 hx
  rw [← hm] at hq
  have hL : (BitVec.ofNat 64 18446744073709551488).toNat = 2 ^ 64 - 2 ^ 7 := by decide
  rw [e]
  generalize mulS.eval env = h at hq
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_and, hL, and_neg128 h.isLt, BitVec.toNat_mul,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem blocksC_eval : blocksC.eval env = decide (0 < (env.regs .rdx).toNat / 136) := by
  have hx := (env.regs .rdx).isLt
  have e : blocksC.eval env = !(blocksS.eval env == BitVec.ofNat 64 0) := by
    simp only [blocksC, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      BitVec.and_self]
  rw [e, blocks_eval]
  by_cases h : 0 < (env.regs .rdx).toNat / 136
  · rw [beq_eq_false_iff_ne.mpr (ofNat_ne (by omega) (by decide) (by omega)), decide_eq_true h]
    rfl
  · rw [show (env.regs .rdx).toNat / 136 = 0 by omega]
    rfl

end

variable [Host] {k S : Nat} {rt : Runtime} {σ : RtState} {bs : List UInt8} {m0 : MachineData}

omit [Host] in
/-- The frame's bytes a walk zeroed. -/
theorem fb_zero [Kraken.Labels] {env : Env} {S' : SState} {d' : MachineData} (hm : Match env S' d')
    (h0 : env.regions[0]? = some (frAt m0, 536)) {o t : Nat} (ho : o < 536)
    (hw : findWrite 0 o S'.mem = some (.lit 0, t)) : fb m0 d' o = 0 := by
  rw [walk_fb hm h0 ho, hw]
  show byteOf (BitVec.ofNat 64 0) t = 0
  simp [byteOf]

/-! ## The entry -/

/-- **The entry**: to the loop's head with a whole block, else to `memcpy`'s call. -/
theorem entry_step (hp : Placed code k) (hpre : KeccakHashPre rt S σ bs m0) (g : Geo S m0 bs.length)
    {R : MachineState → Prop}
    (cont : ∀ d, 0 < bs.length / 136 → Lp S m0 bs 0 0 d →
      Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + 38)⟩)
    (contE : ∀ st, Cp k S m0 bs st → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m0, Host.addrOf (k + 0)⟩ := by
  have hS := g.hS; have hs := g.s; have hs8 := g.s8
  have hF := frAt_toNat g
  have hrdx : (reg m0 .rdx).toNat = bs.length := hpre.2.2.1
  obtain ⟨hgN, hgS⟩ := got_side hpre g
  have hgot : ∀ i < 8, m0.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 i) =
      some (byteOf (Kraken.Labels.label! "memcpy").toBitVec i) := fun i hi ↦
    ProverAsm.Bus.X64.LayoutTables.GotSlots.byte hpre.1.2.2.2.2.1 (by decide) hi
  have hgm : Mapped m0.dmem (gotAddr "memcpy") 8 := fun i hi ↦ by rw [hgot i hi]; rfl
  let env := Env.ofMachine m0 [(frAt m0, 536), (gotAddr "memcpy", 8)] (fun _ ↦ 0)
    (Host.addrOf (k + 80)).toBitVec
  have hwf : env.WFRo := (Env.wf_of (env := env) ⟨⟨fun i hi ↦ stack_mapped hpre
      (by rw [frAt_add g hi]; omega) (by rw [frAt_add g hi]; omega), by
      show (frAt m0).toNat + 536 ≤ 2 ^ 64
      rw [hF]; omega⟩, ⟨hgm, hgN⟩, trivial⟩
    (List.pairwise_pair.mpr (by
      show (frAt m0).toNat + 536 ≤ (gotAddr "memcpy").toNat ∨
        (gotAddr "memcpy").toNat + 8 ≤ (frAt m0).toNat
      rw [hF]; omega))).toWFRo
  have hm : Match env entryS m0 :=
    (match_ofMachine (m := m0) (regions := [(frAt m0, 536), (gotAddr "memcpy", 8)])
      (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + 80)).toBitVec) (sregions := [536, 8])
      (known := [(.rsp, .ptr 0 528)]) (labels := []) (bounds := [])
      (aliases := [(.label "memcpy@GOTPCREL", 1, 0)]) ⟨rfl, rfl, trivial⟩
      ⟨(BitVec.sub_add_cancel _ _).symm, trivial⟩ trivial trivial
      ⟨(BitVec.add_zero _).symm, trivial⟩).withKnownBytes fun i hi ↦ by
        rw [Nat.zero_add]
        exact hgot i hi
  have h0 : env.regions[0]? = some (frAt m0, 536) := rfl
  have hq : blocksS.eval env = BitVec.ofNat 64 (136 * (bs.length / 136)) := by
    rw [blocks_eval, show env.regs .rdx = reg m0 .rdx from rfl, hrdx]
  have hc : blocksC.eval env = decide (0 < bs.length / 136) := by
    rw [blocksC_eval, show env.regs .rdx = reg m0 .rdx from rfl, hrdx]
  have h14 : (Sym.bin .sub .W64 (.reg .rdx) blocksS).eval env = BitVec.ofNat 64 (bs.length % 136) := by
    have e : (Sym.bin .sub .W64 (.reg .rdx) blocksS).eval env = reg m0 .rdx - blocksS.eval env := by
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rfl
    have := (reg m0 .rdx).isLt
    rw [e, hq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hrdx]
    omega
  have h15 : (Sym.bin .add .W64 (.reg .rsi) blocksS).eval env =
      reg m0 .rsi + BitVec.ofNat 64 (136 * (bs.length / 136)) := by
    rw [← hq]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rfl
  -- What both ends keep.
  have hfr : ∀ {S' : SState} {d : MachineData} {o : Nat}, Match env S' d →
      (∀ w ∈ S'.mem, w.r = 0 ∧ w.off + w.n ≤ 528) →
      (∀ p ∈ slots, ∀ i < 8, findWrite 0 (p.1 + i) S'.mem = some (.reg p.2, i)) →
      reg d .rsp = frAt m0 + BitVec.ofNat 64 o → S'.reg .rbx = some (.reg .rdi) →
      S'.reg .rbp = some (.reg .rbp) → Fr S m0 o d := fun {S' d o} hm1 hlow hsl hrsp hbx hbp ↦
    { rsp := hrsp
      rbx := hm1.regs .rbx _ hbx
      rbp := hm1.regs .rbp _ hbp
      slots := fun p hpm i hi ↦ by
        have hb := slots_bound p hpm
        rw [hm1.mem 0 _ 536 h0 (p.1 + i) (by omega)]
        unfold memByte
        rw [hsl p hpm i hi]
        rfl
      same := fun p hpn ↦ hm1.get?_mem0_ro hwf fun ⟨w, hw', b, sz, hb, h1, h2⟩ ↦ hpn (by
        obtain ⟨hr, hle⟩ := hlow w hw'
        rw [hr, h0, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        rw [hF] at h1 h2
        omega)
      kept := hm1.kept_ro hwf
      df := hm1.df.trans hpre.2.1 }
  have hz : ∀ {d : MachineData}, (∀ j < 200, fb m0 d (8 + j) = 0) → St m0 d (stN bs 0) :=
    fun h j hj ↦ (h j hj).trans (getD_lanesBytes_zero j).symm
  refine walk_then hp wEntry hwf ⟨trivial, rfl, trivial⟩ rfl hm
    ⟨fun st ⟨hm1, hcs, hpc⟩ ↦ ?_, fun st ⟨hm1, hcs, hpc⟩ ↦ ?_, trivial⟩
  · have hpos : 0 < bs.length / 136 := of_decide_eq_true (hc.symm.trans hcs.1)
    obtain ⟨d, pc⟩ := st
    obtain rfl : pc = Host.addrOf (k + 38) := hpc
    have hm1 : Match env wEntry.S0 d := hm1
    refine cont d hpos ⟨hfr hm1 entry_low.1 (fun p hpm i hi ↦ (entry_slots p hpm i hi).1)
      ((hm1.regs .rsp (.ptr 0 8) rfl).trans (eval_ptr h0 8)) rfl rfl, ?_,
      (hm1.regs .r13 (.ptr 0 8) rfl).trans (eval_ptr h0 8), (hm1.regs .r14 _ rfl).trans h14,
      (hm1.regs .r15 _ rfl).trans h15,
      hz fun j hj ↦ fb_zero hm1 h0 (by omega) (entry_zero.1 j hj)⟩
    exact (hm1.regs .r12 (.reg .rsi) rfl).trans (BitVec.add_zero _).symm
  · have hn : bs.length / 136 = 0 := Nat.eq_zero_of_not_pos (of_decide_eq_false (hc.symm.trans hcs.1))
    have hm1 : Match env wEntry.S1 st.data := hm1
    have hzs : ∀ j < 200, fb m0 st.data (8 + j) = 0 := fun j hj ↦
      fb_zero hm1 h0 (by omega) (entry_zero.2 j hj)
    have hzt : ∀ j < 264, ¬(136 ≤ j ∧ j < 144) → fb m0 st.data (216 + j) = 0 := fun j hj hn ↦
      fb_zero hm1 h0 (by omega) ((entry_tail j hj).trans (ite_neg' hn _ _))
    refine contE st ⟨hpc.1, hpc.2, ⟨hfr hm1 entry_low.2 (fun p hpm i hi ↦ (entry_slots p hpm i hi).2)
      ((hm1.regs .rsp (.ptr 0 0) rfl).trans (eval_ptr h0 0)) rfl rfl, fun i hi ↦ ?_,
      (hm1.regs .r14 _ rfl).trans h14, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_,
      by rw [hn]; exact hz hzs, fun j hj ↦ hzt j (by omega) (by omega)⟩,
      (hm1.regs .rdi (.ptr 0 216) rfl).trans (eval_ptr h0 216), (hm1.regs .rsi _ rfl).trans h15,
      (hm1.regs .rdx _ rfl).trans h14⟩
    · rw [show reg st.data .r12 = BitVec.ofNat 64 0 from hm1.regs .r12 (.lit 0) rfl,
        show 120 + i = 8 + (112 + i) by omega, hzs _ (by omega)]
      simp [byteOf]
    · rw [show 392 + j = 216 + (176 + j) by omega, hzt _ (by omega) (by omega), hzs _ (by omega)]
    · rw [show 360 + j = 216 + (144 + j) by omega, hzt _ (by omega) (by omega),
        show 40 + j = 8 + (32 + j) by omega, hzs _ (by omega)]
    · rw [show 424 + j = 216 + (208 + j) by omega, hzt _ (by omega) (by omega),
        show 72 + j = 8 + (64 + j) by omega, hzs _ (by omega)]
    · rw [show 456 + j = 216 + (240 + j) by omega, hzt _ (by omega) (by omega),
        show 104 + j = 8 + (96 + j) by omega, hzs _ (by omega)]

/-! ## The loop -/

/-- **A block absorbed**: block `i` XORed into the rate, then `keccak_f`. -/
theorem loop_step (hp : Placed code k) (hkf : VerifierKeccakFSpec)
    (hpre : KeccakHashPre rt S σ bs m0) (g : Geo S m0 bs.length) {i : Nat} (hi : i < bs.length / 136)
    {d : MachineData} (h : Lp S m0 bs i i d) {R : MachineState → Prop}
    (cont : ∀ d', Lp S m0 bs i (i + 1) d' →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + 56)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + 38)⟩ := by
  have hle : 136 * i + 136 ≤ bs.length := by omega
  have hbN : (reg m0 .rsi + BitVec.ofNat 64 (136 * i)).toNat = (reg m0 .rsi).toNat + 136 * i :=
    src_add g (by omega)
  have hgd := g.d
  have hgs := g.ds (by omega)
  have hsrc : ∀ j < 136, d.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 (136 * i) + BitVec.ofNat 64 j) =
      some (bs.getD (136 * i + j) 0) := fun j hj ↦ by
    rw [Hasher.add_ofNat_add]
    exact h.fr.src hpre g (by omega)
  let env := Env.ofMachine d [(frAt m0, 536), (reg m0 .rsi + BitVec.ofNat 64 (136 * i), 136)]
    (fun _ ↦ 0) (Host.addrOf (k + 56)).toBitVec
  have hwf : env.WFRo := h.fr.wf2 hpre g (fun j hj ↦ by rw [hsrc j hj]; rfl) (by rw [hbN]; omega)
    (by rw [hbN]; omega)
  have h0 : env.regions[0]? = some (frAt m0, 536) := rfl
  have hm : Match env loopS d :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.fr.rsp, h.r12.trans (BitVec.add_zero _).symm, trivial⟩
      trivial trivial trivial
  refine walk_then hp wLoop hwf ⟨rfl, trivial⟩ rfl hm ⟨fun st ⟨hm1, _, hpc⟩ ↦ ?_, trivial⟩
  have hfr1 : Fr S m0 0 st.data := h.fr.step g
    ((hm1.regs .rsp (.ptr 0 0) rfl).trans (eval_ptr h0 0)) (hm1.regs .rbx (.reg .rbx) rfl)
    (hm1.regs .rbp (.reg .rbp) rfl) (walk_low g hm1 hwf h0 loop_low) (hm1.kept_ro hwf) hm1.df
  have hrdi : reg st.data .rdi = frAt m0 + BitVec.ofNat 64 8 :=
    (hm1.regs .rdi (.reg .r13) rfl).trans h.r13
  have hA : ProverAsm.Statement.Keccak.lanesOf
      (NativeRustcX64.bytesOf st.data.dmem (frAt m0 + BitVec.ofNat 64 8) 200) =
        xorRate (stN bs i) (blockOf bs (136 * i)) := lanesOf_absorb fun j hj ↦ by
    rw [getD_bytesOf _ _ hj, Hasher.add_ofNat_add]
    show fb m0 st.data (8 + j) = _
    rw [walk_fb hm1 h0 (by omega), loop_state j hj]
    by_cases h136 : j < 136
    · rw [ite_pos' h136, ite_pos' h136]
      simp only [Option.map_some, Option.getD_some, Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [byteOf_xor, byteOf_frame (by omega), show 8 + 8 * (j / 8) + j % 8 = 8 + j by omega,
        h.st j hj, byteOf_load (by omega) (by omega), show 8 * (j / 8) + j % 8 = j by omega]
      show _ ^^^ (d.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 (136 * i) + BitVec.ofNat 64 j)).getD 0 = _
      rw [hsrc j h136, Option.getD_some]
    · rw [ite_neg' h136, ite_neg' h136]
      exact h.st j hj
  refine call_leaf hpc hkf (kf_pre hpre g hfr1 hrdi) fun st2 hpc2 hrsp2 hpost ↦ ?_
  obtain ⟨hfr2, hst2, hsv⟩ := kf_post g hfr1 hrdi hA hrsp2 hpost
  obtain ⟨d2, pc2⟩ := st2
  obtain rfl : pc2 = Host.addrOf (k + 56) := hpc2
  exact cont d2 ⟨hfr2,
    (hsv .r12 rfl).trans ((hm1.regs .r12 (.ptr 1 0) rfl).trans (BitVec.add_zero _)),
    (hsv .r13 rfl).trans ((hm1.regs .r13 (.reg .r13) rfl).trans h.r13),
    (hsv .r14 rfl).trans ((hm1.regs .r14 (.reg .r14) rfl).trans h.r14),
    (hsv .r15 rfl).trans ((hm1.regs .r15 (.reg .r15) rfl).trans h.r15),
    by rw [stN_succ]; exact hst2⟩

/-- **After a block**: to the next one, or, after the last, to `memcpy`'s call. -/
theorem back_step (hp : Placed code k) (hpre : KeccakHashPre rt S σ bs m0) (g : Geo S m0 bs.length)
    {i : Nat} (hi : i < bs.length / 136) {d : MachineData} (h : Lp S m0 bs i (i + 1) d)
    {R : MachineState → Prop}
    (cont : ∀ d', i + 1 < bs.length / 136 → Lp S m0 bs (i + 1) (i + 1) d' →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + 38)⟩)
    (contE : ∀ st, Cp k S m0 bs st → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + 56)⟩ := by
  obtain ⟨hgN, hgS⟩ := got_side hpre g
  have hgd := g.d
  let env := Env.ofMachine d [(frAt m0, 536), (gotAddr "memcpy", 8)] (fun _ ↦ 0)
    (Host.addrOf (k + 80)).toBitVec
  have hwf : env.WFRo := h.fr.wf2 hpre g (fun j hj ↦ by rw [h.fr.got hpre g hj]; rfl) hgN hgS
  have h0 : env.regions[0]? = some (frAt m0, 536) := rfl
  have hm : Match env backS d :=
    (match_ofMachine (m := d) (regions := [(frAt m0, 536), (gotAddr "memcpy", 8)])
      (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + 80)).toBitVec) (sregions := [536, 8])
      (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := [])
      (aliases := [(.label "memcpy@GOTPCREL", 1, 0)]) ⟨rfl, rfl, trivial⟩ ⟨h.fr.rsp, trivial⟩
      trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩).withKnownBytes fun i hi ↦ by
        rw [Nat.zero_add]
        exact h.fr.got hpre g hi
  have hnext : reg d .r12 + BitVec.ofNat 64 136 = reg m0 .rsi + BitVec.ofNat 64 (136 * (i + 1)) := by
    rw [h.r12, Hasher.add_ofNat_add, Nat.mul_succ]
  have h12 : (Sym.bin .add .W64 (.lit 136) (.reg .r12)).eval env =
      reg m0 .rsi + BitVec.ofNat 64 (136 * (i + 1)) := by
    rw [← hnext, BitVec.add_comm]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rfl
  have hc : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.lit 136) (.reg .r12)) (.reg .r15))).eval env =
      !decide (i + 1 = bs.length / 136) := by
    have e : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.lit 136) (.reg .r12)) (.reg .r15))).eval env =
        !((Sym.bin .add .W64 (.lit 136) (.reg .r12)).eval env == reg d .r15) := by
      simp only [SBool.eval, CmpOp.apply, low_W64]
      rfl
    rw [e, h12, h.r15]
    by_cases hl : i + 1 = bs.length / 136
    · rw [hl, decide_eq_true rfl, beq_self_eq_true]
    · have hne : reg m0 .rsi + BitVec.ofNat 64 (136 * (i + 1)) ≠
          reg m0 .rsi + BitVec.ofNat 64 (136 * (bs.length / 136)) := fun he ↦
        ofNat_ne (by omega) (by omega) (by omega) ((BitVec.add_right_inj _).mp he)
      rw [beq_eq_false_iff_ne.mpr hne, decide_eq_false hl]
  refine walk_then hp wBack hwf ⟨trivial, rfl, trivial⟩ rfl hm
    ⟨fun st ⟨hm1, hcs, hpc⟩ ↦ ?_, fun st ⟨hm1, hcs, hpc⟩ ↦ ?_, trivial⟩
  · have hl : i + 1 ≠ bs.length / 136 := by
      have := hc.symm.trans hcs.1
      simpa using this
    obtain ⟨d', pc⟩ := st
    obtain rfl : pc = Host.addrOf (k + 38) := hpc
    have hm1 : Match env wBack.S0 d' := hm1
    refine cont d' (by omega) ⟨h.fr.step g ((hm1.regs .rsp (.ptr 0 8) rfl).trans (eval_ptr h0 8))
      (hm1.regs .rbx (.reg .rbx) rfl) (hm1.regs .rbp (.reg .rbp) rfl)
      (walk_low g hm1 hwf h0 back_low.1) (hm1.kept_ro hwf) hm1.df, (hm1.regs .r12 _ rfl).trans h12,
      (hm1.regs .r13 (.reg .r13) rfl).trans h.r13, (hm1.regs .r14 (.reg .r14) rfl).trans h.r14,
      (hm1.regs .r15 (.reg .r15) rfl).trans h.r15, fun j hj ↦ ?_⟩
    rw [walk_fb hm1 h0 (by omega), back_state.1 j hj]
    exact h.st j hj
  · have hl : i + 1 = bs.length / 136 := by
      have := hc.symm.trans hcs.1
      simpa using this
    have hm1 : Match env wBack.S1 st.data := hm1
    have hst : ∀ j < 200, fb m0 st.data (8 + j) = fb m0 d (8 + j) := fun j hj ↦ by
      rw [walk_fb hm1 h0 (by omega), back_state.2 j hj]
      rfl
    have hcp : ∀ o o' t, o < 536 → t < 8 →
        findWrite 0 o wBack.S1.mem = some (.load 0 o' 8, t) → fb m0 st.data o = fb m0 d (o' + t) :=
      fun o o' t ho ht hw ↦ by
        rw [walk_fb hm1 h0 ho, hw]
        exact byteOf_frame ht
    obtain ⟨hc0, hc1, hc2, hc3⟩ := back_copies
    refine contE st ⟨hpc.1, hpc.2, ⟨h.fr.step g ((hm1.regs .rsp (.ptr 0 0) rfl).trans (eval_ptr h0 0))
      (hm1.regs .rbx (.reg .rbx) rfl) (hm1.regs .rbp (.reg .rbp) rfl)
      (walk_low g hm1 hwf h0 back_low.2) (hm1.kept_ro hwf) hm1.df, fun i hi ↦ ?_,
      (hm1.regs .r14 (.reg .r14) rfl).trans h.r14, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_,
      fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ fb_zero hm1 h0 (by omega) (back_blk j hj)⟩,
      (hm1.regs .rdi (.ptr 0 216) rfl).trans (eval_ptr h0 216),
      (hm1.regs .rsi (.reg .r15) rfl).trans h.r15, (hm1.regs .rdx (.reg .r14) rfl).trans h.r14⟩
    · rw [show reg st.data .r12 = env.load 0 120 8 from hm1.regs .r12 (.load 0 120 8) rfl,
        show 120 + i = 8 + (112 + i) by omega, hst _ (by omega),
        show 8 + (112 + i) = 120 + i by omega]
      exact byteOf_frame hi
    · rw [hcp _ _ _ (by omega) (by omega) (hc0 j hj), hst j (by omega),
        show 8 + 8 * (j / 8) + j % 8 = 8 + j by omega]
    · rw [hcp _ _ _ (by omega) (by omega) (hc1 j hj), show 40 + j = 8 + (32 + j) by omega,
        hst _ (by omega), show 40 + 8 * (j / 8) + j % 8 = 8 + (32 + j) by omega]
    · rw [hcp _ _ _ (by omega) (by omega) (hc2 j hj), show 72 + j = 8 + (64 + j) by omega,
        hst _ (by omega), show 72 + 8 * (j / 8) + j % 8 = 8 + (64 + j) by omega]
    · rw [hcp _ _ _ (by omega) (by omega) (hc3 j hj), show 104 + j = 8 + (96 + j) by omega,
        hst _ (by omega), show 104 + 8 * (j / 8) + j % 8 = 8 + (96 + j) by omega]
    · rw [hst j hj, ← hl]
      exact h.st j hj

/-- **From the entry to `memcpy`'s call.** -/
theorem blocks_run (hp : Placed code k) (hkf : VerifierKeccakFSpec)
    (hpre : KeccakHashPre rt S σ bs m0) (g : Geo S m0 bs.length) {R : MachineState → Prop}
    (contE : ∀ st, Cp k S m0 bs st → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m0, Host.addrOf (k + 0)⟩ := by
  have hloop : ∀ n i d, i + (n + 1) = bs.length / 136 → Lp S m0 bs i i d →
      Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + 38)⟩ := by
    intro n
    induction n with
    | zero =>
      intro i d hn h
      exact loop_step hp hkf hpre g (by omega) h fun d' h' ↦
        back_step hp hpre g (by omega) h' (fun _ hlt _ ↦ absurd hlt (by omega)) contE
    | succ n ih =>
      intro i d hn h
      exact loop_step hp hkf hpre g (by omega) h fun d' h' ↦
        back_step hp hpre g (by omega) h' (fun d2 _ h2 ↦ ih (i + 1) d2 (by omega) h2) contE
  exact entry_step hp hpre g (fun d hpos h ↦ hloop (bs.length / 136 - 1) 0 d (by omega) h) contE

end

end ProverX64V3Clmul.Shim.ProgramNew.KeccakHash

-- FILE Spec







/-!
# `keccak_hash` meets its contract (x86-64)

`keccakHash_spec`: `KeccakHashSpec` for the pinned `verifier::hash::keccak_hash`, from its placed code,
the placed `verifier::hash::keccak_f` it calls and `memcpy`'s contract. The stack: its frame's 528
bytes, then `keccak_f`'s 480 or `memcpy`'s. `out_step` is the end: the state's first 32 bytes to `out`,
the epilogue, `ret`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.KeccakHash

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Hasher ProverAsm.Runtime
open LeanVM.Semantics LeanVM.Protocol.KeccakHash ProverAsm.Model.Keccak.Sponge
open ProverAsm.Statement.Transcript (lanesBytes)
open ProverAsm.Bus.X64.LayoutTables (VerifierKeccakFSpec verifierKeccakF_spec word_of_bytes)
open ProverX64V3Clmul.Isa.HashKeccakHash (code)

section

variable [Host] {k S : Nat} {rt : Runtime} {σ : RtState} {bs : List UInt8} {m0 : MachineData}

omit [Host] in
/-- **A pushed register**, loaded back. -/
theorem load_slot {o : Nat} {d : MachineData} (h : Fr S m0 o d) {p : Nat × Reg64} (hp : p ∈ slots)
    {rs : List (BitVec 64 × Nat)} {vs : Nat → BitVec 64} {ret : BitVec 64} :
    (Env.ofMachine d ((frAt m0, 536) :: rs) vs ret).load 0 p.1 8 = reg m0 p.2 := by
  rw [Env.load_of_bytesAt (bs := (List.range 8).map (byteOf (reg m0 p.2))) (by simp) ?_,
    ofInt_ofBytes_byteOf]
  intro i hi
  have hi8 : i < 8 := by simpa using hi
  show d.dmem.get? (frAt m0 + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) = _
  rw [Hasher.add_ofNat_add, h.slots p hp i hi8]
  simp

omit [Host] in
/-- **The return address**, loaded from the frame. -/
theorem load_ret [Kraken.Labels] (hpre : KeccakHashPre rt S σ bs m0) (g : Geo S m0 bs.length) {o : Nat}
    {d : MachineData} (h : Fr S m0 o d) {rs : List (BitVec 64 × Nat)} {vs : Nat → BitVec 64}
    {ret : BitVec 64} : Int64.ofBitVec
      ((Env.ofMachine d ((frAt m0, 536) :: rs) vs ret).load 0 528 8) = retOf m0 := by
  have hs8 := g.s8
  rw [retOf_eq_word, word_of_bytes fun i hi ↦ ?_]
  have ht := toNat_add_ofNat (rspOf m0) i (by omega)
  rw [byteOf_frame hi, fb, frAt_528, h.same _ (by omega)]
  have := stack_mapped hpre (p := rspOf m0 + BitVec.ofNat 64 i) (by omega) (by omega)
  revert this
  cases m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 i) <;> simp

/-- **The end**: the digest to `out`, the epilogue, `ret`. -/
theorem out_step (hp : Placed code k) (hpre : KeccakHashPre rt S σ bs m0) (g : Geo S m0 bs.length)
    {d : MachineData} (h : Fr S m0 8 d) {A : KeccakState} (hA : St m0 d A)
    (hd : digestOf A = digestBytes (keccak256 bs)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      KeccakHashPost rt S σ bs m0 st.data) ⟨d, Host.addrOf (k + 102)⟩ := by
  obtain ⟨hmapO, -, hoo⟩ := hpre.2.2.2.2.1 (reg m0 .rdi, 32) (by simp)
  have hmapO : Mapped m0.dmem (reg m0 .rdi) 32 := hmapO
  let env := Env.ofMachine d [(frAt m0, 536), (reg m0 .rdi, 32)]
  have hwf : env.WFRo := h.wf2 hpre g (fun i hi ↦ h.kept _ (hmapO i hi)) g.o g.os
  have hm : Match env outS d :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.rsp, h.rbx.trans (BitVec.add_zero _).symm, trivial⟩
      trivial trivial trivial
  have h0 : env.regions[0]? = some (frAt m0, 536) := rfl
  refine walk_then hp wOut hwf ⟨trivial, trivial⟩ rfl hm ⟨fun st ⟨hm1, _, hpc⟩ ↦ ?_, trivial⟩
  have hm1 : Match env wOut.S0 st.data := hm1
  have hslot : ∀ p ∈ slots, wOut.S0.reg p.2 = some (.load 0 p.1 8) → reg st.data p.2 = reg m0 p.2 :=
    fun p hpm hr ↦ (hm1.regs p.2 _ hr).trans (load_slot h hpm)
  have hO : ∀ p : BitVec 64, InRange (reg m0 .rdi) 32 p ↔
      (reg m0 .rdi).toNat ≤ p.toNat ∧ p.toNat < (reg m0 .rdi).toNat + 32 := fun p ↦
    NativeRustcX64.Sym.inRange_iff g.o
  -- Memory changed only in the scratch stack and `out`.
  have hsame : SameOutside m0.dmem st.data.dmem
      (fun p ↦ scratch m0 S p ∨ InRange (reg m0 .rdi) 32 p) := fun p hpn ↦ by
    have hn1 : ¬scratch m0 S p := fun h ↦ hpn (.inl h)
    have hn2 : ¬InRange (reg m0 .rdi) 32 p := fun h ↦ hpn (.inr h)
    rw [scratch_iff g.s] at hn1
    rw [hO] at hn2
    refine (hm1.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hn2 ?_).trans (h.same p hn1)
    obtain ⟨hr, hle⟩ := out_mem w hw
    rw [hr] at hb
    have hb' : some (reg m0 .rdi, 32) = some (b, sz) := hb
    rw [Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    omega
  have hkept : Kept m0.dmem st.data.dmem := fun p hp ↦ hm1.kept_ro hwf p (h.kept p hp)
  have hown : ∀ p, scratch m0 S p ∨ InRange (reg m0 .rdi) 32 p → ¬σ.own p := fun p hpw ho ↦ by
    rcases hpw with hpw | hpw
    · refine hpre.1.2.2.2.1 p ?_ ho
      rw [scratch_iff g.s] at hpw
      rw [scratchRet_iff g.s g.s8]
      omega
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hpw
      exact (hoo i hi).1 ho
  have hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬(scratch m0 S (gotAddr l + BitVec.ofNat 64 i) ∨
      InRange (reg m0 .rdi) 32 (gotAddr l + BitVec.ofNat 64 i)) := fun l hl i hi hpw ↦ by
    rcases hpw with hpw | hpw
    · refine hpre.1.2.2.2.2.2 l hl i hi ?_
      rw [scratch_iff g.s] at hpw
      rw [scratchRet_iff g.s g.s8]
      omega
    · exact hpre.2.2.2.2.2.2.1 l hl i hi hpw
  refine .done _ ⟨hpc.trans (load_ret hpre g h), ?_, σ, hm1.df.trans h.df,
    ⟨⟨⟨fun r hr ↦ ?_, hkept⟩, rt.inv_frame σ _ _ hpre.1.2.1 fun p hp ↦ hsame p fun hw ↦ hown p hw hp,
      ProverX64V3Clmul.Runtime.LiveApart.of_kept hpre.1.2.2.1 hkept, fun p hpn ↦ hsame p fun hw ↦
        hpn (hw.elim (fun hw ↦ .inr (.inl hw)) fun hw ↦ .inr (.inr (.inl hw))),
      fun p hp ↦ .inl hp, ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hpre.1.2.2.2.2.1 hsame hgot⟩,
      fun p hp ↦ .inl hp⟩, fun _ hb ↦ hb, fun _ hb ↦ hb, fun j hj ↦ ?_,
    HoleKept.of_sameOutside hsame fun p hpw ↦ ?_⟩
  · refine (hm1.regs .rsp (.ptr 0 536) rfl).trans ((eval_ptr h0 536).trans ?_)
    exact frAt_528 m0 8
  · cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact hslot (488, .rbx) (by simp [slots]) rfl
    · exact (hm1.regs .rbp (.reg .rbp) rfl).trans h.rbp
    · exact hslot (496, .r12) (by simp [slots]) rfl
    · exact hslot (504, .r13) (by simp [slots]) rfl
    · exact hslot (512, .r14) (by simp [slots]) rfl
    · exact hslot (520, .r15) (by simp [slots]) rfl
  · have hj32 : j < 32 := by rwa [length_digest] at hj
    rw [hm1.mem 1 (reg m0 .rdi) 32 rfl j hj32]
    unfold memByte
    rw [out_digest j hj32]
    show some (byteOf (env.load 0 (8 + 8 * (j / 8)) 8) (j % 8)) = _
    rw [byteOf_frame (by omega), show 8 + 8 * (j / 8) + j % 8 = 8 + j by omega, hA j (by omega),
      ← getD_digestOf A hj32, hd, List.getD_eq_getElem _ _ hj]
  · rcases hpw with hpw | hpw
    · exact StackOk.isSome_of_scratch hpre.1.1 (Nat.le_refl _) hpw
    · exact Mapped.isSome_of_inRange hmapO hpw

/-- **`keccak_hash` meets its contract**, given `keccak_f`'s and `memcpy`'s. -/
theorem keccakHash_spec_of (hp : Placed code k) (hkf : VerifierKeccakFSpec) {Sm : Nat}
    (hmc : MemcpySpec Sm) (hSm : Sm + 528 ≤ S) (hS : 1008 ≤ S) : KeccakHashSpec rt S := by
  intro σ bs m0 hpre
  have g := geo_of hpre hS
  rw [show Kraken.label! keccakHashLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  refine blocks_run hp hkf hpre g fun st hc ↦ ?_
  refine memcpy_step hmc hSm hpre g hc.pc hc.ret hc.md hc.rdi hc.rsi hc.rdx fun d1 h1 ↦ ?_
  have ht : bs.length % 136 < 136 := Nat.mod_lt _ (by decide)
  have hmap := h1.fr.mapped hpre g
  -- `PAD_FIRST` after the tail.
  refine xorb_step (x := frAt m0 + BitVec.ofNat 64 (216 + bs.length % 136)) hp wPad rfl
    (fun r ↦ by cases r <;> rfl) (b := 1) rfl ?_ (hmap _ (by omega)) fun d2 hr2 hs2 hx2 hk2 hd2 ↦ ?_
  · show BinOp.apply .add .W64 (BinOp.apply .add .W64 (reg d1 .rsp) (reg d1 .r14)) (BitVec.ofNat 64 208) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [h1.fr.rsp, h1.r14, Hasher.add_ofNat_add, Hasher.add_ofNat_add]
    congr 2
    omega
  have h2 := pad_step g ht h1 hr2 hs2 hx2 hk2 hd2
  -- `PAD_LAST` in the last byte.
  refine xorb_step (x := frAt m0 + BitVec.ofNat 64 (216 + 135)) hp wLast rfl
    (fun r ↦ by cases r <;> rfl) (b := 0x80) rfl ?_ (h2.fr.mapped hpre g _ (by omega))
    fun d3 hr3 hs3 hx3 hk3 hd3 ↦ ?_
  · show BinOp.apply .add .W64 (reg d2 .rsp) (BitVec.ofNat 64 343) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [h2.fr.rsp, Hasher.add_ofNat_add]
  have h3 := pad_step g (by decide) h2 hr3 hs3 hx3 hk3 hd3
  have h3' : Md S m0 8 (stN bs (bs.length / 136)) (bs.length % 136)
      (fun j ↦ (padBlock (tailOf bs)).getD j 0) d3 :=
    { h3 with blk := fun j hj ↦ (h3.blk j hj).trans (getD_pad bs hj).symm }
  exact fin_step hp hkf hpre g h3' fun d4 hfr4 hst4 ↦ out_step hp hpre g hfr4 hst4 (digest_eq bs)

/-- **`keccak_hash` meets its contract**, from its placed code, `keccak_f`'s and `memcpy`'s contract:
its frame's 528 bytes of stack, then `keccak_f`'s 480 or `memcpy`'s `Sm`. -/
theorem keccakHash_spec {kf : Nat} (hp : Placed code k)
    (hpf : Placed ProverX64V3Clmul.Verifier.HashKeccakF.code kf) {Sm : Nat} (hmc : MemcpySpec Sm)
    (hSm : Sm + 528 ≤ S) (hS : 1008 ≤ S) : KeccakHashSpec rt S :=
  keccakHash_spec_of hp (verifierKeccakF_spec hpf) hmc hSm hS

end

#guard_axioms keccakHash_spec

end ProverX64V3Clmul.Shim.ProgramNew.KeccakHash
