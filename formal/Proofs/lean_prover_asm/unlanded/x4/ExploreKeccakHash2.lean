import Elf.X64.Sym.Walk
import Elf.X64.Sym.WalkCmd
import Bridge.ProverX64V3Clmul.Code.Isa.HashKeccakHash
import ProverX64V3Clmul.Shim.ProgramNew.Contract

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
open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Shim.ProgramNew.KeccakHash in
def shw (S : SState) : IO Unit := do
      for (r, i) in S.regs.zipIdx do IO.println s!"reg {i}: {repr r}"
      for w in S.mem do IO.println s!"w {repr w}"
open ProverX64V3Clmul.Shim.ProgramNew.KeccakHash
#check wEntry
#check wBack
#check wPad
#eval shw wBack.S0
#eval shw wPad.S0
#eval shw wLast.S0
#eval shw wFin.S0
#eval shw wOut.S0
#check wOut
