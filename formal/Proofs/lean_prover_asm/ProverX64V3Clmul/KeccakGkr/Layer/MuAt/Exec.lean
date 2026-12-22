module

public import ProverX64V3Clmul.KeccakGkr.Layer.MuAt.Contract
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProtocolMuAt
public meta import ProverX64V3Clmul.KeccakGkr.Layer.MuAt.Contract

/-!
# `mu_at`'s walks (x86-64)

`mu_at` (`ProverX64V3Clmul.KeccakGkr.ProtocolMuAt`, 81 directives) is straight-line once `powers`'
length (`24`) and `RMFE.emb` are known: its loops over the sixteen instances and the 24 bits unroll
in the symbolic executor. Region 0 of every walk is the frame, the `muFrame` bytes below the
entry's RSP and the return address (the frame's RSP at offset 8, `powers`' `Vec` at 8, the sums at
32, the pushed RBX and R14 at 416 and 424, the return address at 432).

- `wEntry` from the entry (0): the pushes, `powers(&vec, s, 24)` (back at 8).
- `wSums` from 8 to 51, region 1 `powers`' buffer (the word at 16), region 2 `RMFE` (its label):
  limb `j` of instance `i`'s sum at `32 + 24 i + 8 j`, the `xor` of limb `j` of the powers at the
  set bits of `emb[i]` (`sumS`, `sums_ok`); the bounds checks fall away (the length is `24`).
- `wCopy` from 51: `memcpy(out, &sums, 384)` (back at 56), region 1 `memcpy`'s GOT slot.
- `wTail` from 56: the buffer's capacity is `24`, not `0`: the registers restored and `free(buf)` by
  a tail call, region 1 `free`'s GOT slot.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.MuAt

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.ProtocolMuAt

@[expose] public section

/-- The frame region's bytes: the frame and the return address. -/
abbrev frameBytes : Nat := muFrame + 8

/-- At the entry: the frame, RSP at the return address. -/
def entS : SState := init [frameBytes] [(.rsp, .ptr 0 muFrame)]

/-- The known words of `emb`, in `RMFE` (region 2). -/
def embKnown : List Write :=
  (List.range 16).map fun i ↦ ⟨2, 2048 + 4 * i, 4, .lit (LeanVM.Protocol.Verifier.rmfeEmbed.getD i 0)⟩

/-- At `powers`' return: the frame, `powers`' buffer (the word at 16), `RMFE`; the length `24`. -/
def sumsS : SState :=
  { initRo [1, 2] [frameBytes, 576, rmfeBytes] [(.rsp, .ptr 0 8)] [(rmfeLabel, 2)] []
      [(.load 0 16 8, 1, 0)] with
    known := ⟨0, 24, 8, .lit 24⟩ :: embKnown }

/-- A GOT slot's state: the frame and the slot of `l`, holding `l`'s address; `known` more
words. -/
def gotS (l : Label) (known : List Write) : SState :=
  { initRo [1] [frameBytes, 8] [(.rsp, .ptr 0 8)] [] [] [(.label (l ++ "@GOTPCREL"), 1, 0)] with
    known := ⟨1, 0, 8, .label l⟩ :: known }

/-- At the sums' end. -/
def copyS : SState := gotS "memcpy" []

/-- After `memcpy`: the capacity `24` at 8, the pushed registers at 416 and 424. -/
def tailS : SState :=
  gotS "free" [⟨0, 8, 8, .lit 24⟩, ⟨0, 416, 8, .var 0⟩, ⟨0, 424, 8, .var 1⟩]

end

set_option Elab.async false

sym_walk wEntry := run code (jumpTable code) [] 0 entS
sym_walk wSums := run code (jumpTable code) [51] 8 sumsS
sym_walk wCopy := run code (jumpTable code) [56] 51 copyS
sym_walk wTail := run code (jumpTable code) [] 56 tailS

@[expose] public section

/-- Limb `j` of instance `i`'s sum: from zero, the `xor` of limb `j` of each power `b < 24` at a
set bit of `emb[i]`, in order. -/
def sumS (i j : Nat) : Sym :=
  (List.range 24).foldl (fun acc b ↦
    if (LeanVM.Protocol.Verifier.rmfeEmbed.getD i 0).testBit b then
      .bin .xor .W64 acc (.load 1 (24 * b + 8 * j) 8)
    else acc) (.lit 0)

/-- The sums' bytes in the frame: the 384 bytes from 32. -/
def inSums (w : Write) : Bool := w.r == 0 && decide (32 ≤ w.off ∧ w.off + w.n ≤ 416)

end

public section

theorem entry_ok : wEntry.S0.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 416, 8, .reg .rbx⟩,
      ⟨0, 424, 8, .reg .r14⟩] ∧
    wEntry.S0.reg .rsp = some (.ptr 0 0) ∧ wEntry.S0.reg .rdi = some (.ptr 0 8) ∧
    wEntry.S0.reg .rdx = some (.lit 24) ∧ wEntry.S0.reg .r14 = some (.reg .rdi) ∧
    wEntry.S0.reg .rsi = some (.reg .rsi) := by heavy_decide

theorem sums_ok : (wSums.S0.mem.all inSums) = true ∧
    (List.range 16).all (fun i ↦ (List.range 3).all fun j ↦ (List.range 8).all fun t ↦
      findWrite 0 (32 + 24 * i + 8 * j + t) wSums.S0.mem == some (sumS i j, t)) = true ∧
    wSums.S0.reg .rsp = some (.ptr 0 8) ∧ wSums.S0.reg .rbx = some (.load 0 16 8) ∧
    wSums.S0.reg .r14 = some (.reg .r14) := by heavy_decide

theorem copy_ok : wCopy.S0.mem = [⟨0, 0, 8, .retAddr⟩] ∧ wCopy.S0.reg .rsp = some (.ptr 0 0) ∧
    wCopy.S0.reg .rdi = some (.reg .r14) ∧ wCopy.S0.reg .rsi = some (.ptr 0 32) ∧
    wCopy.S0.reg .rdx = some (.lit 384) ∧ wCopy.S0.reg .rbx = some (.reg .rbx) := by heavy_decide

theorem tail_ok : wTail.S0.mem = [] ∧ wTail.S0.reg .rsp = some (.ptr 0 muFrame) ∧
    wTail.S0.reg .rdi = some (.reg .rbx) ∧ wTail.S0.reg .rbx = some (.var 0) ∧
    wTail.S0.reg .r14 = some (.var 1) := by heavy_decide

theorem keep_ok : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r15],
    wEntry.S0.reg r = some (.reg r) ∧ wSums.S0.reg r = some (.reg r) ∧
      wCopy.S0.reg r = some (.reg r) ∧ wTail.S0.reg r = some (.reg r) := by heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Layer.MuAt
