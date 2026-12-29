module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Rt
public import Bridge.ProverAsm.Statement.Runtime
public import Bridge.ProverX64V3Clmul.Code.Whir.StackOpenOpenBatchMixedWhirStacked
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Elf.X64.Sym.Cfg.Rt
public meta import Bridge.ProverX64V3Clmul.Code.Whir.StackOpenOpenBatchMixedWhirStacked

/-!
# `open_batch_mixed_whir_stacked`'s prefix: the cuts

From the function's entry (directive 0) to the ring switch's start (directive 86, `imulq $1560, %rbx, %r12`,
`openRingLoc`): the six pushes and the `18008`-byte frame (with its four stack probes), the `RingSwitchOpen`'s
claims' count (`16(%rcx)`, `1`, so the branch to `.LBB648_161` (1031) is refuted), the ring claim's block check
(`bzhi`, a miss to `.LBB648_162` (1036)), its end against `2^log_n` (`.LBB648_515`, 3879), the loop over the point
claims (`.LBB648_4`, 45: each claim's end against `2^log_n`, a miss to `.LBB648_517`), the claims' count against
`513` (`.LBB648_516`, 3884), the packed witness's slice (`.LBB648_518`, 3891), then the frame's words the ring switch
reads (`104(%rsp)`, RBX). Every miss ends at a panic's call: `panic_fmt` (3889) or `slice_index_fail` (3895).

The regions: 0 the frame, from `fsz = 18064` bytes below the entry's RSP to its return address, so that frame slot
`o(%rsp)` after the prologue is offset `o + 8`; 1 the two stack arguments (16 bytes from the entry's RSP + 8,
ghost 30, read-only): the point claims' count (23) and the `RingSwitchOpen`'s address; 2 the `RingSwitchOpen`
(32 bytes, ghost 24, read-only): its claims' buffer, count `1` and offset (26); 3 the ring claim (48 bytes, ghost
25, read-only), its point's length (27); 4 the stack's `Vec` (24 bytes at the entry's RDX, read-only), its buffer
(28) and length (29); in the loop's body, 5 the point claim at R9 (32 bytes, ghost 31, read-only). Ghosts at the
loop's head: R9 (31), R11 (32), RAX (33).
-/

namespace ProverAsm.Whir.X64.Ring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked

set_option Elab.async false

@[expose] public section

/-- The prefix's frame below the entry's RSP: six pushes and `18008` bytes, and the callees' return slot. -/
abbrev pfsz : Nat := 18064

/-- The jumps of the prefix and of the panic blocks it reaches (`jumpTable code` restricted). -/
def pjt : List (Nat × Nat) :=
  [(25, 1031), (30, 1036), (37, 3879), (47, 57), (54, 45), (56, 3888), (62, 3884), (77, 3891), (82, 1041),
    (1035, 31), (1040, 3888), (3883, 3888), (3890, 4490), (3896, 4490)]

/-- The calls of stop entries the prefix reaches: `panic_fmt` (3889), `slice_index_fail` (3895). -/
def pStops : List Nat := [3889, 3895]

/-- The prefix's cuts: the loop's head and body, the ring switch's start, the stops. -/
def pcuts : List Nat := [45, 48, 86] ++ pStops

/-- The entry's regions besides the frame. -/
def prest : List (Nat × Nat) := [(30, 16), (24, 32), (25, 48), (3, 24)]

/-- The stack arguments', the `RingSwitchOpen`'s, the ring claim's and the stack `Vec`'s words. -/
def pinW : List Write :=
  [⟨1, 0, 8, .var 23⟩, ⟨1, 8, 8, .ptr 2 0⟩, ⟨2, 8, 8, .ptr 3 0⟩, ⟨2, 16, 8, .lit 1⟩, ⟨2, 24, 8, .var 26⟩,
    ⟨3, 16, 8, .var 27⟩, ⟨4, 8, 8, .var 28⟩, ⟨4, 16, 8, .var 29⟩]

/-- The stack arguments past the frame's top, `18064(%rsp)` and `18072(%rsp)` after the prologue: region 1. -/
def pAl : List (Sym × Nat × Int) := [(.ptr 0 18072, 1, 0), (.ptr 0 18080, 1, 8)]

/-- **The entry** (0): the frame, the read-only regions 1 to 4 and their words. -/
def p0 : Cut2 := { Cut2.entry pfsz prest [] pinW 0 [1, 2, 3, 4] with aliases := pAl }

/-- The regions at the loop's head and at the end. -/
def prs : List (Nat × Nat) := (17, pfsz + 8) :: prest

/-- The frame's words the loop keeps: the `ProverState` at `280(%rsp)` (the entry's RDI), the claims' count `1`
at `216(%rsp)`. -/
def pfW : List Write := [⟨0, 288, 8, .var 5⟩, ⟨0, 224, 8, .lit 1⟩]

/-- The registers at the loop's head and body: RSP in the frame, RBX the point claims (the entry's R9), R15 the
stack's `Vec`, R14 the ring claim, R12 the offset, RAX the ring claim's end (33), R11 the bytes left (32), RCX
`2^log_n` (34), R8 `1`, RSI the entry's `log_n`. -/
def pRegs (r9 : Sym) : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .var 9), (.r15, .ptr 4 0), (.r14, .ptr 3 0), (.r12, .var 26), (.rax, .var 33),
    (.r9, r9), (.r11, .var 32), (.rcx, .var 34), (.r8, .lit 1), (.rsi, .var 4)]

/-- **The loop's head** (45): R9 the next point claim (31). -/
def pL : Cut2 where
  i := 45
  rs := prs
  regs := pRegs (.var 31)
  words := pinW ++ pfW
  dirty := [(0, 8, pfsz)]
  ro := [1, 2, 3, 4]
  aliases := pAl

/-- **The loop's body** (48): the point claim at R9 (region 5, ghost 31). -/
def pB : Cut2 where
  i := 48
  rs := prs ++ [(31, 32)]
  regs := pRegs (.ptr 5 0)
  words := pinW ++ pfW
  dirty := [(0, 8, pfsz)]
  ro := [1, 2, 3, 4, 5]

/-- **The ring switch's start** (86): RSP in the frame, RBX the claims' count `1`; the frame's words at `280(%rsp)`
(the `ProverState`) and `104(%rsp)` (the ring claims' buffer). -/
def pE : Cut2 where
  i := 86
  rs := prs
  regs := [(.rsp, .ptr 0 8), (.rbx, .lit 1)]
  words := pinW ++ [⟨0, 288, 8, .var 5⟩, ⟨0, 112, 8, .ptr 3 0⟩]
  dirty := [(0, 8, pfsz)]
  ro := [1, 2, 3, 4]

sym_walk wP0 := run code pjt pcuts p0.i p0.S

sym_walk wPL := run code pjt pcuts pL.i pL.S

sym_walk wPB := run code pjt pcuts pB.i pB.S

sym_walk wStop3889 := run code pjt [] 3889 stopS
sym_walk wStop3895 := run code pjt [] 3895 stopS

/-! ## The edge checks, each in the module of its walk -/

/-- The prefix's writes: the frame below the entry's return address. -/
def plim : List (Nat × Nat × Nat) := [(0, 8, pfsz)]

/-- The ring claim's end against `2^log_n` at the loop's head: `offset + 2^(len & 63)`. -/
def endS : Sym := .bin .add .W64 (.var 26) (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.var 27) (.lit 63)))

/-- The edge from the entry to the loop's head: R9 the first claim (the entry's R9), R11 `56` times the claims'
count, RAX the ring claim's end, RCX `2^log_n`. -/
def σE : List (Nat × Sym) :=
  [(31, .var 9), (32, .bin .mul .W64 (.var 23) (.lit 56)), (33, endS), (34, .bin .shl .W64 (.lit 1) (.var 4))]

/-- The edge from the loop's body to its head: R9 the next claim, R11 `56` less. -/
def σB : List (Nat × Sym) := [(31, .ptr 5 56), (32, .bin .add .W64 (.lit 18446744073709551560) (.var 32))]

/-- **`wP0`'s leaves**: the two panics' calls (`S0`, `S1`) with RSP 8 into the frame; the loop's head (`S2`). -/
theorem wP0_ok : edgeOk2 σE p0 pL 5 wP0.S2 plim = true ∧ (p0.dirty ++ plim).all (covered σE [] p0 pL) = true ∧
    wP0.S0.reg .rsp = some (.ptr 0 8) ∧ wP0.S1.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- **`wPL`'s leaves**: the panics' calls (`S0` at 3889, `S1` at 3895); the ring switch's start (`S2`); the
loop's body (`S3`, region 5 new). -/
theorem wPL_ok : edgeOk2 [] pL pE 5 wPL.S2 plim = true ∧ (pL.dirty ++ plim).all (covered [] [] pL pE) = true ∧
    edgeOk2 [] pL pB 5 wPL.S3 plim = true ∧ (pL.dirty ++ plim).all (covered [] [] pL pB) = true ∧
    wPL.S0.reg .rsp = some (.ptr 0 8) ∧ wPL.S1.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- **`wPB`'s leaves**: back to the loop's head (`S0`), the claim's end within `2^log_n`; a panic's call
(`S1`). -/
theorem wPB_ok : edgeOk2 σB pB pL 5 wPB.S0 plim = true ∧ (pB.dirty ++ plim).all (covered σB [] pB pL) = true ∧
    wPB.S1.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

end

end ProverAsm.Whir.X64.Ring
