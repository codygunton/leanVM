module

public import ProverAsm.Bus.X64.Balance.Layouts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Balance.Layouts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance

/-!
# `leaf::prove_balance`: the samples (432 to 776)

`let w = ps.sample_vec(16); let beta = ps.sample();`: `malloc(384)` (436) for `w`, then sixteen times `sample`, `sample`
inlined: no ground challenge waits (`PsPre`, and `duplex` keeps the ground), so each is a call of `duplex` on the
`ProverState`'s `FiatShamirState` at its first 240 bytes (region 7, ghost 30, the eighth stack argument), its 24 bytes
out at `272(%rsp)`, copied to `w`'s slot. `β`'s call (775) writes its 24 bytes at `1216(%rsp)`.

The cuts: `c432` after `check_bus_shape`; `c437` after `malloc`, `w`'s block in ghost 79, its region 8 from `cS 1` on; `cS k` after the
`k`-th call of `duplex` (`459 + 20 (k - 1)`, the sixteenth at 759); `cB` after `β`'s (776). The `ProverState`'s
bytes are outer memory (`Out`: the transcript's calls write them), so its region is born, as `w`'s block. Ghosts: 78 `40 n` of the
push side (R9, stored at `728(%rsp)`); 80 to 127 the samples' words, sample `j`'s limb `t` ghost `80 + 3 j + t`; 128 to
130 `β`'s. The ground's tag, the `FiatShamirState`'s first word, is `0` at every cut (`ground = none`: `PsPre`, and
`duplex` keeps the ground), so the walks take no `ground.take()` branch and a call of `duplex` leaves those 8 bytes.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus ProverX64V3Clmul.Bus.LeafProveBalance

set_option Elab.async false

@[expose] public section

/-- The words every cut of the samples keeps: the layouts', the ground's tag `0`. -/
def sampW : List Write := baseW ++ entryW ++ [blkW] ++ laysW 2 ++ [⟨7, 0, 8, .lit 0⟩]

/-- `40 n` of the push side at `728(%rsp)` (ghost 78). -/
def r9W : Write := slotW 728 (.var 78)

/-- The word 445 stores at `1104(%rsp)`: the `ProverState`'s sponge, 8 past its `FiatShamirState` (the eighth stack
argument, ghost 30), which part C reads (5846); every cut from 445 to 3466 keeps it. -/
def spW : Write := slotW 1104 (.bin .add .W64 (.var 30) (.lit 8))

/-- The regions of the samples' cuts: the `FiatShamirState` (region 7, ghost 30). -/
def rsS : List (Nat × Nat) := rsF ++ [(30, 240)]

/-- The frame's slots the samples' aligned vector moves read or write: `272(%rsp)` and `1216(%rsp)`, at `280` and `1224`
of region 0 (RSP after the prologue is 16-aligned). -/
def alignS : List (Sym × Nat) := [alignFactAt 0 280 16, alignFactAt 0 1224 16]

/-- **After `check_bus_shape`** (432): R9 `40 n` (ghost 78), R14 the push layout's `μ` (45); `malloc` returns to
437. -/
def c432 : Cut2 where
  i := 432
  rs := rsS
  regs := [(.rsp, .ptr 0 8), (.r9, .var 78), (.r12, .var 4), (.r13, .var 40), (.r14, .var 45), (.r15, .var 2),
    (.rbp, .var 8)]
  words := sampW
  dirty := dirtyF ++ [(7, 0, 240)]
  born := [7]
  aliases := [(.var 30, 7, 0)]
  labels := labsF
  ro := roF
  ret := 437

/-- **After `malloc`** (437): RAX `w`'s block (ghost 79), null or not: its region (8) is born at the first call of
`duplex`, past the null check. -/
def c437 : Cut2 where
  i := 437
  rs := rsS
  regs := [(.rsp, .ptr 0 8), (.rax, .var 79), (.r13, .var 40), (.r14, .var 45), (.r15, .var 2), (.rbp, .var 8)]
  words := sampW ++ [r9W]
  dirty := dirtyF ++ [(7, 0, 240)]
  born := [7]
  bounds := alignS
  aliases := [(.var 30, 7, 0)]
  labels := labsF
  ro := roF
  ret := 459

/-- Samples `0` to `k - 1` in `w`'s block. -/
def bufW (k : Nat) : List Write :=
  (List.range (3 * k)).map fun q => ⟨8, 8 * q, 8, .var (80 + q)⟩

/-- Sample `k`'s words at `272(%rsp)`. -/
def outW (k : Nat) : List Write :=
  (List.range 3).map fun t => slotW (272 + 8 * t) (.var (80 + 3 * k + t))

/-- **After the `k`-th call of `duplex`** (`1 ≤ k ≤ 16`, `459 + 20 (k - 1)`): RBX the `ProverState` (ghost 30), R12
`w`'s block (79); samples `0` to `k - 2` in the block, sample `k - 1` at `272(%rsp)`. -/
def cS (k : Nat) : Cut2 where
  i := 439 + 20 * k
  rs := rsS ++ [(79, 384)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 30), (.r12, .var 79), (.r13, .var 40), (.r14, .var 45), (.r15, .var 2),
    (.rbp, .var 8)]
  words := sampW ++ [r9W] ++ bufW (k - 1) ++ outW (k - 1) ++ [spW]
  dirty := dirtyF ++ [(7, 0, 240), (8, 0, 384)]
  born := [7, 8]
  bounds := alignS
  aliases := [(.var 30, 7, 0), (.var 79, 8, 0)]
  labels := labsF
  ro := roF
  ret := if k < 16 then 459 + 20 * k else 776

/-- `β`'s words at `1216(%rsp)` (ghosts 128 to 130). -/
def betaW : List Write := (List.range 3).map fun t => slotW (1216 + 8 * t) (.var (128 + t))

/-- **After `β`'s call** (776): the sixteen samples in the block, `β` at `1216(%rsp)`; `malloc` returns to 779. -/
def cB : Cut2 where
  i := 776
  rs := rsS ++ [(79, 384)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 30), (.r12, .var 79), (.r13, .var 40), (.r14, .var 45), (.r15, .var 2),
    (.rbp, .var 8)]
  words := sampW ++ [r9W] ++ bufW 16 ++ betaW ++ [spW]
  dirty := dirtyF ++ [(7, 0, 240), (8, 0, 384)]
  born := [7, 8]
  bounds := alignS
  aliases := [(.var 30, 7, 0), (.var 79, 8, 0)]
  labels := labsF
  ro := roF
  ret := 779

/-- The cuts of the samples' walks. -/
def cutsS : List Nat := cutsA ++ [432]

sym_walk w432 := run code jumpTargets cutsS c432.i c432.S
sym_walk w437 := run code jumpTargets cutsS c437.i c437.S
sym_walk wS1 := run code jumpTargets cutsS (cS 1).i (cS 1).S
sym_walk wS2 := run code jumpTargets cutsS (cS 2).i (cS 2).S
sym_walk wS3 := run code jumpTargets cutsS (cS 3).i (cS 3).S
sym_walk wS4 := run code jumpTargets cutsS (cS 4).i (cS 4).S
sym_walk wS5 := run code jumpTargets cutsS (cS 5).i (cS 5).S
sym_walk wS6 := run code jumpTargets cutsS (cS 6).i (cS 6).S
sym_walk wS7 := run code jumpTargets cutsS (cS 7).i (cS 7).S
sym_walk wS8 := run code jumpTargets cutsS (cS 8).i (cS 8).S
sym_walk wS9 := run code jumpTargets cutsS (cS 9).i (cS 9).S
sym_walk wS10 := run code jumpTargets cutsS (cS 10).i (cS 10).S
sym_walk wS11 := run code jumpTargets cutsS (cS 11).i (cS 11).S
sym_walk wS12 := run code jumpTargets cutsS (cS 12).i (cS 12).S
sym_walk wS13 := run code jumpTargets cutsS (cS 13).i (cS 13).S
sym_walk wS14 := run code jumpTargets cutsS (cS 14).i (cS 14).S
sym_walk wS15 := run code jumpTargets cutsS (cS 15).i (cS 15).S
sym_walk wS16 := run code jumpTargets cutsS (cS 16).i (cS 16).S

/-- A call's result words: draw `j`'s challenge at `o` of region 0 (`272(%rsp)` or `1216(%rsp)`), its ghosts
`80 + 3 j` on. -/
def resD (o j : Nat) : List (Nat × Nat × Nat) := (List.range 3).map fun t => (0, o + 8 * t, 80 + 3 * j + t)

/-- A call's bytes: its 24 bytes out at `o`, the `FiatShamirState` past the ground's tag. -/
def climD (o : Nat) : List (Nat × Nat × Nat) := [(0, o, o + 24), (7, 8, 240)]

/-- The writes of the walk after `malloc`: the frame below the return address, the ground's tag. -/
def limE7 : List (Nat × Nat × Nat) := [(0, 0, fsz), (7, 0, 8)]

/-- The writes of the walk after call `k` (`k ≥ 1`): the ground's tag, sample `k - 1`'s slot in the block. -/
def limS (k : Nat) : List (Nat × Nat × Nat) := [(0, 0, fsz), (7, 0, 8), (8, 24 * (k - 1), 24 * k)]

/-- A sample's call of `duplex` as the walk leaves it: RDI the frame's slot at `o` of region 0, RSI the
`FiatShamirState` (ghost 30), RSP the frame's base, the ground's tag written `0`. -/
def drawOk (o : Nat) (S : SState) : Bool :=
  S.reg .rdi == some (.ptr 0 o) && S.reg .rsi == some (.var 30) && S.reg .rsp == some (.ptr 0 0) &&
    (List.range 8).all fun t => findWrite 7 t S.mem == some (.lit 0, t)

/-- `malloc`'s call after `check_bus_shape`: RDI `w`'s 384 bytes, RSP the frame's base. -/
theorem w432_args : w432.S0.reg .rdi = some (.lit 384) ∧ w432.S0.reg .rsp = some (.ptr 0 0) := by decide +kernel

/-- The walk after `malloc` leaves to a panic, `w`'s block null, with RSP the return slot's. -/
theorem w437_rsp : w437.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel

theorem e432 : callOk2 [] [(.rax, 79)] [] c432 c437 8 w432.S0 limE [] [] = true ∧
    (c432.dirty ++ limE).all (covered [] (exOf [(.rax, 79)] []) c432 c437) = true ∧
    writesWithin w432.S0 limE = true := by decide +kernel

theorem e437 : callOk2 [] [] (resD 280 0) c437 (cS 1) 8 w437.S1 limE7 (climD 280) [] = true ∧
    (c437.dirty ++ limE7 ++ climD 280).all (covered [] (exOf [] (resD 280 0)) c437 (cS 1)) = true ∧
    writesWithin w437.S1 limE7 = true ∧ drawOk 280 w437.S1 = true := by decide +kernel

theorem eS1 : callOk2 [] [] (resD 280 1) (cS 1) (cS 2) 9 wS1.S0 (limS 1) (climD 280) [] = true ∧
    ((cS 1).dirty ++ limS 1 ++ climD 280).all (covered [] (exOf [] (resD 280 1)) (cS 1) (cS 2)) = true ∧
    writesWithin wS1.S0 (limS 1) = true ∧ drawOk 280 wS1.S0 = true := by
    decide +kernel

theorem eS2 : callOk2 [] [] (resD 280 2) (cS 2) (cS 3) 9 wS2.S0 (limS 2) (climD 280) [] = true ∧
    ((cS 2).dirty ++ limS 2 ++ climD 280).all (covered [] (exOf [] (resD 280 2)) (cS 2) (cS 3)) = true ∧
    writesWithin wS2.S0 (limS 2) = true ∧ drawOk 280 wS2.S0 = true := by
    decide +kernel

theorem eS3 : callOk2 [] [] (resD 280 3) (cS 3) (cS 4) 9 wS3.S0 (limS 3) (climD 280) [] = true ∧
    ((cS 3).dirty ++ limS 3 ++ climD 280).all (covered [] (exOf [] (resD 280 3)) (cS 3) (cS 4)) = true ∧
    writesWithin wS3.S0 (limS 3) = true ∧ drawOk 280 wS3.S0 = true := by
    decide +kernel

theorem eS4 : callOk2 [] [] (resD 280 4) (cS 4) (cS 5) 9 wS4.S0 (limS 4) (climD 280) [] = true ∧
    ((cS 4).dirty ++ limS 4 ++ climD 280).all (covered [] (exOf [] (resD 280 4)) (cS 4) (cS 5)) = true ∧
    writesWithin wS4.S0 (limS 4) = true ∧ drawOk 280 wS4.S0 = true := by
    decide +kernel

theorem eS5 : callOk2 [] [] (resD 280 5) (cS 5) (cS 6) 9 wS5.S0 (limS 5) (climD 280) [] = true ∧
    ((cS 5).dirty ++ limS 5 ++ climD 280).all (covered [] (exOf [] (resD 280 5)) (cS 5) (cS 6)) = true ∧
    writesWithin wS5.S0 (limS 5) = true ∧ drawOk 280 wS5.S0 = true := by
    decide +kernel

theorem eS6 : callOk2 [] [] (resD 280 6) (cS 6) (cS 7) 9 wS6.S0 (limS 6) (climD 280) [] = true ∧
    ((cS 6).dirty ++ limS 6 ++ climD 280).all (covered [] (exOf [] (resD 280 6)) (cS 6) (cS 7)) = true ∧
    writesWithin wS6.S0 (limS 6) = true ∧ drawOk 280 wS6.S0 = true := by
    decide +kernel

theorem eS7 : callOk2 [] [] (resD 280 7) (cS 7) (cS 8) 9 wS7.S0 (limS 7) (climD 280) [] = true ∧
    ((cS 7).dirty ++ limS 7 ++ climD 280).all (covered [] (exOf [] (resD 280 7)) (cS 7) (cS 8)) = true ∧
    writesWithin wS7.S0 (limS 7) = true ∧ drawOk 280 wS7.S0 = true := by
    decide +kernel

theorem eS8 : callOk2 [] [] (resD 280 8) (cS 8) (cS 9) 9 wS8.S0 (limS 8) (climD 280) [] = true ∧
    ((cS 8).dirty ++ limS 8 ++ climD 280).all (covered [] (exOf [] (resD 280 8)) (cS 8) (cS 9)) = true ∧
    writesWithin wS8.S0 (limS 8) = true ∧ drawOk 280 wS8.S0 = true := by
    decide +kernel

theorem eS9 : callOk2 [] [] (resD 280 9) (cS 9) (cS 10) 9 wS9.S0 (limS 9) (climD 280) [] = true ∧
    ((cS 9).dirty ++ limS 9 ++ climD 280).all (covered [] (exOf [] (resD 280 9)) (cS 9) (cS 10)) = true ∧
    writesWithin wS9.S0 (limS 9) = true ∧ drawOk 280 wS9.S0 = true := by
    decide +kernel

theorem eS10 : callOk2 [] [] (resD 280 10) (cS 10) (cS 11) 9 wS10.S0 (limS 10) (climD 280) [] = true ∧
    ((cS 10).dirty ++ limS 10 ++ climD 280).all (covered [] (exOf [] (resD 280 10)) (cS 10) (cS 11)) = true ∧
    writesWithin wS10.S0 (limS 10) = true ∧ drawOk 280 wS10.S0 = true := by
    decide +kernel

theorem eS11 : callOk2 [] [] (resD 280 11) (cS 11) (cS 12) 9 wS11.S0 (limS 11) (climD 280) [] = true ∧
    ((cS 11).dirty ++ limS 11 ++ climD 280).all (covered [] (exOf [] (resD 280 11)) (cS 11) (cS 12)) = true ∧
    writesWithin wS11.S0 (limS 11) = true ∧ drawOk 280 wS11.S0 = true := by
    decide +kernel

theorem eS12 : callOk2 [] [] (resD 280 12) (cS 12) (cS 13) 9 wS12.S0 (limS 12) (climD 280) [] = true ∧
    ((cS 12).dirty ++ limS 12 ++ climD 280).all (covered [] (exOf [] (resD 280 12)) (cS 12) (cS 13)) = true ∧
    writesWithin wS12.S0 (limS 12) = true ∧ drawOk 280 wS12.S0 = true := by
    decide +kernel

theorem eS13 : callOk2 [] [] (resD 280 13) (cS 13) (cS 14) 9 wS13.S0 (limS 13) (climD 280) [] = true ∧
    ((cS 13).dirty ++ limS 13 ++ climD 280).all (covered [] (exOf [] (resD 280 13)) (cS 13) (cS 14)) = true ∧
    writesWithin wS13.S0 (limS 13) = true ∧ drawOk 280 wS13.S0 = true := by
    decide +kernel

theorem eS14 : callOk2 [] [] (resD 280 14) (cS 14) (cS 15) 9 wS14.S0 (limS 14) (climD 280) [] = true ∧
    ((cS 14).dirty ++ limS 14 ++ climD 280).all (covered [] (exOf [] (resD 280 14)) (cS 14) (cS 15)) = true ∧
    writesWithin wS14.S0 (limS 14) = true ∧ drawOk 280 wS14.S0 = true := by
    decide +kernel

theorem eS15 : callOk2 [] [] (resD 280 15) (cS 15) (cS 16) 9 wS15.S0 (limS 15) (climD 280) [] = true ∧
    ((cS 15).dirty ++ limS 15 ++ climD 280).all (covered [] (exOf [] (resD 280 15)) (cS 15) (cS 16)) = true ∧
    writesWithin wS15.S0 (limS 15) = true ∧ drawOk 280 wS15.S0 = true := by
    decide +kernel

theorem eS16 : callOk2 [] [] (resD 1224 16) (cS 16) cB 9 wS16.S0 (limS 16) (climD 1224) [] = true ∧
    ((cS 16).dirty ++ limS 16 ++ climD 1224).all (covered [] (exOf [] (resD 1224 16)) (cS 16) cB) = true ∧
    writesWithin wS16.S0 (limS 16) = true ∧ drawOk 1224 wS16.S0 = true := by
    decide +kernel

end

end ProverAsm.Bus.X64.Balance
