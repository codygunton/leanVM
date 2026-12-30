module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.EdgeFast
public import ProverAsm.Transcript.X64Tier.SampleQueries.Steps
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverAsm.Transcript.X64Tier.SampleQueries.Steps
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirSampleQueriesOrdered
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirSampleQueriesOrdered

/-!
# `whir::sample_queries_ordered`'s cuts and walks (x86-64)

`count` positions of `d` bits each, `d` the trailing zeros of `block_len`: `tzcnt`, the positions a challenge
`192 / d` by `divb`, a `malloc` of `8 count` bytes, then two loops.

The regions: 0 the frame, the 184 bytes from 176 below the entry's RSP (ghost 17); 1 the result's `Vec` (RDI); 2 the
sponge's state (RSI); 3 `malloc`'s GOT slot (read-only); in the inner loop, 4 the next position in the block (born).

The cuts: `entryC` (0), `mC` after `malloc` (33), `hO` the outer loop's head (64), `dC` with a challenge at `32(%rsp)`
(79), `hI` the inner loop's head (105). `tzcnt` at 9 and `divb` at 14 are steps of their own (`Steps.lean`).

The checks of the walks' leaves (`ok_*`) are here. The contract's proof on these cuts is not written yet.
-/

namespace ProverAsm.Transcript.X64Tier.SampleQueries

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.WhirSampleQueriesOrdered

set_option Elab.async false

@[expose] public section

/-- The frame below the entry's RSP: six pushes, 120 bytes of locals, the return slot of a call. -/
abbrev frameSize : Nat := 176

def labs : List (Label × Nat) := gotLabs ["malloc"]

def entryC : Cut2 :=
  Cut2.entry frameSize [(Reg64.rdi.idx, 24), (Reg64.rsi.idx, 240)] labs (gotWords 2 ["malloc"]) 33 [3]

def baseRs : List (Nat × Nat) := [(17, 184), (Reg64.rdi.idx, 24), (Reg64.rsi.idx, 240), (18, 8)]

/-- The return address and the six pushed registers. -/
def frameWords : List Write :=
  [⟨0, 176, 8, .var 16⟩, ⟨0, 128, 8, .var Reg64.rbx.idx⟩, ⟨0, 136, 8, .var Reg64.r12.idx⟩,
    ⟨0, 144, 8, .var Reg64.r13.idx⟩, ⟨0, 152, 8, .var Reg64.r14.idx⟩,
    ⟨0, 160, 8, .var Reg64.r15.idx⟩, ⟨0, 168, 8, .var Reg64.rbp.idx⟩]

def nS : Sym := .var Reg64.rcx.idx
def bufS : Sym := .var 21

/-- After `malloc`: RAX the block (ghost 21), RBX the positions a challenge (ghost 41, its low byte), R12 the
position's bits (ghost 42); `handle_error`'s call returns to directive 156. -/
def mC : Cut2 where
  i := 33
  ret := 156
  rs := baseRs
  regs := [(.rsp, .ptr 0 8), (.rax, bufS), (.r15, nS), (.r14, .ptr 2 0), (.r12, .var 42),
    (.rbx, .un .trunc .W32 (.var 41)), (.rbp, .bin .mul .W64 nS (.lit 8))]
  words := frameWords ++ [⟨0, 32, 8, .var Reg64.rdx.idx⟩, ⟨0, 80, 8, .ptr 1 0⟩, ⟨0, 120, 8, .var 42⟩] ++
    gotWords 2 ["malloc"]
  dirty := [(0, 0, 176)]
  labels := [(gotLabel "malloc", 3)]
  ro := [3]

/-- The locals in the loops: the `Vec` at `(%rsp)`, its length `len`; the mask (ghost 43), `out`, the challenge's and
the state's addresses, `count`, the positions a challenge (ghost 44) and the bits (ghost 42). -/
def localWords (len : Sym) : List Write :=
  [⟨0, 8, 8, nS⟩, ⟨0, 16, 8, bufS⟩, ⟨0, 24, 8, len⟩, ⟨0, 32, 8, .var 43⟩, ⟨0, 80, 8, .ptr 1 0⟩,
    ⟨0, 88, 8, .ptr 2 8⟩, ⟨0, 96, 8, .ptr 2 0⟩, ⟨0, 104, 8, nS⟩, ⟨0, 112, 8, .var 44⟩, ⟨0, 120, 8, .var 42⟩]

/-- The outer loop's head: R12 the positions out (ghost 28). -/
def hO : Cut2 where
  i := 64
  ret := 79
  rs := baseRs
  regs := [(.rsp, .ptr 0 8), (.rsi, .ptr 2 0), (.r15, nS), (.r12, .var 28), (.r13, bufS)]
  words := frameWords ++ localWords (.var 28) ++ gotWords 2 ["malloc"]
  bounds := [alignFactAt 0 40 16]
  dirty := [(0, 0, 176), (2, 0, 240)]
  labels := [(gotLabel "malloc", 3)]
  ro := [3]

/-- After the challenge, at `32(%rsp)`. -/
def dC : Cut2 :=
  { hO with
    i := 79
    ret := 0
    regs := [(.rsp, .ptr 0 8), (.r15, nS), (.r12, .var 28), (.r13, bufS)] }

/-- The inner loop's head: RBP the position's first bit (ghost 32), R15 its index in the challenge (ghost 33), R14 the
number of positions to take (ghost 34); region 4 the next position's 8 bytes in the block (ghost 30). -/
def hI : Cut2 where
  i := 105
  rs := baseRs ++ [(30, 8)]
  born := [4]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 32), (.r15, .var 33), (.r14, .var 34), (.r12, .var 28), (.r13, bufS)]
  words := frameWords ++ localWords (.var 28) ++ gotWords 2 ["malloc"]
  aliases := [(.bin .add .W64 bufS (.bin .mul .W64 (.var 28) (.lit 8)), 4, 0)]
  bounds := [(.bin .shr .W64 (.var 32) (.lit 6), 3)]
  dirty := [(0, 0, 176), (2, 0, 240)]
  labels := [(gotLabel "malloc", 3)]
  ro := [3]

end

sym_walk wA := run code (jumpTable code) [9] entryC.i entryC.S
sym_walk wB := run code (jumpTable code) [14, 149] 10 (afterTzcnt (.var Reg64.rdx.idx) wA.S0)
sym_walk wC := run code (jumpTable code) [23, 40] 15 (afterDivb 41 wB.S1)
sym_walk wM := run code (jumpTable code) [64, 123] mC.i mC.S
sym_walk wO := run code (jumpTable code) [79] hO.i hO.S
sym_walk wD := run code (jumpTable code) [105, 123] dC.i dC.S
sym_walk wI := run code (jumpTable code) [64, 105, 119, 139, 143] hI.i hI.S

@[expose] public section

def lim0 : List (Nat × Nat × Nat) := [(0, 0, 176)]
/-- The frame and the ground's tag. -/
def limT : List (Nat × Nat × Nat) := [(0, 0, 176), (2, 0, 8)]
/-- The frame and the position. -/
def limP : List (Nat × Nat × Nat) := [(0, 0, 176), (4, 0, 8)]
/-- The frame, `out` and the position. -/
def limX : List (Nat × Nat × Nat) := [(0, 0, 176), (1, 0, 24), (4, 0, 8)]
/-- What `duplex` writes: its output `32(%rsp)` and the state. -/
def climD : List (Nat × Nat × Nat) := [(0, 40, 64), (2, 0, 240)]

/-- The ghosts after `malloc`: the position's bits. -/
def σE : List (Nat × Sym) := [(42, .un .ctz .W64 (.var Reg64.rdx.idx))]

/-- The ghosts at the outer head: no position out, the mask, the positions a challenge. -/
def σM : List (Nat × Sym) :=
  [(28, .lit 0), (43, .bin .sub .W64 (.var Reg64.rdx.idx) (.lit 1)),
    (44, .un (.zext .W8) .W32 (.un .trunc .W32 (.var 41)))]

/-- The positions left. -/
def leftS : Sym := .bin .sub .W64 nS (.var 28)

/-- The ghosts at the inner head: position `0` of the challenge, `min(per, left)` to take. -/
def σD : List (Nat × Sym) :=
  [(30, .bin .add .W64 bufS (.bin .mul .W64 (.var 28) (.lit 8))), (32, .lit 0), (33, .lit 0),
    (34, .ite (.not (.cmp .ult .W64 leftS (.var 44))) (.var 44) leftS)]

/-- One position more is out. -/
def nextS : Sym := .bin .add .W64 (.var 28) (.lit 1)

/-- The ghosts at the inner head after a position. -/
def σI : List (Nat × Sym) :=
  [(28, nextS), (30, .bin .add .W64 bufS (.bin .mul .W64 nextS (.lit 8))), (32, .bin .add .W64 (.var 42) (.var 32)),
    (33, .bin .add .W64 (.var 33) (.lit 1))]

/-- The ghosts at the outer head after a challenge's last position. -/
def σO : List (Nat × Sym) := [(28, nextS)]

/-- The limb's offset. -/
def limbS : Sym := .bin .mul .W64 (.bin .shr .W64 (.var 32) (.lit 6)) (.lit 8)

/-- The position: two limbs shifted right by the bit's offset in the first, masked. -/
def posS : Sym :=
  .bin .and .W64 (.tern .shrd .W64 (.loadx 0 40 limbS 8) (.loadx 0 48 limbS 8)
    (.bin .and .W32 (.un .trunc .W32 (.var 32)) (.lit 63))) (.var 43)

end

/-! ## The walks' leaves at the next cut -/

public section

theorem ok_wA : wA.S0.reg .rdx = some (.var Reg64.rdx.idx) := by decide +kernel

theorem ok_wB : wB.S1.reg .r12 = some (.un .ctz .W64 (.var Reg64.rdx.idx)) := by decide +kernel

theorem ok_wC : callOk2 σE [(.rax, 21)] [] entryC mC 4 wC.S1 lim0 [] [] = true ∧
    writesWithin wC.S1 lim0 = true ∧
    (entryC.dirty ++ lim0 ++ []).all (covered σE (exOf [(.rax, 21)] []) entryC mC) = true ∧
    wC.S1.reg .rdi = some (.bin .mul .W64 nS (.lit 8)) ∧ wC.S1.reg .rsp = some (.ptr 0 0) := by decide +kernel

theorem ok_wM : edgeOkF 18 σM mC hO 4 wM.S2 lim0 = true ∧
    (mC.dirty ++ lim0).all (covered σM [] mC hO) = true := by decide +kernel

/-- The ground's challenge copied to the frame. -/
theorem ok_wO : edgeOkF 18 [] hO dC 4 wO.S1 limT = true ∧
    (hO.dirty ++ limT).all (covered [] [] hO dC) = true ∧
    (∀ j < 24, findWrite 0 (40 + j) wO.S1.mem = some (.load 2 (8 + 8 * (j / 8)) 8, j % 8)) ∧
    (∀ i < 8, findWrite 2 (0 + i) wO.S1.mem = some (.lit 0, i)) ∧
    (∀ j < 232, findWrite 2 (8 + j) wO.S1.mem = none) := by decide +kernel

theorem ok_wO_dup : callOk2 [] [] [] hO dC 4 wO.S0 limT climD [] = true ∧
    writesWithin wO.S0 limT = true ∧
    (hO.dirty ++ limT ++ climD).all (covered [] (exOf [] []) hO dC) = true ∧
    wO.S0.reg .rdi = some (.ptr 0 40) ∧ wO.S0.reg .rsi = some (.ptr 2 0) ∧
    wO.S0.reg .rsp = some (.ptr 0 0) ∧
    (∀ i < 8, findWrite 2 (0 + i) wO.S0.mem = some (.lit 0, i)) ∧
    (∀ j < 232, findWrite 2 (8 + j) wO.S0.mem = none) := by decide +kernel

/-- The challenge's limbs stay, and a zero limb after them. -/
theorem ok_wD : edgeOkF 18 σD dC hI 4 wD.S1 lim0 = true ∧
    (dC.dirty ++ lim0).all (covered σD [] dC hI) = true ∧
    (∀ j < 24, findWrite 0 (40 + j) wD.S1.mem = some (.load 0 (40 + 8 * (j / 8)) 8, j % 8)) ∧
    (∀ i < 8, findWrite 0 (64 + i) wD.S1.mem = some (.lit 0, i)) ∧
    (∀ j < 240, findWrite 2 j wD.S1.mem = none) := by decide +kernel

theorem ok_wI : edgeOkF 18 σI hI hI 4 wI.S4 limP = true ∧
    (hI.dirty ++ lim0).all (covered σI [] hI hI) = true ∧
    (∀ j < 8, findWrite 4 j wI.S4.mem = some (posS, j)) ∧ (∀ j < 32, findWrite 0 (40 + j) wI.S4.mem = none) ∧
    (∀ j < 240, findWrite 2 j wI.S4.mem = none) := by decide +kernel

theorem ok_wI_out : edgeOkF 18 σO hI hO 4 wI.S3 limP = true ∧
    (hI.dirty ++ lim0).all (covered σO [] hI hO) = true ∧
    (∀ j < 8, findWrite 4 j wI.S3.mem = some (posS, j)) ∧ (∀ j < 240, findWrite 2 j wI.S3.mem = none) := by
  decide +kernel

theorem ok_wI_ret : exitOk frameSize hI.toCut wI.S2 (.var 16) limX = true ∧
    (∀ i < 8, findWrite 1 (0 + i) wI.S2.mem = some (nS, i)) ∧
    (∀ i < 8, findWrite 1 (8 + i) wI.S2.mem = some (bufS, i)) ∧
    (∀ i < 8, findWrite 1 (16 + i) wI.S2.mem = some (nextS, i)) ∧
    (∀ j < 8, findWrite 4 j wI.S2.mem = some (posS, j)) ∧ (∀ j < 240, findWrite 2 j wI.S2.mem = none) := by
  decide +kernel

end

end ProverAsm.Transcript.X64Tier.SampleQueries
