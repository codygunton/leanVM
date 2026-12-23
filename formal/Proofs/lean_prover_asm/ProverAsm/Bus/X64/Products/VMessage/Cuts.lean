module

public import Elf.X64.Sym.Cfg.Got
public import ProverAsm.Field.F192Lanes
public import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0
public import ProverAsm.Bus.X64.Products.VMessage.Arith
public import ProverAsm.Bus.X64.Products.Closure.KitAbs

/-!
# `vertical::message`'s task: its frame and the `add_message` block's entry

`vertical::message::{closure#0}` of the pinned `x86v3clmul` tier, as the ingested code
`ProverX64V3Clmul.Bus.MessageClosure0.code` (2255 directives):

- the frame (region 0): RBP and five callee-saved registers pushed, 48 bytes below the return
  address, RBP the frame pointer at offset 40;
- the message at RDI (region 1, 96 bytes) and the environment at RSI (region 2, 48 bytes,
  read-only);
- `memcpy`'s GOT slot (region 3), the reduction table `.LCPI396_0` (region 4) and the padding's
  constant `.Lanon…51` (region 5), label regions of the entry;
- `andq $-64, %rsp; subq $4032, %rsp; …; subq $1664, %rsp`: a 64-aligned local area of 5696 bytes
  (region 6, its base the realigned RSP), and the 8 bytes below it, the callees' return slot
  (region 7, the alias `ptr 6 (-8)`).

The local area (`localW`): RDI (region 1's base) at 712, the last group at 728, the values' count at 248, their
address at 720, the runs' count at 240; the `Message` at 1792 (`Message::flush`'s argument): the
accumulators' 48 words at `1792 + 8 k` (`accW`), the message's 12 at 2176 (`msgW`), the current
block at 2272 and the `SplitEq`'s address at 2280; the group's 48 slots at `2304 + 32 s` and the
copies of 47 of them (`copies`).

`k0` (directive 463) is the `add_message` block's entry: the `eq` factors' `F192x8` (region 8,
read-only, 192 bytes, at RAX + RCX, which the block keeps), slot `0` in YMM4.

Ghosts: the fixed ones (5 the entry's RDI); 18, 19, 20 the label regions' bases; 21 the local
area's base, 22 the return slot's; 23 the `SplitEq`'s address, 24 the current block, 25 the last
group, 26 the values' count, 27 their address, 28 the runs' count; 29 the group (R12), 30 R13, 31
the runs' address (R15), 32 the shift (RBX), 33 and 34 the `eq` factors' base and offset (RAX, RCX), 35 their address; `100 + 4 s
+ i` lane `i` of slot `s`; `300 + k` accumulator word `k`; `348 + k` the message's word `k`; the
block's from 400 on.
-/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Field.Lanes
open ProverAsm.Bus.X64.Products.Closure

@[expose] public section

/-- The entry's label regions. -/
abbrev elabs : List (Label × Nat) :=
  gotLabs ["memcpy"] ++ [(".LCPI396_0", 32), (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51", 16)]

/-- The entry: the frame, the message (RDI), the environment (RSI, read-only), the label regions. -/
def entry : Cut2 :=
  Cut2.entry 48 [(Reg64.rdi.idx, 96), (Reg64.rsi.idx, 48)] elabs (gotWords 2 ["memcpy"]) 0 [2, 3, 4, 5]

/-- The pushed registers and the return address. -/
def pushW : List Write :=
  [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var 7⟩, ⟨0, 32, 8, .var 15⟩, ⟨0, 24, 8, .var 14⟩,
    ⟨0, 16, 8, .var 13⟩, ⟨0, 8, 8, .var 12⟩, ⟨0, 0, 8, .var 1⟩]

/-- The GOT slot's word and the table's. -/
def labW : List Write :=
  [⟨3, 0, 8, .label "memcpy"⟩, ⟨4, 0, 8, .lit tab0⟩, ⟨4, 8, 8, .lit tab1⟩, ⟨4, 16, 8, .lit tab0⟩,
    ⟨4, 24, 8, .lit tab1⟩]

/-- The regions every cut from the realignment on has. -/
def baseRs : List (Nat × Nat) := [(17, 56), (5, 96), (4, 48), (18, 8), (19, 32), (20, 16), (21, 5696), (22, 8)]

/-- The label regions. -/
def labs : List (Label × Nat) := elabs.mapIdx fun j q => (q.1, 3 + j)

/-- The local area's alignment and the table's. -/
def alignB : List (Sym × Nat) := [alignFact 6 64, alignFact 6 32, alignFact 4 32]

/-- The dirty ranges from the realignment on. -/
def dirtyB : List (Nat × Nat × Nat) := [(0, 0, 48), (6, 0, 5696), (7, 0, 8)]

/-- The local words the loop keeps. -/
def localW : List Write :=
  [⟨6, 712, 8, .ptr 1 0⟩, ⟨6, 728, 8, .var 25⟩, ⟨6, 248, 8, .var 26⟩, ⟨6, 720, 8, .var 27⟩,
    ⟨6, 240, 8, .var 28⟩, ⟨6, 2272, 8, .var 24⟩, ⟨6, 2280, 8, .var 23⟩]

/-- Four ghost lanes from `g` on. -/
def lanesG (g : Nat) : List Sym := (List.range 4).map fun j => .var (g + j)

/-- A vector register whose lanes are ghosts `g` to `g + 3`. -/
def vg (r : RegMm) (g : Nat) : RegMm × List Sym := (r, lanesG g)

/-- A vector of the local area at `off` whose lanes are ghosts `g` to `g + 3`. -/
def wg (off g : Nat) : List Write := (List.range 4).map fun j => ⟨6, off + 8 * j, 8, .var (g + j)⟩

/-- Group slot `s` (32 bytes at `2304 + 32 s`) copied to these offsets of the local area. -/
def copies : List (Nat × Nat) :=
  [(1, 64), (2, 128), (3, 928), (4, 896), (5, 1376), (6, 672), (7, 640), (8, 608), (9, 1472), (10, 1440),
    (11, 1408), (12, 512), (13, 480), (14, 864), (15, 1664), (16, 1632), (17, 1600), (18, 832), (19, 800),
    (20, 1248), (21, 1568), (22, 1536), (23, 1504), (24, 320), (25, 768), (26, 736), (27, 1344), (28, 1312),
    (29, 1280), (30, 32), (31, 0), (32, 96), (33, 256), (34, 448), (35, 416), (36, 1024), (37, 992), (38, 960),
    (39, 288), (40, 1216), (41, 1184), (42, 192), (43, 384), (44, 352), (45, 1152), (46, 1120), (47, 1088)]

/-- The copies of the group's slots, which the block reads. -/
def copyW : List Write := copies.flatMap fun p => wg p.2 (100 + 4 * p.1)

/-- The accumulators' words. -/
def accW : List Write := (List.range 48).map fun k => ⟨6, 1792 + 8 * k, 8, .var (300 + k)⟩

/-- The message's words. -/
def msgW : List Write := (List.range 12).map fun k => ⟨6, 2176 + 8 * k, 8, .var (348 + k)⟩

/-- The loop's registers: RSP, RBP, the group, R13, the runs' address and count, the shift. -/
def loopRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 6 0), (.rbp, .ptr 0 40), (.r12, .var 29), (.r13, .var 30), (.r15, .var 31),
    (.r9, .var 28), (.rbx, .var 32)]

/-- The block's regions: the base ones and the `eq` factors' `F192x8` (region 8). -/
def blockRs : List (Nat × Nat) := baseRs ++ [(35, 192)]

/-- The `eq` factors' alignment. -/
def alignE : List (Sym × Nat) := alignB ++ [alignFact 8 32]

/-- A cut of the `add_message` block at `i`: the loop's registers and words, the vector registers
`vr` and the words `ws` of the local area. -/
def mkB (i : Nat) (vr : List (RegMm × List Sym)) (ws : List Write) : Cut2 where
  i := i
  rs := blockRs
  regs := loopRegs ++ [(.rax, .var 33), (.rcx, .var 34)]
  vregs := vr
  words := pushW ++ labW ++ localW ++ ws
  labels := labs
  aliases := [(.ptr 6 (-8), 7, 0), (.bin .add .W64 (.var 33) (.var 34), 8, 0)]
  bounds := alignE
  ro := [2, 3, 4, 5, 8]
  born := [6, 7]
  dirty := dirtyB

/-- **The block's entry** (directive 463): slot `0` in YMM4, the slots' copies, the accumulators
and the message in the local area. -/
def k0 : Cut2 := mkB 463 [vg .mm4 100] (copyW ++ accW ++ msgW)

/-- The code's jump table (`jumpTable code`), as a literal. -/
def jt : List (Nat × Nat) :=
  [(44, 2220), (56, 63), (62, 2220), (65, 101), (69, 73), (71, 89), (88, 77), (96, 101), (100, 58), (106, 258),
    (160, 109), (256, 439), (273, 261), (279, 2245), (342, 291), (446, 455), (459, 2251), (2219, 58)]

/-- The checks' arithmetic: `add_message`'s with the `eq` factors at region 8, its values zero (the
checks read only the operands and the loads, `factsOk_arith`). -/
def Rz : Arith At := arith 8 (fun _ _ => 0) (fun _ => 0)

/-- The checks read no value of the arithmetic. -/
theorem factsOk_arith (G : ProverAsm.Model.Gkr.Vertical.Group) (e : Fin 8 → LeanVM.Parameters.E)
    (σ : List (Nat × Sym)) (F F' : List (Nat × Fact At)) (spec : Nat → Nat → Nat → List (TermD (Lf At))) :
    factsOk (arith 8 G e) σ F F' spec = factsOk Rz σ F F' spec := rfl

/-- The accumulators' terms read no value of the arithmetic. -/
theorem mulSumSpec_arith (G : ProverAsm.Model.Gkr.Vertical.Group) (e : Fin 8 → LeanVM.Parameters.E)
    (f : Nat → List (List At × List At)) : mulSumSpec (arith 8 G e) f = mulSumSpec Rz f := rfl

/-- The first half's `mul_sum`s, which the block adds at directive 1375, but accumulator 3's. -/
def formulaA (k : Nat) : List (List At × List At) := if k < 3 then formula 0 k else []

/-- The second half's, and accumulator 3's of both, which the block adds before the loop's head. -/
def formulaB (k : Nat) : List (List At × List At) := if k < 3 then formula 1 k else formula 0 3 ++ formula 1 3

/-- The slots' facts: lane `i` of slot `s` is limb `s % 3` of lane `i` of vector `s / 6` of half
`s % 6 / 3`. -/
def grpFacts : List (Nat × Fact At) := (List.range 48).flatMap fun s => (List.range 4).map fun i =>
  (100 + 4 * s + i, .lim [.grp (s / 6) (s % 6 / 3)] (s % 3) i)

/-- The accumulators' facts: word `n` is word `n % 4` of coefficient `n % 12 / 4` of `n / 12`. -/
def accFacts : List (Nat × Fact At) :=
  (List.range 48).map fun n => (300 + n, .acc (n / 12) (n % 12 / 4) (n % 4))

/-- The block's entry's facts. -/
def F0 : List (Nat × Fact At) := grpFacts ++ accFacts

end

end ProverAsm.Bus.X64.Products.VMessage
