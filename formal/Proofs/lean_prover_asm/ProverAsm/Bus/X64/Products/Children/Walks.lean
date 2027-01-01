module

public import ProverAsm.Bus.X64.Products.Kit.Path
public import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith
public import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.Kit.Path
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith
public meta import Elf.X64.Sym.WalkCmd

/-!
# The children: the walks between the calls (x86-64)

From 2689 to the head of the next step (1457) or to the walk's end (1358). Each template is the state at a border of two calls; region `0` is the frame from 8 bytes below RSP.

| template | directive | from there |
|---|---|---|
| `atK t` | 2689, 2714, 2738 | tree `t`'s row is copied to 672, and the first of its four values is sent |
| `atS i` | the returns of `add_scalar` | the next value is sent |
| `atD` | 2762, 2815 | the two draws |
| `atM`, `atM1`, `atN` | 2998, 3000, 3015 | the next point's buffer: its allocation, the old one's `free`, its header |
| `atV`, `atV1`, `atV2` | 8643, 8650, 8658 | the rounds' challenges go after the two draws |
| `atR` | 3028 | the `free` of the challenges' buffer |
| `atL u` | 3031 to 3087 | the `free`s of the three layers' twelve buffers |
| `atZ` | 3093 | the head of the next step, or the walk's end |
-/

namespace ProverAsm.Bus.X64.Products.Children

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Kit
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- **Tree `t`'s row comes.** Region 1 is the row, its limbs the ghosts from 22 on; 19 is the number of values, 20 the `ProverState`. -/
def atK (t : Nat) : Cut2 where
  i := [2689, 2714, 2738].getD t 0
  rs := [(17, frameSize), (18, 96)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 64 (.var 20), fw (1816 + 104 * t) (.ptr 1 0), fw (1824 + 104 * t) (.var 19)] ++ (List.range 12).map fun j ↦ ⟨1, 8 * j, 8, .var (22 + j)⟩
  bounds := frameBounds [(672, 32), (704, 32), (736, 32)]
  ro := [1]
  ret := [2705, 2729, 2753].getD t 0

/-- A template whose one region is the frame. -/
def frameCut (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat := 0) : Cut2 where
  i := i
  rs := [(17, frameSize)]
  regs := (.rsp, .ptr 0 8) :: regs
  words := words
  ret := ret

/-- **After an `add_scalar` that another one follows.** -/
def atS (i : Nat) : Cut2 := frameCut i [(.rbx, .var 19)] [] (i + 3)

/-- **The two draws.** -/
def atD (i ret : Nat) : Cut2 := drawCut i ret [(.rbx, .ptr 1 0)] []

/-- The frame, and the GOT slot of `l` as region 1. -/
def gotCut (i : Nat) (l : Label) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat) : Cut2 where
  i := i
  rs := [(17, frameSize), (18, 8)]
  regs := (.rsp, .ptr 0 8) :: regs
  words := ⟨1, 0, 8, .label l⟩ :: words
  labels := [(gotLabel l, 1)]
  ro := [1]
  ret := ret

/-- **The next point's buffer** is asked. -/
def atM : Cut2 := gotCut 2998 "malloc" [] [] 3000

/-- **Its answer**: RAX is the buffer, or `0`. -/
def atM0 : Cut2 := frameCut 3000 [(.rax, .var 19)] [] 8931

/-- **The buffer** is region 1, the slot of `free` region 2. Ghosts 20 to 25 are the two draws; 26 and 27 the old point's capacity and buffer. -/
def atM1 : Cut2 where
  i := 3002
  rs := [(17, frameSize), (18, 48), (19, 8)]
  regs := [(.rsp, .ptr 0 8), (.rax, .ptr 1 0)]
  words := [⟨2, 0, 8, .label "free"⟩, fw 1472 (.var 20), fw 1480 (.var 21), fw 1488 (.var 22), fw 672 (.var 23), fw 680 (.var 24), fw 688 (.var 25), fw 488 (.var 26), fw 496 (.var 27)]
  labels := [(gotLabel "free", 2)]
  bounds := frameBounds [(1472, 16), (672, 16)]
  ro := [2]
  ret := 3015

/-- **The next point's header.** Ghosts: 20 its buffer; 21 to 23 the challenges' capacity, buffer and number. -/
def atN : Cut2 := frameCut 3015 [(.r15, .var 20)] [fw 2184 (.var 21), fw 2192 (.var 22), fw 2200 (.var 23)]

/-- **Room for the challenges** is asked. -/
def atV : Cut2 := frameCut 8643 [(.r14, .var 23)] [] 8650

/-- **The challenges are copied** after the two draws: 20 is the new buffer, 21 the length. -/
def atV1 : Cut2 := gotCut 8650 "memcpy" [(.rbx, .var 22), (.r14, .var 23)] [fw 496 (.var 20), fw 504 (.var 21)] 8658

/-- **The point's length**: 24 is the challenges' capacity. -/
def atV2 : Cut2 := frameCut 8658 [(.r14, .var 23), (.r12, .var 21)] [fw 2184 (.var 24)]

/-- **The challenges' buffer** is freed. -/
def atR : Cut2 := gotCut 3028 "free" [(.rbx, .var 22)] [] 3031

/-- The directives before the twelve `free`s of the layers' buffers, and the one after them. -/
def freeAt : List Nat := [3031, 3037, 3042, 3047, 3052, 3057, 3062, 3067, 3072, 3077, 3082, 3087, 3093]

/-- The header of the buffer `u`: tree `u / 4`'s `Vec` `u % 4`. -/
def hdrAt (u : Nat) : Nat := 1808 + 104 * (u / 4) + 24 * (u % 4)

/-- **The layers' buffer `u`**: 22 is the number of levels left. -/
def atL (u : Nat) : Cut2 := freeCut (freeAt.getD u 0) (freeAt.getD (u + 1) 0) (hdrAt u) [] [fw 2584 (.var 22)]

/-- **All is freed**: 20 is the point's capacity, 21 its buffer, 22 the levels left, 23 its length, 24 the depth. -/
def atZ : Cut2 := frameCut 3093 [(.r12, .var 23), (.r14, .var 22), (.r15, .var 21)] [fw 488 (.var 20), fw 80 (.var 23), fw 120 (.var 24)]

/-- The jumps' targets on the way, and the calls of the panics. -/
def cutsW : List Nat := [1358, 1457, 2714, 2738, 2762, 3002, 3015, 3028, 8643, 8823] ++ freeAt

sym_walk wK0 := run code jumpTargets cutsW (atK 0).i (atK 0).S
sym_walk wK1 := run code jumpTargets cutsW (atK 1).i (atK 1).S
sym_walk wK2 := run code jumpTargets cutsW (atK 2).i (atK 2).S
sym_walk wS2705 := run code jumpTargets cutsW (atS 2705).i (atS 2705).S
sym_walk wS2708 := run code jumpTargets cutsW (atS 2708).i (atS 2708).S
sym_walk wS2711 := run code jumpTargets cutsW (atS 2711).i (atS 2711).S
sym_walk wS2729 := run code jumpTargets cutsW (atS 2729).i (atS 2729).S
sym_walk wS2732 := run code jumpTargets cutsW (atS 2732).i (atS 2732).S
sym_walk wS2735 := run code jumpTargets cutsW (atS 2735).i (atS 2735).S
sym_walk wS2753 := run code jumpTargets cutsW (atS 2753).i (atS 2753).S
sym_walk wS2756 := run code jumpTargets cutsW (atS 2756).i (atS 2756).S
sym_walk wS2759 := run code jumpTargets cutsW (atS 2759).i (atS 2759).S
sym_walk wD0 := run code jumpTargets cutsW (atD 2762 2815).i (atD 2762 2815).S
sym_walk wD1 := run code jumpTargets cutsW (atD 2815 2829).i (atD 2815 2829).S
sym_walk wM := run code jumpTargets cutsW (atM).i (atM).S
sym_walk wM0 := run code jumpTargets cutsW (atM0).i (atM0).S
sym_walk wM1 := run code jumpTargets cutsW (atM1).i (atM1).S
sym_walk wN := run code jumpTargets cutsW (atN).i (atN).S
sym_walk wV := run code jumpTargets cutsW (atV).i (atV).S
sym_walk wV1 := run code jumpTargets cutsW (atV1).i (atV1).S
sym_walk wV2 := run code jumpTargets cutsW (atV2).i (atV2).S
sym_walk wR := run code jumpTargets cutsW (atR).i (atR).S
sym_walk wL0 := run code jumpTargets cutsW (atL 0).i (atL 0).S
sym_walk wL1 := run code jumpTargets cutsW (atL 1).i (atL 1).S
sym_walk wL2 := run code jumpTargets cutsW (atL 2).i (atL 2).S
sym_walk wL3 := run code jumpTargets cutsW (atL 3).i (atL 3).S
sym_walk wL4 := run code jumpTargets cutsW (atL 4).i (atL 4).S
sym_walk wL5 := run code jumpTargets cutsW (atL 5).i (atL 5).S
sym_walk wL6 := run code jumpTargets cutsW (atL 6).i (atL 6).S
sym_walk wL7 := run code jumpTargets cutsW (atL 7).i (atL 7).S
sym_walk wL8 := run code jumpTargets cutsW (atL 8).i (atL 8).S
sym_walk wL9 := run code jumpTargets cutsW (atL 9).i (atL 9).S
sym_walk wL10 := run code jumpTargets cutsW (atL 10).i (atL 10).S
sym_walk wL11 := run code jumpTargets cutsW (atL 11).i (atL 11).S
sym_walk wZ := run code jumpTargets cutsW (atZ).i (atZ).S

end

end ProverAsm.Bus.X64.Products.Children
