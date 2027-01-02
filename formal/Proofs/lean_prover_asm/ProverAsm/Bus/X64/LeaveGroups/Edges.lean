module

public import ProverAsm.Bus.X64.LeaveGroups.MsStep
public import ProverAsm.Bus.X64.LayoutTables.Leaf

/-!
# `leave_groups`' group loop: walks and edges

The walks from the group head `h`, the search's cuts `bs`, `b6`, `b8`, the copy `cp` and the identity `on`, and
their edges' ghosts, each edge's check decided on its walk's leaf.
-/

namespace ProverAsm.Bus.X64.LeaveGroups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.QuaternaryLayerStateLeaveGroups

set_option Elab.async false

@[expose] public section

sym_walk wH := run code (jumpTable code) cuts h.i h.S
sym_walk wBs := run code (jumpTable code) cuts bs.i bs.S
sym_walk wB6 := run code (jumpTable code) cuts b6.i b6.S
sym_walk wB8 := run code (jumpTable code) cuts b8.i b8.S
sym_walk wCp := run code (jumpTable code) cuts cp.i cp.S
sym_walk wOn := run code (jumpTable code) cuts on.i on.S

/-- `-x` as the code's 64-bit literal. -/
def neg (x : Nat) : Sym := .lit (2 ^ 64 - x)

/-- The run the search tests: `ones` plus `16 x`. -/
def runAt (x : Sym) : Sym := .bin .add .W64 (.var 24) x

/-- To the copy of the group's first `F192x8`. -/
def σCp : List (Nat × Sym) :=
  [(50, .lit 184), (51, .var 33), (52, .bin .sub .W64 (.var 32) (.lit 1360)), (53, .var 31)]

/-- To the search's last test with one run. -/
def σH6 : List (Nat × Sym) :=
  [(36, .bin .shl .W64 (.var 27) (.lit 4)), (41, .lit 0), (42, .lit 0), (39, .var 24)]

/-- The search's first half. -/
def halfS : Sym := .bin .shr .W64 (.var 25) (.lit 1)

/-- To the search's first step. -/
def σHs : List (Nat × Sym) :=
  [(36, .bin .shl .W64 (.var 27) (.lit 4)), (37, .lit 0), (38, .var 25), (40, halfS), (41, halfS),
    (42, .bin .shl .W64 halfS (.lit 4)), (39, runAt (.bin .shl .W64 halfS (.lit 4)))]

/-- The run's start is above `16 g`: the search keeps its low end. -/
def aboveS : SBool :=
  .and (.not (.cmp .ult .W64 (.load 6 0 8) (.var 36))) (.not (.cmp .eq .W64 (.load 6 0 8) (.var 36)))

/-- The search's low end after the step. -/
def nbS : Sym := .ite aboveS (.var 37) (.var 41)

/-- The size after the step. -/
def sizeS : Sym := .bin .sub .W64 (.var 38) (.var 40)

/-- The half after the step. -/
def half2S : Sym := .bin .shr .W64 sizeS (.lit 1)

/-- The middle after the step. -/
def mid2S : Sym := .bin .add .W64 half2S nbS

/-- A step of the search. -/
def σBs : List (Nat × Sym) :=
  [(37, nbS), (38, sizeS), (40, half2S), (41, mid2S), (42, .bin .shl .W64 mid2S (.lit 4)),
    (39, runAt (.bin .shl .W64 mid2S (.lit 4)))]

/-- The search's end. -/
def σB6 : List (Nat × Sym) :=
  [(41, nbS), (42, .bin .shl .W64 nbS (.lit 4)), (39, runAt (.bin .shl .W64 nbS (.lit 4)))]

/-- The index: the low end plus whether its run starts at or before `16 g`. -/
def idxS : Sym :=
  .bin .add .W64 (.var 41) (.bin .merge .W8 (.lit 0)
    (.ite (.or (.cmp .ult .W64 (.load 6 0 8) (.var 36)) (.cmp .eq .W64 (.load 6 0 8) (.var 36))) (.lit 1) (.lit 0)))

/-- To the covering run's end. -/
def σB8 : List (Nat × Sym) :=
  [(44, .bin .add .W64 (.lit 16) (.var 36)), (43, .bin .shl .W64 idxS (.lit 4)),
    (39, .bin .add .W64 (runAt (.bin .shl .W64 idxS (.lit 4))) (neg 16))]

/-- To the group's identity rows. -/
def σOn : List (Nat × Sym) := [(54, .lit 0), (55, .var 34)]

/-- The next copy. -/
def σCp2 : List (Nat × Sym) :=
  [(50, .bin .add .W64 (.lit 192) (.var 50)), (51, .bin .add .W64 (.var 51) (.lit 1)),
    (52, .bin .sub .W64 (.ptr 6 1384) (.lit 1360)), (53, .bin .add .W64 (.var 53) (.lit 192))]

/-- The next four identity rows. -/
def σOn2 : List (Nat × Sym) :=
  [(54, .bin .add .W64 (.lit 96) (.var 54)), (55, .bin .add .W64 (.var 55) (.lit 96))]

/-- The next group. -/
def σNx : List (Nat × Sym) :=
  [(27, .bin .add .W64 (.var 27) (.lit 1)), (31, .bin .add .W64 (.lit 1536) (.var 31)),
    (32, .bin .add .W64 (.lit 1536) (.var 32)), (33, .bin .add .W64 (.lit 64) (.var 33)),
    (34, .bin .add .W64 (.lit 1536) (.var 34))]

theorem h_cp : edgeOk2 σCp h cp 6 wH.S0 [] = true := by decide +kernel
theorem h_b6 : edgeOk2 σH6 h b6 6 wH.S1 [] = true := by decide +kernel
theorem h_bs : edgeOk2 σHs h bs 6 wH.S2 [] = true := by decide +kernel
theorem bs_bs : edgeOk2 σBs bs bs 6 wBs.S0 [] = true := by decide +kernel
theorem bs_b6 : edgeOk2 σB6 bs b6 6 wBs.S1 [] = true := by decide +kernel
theorem b6_cp : edgeOk2 σCp b6 cp 6 wB6.S0 [] = true := by decide +kernel
theorem b6_b8 : edgeOk2 σB8 b6 b8 6 wB6.S1 [] = true := by decide +kernel
theorem b8_on : edgeOk2 σOn b8 on 6 wB8.S1 [] = true := by decide +kernel
theorem b8_cp : edgeOk2 σCp b8 cp 6 wB8.S2 [] = true := by decide +kernel
/-- A copy's ranges: the frame's spills and the three limbs of each of its eight rows. -/
def cpLim : List (Nat × Nat × Nat) := (0, 0, 256) :: (List.range 8).map fun p ↦ (6, 192 * p, 192 * p + 24)

theorem cp_cp : edgeOk2 σCp2 cp cp 6 wCp.S8 cpLim = true := by decide +kernel
theorem cp_fr : edgeOk2 σNx cp fr 6 wCp.S9 cpLim = true := by decide +kernel
theorem cp_h : edgeOk2 σNx cp h 6 wCp.S9 cpLim = true := by decide +kernel
theorem on_on : edgeOk2 σOn2 on on 6 wOn.S0 [(0, 0, 256), (6, 0, 96)] = true := by decide +kernel
theorem on_fr : edgeOk2 σNx on fr 6 wOn.S1 [(0, 0, 256), (6, 0, 96)] = true := by decide +kernel
theorem on_h : edgeOk2 σNx on h 6 wOn.S1 [(0, 0, 256), (6, 0, 96)] = true := by decide +kernel

/-- The identity rows' words: `1, 0, 0` four times, region 6. -/
def onWords (Sy : SState) : Bool :=
  (List.range 4).all fun r ↦ (List.range 3).all fun l ↦
    ProverAsm.Bus.X64.LayoutTables.wrote Sy 6 (24 * r + 8 * l) (.lit (if l = 0 then 1 else 0))

theorem on_words0 : onWords wOn.S0 = true := by decide +kernel
theorem on_words1 : onWords wOn.S1 = true := by decide +kernel

/-- A copy's words: limb `l` of row `p` (region 6, `192 p + 8 l`) is the word of lane `p`'s limb `l` of the
`F192x8` (region 7, `96 (p / 4) + 32 l + 8 (p % 4)`). -/
def cpWords (Sy : SState) : Bool :=
  (List.range 8).all fun p ↦ (List.range 3).all fun l ↦
    ProverAsm.Bus.X64.LayoutTables.wrote Sy 6 (192 * p + 8 * l) (.load 7 (96 * (p / 4) + 32 * l + 8 * (p % 4)) 8)

theorem cp_words8 : cpWords wCp.S8 = true := by decide +kernel
theorem cp_words9 : cpWords wCp.S9 = true := by decide +kernel

end

end ProverAsm.Bus.X64.LeaveGroups
