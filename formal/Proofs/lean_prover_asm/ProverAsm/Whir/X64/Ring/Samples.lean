module

public import ProverAsm.Whir.X64.Ring.Cuts
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Whir.X64.Ring.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Whir.StackOpenOpenBatchMixedWhirStacked
import ProverAsm.Heavy

namespace ProverAsm.Whir.X64.Ring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked

set_option Elab.async false

@[expose] public section

/-- The samples' jumps (`jumpTable code` restricted). -/
def jtS : List (Nat × Nat) :=
  [(1050, 1059), (1058, 1079), (1070, 1079), (1078, 1099), (1090, 1099), (1098, 1119), (1110, 1119), (1118, 1139),
    (1130, 1139), (1138, 1159), (1150, 1159), (1158, 1179), (1170, 1179), (1178, 1199), (1190, 1199), (1198, 1219),
    (1210, 1219), (1218, 1239), (1230, 1239), (1238, 1259), (1250, 1259), (1258, 1279), (1270, 1279), (1278, 1299),
    (1290, 1299), (1298, 1319), (1310, 1319), (1318, 1339), (1330, 1339), (1338, 1356), (1350, 1356), (1355, 1360)]

sym_walk wE := run code jtS cutsS cE.i cE.S
sym_walk wD0 := run code jtS cutsS (dC 0).i (dC 0).S
sym_walk wR0 := run code jtS cutsS (rC 0).i (rC 0).S
sym_walk wD1 := run code jtS cutsS (dC 1).i (dC 1).S
sym_walk wR1 := run code jtS cutsS (rC 1).i (rC 1).S
sym_walk wD2 := run code jtS cutsS (dC 2).i (dC 2).S
sym_walk wR2 := run code jtS cutsS (rC 2).i (rC 2).S
sym_walk wD3 := run code jtS cutsS (dC 3).i (dC 3).S
sym_walk wR3 := run code jtS cutsS (rC 3).i (rC 3).S
sym_walk wD4 := run code jtS cutsS (dC 4).i (dC 4).S
sym_walk wR4 := run code jtS cutsS (rC 4).i (rC 4).S
sym_walk wD5 := run code jtS cutsS (dC 5).i (dC 5).S
sym_walk wR5 := run code jtS cutsS (rC 5).i (rC 5).S
sym_walk wD6 := run code jtS cutsS (dC 6).i (dC 6).S
sym_walk wR6 := run code jtS cutsS (rC 6).i (rC 6).S
sym_walk wD7 := run code jtS cutsS (dC 7).i (dC 7).S
sym_walk wR7 := run code jtS cutsS (rC 7).i (rC 7).S
sym_walk wD8 := run code jtS cutsS (dC 8).i (dC 8).S
sym_walk wR8 := run code jtS cutsS (rC 8).i (rC 8).S
sym_walk wD9 := run code jtS cutsS (dC 9).i (dC 9).S
sym_walk wR9 := run code jtS cutsS (rC 9).i (rC 9).S
sym_walk wD10 := run code jtS cutsS (dC 10).i (dC 10).S
sym_walk wR10 := run code jtS cutsS (rC 10).i (rC 10).S
sym_walk wD11 := run code jtS cutsS (dC 11).i (dC 11).S
sym_walk wR11 := run code jtS cutsS (rC 11).i (rC 11).S
sym_walk wD12 := run code jtS cutsS (dC 12).i (dC 12).S
sym_walk wR12 := run code jtS cutsS (rC 12).i (rC 12).S
sym_walk wD13 := run code jtS cutsS (dC 13).i (dC 13).S
sym_walk wR13 := run code jtS cutsS (rC 13).i (rC 13).S
sym_walk wD14 := run code jtS cutsS (dC 14).i (dC 14).S
sym_walk wR14 := run code jtS cutsS (rC 14).i (rC 14).S
sym_walk wD15 := run code jtS cutsS (dC 15).i (dC 15).S
sym_walk wR15 := run code jtS cutsS (rC 15).i (rC 15).S

/-! ## The edge checks, each in the module of its walk -/

/-- `duplex`'s results: the challenge's limbs at `640(%rsp)` (`648` in the frame) as ghosts `40 + 3 j` to
`42 + 3 j`, the `ground`'s tag after it as ghost `90 + j`. -/
def resD (j : Nat) : List (Nat × Nat × Nat) :=
  [(0, 648, 40 + 3 * j), (0, 656, 41 + 3 * j), (0, 664, 42 + 3 * j), (4, 0, 90 + j)]

/-- `duplex`'s writes: the challenge's slot and the sponge's 240 bytes. -/
def climD : List (Nat × Nat × Nat) := [(0, 648, 672), (4, 0, 240)]

/-- **Sample `j`'s call of `duplex`**, from `dC j` to `rC j`: the walk writes the return slot; RSP the callees'
return slot, RDI `640(%rsp)`, RSI the sponge. -/
def dOk (j : Nat) (S : SState) : Bool :=
  callOk2 [] [] (resD j) (dC j) (rC j) 6 S [(0, 0, 8)] climD [] &&
    ((dC j).dirty ++ [(0, 0, 8)] ++ climD).all (covered [] (exOf [] (resD j)) (dC j) (rC j)) &&
    writesWithin S [(0, 0, 8)] && decide (S.reg .rsp = some (.ptr 0 0)) &&
    decide (S.reg .rdi = some (.ptr 0 648)) && decide (S.reg .rsi = some (.ptr 4 0))

/-- The walk's writes hold a challenge's limbs, ghosts `v` to `v + 2`, in the 24 bytes from frame offset `o`. -/
def chOk (S : SState) (o v : Nat) : Bool :=
  (List.range 3).all fun k => (List.range 8).all fun t =>
    decide (findWrite 0 (o + 8 * k + t) S.mem = some (.var (v + k), t))

/-- The walk writes `0` to the `ground`'s tag, the sponge's first word. -/
def tagOk (S : SState) : Bool := (List.range 8).all fun t => decide (findWrite 4 t S.mem = some (.lit 0, t))

/-- The writes from sample `j`'s return: the `ground`'s tag and challenge `j`'s slot at `5248 + 24 j`. -/
def limR (j : Nat) : List (Nat × Nat × Nat) := [(4, 0, 8), (0, 5256 + 24 * j, 5280 + 24 * j)]

/-- **From sample `j`'s return to sample `j + 1`'s `duplex`**, nothing waiting (`S`, the walk's first leaf):
challenge `j`'s limbs stored at `5248 + 24 j`. -/
def rOk (j : Nat) (S : SState) : Bool :=
  edgeOk2 [] (rC j) (dC (j + 1)) 6 S (limR j) &&
    ((rC j).dirty ++ limR j).all (covered [] [] (rC j) (dC (j + 1))) && writesWithin S (limR j) &&
    chOk S (5256 + 24 * j) (40 + 3 * j) && tagOk S

theorem wD_ok : dOk 0 wD0.S0 = true ∧ dOk 1 wD1.S0 = true ∧ dOk 2 wD2.S0 = true ∧ dOk 3 wD3.S0 = true ∧
    dOk 4 wD4.S0 = true ∧ dOk 5 wD5.S0 = true ∧ dOk 6 wD6.S0 = true ∧ dOk 7 wD7.S0 = true ∧
    dOk 8 wD8.S0 = true ∧ dOk 9 wD9.S0 = true ∧ dOk 10 wD10.S0 = true ∧ dOk 11 wD11.S0 = true ∧
    dOk 12 wD12.S0 = true ∧ dOk 13 wD13.S0 = true ∧ dOk 14 wD14.S0 = true ∧ dOk 15 wD15.S0 = true := by
  unfold dOk
  decide +kernel

theorem wR_ok : rOk 0 wR0.S0 = true ∧ rOk 1 wR1.S0 = true ∧ rOk 2 wR2.S0 = true ∧ rOk 3 wR3.S0 = true ∧
    rOk 4 wR4.S0 = true ∧ rOk 5 wR5.S0 = true ∧ rOk 6 wR6.S0 = true ∧ rOk 7 wR7.S0 = true ∧
    rOk 8 wR8.S0 = true ∧ rOk 9 wR9.S0 = true ∧ rOk 10 wR10.S0 = true ∧ rOk 11 wR11.S0 = true ∧
    rOk 12 wR12.S0 = true ∧ rOk 13 wR13.S0 = true ∧ rOk 14 wR14.S0 = true := by
  unfold rOk chOk tagOk
  decide +kernel

/-- **The samples' entry**: with no challenge waiting to `dC 0` (`S0`), writing the tag; with one, its limbs
(ghosts 30 to 32) to `640(%rsp)` and `5248(%rsp)` as challenge `0`, to `dC 1` (`S1`). -/
theorem wE_ok : edgeOk2 [] cE (dC 0) 6 wE.S0 [(4, 0, 8)] = true ∧
    (cE.dirty ++ [(4, 0, 8)]).all (covered [] [] cE (dC 0)) = true ∧ writesWithin wE.S0 [(4, 0, 8)] = true ∧
    edgeOk2 [(40, .var 30), (41, .var 31), (42, .var 32)] cE (dC 1) 6 wE.S1
      [(4, 0, 8), (0, 648, 672), (0, 5256, 5280)] = true ∧
    (cE.dirty ++ [(4, 0, 8), (0, 648, 672), (0, 5256, 5280)]).all
      (covered [(40, .var 30), (41, .var 31), (42, .var 32)] [] cE (dC 1)) = true ∧
    writesWithin wE.S1 [(4, 0, 8), (0, 648, 672), (0, 5256, 5280)] = true ∧ chOk wE.S1 5256 30 = true ∧
    tagOk wE.S0 = true ∧ tagOk wE.S1 = true := by
  heavy_decide

/-- The writes from the last sample's return to the challenges' copy: the return slot, challenge 15's slot. -/
def limA : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 5616, 5640)]

/-- **The challenges' copy**: `memcpy(9888(%rsp), 5248(%rsp), 384)` to `cA`, challenge 15's limbs stored at
`5608(%rsp)`. -/
theorem wR15_ok : callOk2 [] [] [] (rC 15) cA 6 wR15.S0 limA [(0, 9896, 10280)] [] = true ∧
    ((rC 15).dirty ++ limA ++ [(0, 9896, 10280)]).all (covered [] [] (rC 15) cA) = true ∧
    writesWithin wR15.S0 limA = true ∧ wR15.S0.reg .rsp = some (.ptr 0 0) ∧
    wR15.S0.reg .rdi = some (.ptr 0 9896) ∧ wR15.S0.reg .rsi = some (.ptr 0 5256) ∧
    wR15.S0.reg .rdx = some (.lit 384) ∧ chOk wR15.S0 5616 85 = true := by
  heavy_decide

end

end ProverAsm.Whir.X64.Ring
