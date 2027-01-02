module

public import ProverAsm.Bus.X64.Table.Prove.Msg.AccWalks
public import ProverAsm.Bus.X64.Table.Prove.Bind.Large.AccWalks
public import ProverAsm.Bus.X64.Table.Prove.Bind.SumWalks
public meta import ProverAsm.Bus.X64.Table.Prove.Msg.AccWalks
public meta import ProverAsm.Bus.X64.Table.Prove.Bind.Large.AccWalks
public meta import ProverAsm.Bus.X64.Table.Prove.Bind.SumWalks
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve
public meta import ProverAsm.Field.F192Lanes

/-!
# A table's first active round, eight rows a half or more: the walks from the slots' sum to the message (2595 to 2784)

- `upT`: the 36 groups add up to nine, one for each coefficient of each of the three sums (`nine`), and the slots are freed. `constT`: the constant of the form is copied.
- `sideT`, `sideBackT`: a turn of the loop that frees the right sides; `sidesEndT`: their `Vec`. `redT`: the three reductions.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit ProverAsm.Runtime ProverAsm.Statement
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)
open ProverAsm.Bus.X64.Table.Prove
open ProverAsm.Field.Lanes (tab0 tab1)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverAsm.Bus.X64.Table.Prove.Bind (hasTerms nfB sumUp sumR nms)

set_option Elab.async false

@[expose] public section

/-- The places of the nine groups: coefficient `q` of sum `p` is group `3 p + q`. -/
def nine : List (Nat × Nat) := [(0, 1632), (1, 1376), (2, 1088), (3, 1024), (4, 896), (5, 544), (6, 352), (7, 96), (8, 32)]

/-- **Behind the loop over the slots** (2595). Region 1 is the GOT slot of `free`. Ghosts: 20 the slots, 21 the number of the threads; the groups' words as at `sumT`. -/
def upT : Cut2 where
  i := 2595
  ret := 2663
  rs := [(17, 3848), (19, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18)]
  words := [fw 520 (.var 20), fw 1248 (.var 21), ⟨1, 0, 8, .label "free"⟩] ++ locM.flatMap fun p ↦ (List.range 4).map fun t ↦ fw (p.2 + 8 * t) (.var (24 + 4 * p.1 + t))
  labels := [(gotLabel "free", 1)]
  bounds := frameBounds sumB
  vregs := locR.map fun p ↦ (p.2, (List.range 4).map fun t ↦ .var (24 + 4 * p.1 + t))
  ro := [1]

/-- The places that the constant takes. -/
def constB : List (Nat × Nat) := [(160, 16), (320, 16)]

/-- **After `free`** (2663). Region 1 is the table's record. Ghosts: 20 to 22 the constant, 23 the right sides' `Vec`s, 24 their number. -/
def constT : Cut2 where
  i := 2663
  rs := [(17, 3848), (19, 224)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rbx, .ptr 1 0)]
  words := [⟨1, 128, 8, .var 20⟩, ⟨1, 136, 8, .var 21⟩, ⟨1, 144, 8, .var 22⟩, fw 456 (.var 23), fw 464 (.var 24)]
  bounds := frameBounds constB
  ro := [1]

/-- **A turn of the loop over the right sides** (2678). Region 1 is the `Vec`, region 2 the GOT slot of `free`. Ghosts: 21 how many are left, 22 the capacity, 23 the buffer. -/
def sideT : Cut2 where
  i := 2678
  ret := 2684
  rs := [(17, 3848), (19, 24), (20, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r13, .ptr 1 8), (.rbx, .var 21)]
  words := [⟨1, 0, 8, .var 22⟩, ⟨1, 8, 8, .var 23⟩, ⟨2, 0, 8, .label "free"⟩]
  labels := [(gotLabel "free", 2)]
  ro := [1, 2]

/-- **After `free`** (2684). Ghosts: 19 the place in the `Vec`s, 20 how many are left. -/
def sideBackT : Cut2 where
  i := 2684
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r13, .var 19), (.rbx, .var 20)]
  words := []

/-- **Behind the loop** (2685). Region 1 is the GOT slot of `free`. Ghosts: 20 the `Vec`s, 21 their number. -/
def sidesEndT : Cut2 where
  i := 2685
  ret := 2691
  rs := [(17, 3848), (19, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r15, .var 20)]
  words := [fw 448 (.var 21), ⟨1, 0, 8, .label "free"⟩]
  labels := [(gotLabel "free", 1)]
  ro := [1]

/-- **The reductions** (2691). Region 1 is the constant of the reduction. Ghosts: 20 the number of linear terms, 21 to 23 the constant; word `j` of the nine groups is `24 + j`. -/
def redT : Cut2 where
  i := 2691
  rs := [(17, 3848), (19, 16)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18)]
  words := [fw 952 (.var 20), fw 320 (.var 21), fw 328 (.var 22), fw 160 (.var 23), fw 168 (.var 23), ⟨1, 0, 8, .lit tab0⟩, ⟨1, 8, 8, .lit tab1⟩] ++ nine.flatMap fun p ↦ (List.range 4).map fun t ↦ fw (p.2 + 8 * t) (.var (24 + 4 * p.1 + t))
  labels := [(".LCPI336_5", 1)]
  bounds := frameBounds (constB ++ [(352, 16), (32, 16)] ++ nine.map fun p ↦ (p.2, 32)) ++ [alignFact 1 16]
  ro := [1]

sym_walk wUp := run code jumpTargets [2663] upT.i upT.S
sym_walk wConst := run code jumpTargets [2678, 2685] constT.i constT.S
sym_walk wSide := run code jumpTargets [2678, 2685] sideT.i sideT.S
sym_walk wSideBack := run code jumpTargets [2678, 2685] sideBackT.i sideBackT.S
sym_walk wSidesEnd := run code jumpTargets [2691] sidesEndT.i sidesEndT.S
sym_walk wRed := run code jumpTargets [2017, 2024] redT.i redT.S

/-- The names of the sums' words. -/
def upE : List (Sym × List Term) := (List.range 144).map fun j ↦ (.var (24 + j), names [j])

/-- The names of the nine groups' words, and of the constant's limbs. -/
def redE : List (Sym × List Term) := ((List.range 36).map fun j ↦ (.var (24 + j), nms [j])) ++ (List.range 3).map fun q ↦ (.var (21 + q), nms [36 + q])

/-- Limb `q` of sum `p`, reduced, and the constant for the first two. -/
def redO (p q : Nat) : List Term := if p < 2 then addT (sumR (12 * p + 4 * q)) (nms [36 + q]) else sumR (12 * p + 4 * q)

/-- The word has these terms. -/
def symTerms (e : List (Sym × List Term)) (s : Option Sym) (t : List Term) : Bool := match s.bind (nfB e 200) with
  | some l => decide (addT l t = [])
  | none => false

/-- The leaf has the message. -/
def redOk (S : SState) : Bool :=
  (hasTerms redT S redE 0 360 (redO 0 0) && hasTerms redT S redE 0 368 (redO 0 1) && hasTerms redT S redE 0 40 (redO 0 2)) && (hasTerms redT S redE 0 328 (redO 1 0) && hasTerms redT S redE 0 336 (redO 1 1) && hasTerms redT S redE 0 48 (redO 1 2)) &&
    (symTerms redE ((S.vreg .mm13).map (vlaneAt · 0)) (redO 2 0) && symTerms redE ((S.vreg .mm13).map (vlaneAt · 1)) (redO 2 1) && symTerms redE (S.reg .r15) (redO 2 2))

end

public section

theorem up_ok : memTerms upT wUp.S1 upE nine (fun j ↦ sumUp j) = true := by decide +kernel

theorem red_ok : redOk wRed.S0 = true := by decide +kernel

end

end ProverAsm.Bus.X64.Table.Prove.Msg
