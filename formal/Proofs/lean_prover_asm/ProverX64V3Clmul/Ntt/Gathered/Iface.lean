module

public import ProverX64V3Clmul.Ntt.Gathered.Run
public import ProverX64V3Clmul.Ntt.Gathered.Cuts

/-!
# `GatheredPass::run`'s task closure: the facts at the loops' boundary cuts

The passes' loops, their inner segments and the inlined `run_layers` are proved apart; they meet at the boundary cuts
of `Cuts`, with these facts.

- `AtU t l g`, `AtB t b l g`: the constants of an unstaged task `t`, of its block `b`; `AtO o l g`, `AtT o q l g`,
  `AtC o q b l g`: of a staged pass's octet `o`, its task `q`, its block `b`. Blocks run from the last to the first.
- `StgU`, `StgS`: the stage holds the source's group while a block but the first is to come (a drain and
  `run_layers` leave it).
- `P…`: the facts at each cut: the gathers' heads (`P245`, `P497`) and ends (`P262`, `P511`), the drains' heads
  (`P364`, `P431`, `P730`, `P776`, `P841`, `P905`, `P1319`, `P1365`, `P1427`, `P1488`), the blocks' ends (`P189`,
  `P522`, `P976`), the inlined `run_layers` (`P1029`, `P1203`).
- `InnerSpec k x C P C' P'`: a segment from cut `C` with `P` reaches `C'` with `P'` (`InnerSpecS`: or a stop).
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters ProverAsm.Model.Ntt

@[expose] public section

/-- A number as a 64-bit word. -/
local notation "w64 " n:max => BitVec.ofNat 64 n

namespace GArgs

variable (x : GArgs)

/-- One past the last block. -/
def hiB : Nat := x.gp.firstBlock + x.nB

/-- A drain's lane pieces of an unstaged group: whole rows, or cache lines when the pass streams. -/
def pieceU : Nat := if x.stream then 8 else x.gp.numNtts

end GArgs

namespace GCtx

variable (x : GCtx)

/-- The drains' checks: no alignment bit set when the pass streams, the scratch's and the stage's lines. -/
def Chk (g : Nat → BitVec 64) : Prop :=
  (x.stream = true → g 35 = 0 ∧ g 37 = 0) ∧ g 36 = w64 (x.scratchLen / 8) ∧ g 38 = w64 (x.stageLen / 8)

/-- **An unstaged task** `t`. -/
def AtU [Kraken.Labels] (t : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) : Prop :=
  x.Gh g ∧ x.Gv l g ∧ x.Chk g ∧ x.src.staged = false ∧ x.c.start ≤ t ∧ t < x.c.stop ∧ g 40 = w64 t

/-- **A block** `b` of an unstaged task. -/
def AtB [Kraken.Labels] (t b : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) : Prop :=
  x.AtU t l g ∧ x.gp.firstBlock ≤ b ∧ b < x.hiB ∧ g 41 = w64 b ∧ g 42 = w64 x.gp.firstBlock

/-- The stage holds the source's group of residue `t`, if a block below `b` is to come. -/
def StgU (t b : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  x.gp.firstBlock < b → x.GrpU x.G0 x.gp.firstBlock t (g 32) d

/-! ## The gathers -/

/-- **The replicas' gather**: residue `t` of block `b` to the scratch, no row read yet. -/
def P245 [Kraken.Labels] (t b : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.AtB t b l g ∧ x.src = .replicas ∧ g 43 = w64 (b + 1) ∧ x.RunB (x.DU t (b + 1)) l d ∧
    g 50 = w64 x.scratchLen ∧ g 51 = g 33 ∧ g 52 = winAddr x.w x.n x.gp.firstRow (x.rowU b t 0) 0 ∧
    g 47 = w64 x.n ∧ g 48 = w64 (8 * (x.gp.step * x.n)) ∧
    g 44 = w64 x.gp.B ∧ g 45 = w64 x.n ∧ g 46 = w64 x.gp.firstRow

/-- **The replicas' group gathered**. -/
def P262 [Kraken.Labels] (t b : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.AtB t b l g ∧ x.src = .replicas ∧ g 43 = w64 (b + 1) ∧ x.RunB (x.DU t (b + 1)) l d ∧
    x.GrpU x.G0 b t (g 33) d.dmem ∧ g 53 = x.w ∧ g 47 = w64 x.n ∧ g 54 = w64 x.gp.step ∧
    g 44 = w64 x.gp.B ∧ g 45 = w64 x.n ∧ g 46 = w64 x.gp.firstRow

/-- **The in-place gather**: residue `t` of the first block to the stage, no row read yet. -/
def P497 [Kraken.Labels] (t : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.AtU t l g ∧ x.src = .inPlace ∧ x.RunB (x.DU t x.hiB) l d ∧
    g 50 = w64 x.stageLen ∧ g 51 = g 32 ∧ g 52 = winAddr x.w x.n x.gp.firstRow (x.rowU x.gp.firstBlock t 0) 0 ∧
    g 47 = w64 x.n ∧ g 48 = w64 (8 * (x.gp.step * x.n))

/-- **The stage gathered**. -/
def P511 [Kraken.Labels] (t : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.AtU t l g ∧ x.src = .inPlace ∧ x.RunB (x.DU t x.hiB) l d ∧
    x.GrpU x.G0 x.gp.firstBlock t (g 32) d.dmem

/-! ## The unstaged drains -/

/-- A drain of block `b`'s group of residue `t` from the buffer `a` (ghost `64`), no row written yet. -/
def DrainU [Kraken.Labels] (inp : Bool) (t b : Nat) (l : BitVec 64 × Nat) (a : BitVec 64) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  x.AtB t b l g ∧ (if inp then x.src = .inPlace ∧ x.StgU t b g d.dmem else x.src = .replicas) ∧ g 43 = w64 b ∧
    x.RunB (x.DU t (b + 1)) l d ∧ x.GrpU x.LG b t a d.dmem ∧ g 64 = a ∧
    g 62 = winAddr x.w x.n x.gp.firstRow (x.rowU b t 0) 0

/-- **A block done**. -/
def EndU [Kraken.Labels] (inp : Bool) (t b : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  x.AtB t b l g ∧ (if inp then x.src = .inPlace ∧ x.StgU t b g d.dmem else x.src = .replicas) ∧
    g 43 = w64 b ∧ x.RunB (x.DU t b) l d

/-- A streamed drain's registers: the lines left, a row's lines, the row, the rows' stride in words. -/
def StrU (g : Nat → BitVec 64) : Prop :=
  x.stream = true ∧ g 60 = w64 (2 ^ x.gp.g * (x.n / 8)) ∧ g 61 = w64 (x.n / 8) ∧ g 63 = 0 ∧
    g 65 = w64 (x.gp.step * x.n)

/-- A plain drain's registers: the words left, a row's words, a piece's, the pieces' and the rows' strides in bytes
(a piece is a row). -/
def PlU (g : Nat → BitVec 64) : Prop :=
  x.stream = false ∧ g 60 = w64 (2 ^ x.gp.g * x.n) ∧ g 61 = w64 x.n ∧ g 66 = w64 x.n ∧ g 67 = w64 (8 * x.n) ∧
    g 68 = w64 x.n ∧ g 65 = w64 (8 * (x.gp.step * x.n))

def P364 [Kraken.Labels] (t b : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.DrainU false t b l (g 33) g d ∧ x.StrU g
def P431 [Kraken.Labels] (t b : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.DrainU false t b l (g 33) g d ∧ x.PlU g
def P730 [Kraken.Labels] (t : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.DrainU true t x.gp.firstBlock l (g 32) g d ∧ x.StrU g
def P776 [Kraken.Labels] (t b : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.gp.firstBlock < b ∧ x.DrainU true t b l (g 33) g d ∧ x.StrU g
def P841 [Kraken.Labels] (t : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.DrainU true t x.gp.firstBlock l (g 32) g d ∧ x.PlU g
def P905 [Kraken.Labels] (t b : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.gp.firstBlock < b ∧ x.DrainU true t b l (g 33) g d ∧ x.PlU g

/-! ## The staged pass -/

/-- **An octet** `o` of a staged pass. -/
def AtO [Kraken.Labels] (o : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) : Prop :=
  x.Gh g ∧ x.Gv l g ∧ x.Chk g ∧ x.src.staged = true ∧ o < x.n / 8 ∧ g 71 = w64 (x.n / 8) ∧ g 72 = w64 (64 * o) ∧
    g 70 = w64 o ∧ g 77 = w64 (o + 1)

/-- **A task** `q` of an octet: the residues `8 q` to `8 q + 7`. -/
def AtT [Kraken.Labels] (o q : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) : Prop :=
  x.AtO o l g ∧ x.c.start ≤ q ∧ q < x.c.stop ∧ g 74 = w64 q ∧ g 75 = w64 (8 * q)

/-- **A block** `b` of a task of an octet. -/
def AtC [Kraken.Labels] (o q b : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) : Prop :=
  x.AtT o q l g ∧ x.gp.firstBlock ≤ b ∧ b < x.hiB ∧ g 41 = w64 b ∧ g 42 = w64 x.gp.firstBlock

/-- The stage holds the message's lanes of the task and the octet, if a block below `b` is to come. -/
def StgS (o q b : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  x.gp.firstBlock < b → x.GrpS x.G0 x.gp.firstBlock q o (g 32) d

/-- A drain of block `b`'s group of octet `o` and task `q` from the buffer `a` (ghost `64`), no row written yet. -/
def DrainS [Kraken.Labels] (o q b : Nat) (l : BitVec 64 × Nat) (a : BitVec 64) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  x.AtC o q b l g ∧ x.StgS o q b g d.dmem ∧ g 43 = w64 b ∧ x.RunB (x.DS o q (b + 1)) l d ∧
    x.GrpS x.LG b q o a d.dmem ∧ g 64 = a ∧
    g 62 = winAddr x.w x.n x.gp.firstRow (x.rowU b (8 * q) 0) (8 * o)

/-- **A staged block done**. -/
def P976 [Kraken.Labels] (o q b : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.AtC o q b l g ∧ x.StgS o q b g d.dmem ∧ g 43 = w64 b ∧ x.RunB (x.DS o q b) l d

/-- A staged streamed drain's registers (`8` lines a row, a line for each residue). -/
def StrS (g : Nat → BitVec 64) : Prop :=
  x.stream = true ∧ g 60 = w64 (2 ^ x.gp.g * 8) ∧ g 61 = w64 8 ∧ g 63 = 0 ∧ g 65 = w64 (x.gp.step * x.n)

/-- A staged plain drain's registers (`8` pieces of `8` words a row, a piece for each residue). -/
def PlS (g : Nat → BitVec 64) : Prop :=
  x.stream = false ∧ g 60 = w64 (2 ^ x.gp.g * 64) ∧ g 61 = w64 64 ∧ g 66 = w64 8 ∧ g 67 = w64 (8 * x.n) ∧
    g 68 = w64 64 ∧ g 65 = w64 (8 * (x.gp.step * x.n))

def P1319 [Kraken.Labels] (o q b : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.gp.firstBlock < b ∧ x.DrainS o q b l (g 33) g d ∧ x.StrS g
def P1365 [Kraken.Labels] (o q : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.DrainS o q x.gp.firstBlock l (g 32) g d ∧ x.StrS g
def P1427 [Kraken.Labels] (o q b : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.gp.firstBlock < b ∧ x.DrainS o q b l (g 33) g d ∧ x.PlS g
def P1488 [Kraken.Labels] (o q : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.DrainS o q x.gp.firstBlock l (g 32) g d ∧ x.PlS g

/-- The first staged block's constants around the inlined `run_layers`: `block_rows`, the window's words a row, first
row, the group's first word in the window, the words' address, the pass's words a row, the step, the transform's
words a row. -/
def AtF [Kraken.Labels] (o q : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) : Prop :=
  x.AtC o q x.gp.firstBlock l g ∧ g 43 = w64 x.gp.firstBlock ∧ g 44 = w64 x.gp.B ∧ g 45 = w64 x.n ∧
    g 46 = w64 x.gp.firstRow ∧
    g 55 = w64 ((x.rowU x.gp.firstBlock (8 * q) 0 - x.gp.firstRow) * x.n + 8 * o) ∧ g 53 = x.w ∧
    g 47 = w64 x.n ∧ g 54 = w64 x.gp.step ∧ g 76 = w64 64

/-- **The inlined `run_layers`' entry**, from the loop's head at the first layer: the stage holds the lanes
(`0 < g`). -/
def P1029 [Kraken.Labels] (o q : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.AtF o q l g ∧ x.RunB (x.DS o q (x.gp.firstBlock + 1)) l d ∧ 0 < x.gp.g ∧
    x.GrpS x.G0 x.gp.firstBlock q o (g 32) d.dmem ∧ g 78 = w64 x.gp.layer ∧ g 79 = w64 x.gp.layer ∧
    g 80 = w64 (x.gp.layer + x.gp.g)

/-- **The first staged block transformed** in the stage. -/
def P1203 [Kraken.Labels] (o q : Nat) (l : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.AtF o q l g ∧ x.RunB (x.DS o q (x.gp.firstBlock + 1)) l d ∧
    x.GrpS x.LG x.gp.firstBlock q o (g 32) d.dmem

end GCtx

/-- **A segment** of the closure from cut `C` with the facts `P` to cut `C'` with `P'`. -/
def InnerSpec [Host] (k : Nat) (x : GCtx) (C : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop) (C' : Cut2)
    (P' : (Nat → BitVec 64) → MachineData → Prop) : Prop :=
  ∀ g st, At2 k x.m0 fsz x.Out NoH C P g st →
    Eventually (step1 Host.exe) (fun s ↦ ∃ g', At2 k x.m0 fsz x.Out NoH C' P' g' s) st

/-- **A segment whose callees may stop**: `InnerSpec`, or a stop. -/
def InnerSpecS [Host] (k : Nat) (x : GCtx) (C : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop) (C' : Cut2)
    (P' : (Nat → BitVec 64) → MachineData → Prop) : Prop :=
  ∀ g st, At2 k x.m0 fsz x.Out NoH C P g st →
    Eventually (step1 Host.exe) (fun s ↦ (∃ g', At2 k x.m0 fsz x.Out NoH C' P' g' s) ∨ AtStop s) st

/-- **The inner segments** of the passes' loops, each on the group its indices name. -/
structure Inner [Host] (k : Nat) (x : GCtx) : Prop where
  s245 : ∀ t b l, InnerSpec k x c245 (x.P245 t b l) c262 (x.P262 t b l)
  s497 : ∀ t l, InnerSpec k x c497 (x.P497 t l) c511 (x.P511 t l)
  s364 : ∀ t b l, InnerSpec k x c364 (x.P364 t b l) c189 (x.EndU false t b l)
  s431 : ∀ t b l, InnerSpec k x c431 (x.P431 t b l) c189 (x.EndU false t b l)
  s730 : ∀ t l, InnerSpec k x c730 (x.P730 t l) c522 (x.EndU true t x.gp.firstBlock l)
  s776 : ∀ t b l, InnerSpec k x c776 (x.P776 t b l) c522 (x.EndU true t b l)
  s841 : ∀ t l, InnerSpec k x c841 (x.P841 t l) c522 (x.EndU true t x.gp.firstBlock l)
  s905 : ∀ t b l, InnerSpec k x c905 (x.P905 t b l) c522 (x.EndU true t b l)
  s1319 : ∀ o q b l, InnerSpec k x c1319 (x.P1319 o q b l) c976 (x.P976 o q b l)
  s1365 : ∀ o q l, InnerSpec k x c1365 (x.P1365 o q l) c976 (x.P976 o q x.gp.firstBlock l)
  s1427 : ∀ o q b l, InnerSpec k x c1427 (x.P1427 o q b l) c976 (x.P976 o q b l)
  s1488 : ∀ o q l, InnerSpec k x c1488 (x.P1488 o q l) c976 (x.P976 o q x.gp.firstBlock l)
  s1029 : ∀ o q l, InnerSpecS k x c1029 (x.P1029 o q l) c1203 (x.P1203 o q l)

end

end ProverX64V3Clmul.Ntt.Gathered
