module

public import ProverAsm.Bus.X64.BodyKit.Stage
public import ProverAsm.Bus.X64.Table.Prove.Home
public import ProverAsm.Bus.X64.Table.Prove.Msg.Sum
public import ProverAsm.Bus.X64.Table.Prove.Msg.Lanes
public import ProverAsm.Bus.X64.Table.Prove.Bind.Terms
public import Elf.X64.Got
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve
public meta import ProverAsm.Bus.X64.BodyKit.Stage
public meta import ProverAsm.Bus.X64.Table.Prove.Home
public meta import ProverAsm.Bus.X64.Table.Prove.Msg.Sum
public meta import ProverAsm.Bus.X64.Table.Prove.Msg.Lanes
public meta import ProverAsm.Bus.X64.Table.Prove.Bind.Terms
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve

/-!
# A table's first active round, eight rows a half or more: the walks over the sum of the workers' slots (2351 to 2692)

The three `Prod8`s of a slot are 36 groups of four words, group `g` at `32 + 32 g` of the slot. The loop keeps their sums in registers (`locR`) and in the frame (`locM`); while `free` runs, the registers' sums are in the
frame (`locS`), and so are the slot's groups (`stO`).
-/

namespace ProverAsm.Bus.X64.Table.Prove.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit ProverAsm.Runtime ProverAsm.Statement
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)
open ProverAsm.Bus.X64.Table.Prove
open ProverX64V3Clmul.Field.Powers (xr tableLanes gSpillLo gSpillHi)

open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverAsm.Bus.X64.Table.Prove.Bind (hasTerms nfB)

set_option Elab.async false

@[expose] public section

/-- The groups that the loop keeps in registers. -/
def locR : List (Nat × RegMm) := [(17, .mm1), (20, .mm0), (22, .mm15), (23, .mm14), (24, .mm11), (25, .mm8), (26, .mm5), (27, .mm9), (28, .mm6), (29, .mm3), (30, .mm7), (31, .mm4), (33, .mm13), (34, .mm12), (35, .mm10)]

/-- The groups that the loop keeps in the frame, with their places. -/
def locM : List (Nat × Nat) := [(0, 1984), (1, 2048), (2, 1824), (3, 2016), (4, 1952), (5, 1760), (6, 2080), (7, 1728), (8, 1408), (9, 1632), (10, 1376), (11, 1088), (12, 1440), (13, 896), (14, 160), (15, 1024), (16, 320), (18, 544), (19, 96), (21, 352), (32, 32)]

/-- The places of the groups of `locR` while `free` runs. -/
def locS : List (Nat × Nat) := [(17, 2112), (20, 2496), (22, 2528), (23, 2560), (24, 2656), (25, 2752), (26, 2848), (27, 2720), (28, 2816), (29, 2912), (30, 2784), (31, 2880), (33, 2592), (34, 2624), (35, 2688)]

/-- The places of the slot's groups in the frame. -/
def stO : List Nat := [3680, 2240, 2432, 3104, 3296, 3648, 3616, 2208, 2400, 3072, 3264, 3584, 3552, 2176, 2368, 3040, 3232, 3520, 3488, 2144, 2336, 3008, 3200, 3456, 3424, 3744, 2304, 2976, 3168, 3392, 3360, 3712, 2272, 2944, 3136, 3328]

/-- The frame's places of vectors, for the checks of the alignment. -/
def sumB : List (Nat × Nat) := (locM ++ locS).map (fun p ↦ (p.2, 32)) ++ stO.map (·, 32)

/-- **After the job** (2351). Region 1 is `IN_TASK`. Ghosts: 21 the slots, 22 the threads, 23 the slots' bytes. -/
def clearT : Cut2 where
  i := 2351
  rs := [(17, 3848), (19, 1)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r15, .var 21), (.r13, .var 22)]
  words := [fw 88 (.ptr 1 0), fw 352 (.var 23)]
  bounds := frameBounds sumB

/-- **The head of the loop** (2483). Region 1 is the slot, region 2 the GOT slot of `free`. Ghosts: 21 the slots' end, 22 the slot's first word, 23 its second; group `g`'s words are `24 + 4 g` to `27 + 4 g`. -/
def sumT : Cut2 where
  i := 2483
  ret := 2579
  rs := [(17, 3848), (19, 1280), (20, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r15, .ptr 1 8), (.r13, .var 21)]
  words := [⟨1, 0, 8, .var 22⟩, ⟨1, 8, 8, .var 23⟩, ⟨2, 0, 8, .label "free"⟩] ++ locM.flatMap fun p ↦ (List.range 4).map fun t ↦ fw (p.2 + 8 * t) (.var (24 + 4 * p.1 + t))
  labels := [(gotLabel "free", 2)]
  bounds := frameBounds sumB ++ (List.range 36).map fun g ↦ alignFactAt 1 (32 + 32 * g) 32
  vregs := locR.map fun p ↦ (p.2, (List.range 4).map fun t ↦ .var (24 + 4 * p.1 + t))
  ro := [1, 2]

/-- **After `free`** (2579). Region 1 is the slot. Ghost 21 is the slots' end. -/
def freedT : Cut2 where
  i := 2579
  rs := [(17, 3848), (19, 1280)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r15, .ptr 1 8), (.r13, .var 21)]
  words := []
  bounds := frameBounds sumB
  ro := [1]

sym_walk wClearX := run code jumpTargets [2483, 2646] clearT.i clearT.S
sym_walk wSumX := run code jumpTargets [2398, 2483, 2595] sumT.i sumT.S
sym_walk wFreedX := run code jumpTargets [2483, 2595] freedT.i freedT.S

/-- The sum of the words named `l`. -/
def names (l : List Nat) : List Term := l.map fun n ↦ (0, .v n)

/-- **The register has four words of the terms `t`**, and zeros above. -/
def regTerms (S : SState) (e : List (Sym × List Term)) (r : RegMm) (t : Nat → List Term) : Bool := match S.vreg r with
  | some ls => (List.range 8).all fun j ↦ match nfB e 200 (vlaneAt ls j) with
    | some l => decide (addT l (if j < 4 then t j else []) = [])
    | none => false
  | none => false

/-- The frame has the groups of `locs`, with the terms `t`. -/
def memTerms (A : Cut2) (S : SState) (e : List (Sym × List Term)) (locs : List (Nat × Nat)) (t : Nat → List Term) : Bool :=
  locs.all fun p ↦ (List.range 4).all fun j ↦ hasTerms A S e 0 (p.2 + 8 * j + 8) (t (4 * p.1 + j))

/-- The names in the loop: word `j` of the sums is `j`, the slot's `144 + j`. -/
def sumE : List (Sym × List Term) := (List.range 144).flatMap fun j ↦ [(.var (24 + j), names [j]), (.load 1 (32 + 8 * j) 8, names [144 + j])]

/-- The slot's groups with their places in the frame. -/
def locN : List (Nat × Nat) := stO.zipIdx.map fun p ↦ (p.2, p.1)

/-- The names after `free`, when all words are in the frame. -/
def freedE : List (Sym × List Term) := (locM ++ locS).flatMap (fun p ↦ (List.range 4).map fun t ↦ (.load 0 (p.2 + 8 * t + 8) 8, names [4 * p.1 + t])) ++
  locN.flatMap fun p ↦ (List.range 4).map fun t ↦ (.load 0 (p.2 + 8 * t + 8) 8, names [144 + (4 * p.1 + t)])

/-- All sums are in their places, with the terms `t`. -/
def accTerms (A : Cut2) (S : SState) (e : List (Sym × List Term)) (t : Nat → List Term) : Bool := (locR.all fun p ↦ regTerms S e p.2 fun j ↦ t (4 * p.1 + j)) && memTerms A S e locM t

end

end ProverAsm.Bus.X64.Table.Prove.Msg
