module

public import ProverAsm.Bus.X64.Products.Two.RunsCuts
import all ProverAsm.Bus.X64.Products.Two.RunsCuts
public import ProverAsm.Bus.X64.Products.Defs
public import ProverAsm.Bus.X64.Products.FoldWord
public import ProverAsm.Bus.X64.Products.Kit.PathWant
public import ProverAsm.Bus.X64.Products.Kit.Stage

/-!
# The last round's fold of a tree: its code (5485 to 6077, and 5475 to 5485 or 2689)

The tree `t` has `4 + 4 * z` values, one row or two, so the code takes one path: the groups are left, a block of four scalars is taken, the runs of ones are halved in line (`Halve`), the closure of `fold_scalars` folds the
pair of rows, if there is one, the odd row is folded in line (`odd`), and the two old buffers are freed.
-/

namespace ProverAsm.Bus.X64.Products.Round.Last

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.FoldWord
open ProverAsm.Bus.X64.Products (foldWindowLabel)
open ProverAsm.Bus.X64.Products.Two (both zeroC errL)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- The place `o` of the frame. -/
def at0 (o : Nat) : Sym := .ptr 0 ((o + 8 : Nat) : Int)

/-- The place of the tree's state. -/
def tr (t : Nat) : Nat := 1808 + 104 * t

/-- The cuts where a walk stops. -/
def cuts : List Nat := [5485, 5493, 5529, 6056, 6062, 6072, 5475, 5159, 2689]

/-- The ranges of the frame that the code writes, besides the state of the tree `t`. -/
def wrF : List (Nat × Nat) :=
  [(40, 64), (96, 104), (128, 136), (160, 168), (224, 232), (336, 344), (464, 472), (672, 696), (1440, 1448), (1472, 1496), (1680, 1696), (2128, 2144), (2448, 2456), (2840, 2864), (2872, 2880)]
@[inherit_doc wrF] def wr (t : Nat) : List (Nat × Nat) := wrF ++ [(tr t, tr t + 24), (tr t + 72, tr t + 104)]

/-- **The head** (5485): the challenge is ghosts 20 to 22. -/
def atIn (t : Nat) : Cut2 where
  i := 5485
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .lit (104 * t))]
  words := [fw 2256 (.var 20), fw 2264 (.var 21), fw 2272 (.var 22)]
  bounds := frameBounds [(2256, 16), (1216, 16)]

def wIn (t : Nat) : List Want :=
  [{ stop := some (.at 5493), regs := [(.rdi, at0 (tr t)), (.r14, at0 (tr t)), (.rbx, .lit (104 * t))] ++ both, wr := [(1216, 1240)], words := [(1216, .var 20), (1224, .var 21), (1232, .var 22)] }]

/-- **The groups are left** (5495). -/
def atLen (t z : Nat) : Cut2 where
  i := 5495
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .lit (104 * t)), (.r14, at0 (tr t))]
  words := [fw (tr t + 16) (.lit (4 + 4 * z))]
  ret := 5514

def wLen (t z : Nat) : List Want :=
  [{ call := true, stop := some (.call rustAllocLabel 5514), regs := [(.rdi, .lit 96), (.rsi, .lit 8), (.r14, at0 (tr t))] ++ both, wr := [(40, 64), (96, 104), (128, 136), (160, 168), (464, 472)]
     words := [(40, .lit (4 - 4 * z)), (56, .lit (104 * t)), (96, .lit 4), (128, .lit z), (160, .lit (4 + 4 * z)), (464, .lit (4 * z))] }]

/-- **`__rust_alloc` returned** (5514) the block at ghost 20. The runs are at ghost 21, as many as ghost 22. -/
def atBlock (t : Nat) : Cut2 where
  i := 5514
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 20), (.r14, at0 (tr t))]
  words := [fw (tr t + 80) (.var 21), fw (tr t + 88) (.var 22)]
  ret := 9194

def wBlock (t : Nat) : List Want :=
  [{ dead := true, conds := [(zeroC (.var 20), true)] },
    { stop := some (.at 5529), regs := [(.rcx, .var 21), (.rax, .bin .shl .W64 (.var 22) (.lit 4)), (.rdx, .bin .add .W64 (.var 21) (.bin .shl .W64 (.var 22) (.lit 4))), (.r12, .var 20)] ++ both
      wr := [(48, 56), (224, 232), (1440, 1448)], words := [(48, .var 20), (224, at0 (tr t)), (1440, at0 (tr t + 72))] }]

/-- **`__rust_alloc` was refused.** -/
def atNull : Cut2 where
  i := 5514
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rax, .lit 0)]
  words := []
  ret := 9194

def wNull : List Want := [{ call := true, stop := some (.call errL 9194), regs := (.rdi, .lit 8) :: both }]

/-- **The runs are halved** (5616): their `Vec` is ghosts 20 to 22, the new block ghost 23. -/
def atCall (t z : Nat) : Cut2 where
  i := 5616
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rsi, .var 20), (.rax, .var 21), (.rdi, .var 22), (.r12, .var 23)]
  words := [fw 224 (at0 (tr t)), fw 160 (.lit (4 + 4 * z)), fw 128 (.lit z)]
  ret := 5658

def wCall (t z : Nat) : List Want :=
  [{ call := true, stop := some (.call foldWindowLabel 5658), wr := [(1472, 1496), (1680, 1696), (2128, 2144), (2448, 2456)]
     regs := [(.rdi, at0 2128), (.rsi, .lit 0), (.rdx, .var 23), (.rcx, .lit (4 * z)), (.rbx, at0 (tr t)), (.r12, .var 23), (.r14, .lit (4 * z)), (.r15, .lit (4 + 4 * z))] ++ both
     words := [(1472, .var 20), (1480, .var 21), (1488, .var 22), (1680, at0 (tr t)), (1688, at0 1216), (2128, at0 1472), (2136, at0 1680)] }]

/-- **The closure returned** (5658), and there is no odd row. -/
def atEven (t : Nat) : Cut2 where
  i := 5658
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rbx, at0 (tr t)), (.r12, .var 20)]
  words := [fw 40 (.lit 0)]

def wEven (t : Nat) : List Want := [{ stop := some (.at 6056), regs := [(.rbx, at0 (tr t)), (.r12, .var 20)] ++ both }]

/-- **The closure returned** (5658), and the one row is the odd one. Region 1 has its four values, whose limbs are ghosts 25 to 36; region 2 is the new block; regions 3 and 4 are the constant one and the reduction's table.
The challenge's limbs are ghosts 22 to 24. -/
def odd (t : Nat) : Cut2 where
  i := 5658
  rs := [(17, frameSize), (18, 96), (19, 96), (20, 8), (21, 32)]
  regs := [(.rsp, .ptr 0 8), (.rbx, at0 (tr t)), (.r12, .ptr 2 0), (.r13, .lit 576460752303423488), (.r14, .lit 0), (.r15, .lit 4)]
  words := [fw 40 (.lit 4), fw (tr t + 8) (.ptr 1 0), fw (tr t + 16) (.lit 4), fw 1216 (.var 22), fw 1224 (.var 23), fw 1232 (.var 24)] ++ ((List.range 12).map fun i ↦ ⟨1, 8 * i, 8, .var (25 + i)⟩) ++
    [⟨3, 0, 8, .lit 1⟩, ⟨4, 0, 8, .lit ProverAsm.Field.Lanes.tab0⟩, ⟨4, 8, 8, .lit ProverAsm.Field.Lanes.tab1⟩, ⟨4, 16, 8, .lit ProverAsm.Field.Lanes.tab0⟩, ⟨4, 24, 8, .lit ProverAsm.Field.Lanes.tab1⟩]
  labels := [(".LCPI384_8", 3), (".LCPI384_5", 4)]
  bounds := [alignFact 4 32]
  ro := [1, 3, 4]

/-- The limbs of the value `c` XOR those of one. -/
def oneD (c m : Nat) : Sym := if m = 0 then .bin .xor .W64 (.var (25 + 3 * c)) (.lit 1) else .var (25 + 3 * c + m)

/-- The word `i` of the new block in the leaf `S`. -/
def memW (S : SState) (i : Nat) : Sym := (S.mem.find? fun w ↦ w.r == 2 && w.off == 8 * i && w.n == 8).elim (.lit 0) (·.v)

/-- **The leaf of the odd row** stores the twelve limbs, each as `foldOk` has it. -/
def oddOk (t : Nat) (lf : Leaf) : Bool :=
  decide (lf.stop = .at 6056) && (lf.conds.isEmpty && (decide (lf.S.reg .rsp = some (.ptr 0 (8 : Nat))) && decide (lf.S.reg .rbx = some (at0 (tr t))) && decide (lf.S.reg .r12 = some (.ptr 2 0)))) && PathLeaf' lf.S &&
    (List.range 12).all fun i ↦ hasWord (odd t) lf.S 2 (8 * i) (memW lf.S i) && foldOk (memW lf.S i) (25 + i) (i % 3) (fun m ↦ .var (22 + m)) (oneD (i / 3))
where
  /-- RBP and R13 stay, and the leaf writes region 2 alone. -/
  PathLeaf' (S : SState) : Bool := decide (S.reg .rbp = some (.reg .rbp)) && (decide (S.reg .r13 = some (.lit 576460752303423488)) && writesWithin S [(2, 0, 96)])

/-- **A buffer's free**: its capacity is at the word `o`, ghost 20, and its address after it, ghost 21. Region 1 is the GOT slot of `free`. -/
def atFree (t i ret o : Nat) : Cut2 where
  i := i
  rs := [(17, frameSize), (18, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, at0 (tr t))]
  words := [⟨1, 0, 8, .label "free"⟩, fw o (.var 20), fw (o + 8) (.var 21)]
  labels := [(gotLabel "free", 1)]
  ro := [1]
  ret := ret

def wFree (t ret nxt : Nat) : List Want :=
  [{ stop := some (.at nxt), conds := [(.cmp .eq .W64 (.var 20) (.lit 0), true)], regs := [(.rbx, at0 (tr t)), (.r12, .reg .r12)] ++ both },
    { call := true, stop := some (.call "free" ret), conds := [(.cmp .eq .W64 (.var 20) (.lit 0), false)], regs := [(.rdi, .var 21), (.rbx, at0 (tr t)), (.r12, .reg .r12)] ++ both }]

/-- **The values are freed** (6062): the new ones are at ghost 20, and the halved runs' `Vec` is ghosts 21 to 23. -/
def atFold (t : Nat) : Cut2 where
  i := 6062
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rbx, at0 (tr t)), (.r12, .var 20)]
  words := [fw 96 (.lit 4), fw (tr t + 96) (.lit 2), fw 1472 (.var 21), fw 1480 (.var 22), fw 1488 (.var 23)]
  bounds := frameBounds [(672, 16)]

def wFold (t : Nat) : List Want :=
  [{ stop := some (.at 6072), regs := [(.rbx, at0 (tr t))] ++ both, wr := [(672, 696), (tr t, tr t + 24), (tr t + 96, tr t + 104)]
     words := [(tr t, .lit 4), (tr t + 8, .var 20), (tr t + 16, .lit 4), (tr t + 96, .lit 1), (672, .var 21), (680, .var 22), (688, .var 23)] }]

/-- **After the free of the runs** (6077). -/
def atJump : Cut2 where
  i := 6077
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8)]
  words := []

def wJump : List Want := [{ stop := some (.at 5475), regs := both }]

/-- **The runs are freed** (5475): the new ones' `Vec`, ghosts 20 to 22, goes into the state. The last round's number is ghost 23. -/
def atEnd (t : Nat) : Cut2 where
  i := 5475
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 672 (.var 20), fw 680 (.var 21), fw 688 (.var 22), fw 1440 (at0 (tr t + 72)), fw 56 (.lit (104 * t)), fw 2864 (.var 23), fw 2880 (.var 23)]
  bounds := frameBounds [(672, 16)]

/-- What the code leaves at 5475, whether another tree follows or none. -/
def wStore (t : Nat) : Want := { regs := both, wr := [(tr t + 72, tr t + 96)], words := [(tr t + 72, .var 20), (tr t + 80, .var 21), (tr t + 88, .var 22)] }

@[inherit_doc wStore] def wNext (t : Nat) : List Want := [{ wStore t with stop := some (.at 5485), regs := (.rbx, .lit (104 * (t + 1))) :: both }]
@[inherit_doc wStore] def wDone : List Want := [{ dead := true, conds := [(.not (.cmp .eq .W64 (.var 23) (.var 23)), true)] }, { wStore 2 with stop := some (.at 2689) }]

end

end ProverAsm.Bus.X64.Products.Round.Last
