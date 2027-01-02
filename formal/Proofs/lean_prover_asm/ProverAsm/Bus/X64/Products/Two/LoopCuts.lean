module

public import ProverAsm.Bus.X64.Products.Kit.PathWant
public import ProverAsm.Bus.X64.Products.Split.Cfg

public import Elf.X64.Got
public import ProverAsm.Bus.X64.Products.Defs
public import Bridge.ProverAsm.Statement.Runtime.Pool
public import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# A step of two levels: the first messages of the three trees (3207 to 5067), their code

| template | directive | from there |
|---|---|---|
| `head t` | 3207 | the tree `t`: by rows one by one, or by groups |
| `small` | 3300 | at most 32 groups: one call of `vertical::message`, or none |
-/

namespace ProverAsm.Bus.X64.Products.Two.LoopW

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Kit
open ProverAsm.Bus.X64.Products.Split.SpC (both)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- **The head of the loop** at the tree `t`. Ghosts: 20 RBX, 21 the tree's rows, 22 and 23 the address and the number of the stored scalars, 24 and 25 those of the runs of ones. -/
def head (t : Nat) : Cut2 where
  i := 3207
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rcx, .ptr 0 ((1344 + 8 * t + 8 : Nat) : Int)), (.rdx, .lit t)]
  words := [fw (1344 + 8 * t) (.ptr 0 ((1808 + 104 * t + 8 : Nat) : Int)), fw (1808 + 104 * t + 96) (.var 21), fw (1808 + 104 * t + 8) (.var 22), fw (1808 + 104 * t + 16) (.var 23), fw (1808 + 104 * t + 80) (.var 24),
    fw (1808 + 104 * t + 88) (.var 25)]

/-- **At most 2048 scalars** (3300): RAX to RDX do not matter. Ghosts: 20 the number of tasks, 21 to 26 the closure's environment at 1728. -/
def small : Cut2 where
  i := 3300
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 20)]
  words := [fw 1728 (.var 21), fw 1736 (.var 22), fw 1744 (.var 23), fw 1752 (.var 24), fw 1760 (.var 25), fw 1768 (.var 26)]
  bounds := frameBounds [(1088, 32), (1120, 32), (1152, 32)]
  ret := 3327

/-- The twelve words of the message that the code gathers, in the message's order. -/
def accOff : List Nat := [1120, 1128, 1136, 1144, 1088, 1096, 1104, 1112, 1152, 1160, 1168, 1176]

/-- The words of a closure's result at 1472 are the ghosts from `a` on, and the gathered ones those from `b` on. -/
def resW (a : Nat) : List Write := (List.range 12).map fun i ↦ fw (1472 + 8 * i) (.var (a + i))
@[inherit_doc resW] def accW (b : Nat) : List Write := (List.range 12).map fun i ↦ fw (accOff.getD i 0) (.var (b + i))

/-- **The one task's message is at 1472** (3327). The gathered message is zero. -/
def smallRet : Cut2 where
  i := 3327
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .lit 0), (.r12, .lit 1)]
  words := resW 20 ++ (List.range 12).map fun i ↦ fw (accOff.getD i 0) (.lit 0)
  bounds := frameBounds [(1088, 32), (1120, 32), (1152, 32), (1472, 32)]

/-- **The tree's message is gathered** (3192), as the ghosts from 20 on. -/
def store (t : Nat) : Cut2 where
  i := 3192
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8)]
  words := fw 368 (.lit t) :: fw 416 (.ptr 0 ((1344 + 8 * t + 8 : Nat) : Int)) :: accW 20
  bounds := frameBounds [(1088, 32), (1120, 32), (1152, 32)]

/-- `TOPOLOGY`: its two counts are the ghosts 30 and 31, and it is set up. -/
def topoR (r : Nat) : List Write := [⟨r, 0, 8, .var 30⟩, ⟨r, 8, 8, .var 31⟩, ⟨r, 16, 4, .lit 0⟩]

/-- **More than 2048 scalars** (3235): region 1 is `TOPOLOGY`, region 2 the GOT slot of `posix_memalign`. -/
def par : Cut2 where
  i := 3235
  rs := [(17, frameSize), (18, 20), (19, 8)]
  regs := [(.rsp, .ptr 0 8)]
  words := topoR 1 ++ [⟨2, 0, 8, .label "posix_memalign"⟩]
  labels := [(ProverAsm.Runtime.topologyLabel, 1), (gotLabel "posix_memalign", 2)]
  ro := [1, 2]
  ret := 3267

/-- **`posix_memalign` returned** (3267): ghost 20 is the block for the slots, 21 RAX, 30 and 31 the counts, 32 that of the threads. -/
def given : Cut2 where
  i := 3267
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 21), (.rbx, .var 31), (.r14, .var 32)]
  words := [fw 1472 (.var 20), fw 128 (.var 30)]
  ret := 8757

/-- **The head of the clearing of four tags**: region 1 is the four slots of this turn. -/
def zero4 : Cut2 where
  i := 3491
  rs := [(17, frameSize), (18, 512)]
  regs := [(.rsp, .ptr 0 8), (.rsi, .ptr 1 384), (.rcx, .var 20), (.rdx, .var 21), (.rax, .var 22), (.r8, .var 23)]
  words := []

/-- **The rest of the slots** (3503): RCX the slots that are done, RAX the number of those left. -/
def zeroR : Cut2 where
  i := 3503
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rcx, .var 20), (.rax, .var 22), (.r8, .var 23)]
  words := []

/-- **The head of the clearing of one tag**: region 1 is the slot of this turn. -/
def zero1 : Cut2 where
  i := 3508
  rs := [(17, frameSize), (18, 128)]
  regs := [(.rsp, .ptr 0 8), (.rcx, .var 20), (.rdx, .var 21), (.rax, .var 22), (.r8, .var 23)]
  words := []
  aliases := [(.bin .add .W64 (.var 20) (.var 21), 1, 0)]

/-- **The slots are cleared** (3512): region 1 is the byte `IN_TASK`. -/
def job : Cut2 where
  i := 3512
  rs := [(17, frameSize), (18, 1)]
  regs := [(.rsp, .ptr 0 8), (.r8, .var 23), (.r14, .var 32)]
  words := [fw 72 (.ptr 1 0), ⟨1, 0, 1, .lit 0⟩]
  ro := [1]

/-- **`IN_TASK` is set** (3524): region 1 is that byte, region 2 `TOPOLOGY`. -/
def enter : Cut2 where
  i := 3524
  rs := [(17, frameSize), (18, 1), (19, 20)]
  regs := [(.rsp, .ptr 0 8), (.rax, .ptr 1 0), (.r12, .var 33)]
  words := topoR 2
  labels := [(ProverAsm.Runtime.topologyLabel, 2)]
  ro := [2]
  ret := 3651

/-- **The claims ran** (3651): region 1 is `IN_TASK`. -/
def ran : Cut2 where
  i := 3651
  rs := [(17, frameSize), (18, 1)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.r14, .var 32)]
  words := [fw 72 (.ptr 1 0), fw 128 (.var 30)]

/-- **The head of the sum over the slots** (3679): region 1 is the slot of this turn. Ghosts: 20 R12, 21 RCX, 22 to 33 the slot's message, 34 to 45 the sum so far, 46 the tag, 47 the slots' address. -/
def sum : Cut2 where
  i := 3679
  rs := [(17, frameSize), (18, 128)]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 20), (.rcx, .var 21), (.rbx, .var 34), (.r10, .var 35), (.rdi, .var 36), (.r15, .var 37), (.r11, .var 39), (.r9, .var 40), (.r14, .var 41), (.rdx, .var 42), (.r8, .var 44), (.rsi, .var 45)]
  words := [fw 224 (.var 47), fw 160 (.var 38), fw 128 (.var 43), ⟨1, 0, 8, .var 46⟩] ++ (List.range 12).map fun i ↦ ⟨1, 8 + 8 * i, 8, .var (22 + i)⟩
  aliases := [(.bin .add .W64 (.var 47) (.var 20), 1, 0)]
  ro := [1]

/-- **The sum is done** (3747). -/
def gather : Cut2 where
  i := 3747
  rs := [(17, frameSize), (18, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 34), (.r10, .var 35), (.rdi, .var 36), (.r15, .var 37), (.r11, .var 39), (.r9, .var 40), (.r14, .var 41), (.rdx, .var 42), (.r8, .var 44), (.rsi, .var 45)]
  words := [fw 224 (.var 47), fw 160 (.var 38), fw 128 (.var 43), fw 96 (.var 20), fw 272 (.var 48), ⟨1, 0, 8, .label "free"⟩]
  labels := [(gotLabel "free", 1)]
  ro := [1]
  bounds := frameBounds [(1088, 32), (1120, 32), (1152, 32)]
  ret := 3776

/-! ## What the walks give -/

/-- The ranges of the frame that the loop writes, besides the word at 480, which gets the value that it has. -/
def wr : List (Nat × Nat) :=
  [(32, 64), (80, 112), (128, 192), (216, 240), (296, 376), (384, 432), (440, 456), (464, 480), (512, 528), (576, 584), (608, 624), (648, 656), (992, 1016), (1088, 1184), (1416, 1424), (1440, 1568), (1680, 1688),
    (1728, 1776), (2128, 2144), (2208, 2240), (2312, 2320), (2336, 2384), (2464, 2560)]

/-- `wr`, with the place of the message of the tree `t`, which the end of its turn writes. -/
def wrT (t : Nat) : List (Nat × Nat) := (672 + 96 * t, 672 + 96 * t + 96) :: wr

/-- `wr`, with the places of the three messages. -/
def wrA : List (Nat × Nat) := (672, 960) :: wr

/-- RBP, R13 and R14 stay. -/
def three : List (Reg64 × Sym) := both ++ [(.r14, .reg .r14)]

/-- `a ≤ b`, as the code tests it. -/
def leC (a : Sym) (b : Nat) : SBool := .or (.cmp .ult .W64 a (.lit b)) (.cmp .eq .W64 a (.lit b))

/-- Whether `a` is zero, as the code tests it. -/
def zeroS (a : Sym) : SBool := .cmp .eq .W64 (.bin .and .W64 a a) (.lit 0)

/-- The number of the groups of the tree's scalars, and that of the tasks of 32 groups. -/
def groupsS : Sym := .bin .shr .W64 (.bin .add .W64 (.var 23) (.lit 63)) (.lit 6)
@[inherit_doc groupsS] def tasksS : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.bin .shr .W64 (.bin .add .W64 (.var 23) (.lit 63)) (.lit 11)) (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.bin .and .W32 (.bin .add .W64 (.var 23) (.lit 63)) (.lit 1984)) (.lit 1)) (.lit 1) (.lit 0))

def wHead (t : Nat) : List Want :=
  let w : Want := { wr := [(368, 376), (416, 424)], words := [(368, .lit t), (416, .ptr 0 ((1344 + 8 * t + 8 : Nat) : Int))] }
  let v : Want := { w with
    wr := [(368, 376), (416, 424), (1680, 1688), (1728, 1776)], regs := (.r12, tasksS) :: three
    words := w.words ++ [(1680, groupsS), (1728, .ptr 0 ((1680 + 8 : Nat) : Int)), (1736, .ptr 0 ((1216 + 8 : Nat) : Int)), (1744, .var 24), (1752, .var 25), (1760, .var 22), (1768, .var 23)] }
  [{ w with stop := some (.at 3271), conds := [(leC (.var 21) 1023, true)], regs := (.rcx, .ptr 0 ((1808 + 104 * t + 8 : Nat) : Int)) :: three },
    { v with stop := some (.at 3300), conds := [(leC (.var 23) 2048, true), (leC (.var 21) 1023, false)] },
    { v with stop := some (.at 3235), conds := [(leC (.var 23) 2048, false), (leC (.var 21) 1023, false)] }]

/-- The gathered message is the values `v`. -/
def accV (v : Nat → Sym) : List (Nat × Sym) := (List.range 12).map fun i ↦ (accOff.getD i 0, v i)

def wSmall : List Want :=
  let w : Want := { wr := [(1088, 1184), (2336, 2384)], words := accV fun _ ↦ .lit 0 }
  [{ w with stop := some (.at 3192), conds := [(zeroS (.var 20), true)], regs := three },
    { w with
      call := true, stop := some (.call vMessageLabel 3327), conds := [(zeroS (.var 20), false)], regs := [(.rdi, .ptr 0 ((1472 + 8 : Nat) : Int)), (.rsi, .ptr 0 ((2336 + 8 : Nat) : Int)), (.rdx, .lit 0), (.rbx, .lit 0), (.r12, .var 20)] ++ three
      words := w.words ++ (List.range 6).map fun i ↦ (2336 + 8 * i, .var (21 + i)) }]

def wSmallRet : List Want := [{ stop := some (.at 3192), regs := three, wr := [(1088, 1184)], words := accV fun i ↦ .bin .xor .W64 (.lit 0) (.var (20 + i)) }]

def wStore (t : Nat) : List Want :=
  [{ stop := some (.at (if t = 2 then 5067 else 3207)), regs := [(.rcx, .ptr 0 ((1344 + 8 * (t + 1) + 8 : Nat) : Int)), (.rdx, .lit (t + 1))] ++ three, wr := [(672 + 96 * t, 672 + 96 * t + 96)]
     words := (List.range 12).map fun i ↦ (672 + 96 * t + 8 * i, .var (20 + i)) }]

end

public section

theorem head_ok : ∀ t < 3, walkOk code jumpTargets [3271, 3300, 3235] (head t) (wHead t) = true ∧ stays wr (wHead t) = true := by decide +kernel

theorem small_ok : walkOk code jumpTargets [3192] small wSmall = true ∧ stays wr wSmall = true := by decide +kernel

theorem smallRet_ok : walkOk code jumpTargets [3192, 3321] smallRet wSmallRet = true ∧ stays wr wSmallRet = true := by decide +kernel

theorem wr_in : ∀ t < 3, within wr (wrT t) = true ∧ within (wrT t) wrA = true := by decide

theorem store_ok : ∀ t < 3, walkOk code jumpTargets [3207, 5067] (store t) (wStore t) = true ∧ stays (wrT t) (wStore t) = true := by decide +kernel

end

end ProverAsm.Bus.X64.Products.Two.LoopW
