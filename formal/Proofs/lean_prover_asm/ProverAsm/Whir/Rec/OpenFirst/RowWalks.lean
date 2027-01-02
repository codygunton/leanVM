module

public import ProverAsm.Whir.Rec.OpenFirst.FillWalks
public meta import ProverAsm.Whir.Rec.OpenFirst.FillWalks
import ProverAsm.Heavy

/-!
# The openings of level 0: the rows of the opened leaves, the walks (x86-64)

Directives 3754 to 3977: the list of the rows gets its block, and for each opened leaf the code finds its index among the leaves of the groups (3817, 3825), takes a block (3856) and copies the row's lanes
to it: 16 words a turn (3894), 4 a turn (3919), then one by one (3938) and, where the vector loops were not taken, 4 a turn (3956). At 3807 the block goes to the list.

`uI`: what holds at directive `I`. Region `0` is the frame with the stack argument, the others parts of held blocks (ghosts from `60` on).
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The cuts where the walks stop. -/
def rcuts : List Nat := [3803, 3807, 3817, 3825, 3838, 3894, 3919, 3933, 3938, 3956, 3977, 7673, 7675, 8756, 9016, 9084, 9243, 9254, 9450]

def rjt : List (Nat × Nat) := [(3760, 7673), (3766, 3777), (3775, 3780), (3776, 7675), (3785, 3975), (3788, 9016), (3802, 3817), (3816, 3971), (3820, 3836), (3822, 9254), (3834, 3825), (3835, 3838), (3841, 9084),
  (3847, 8756), (3849, 9450), (3851, 3803), (3858, 9243), (3864, 3870), (3869, 3933), (3881, 3885), (3884, 3933), (3887, 3890), (3889, 3917), (3905, 3894), (3908, 3912), (3911, 3807), (3916, 3933), (3924, 3919),
  (3929, 3933), (3932, 3807), (3935, 3946), (3944, 3938), (3945, 3948), (3951, 3968), (3967, 3956), (3970, 3807), (3974, 3977)]

/-- A template whose region `0` also has the call's stack argument. -/
def tB (i : Nat) (rs : List Nat) (regs : List (Reg64 × NativeRustcX64.Sym)) (us : List Nat) (ws : List Write) (al : List (NativeRustcX64.Sym × Nat × Int)) (bs : List Nat := []) (ret : Nat := 0) : Cut2 :=
  { tA i rs regs us ws al bs false ret with rs := (17, 7840) :: rs.mapIdx fun j n ↦ (60 + j, n) }

/-- The registers that stay in a turn from the allocation on: the new block, the row, the leaves' number, the list, the turn, the sorted leaves, the groups' leaves' number, the row's index. -/
def rR : List (Reg64 × NativeRustcX64.Sym) := [(.rax, .var 18), (.rcx, .var 19), (.r10, .var 20), (.r11, .var 21), (.r13, .var 22), (.rbp, .var 23), (.rbx, .var 24), (.r12, .var 25)]

def u54 : Cut2 := tB 3754 [] [(.rbp, .var 18), (.rdi, .var 19)] [] [] [] (ret := 3771)
/-- The allocation of the list returned. -/
def u71 : Cut2 := tB 3771 [] [(.rax, .var 18), (.rbp, .var 19), (.r12, .var 20), (.r13, .lit 8)] [40, 96, 16, 368, 224, 344, 352, 2584] [] []
def u75 : Cut2 := tB 7675 [] [(.r12, .var 18), (.r13, .lit 8)] [] [] [] (ret := 7679)
/-- The registers that stay from the loop's head to the allocation. -/
def rS : List (Reg64 × NativeRustcX64.Sym) := [(.r10, .var 20), (.r11, .var 21), (.r13, .var 22), (.rbp, .var 23), (.rbx, .var 24), (.rdi, .var 25)]
def u17 : Cut2 := tB 3817 [8] rS [] [⟨1, 0, 8, .var 40⟩] [(e8 (.var 23) (.var 22), 1, 0)]
def u25 : Cut2 := tB 3825 [8] (rS ++ [(.rax, .var 18), (.r12, .var 26), (.rcx, .var 27)]) [] [⟨1, 0, 8, .var 40⟩] [(e8 (.var 25) (.bin .add .W64 (.bin .shr .W64 (.var 27) (.lit 1)) (.var 26)), 1, 0)]
def u38 : Cut2 := tB 3838 [8] (rS ++ [(.rax, .var 18), (.r12, .var 26)]) [16, 560, 368, 680] [⟨1, 0, 8, .var 40⟩] [(e8 (.var 25) (.var 26), 1, 0)] (ret := 3857)
/-- The allocation of a row's block returned. -/
def u57 : Cut2 := tB 3857 [] [(.rax, .var 18), (.r13, .var 22), (.rbp, .var 23), (.rbx, .var 21), (.r12, .var 25), (.r15, .var 26)] [176, 368, 40, 7824, 216, 16, 224, 680, 360, 2592, 2600] [] []
def u43 : Cut2 := tB 9243 [] [] [680] [] [] (ret := 9247)
/-- `.var 27` words are copied; sixteen more go. -/
def u94 : Cut2 := tB 3894 [128, 128] (rR ++ [(.rdx, .var 26), (.rsi, .var 27), (.rdi, .var 28)]) [368, 2024, 128, 2600] [] [(e8 (.var 26) (.var 27), 1, 96), (e8 (.var 18) (.var 27), 2, 0)]
def u19 : Cut2 := tB 3919 [32, 32] (rR ++ [(.rsi, .var 27), (.rdx, .var 28)]) [368, 2032, 128] [] [(e8 (.var 19) (.var 27), 1, 0), (e8 (.var 18) (.var 27), 2, 0)]
def u33 : Cut2 := tB 3933 [] (rR ++ [(.rdi, .var 27), (.rdx, .var 28)]) [368, 672, 2608, 16, 528, 128] [] []
def u38' : Cut2 := tB 3938 [8, 8] (rR ++ [(.rsi, .var 27), (.rdx, .var 28), (.rdi, .var 29), (.r8, .var 30)]) [368, 2608, 16, 528, 128] [] [(e8 (.var 19) (.var 27), 1, 0), (.bin .add .W64 (.var 18) (.var 28), 2, 0)]
def u56 : Cut2 := tB 3956 [32, 32] ((rR.filter fun p ↦ p.1 != .rcx) ++ [(.rcx, .var 19), (.rsi, .var 27), (.rdx, .var 28)]) [128] [] [(e8 (.var 19) (.var 27), 1, 24), (.bin .add .W64 (.var 18) (.var 28), 2, 0)]
/-- The row is copied; its block goes to the list. -/
def u07 : Cut2 := tB 3807 [24] [(.rax, .var 18), (.r10, .var 20), (.r11, .var 21), (.r13, .var 22), (.rbp, .var 23), (.rbx, .var 24), (.rdx, .var 28), (.rdi, .var 25)] [680, 72, 96] []
  [(.bin .add .W64 (.var 21) (.bin .mul .W64 (.bin .add .W64 (.var 22) (.bin .mul .W64 (.var 22) (.lit 2))) (.lit 8)), 1, 0)]

sym_walk y54 := run code rjt rcuts u54.i u54.S
sym_walk y71 := run code rjt rcuts u71.i u71.S
sym_walk y75 := run code rjt rcuts u75.i u75.S
sym_walk y17 := run code rjt rcuts u17.i u17.S
sym_walk y25 := run code rjt rcuts u25.i u25.S
sym_walk y38 := run code rjt rcuts u38.i u38.S
sym_walk y57 := run code rjt rcuts u57.i u57.S
sym_walk y43 := run code rjt rcuts u43.i u43.S
sym_walk y94 := run code rjt rcuts u94.i u94.S
sym_walk y19 := run code rjt rcuts u19.i u19.S
sym_walk y33 := run code rjt rcuts u33.i u33.S
sym_walk y38' := run code rjt rcuts u38'.i u38'.S
sym_walk y56 := run code rjt rcuts u56.i u56.S
sym_walk y07 := run code rjt rcuts u07.i u07.S

end

end ProverAsm.Whir.Rec.OpenFirst
