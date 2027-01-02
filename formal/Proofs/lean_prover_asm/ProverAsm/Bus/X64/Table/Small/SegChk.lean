module

public import ProverAsm.Bus.X64.Table.Small.SegTabs
public import Bridge.ProverAsm.Statement.Bus.X64
import ProverAsm.Heavy

/-!
# `message_small`: its control code, checked

Each theorem is the kernel's check (`goS`) of one stretch of the function: from where to where, the registers it changes, what it leaves in registers and in the frame, and the conditions under which it goes elsewhere.
Offsets in the frame count from the word that a call pushes, 8 below RSP.
-/

namespace ProverAsm.Bus.X64.Table.Small

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Bus.X64 (messageSmallAVtableLabel messageSmallBVtableLabel messageSmallCVtableLabel)
open ProverX64V3Clmul.Whir.Slots

@[expose] public section

/-- The ranges of the frame as a phase's. -/
def frL (L : List (Nat × Nat)) : List (Nat × Nat × Nat) := L.map fun q ↦ (0, q.1, q.2)

def fnL : Label := "_RINvNtCskADBYZwJmSU_4core5array11try_from_fnINtNtNtB4_3ops9try_trait17NeverShortCircuitNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192EKj8_NCINvMBJ_BG_10wrap_mut_1jNCNCNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul14table_sumcheck13message_small00E0EB30_"
def errL : Label := "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error"

/-- The counter `r` is not at its last turn. -/
def moreB (r : Reg64) : SBool := .not (.cmp .eq .W64 (.bin .sub .W64 (.reg r) (.lit 1)) (.lit 0))
/-- EAX is not zero. -/
def failB : SBool := .not (.cmp .eq .W32 (.bin .and .W32 (.reg .rax) (.reg .rax)) (.lit 0))
def decS (r : Reg64) : Sym := .bin .sub .W64 (.reg r) (.lit 1)
def incS (r : Reg64) : Sym := .bin .add .W64 (.lit 192) (.reg r)
def shl6 : Sym := .bin .shl .W64 (.reg .rcx) (.lit 6)
/-- `192 w`. -/
def sizeS : Sym := .bin .add .W64 shl6 (.bin .mul .W64 shl6 (.lit 2))

def L0 : List (Nat × Nat) := [(0, 8), (88, 96), (152, 160), (184, 192), (936, 944), (768, 776), (1392, 1440)]
def mem0 : List (Nat × Sym) := [(88, sizeS), (152, .reg .rdi), (184, .reg .r9), (936, .reg .r8), (768, .reg .rsi), (1392, .reg .rbx), (1400, .reg .r12), (1408, .reg .r13), (1416, .reg .r14),
  (1424, .reg .r15), (1432, .reg .rbp)]
def fnRg (s : Sym) : List (Reg64 × Sym) := [(.rsp, .ptr 0 0), (.rdi, .ptr 0 248), (.rsi, s)]
def rowS : Sym := .bin .add .W64 (.reg .r14) (.load 0 8 8)
def cpCh : List Reg64 := [.rax, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15]
def outRg : List (Reg64 × Sym) := [(.rsp, .ptr 0 1448), (.rbx, .load 0 1392 8), (.r12, .load 0 1400 8), (.r13, .load 0 1408 8), (.r14, .load 0 1416 8), (.r15, .load 0 1424 8), (.rbp, .load 0 1432 8)]

/-- `(w - 1) / 2` rounded up, as the code has it. -/
def grpS : Sym :=
  let p : Sym := .ite (.not (.cmp .ult .W64 (.reg .r14) (.lit 1))) (.bin .sub .W64 (.reg .r14) (.lit 1)) (.lit 0)
  .bin .add .W64 (.bin .shr .W64 p (.lit 1)) (.bin .and .W32 p (.lit 1))
def noGrpB : SBool := .cmp .eq .W64 grpS (.lit 0)
def oneS : Sym := .ite (.not (.cmp .eq .W8 (.load 1 8 1) (.lit 0))) (.reg .rbp) (.reg .r13)
def L267 : List (Nat × Nat × Nat) := frL [(8, 40), (88, 248), (440, 760), (776, 1384)]

/-- The places of the two sums, zero, and the vector registers' high lanes. -/
def zeroT : Tab := (sumTabZ locA ++ sumTabZ locB) ++ grpV.flatMap fun r ↦ (List.range 8).map fun j ↦ (.vr r j, [])
  where sumTabZ (loc : Nat → Nat → Bool → Loc) : Tab := (List.range 8).flatMap fun l ↦ (List.range 3).flatMap fun c ↦ [false, true].map fun h ↦ (loc l c h, [])

end

public section

theorem c0 : goS (gotP "malloc" 1440 (frL L0)) [117] 0 (.call "malloc" 22) 22 [.rax, .rbx, .rdi, .rsp, .r12, .r13] [(.rsp, .ptr 0 0), (.rdi, sizeS), (.r12, .reg .rcx), (.r13, .reg .rdx)] mem0
    [(isZ (.reg .rcx), true)] [] [] = true := by decide +kernel
theorem c22 : goS (gotP "free" 8 (frL [(8, 16), (120, 128)])) [30, 1051] 22 (.at 30) 0 [.rbx, .rcx] [(.rsp, .ptr 0 8), (.rbx, .lit 184), (.rcx, .reg .r12)] [(8, .reg .rax), (120, .reg .r12)]
    [(isZ (.reg .rax), true)] [] [] = true := by decide +kernel
theorem c22' : goS (gotP "free" 8 (frL [])) [30, 1051] 22 (.at 1051) 0 [] [(.rsp, .ptr 0 8)] [] [(isZ (.reg .rax), false)] [] [] = true := by decide +kernel
theorem c1051 : goS (gotP "free" 8 (frL [(0, 8)])) [] 1051 (.call errL 1054) 1054 [.rsp, .rdi, .rsi] [(.rsp, .ptr 0 0), (.rdi, .lit 8)] [] [] [] [] = true := by decide +kernel
theorem c1055 : goS (gotP "free" 8 (frL [(0, 8)])) [] 1055 (.call errL 1058) 1058 [.rsp, .rdi, .rsi] [(.rsp, .ptr 0 0), (.rdi, .lit 64)] [] [] [] [] = true := by decide +kernel
theorem c1060 : goS (gotP "free" 8 (frL [(0, 8)])) [] 1060 (.call errL 1063) 1063 [.rsp, .rdi, .rsi] [(.rsp, .ptr 0 0), (.rdi, .lit 64)] [] [] [] [] = true := by decide +kernel
theorem c30 : goS cpP [105] 30 (.at 105) 0 cpCh [(.rsp, .ptr 0 8)] [] [] (vecTab 1 0 (·)) (esTab 2 0) = true := by decide +kernel
theorem c105 : goS (gotP "posix_memalign" 8 (frL [])) [30] 105 (.at 30) 113 [.rbx, .rcx] [(.rsp, .ptr 0 8), (.rbx, incS .rbx), (.rcx, decS .rcx)] [] [(moreB .rcx, false)] [] [] = true := by decide +kernel
theorem c105' : goS (gotP "posix_memalign" 8 (frL [(0, 8), (248, 256)])) [30] 105 (.call "posix_memalign" 113) 113 [.rbx, .rcx, .rdx, .rsi, .rdi, .rsp]
    [(.rsp, .ptr 0 0), (.rdx, .load 0 88 8), (.rsi, .lit 64), (.rdi, .ptr 0 248)] [] [(moreB .rcx, true)] [] [] = true := by decide +kernel
theorem c113 : goS (gotP "free" 8 (frL [])) [126] 113 (.at 126) 0 [.r13] [(.rsp, .ptr 0 8), (.r13, .load 0 248 8)] [] [(failB, true)] [] [] = true := by decide +kernel
theorem c113' : goS (gotP "free" 8 (frL [])) [126] 113 (.at 126) 0 [.r13] [(.rsp, .ptr 0 8), (.r13, .lit 0)] [] [(failB, false)] [] [] = true := by decide +kernel
theorem c126 : goS (gotP "free" 8 (frL [])) [135, 1055] 126 (.at 135) 0 [.rbx, .rbp, .r12, .r14, .r15]
    [(.rsp, .ptr 0 8), (.rbx, .load 0 152 8), (.rbp, .load 0 120 8), (.r12, .ptr 0 1448), (.r14, .lit 0), (.r15, .ptr 0 64)] [] [(isZ (.reg .r13), true)] [] [] = true := by decide +kernel
theorem c126' : goS (gotP "free" 8 (frL [])) [135, 1055] 126 (.at 1055) 0 [.rbx] [(.rsp, .ptr 0 8)] [] [(isZ (.reg .r13), false)] [] [] = true := by decide +kernel
theorem c135 : goS (gotP "free" 8 (frL [(0, 8), (48, 56), (64, 88)])) [] 135 (.call fnL 147) 147 [.rax, .rsi, .rdi, .rsp] (fnRg (.reg .r15))
    [(48, rowS), (64, .reg .r12), (72, .ptr 0 48), (80, .label messageSmallAVtableLabel)] [] [] [] = true := by decide +kernel
theorem c147 : goS (vsP .r13) [179] 147 (.at 179) 0 [] [(.rsp, .ptr 0 8)] [] [] (esTab 0 248) (vecTab 1 0 (·)) = true := by decide +kernel
theorem c179 : goS (gotP "posix_memalign" 8 (frL [])) [135] 179 (.at 135) 188 [.rbp, .r14] [(.rsp, .ptr 0 8), (.r14, incS .r14), (.rbp, decS .rbp)] [] [(moreB .rbp, false)] [] [] = true := by decide +kernel
theorem c179' : goS (gotP "posix_memalign" 8 (frL [(0, 8), (248, 256)])) [135] 179 (.call "posix_memalign" 188) 188 [.rbp, .r14, .rdx, .rsi, .rdi, .rsp]
    [(.rsp, .ptr 0 0), (.rdx, .load 0 88 8), (.rsi, .lit 64), (.rdi, .ptr 0 248)] [] [(moreB .rbp, true)] [] [] = true := by decide +kernel
theorem c188 : goS (gotP "free" 8 (frL [])) [195] 188 (.at 195) 0 [.rbp] [(.rsp, .ptr 0 8), (.rbp, .load 0 248 8)] [] [(failB, true)] [] [] = true := by decide +kernel
theorem c188' : goS (gotP "free" 8 (frL [])) [195] 188 (.at 195) 0 [.rbp] [(.rsp, .ptr 0 8), (.rbp, .lit 0)] [] [(failB, false)] [] [] = true := by decide +kernel
theorem c195 : goS (gotP "free" 8 (frL [])) [201, 1060] 195 (.at 201) 0 [.r14, .r15] [(.rsp, .ptr 0 8), (.r14, .lit 0), (.r15, .load 0 120 8)] [] [(isZ (.reg .rbp), true)] [] [] = true := by decide +kernel
theorem c195' : goS (gotP "free" 8 (frL [])) [201, 1060] 195 (.at 1060) 0 [] [(.rsp, .ptr 0 8)] [] [(isZ (.reg .rbp), false)] [] [] = true := by decide +kernel
theorem c201 : goS (gotP "free" 8 (frL [(0, 8), (48, 88)])) [] 201 (.call fnL 214) 214 [.rax, .rsi, .rdi, .rsp] (fnRg (.ptr 0 64))
    [(48, rowS), (56, .reg .r12), (64, .reg .r12), (72, .ptr 0 48), (80, .label messageSmallBVtableLabel)] [] [] [] = true := by decide +kernel
theorem c214 : goS (vsP .rbp) [246] 214 (.at 246) 0 [] [(.rsp, .ptr 0 8)] [] [] (esTab 0 248) (vecTab 1 0 (·)) = true := by decide +kernel
theorem c246 : goS (gotP "free" 8 (frL [])) [201, 249] 246 (.at 201) 0 [.r15, .r14] [(.rsp, .ptr 0 8), (.r14, incS .r14), (.r15, decS .r15)] [] [(moreB .r15, false)] [] [] = true := by decide +kernel
theorem c246' : goS (gotP "free" 8 (frL [])) [201, 249] 246 (.at 249) 0 [.r15, .r14] [(.rsp, .ptr 0 8)] [] [(moreB .r15, true)] [] [] = true := by decide +kernel
theorem c249 : goS (gotP "free" 8 (frL [(0, 8), (48, 88)])) [] 249 (.call fnL 267) 267 [.rax, .rsi, .rdi, .rsp, .r8, .r9, .r12, .r14, .r15]
    (fnRg (.ptr 0 64) ++ [(.r12, .load 0 120 8), (.r14, .load 0 120 8), (.r15, .load 0 8 8)])
    [(48, .load 0 936 8), (56, .load 0 184 8), (64, .ptr 0 1448), (72, .ptr 0 48), (80, .label messageSmallCVtableLabel)] [] [] [] = true := by decide +kernel
theorem c267 : goS (argP L267) [337, 578, 1065] 267 (.at 337) 0 [.rax, .rcx, .rdx, .rsi, .rdi] [(.rsp, .ptr 0 8), (.rdi, .lit 1), (.rsi, .lit 272), (.rdx, .un .neg .W64 grpS), (.rcx, oneS)] []
    [(noGrpB, true)] (esTab 0 248) (eqTab 0 ++ zeroT) = true := by decide +kernel
theorem c267' : goS (argP L267) [337, 578, 1065] 267 (.at 578) 0 [.rax, .rcx, .rdx, .rsi, .rdi] [(.rsp, .ptr 0 8), (.rcx, oneS)] []
    [(noGrpB, false), (isZ (.reg .r14), true)] (esTab 0 248) (eqTab 0 ++ zeroT) = true := by decide +kernel
theorem c1017 : goS (gotP "free" 8 (frL [(0, 8)])) [] 1017 (.call "free" 1021) 1021 [.rbx, .rdi, .rsp] [(.rsp, .ptr 0 0), (.rbx, .label "free"), (.rdi, .reg .rbp)] [] [] [] [] = true := by decide +kernel
theorem c1021 : goS (gotP "free" 8 (frL [(0, 8)])) [] 1021 (.callAt (.reg .rbx) 1023) 1023 [.rdi, .rsp] [(.rsp, .ptr 0 0), (.rdi, .reg .r13)] [] [] [] [] = true := by decide +kernel
theorem c1023 : goS (gotP "free" 8 (frL [(0, 8)])) [] 1023 (.call "free" 1027) 1027 [.rbx, .rdi, .rsp, .rbp, .r12, .r13, .r14, .r15] [(.rsp, .ptr 0 0), (.rdi, .reg .r15)] [] [(isZ (.reg .r12), true)] [] [] = true := by
  decide +kernel
theorem c1027 : goS (gotP "free" 8 (frL [])) [] 1027 (.ret (.load 0 1440 8)) 0 [.rsp, .rbx, .rbp, .r12, .r13, .r14, .r15] outRg [] [] [] [] = true := by decide +kernel

end

end ProverAsm.Bus.X64.Table.Small
