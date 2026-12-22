module

public import ProverAsm.Bus.X64.LayoutTables.Cols.Cut
public meta import ProverAsm.Bus.X64.LayoutTables.Cols.Cut
public import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutColsClosure03
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutColsClosure03

/-!
# `cols::<5>`' cuts

`[&str; 5]::try_map` with `cols`' closure (`ProverX64V3Clmul.Verifier.LayoutColsClosure03.code`): the names' words into registers
and stack slots, then the 5 searches (`Cols.Cut`), the instance `I`. The frame is the pushes, 40
bytes of locals and the return address: `F = 88`, RSP its base. Each search's cuts' registers are listed by search
(`hR`, `bR`, `tR`, `zR`): the column (ghost 50), the columns found (`40 + s'`), the names not yet searched
(`20 + 2 s'`, `21 + 2 s'`) and the loop's values; the stack slots are `locW`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Cols.N5

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutColsClosure03

set_option Elab.async false

@[expose] public section

/-- The pushed callee-saved registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 88, 8, .var 16⟩, ⟨0, 80, 8, .var 7⟩, ⟨0, 72, 8, .var 15⟩, ⟨0, 64, 8, .var 14⟩, ⟨0, 56, 8, .var 13⟩, ⟨0, 48, 8, .var 12⟩, ⟨0, 40, 8, .var 1⟩]

/-- The stack slots: the result at 8, names 1, 3 and 4's lengths at 32, 24 and 16. -/
def locW : List Write := [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 32, 8, .var 23⟩, ⟨0, 24, 8, .var 27⟩, ⟨0, 16, 8, .var 29⟩]

/-- Each search's head's registers. -/
def hR : Nat → List (Reg64 × Sym)
  | 0 => [(.rsi, .var 50), (.rcx, .var 2), (.r11, .var 20), (.rdi, .var 21), (.r15, .var 22), (.rbx, .var 24), (.r14, .var 25), (.r9, .var 26), (.rax, .var 28)]
  | 1 => [(.rsi, .var 40), (.r11, .var 50), (.r12, .var 2), (.r15, .var 22), (.rbx, .var 24), (.r14, .var 25), (.r9, .var 26), (.rax, .var 28)]
  | 2 => [(.rsi, .var 40), (.r11, .var 41), (.r15, .var 50), (.rcx, .var 2), (.rbx, .var 24), (.r14, .var 25), (.r9, .var 26), (.rax, .var 28)]
  | 3 => [(.rsi, .var 40), (.r11, .var 41), (.r15, .var 42), (.rbx, .var 50), (.rcx, .var 2), (.r12, .var 27), (.r9, .var 26), (.rax, .var 28)]
  | _ => [(.rsi, .var 40), (.r11, .var 41), (.r15, .var 42), (.rbx, .var 43), (.r9, .var 50), (.rcx, .var 2), (.r12, .var 29), (.rax, .var 28)]

/-- Each search's byte loop's registers. -/
def bR : Nat → List (Reg64 × Sym)
  | 0 => [(.rsi, .var 50), (.r12, .var 2), (.r10, .var 52), (.rbp, .var 53), (.r13, .var 54), (.r8, .var 55), (.rcx, .var 25), (.r11, .var 20), (.rdi, .var 21), (.r15, .var 22), (.rbx, .var 24), (.r9, .var 26), (.rax, .var 28)]
  | 1 => [(.rsi, .var 40), (.r11, .var 50), (.r12, .var 2), (.r10, .var 52), (.r13, .var 53), (.rdi, .var 54), (.r8, .var 55), (.rcx, .var 23), (.r15, .var 22), (.rbx, .var 24), (.r14, .var 25), (.r9, .var 26), (.rax, .var 28)]
  | 2 => [(.rsi, .var 40), (.r11, .var 41), (.r15, .var 50), (.rcx, .var 2), (.r10, .var 52), (.r12, .var 53), (.rdi, .var 54), (.r8, .var 55), (.rbx, .var 24), (.r14, .var 25), (.r9, .var 26), (.rax, .var 28)]
  | 3 => [(.rsi, .var 40), (.r11, .var 41), (.r15, .var 42), (.rbx, .var 50), (.rcx, .var 2), (.r10, .var 52), (.r14, .var 53), (.rdi, .var 54), (.r8, .var 55), (.r12, .var 27), (.r9, .var 26), (.rax, .var 28)]
  | _ => [(.rsi, .var 40), (.r11, .var 41), (.r15, .var 42), (.rbx, .var 43), (.r9, .var 50), (.rcx, .var 2), (.r14, .var 52), (.r10, .var 53), (.rdi, .var 54), (.r8, .var 55), (.r12, .var 29), (.rax, .var 28)]

/-- Each search's test's registers. -/
def tR : Nat → List (Reg64 × Sym)
  | 0 => [(.rsi, .var 50), (.r12, .var 2), (.rbp, .var 53), (.r8, .var 58), (.rcx, .var 25), (.r11, .var 20), (.rdi, .var 21), (.r15, .var 22), (.rbx, .var 24), (.r9, .var 26), (.rax, .var 28)]
  | 1 => [(.rsi, .var 40), (.r11, .var 50), (.r12, .var 2), (.r13, .var 53), (.r8, .var 58), (.rcx, .var 23), (.r15, .var 22), (.rbx, .var 24), (.r14, .var 25), (.r9, .var 26), (.rax, .var 28)]
  | 2 => [(.rsi, .var 40), (.r11, .var 41), (.r15, .var 50), (.rcx, .var 2), (.r12, .var 53), (.r8, .var 58), (.rbx, .var 24), (.r14, .var 25), (.r9, .var 26), (.rax, .var 28)]
  | 3 => [(.rsi, .var 40), (.r11, .var 41), (.r15, .var 42), (.rbx, .var 50), (.rcx, .var 2), (.r14, .var 53), (.r8, .var 58), (.r12, .var 27), (.r9, .var 26), (.rax, .var 28)]
  | _ => [(.rsi, .var 40), (.r11, .var 41), (.r15, .var 42), (.rbx, .var 43), (.r9, .var 50), (.rcx, .var 2), (.r10, .var 53), (.r8, .var 58), (.r12, .var 29), (.rax, .var 28)]

/-- Each search's zero-length test's registers. -/
def zR : Nat → List (Reg64 × Sym)
  | 0 => [(.rsi, .var 50), (.r12, .var 2), (.rbp, .var 53), (.r8, .var 58), (.r14, .var 25), (.r11, .var 20), (.rdi, .var 21), (.r15, .var 22), (.rbx, .var 24), (.r9, .var 26), (.rax, .var 28)]
  | 1 => [(.rsi, .var 40), (.r11, .var 50), (.r12, .var 2), (.r13, .var 53), (.r8, .var 58), (.rcx, .var 23), (.r15, .var 22), (.rbx, .var 24), (.r14, .var 25), (.r9, .var 26), (.rax, .var 28)]
  | 2 => [(.rsi, .var 40), (.r11, .var 41), (.r15, .var 50), (.rcx, .var 2), (.r12, .var 53), (.r8, .var 58), (.rbx, .var 24), (.r14, .var 25), (.r9, .var 26), (.rax, .var 28)]
  | 3 => [(.rsi, .var 40), (.r11, .var 41), (.r15, .var 42), (.rbx, .var 50), (.rcx, .var 2), (.r14, .var 53), (.r8, .var 58), (.r12, .var 27), (.r9, .var 26), (.rax, .var 28)]
  | _ => [(.rsi, .var 40), (.r11, .var 41), (.r15, .var 42), (.rbx, .var 43), (.r9, .var 50), (.rcx, .var 2), (.r10, .var 53), (.r8, .var 58), (.r12, .var 29), (.rax, .var 28)]

/-- Each search's stack slots besides `locW`: the columns found and the column on the stack. -/
def xW : Nat → List Write
  | 0 => []
  | 1 => []
  | 2 => []
  | 3 => []
  | _ => []

/-- Each search's directives. -/
def dirs : Nat → Nat × Nat × Nat × Nat
  | 0 => (36, 50, 58, 27)
  | 1 => (67, 80, 92, 92)
  | 2 => (106, 118, 130, 130)
  | 3 => (143, 155, 167, 167)
  | _ => (179, 191, 203, 203)

/-- The instance. -/
def I : Inst where
  F := 88
  n := 5
  hI s := (dirs s).1
  bI s := (dirs s).2.1
  tI s := (dirs s).2.2.1
  zI s := (dirs s).2.2.2
  hR s := (.rsp, .ptr 0 0) :: (.rdx, .var 3) :: hR s
  bR s := (.rsp, .ptr 0 0) :: (.rdx, .var 3) :: bR s
  tR s := (.rsp, .ptr 0 0) :: (.rdx, .var 3) :: tR s
  zR s := (.rsp, .ptr 0 0) :: (.rdx, .var 3) :: zR s
  hW s := pushW ++ locW ++ xW s
  bW s := pushW ++ locW ++ xW s
  tW s := pushW ++ locW ++ xW s
  zW s := pushW ++ locW ++ xW s

/-- The cuts' directives. -/
def cuts : List Nat := [27, 36, 50, 58, 67, 80, 92, 106, 118, 130, 143, 155, 167, 179, 191, 203]

end

end ProverAsm.Bus.X64.LayoutTables.Cols.N5
