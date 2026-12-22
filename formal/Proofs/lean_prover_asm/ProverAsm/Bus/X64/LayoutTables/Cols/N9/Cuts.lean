module

public import ProverAsm.Bus.X64.LayoutTables.Cols.Cut
public meta import ProverAsm.Bus.X64.LayoutTables.Cols.Cut
public import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutColsClosure04
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutColsClosure04

/-!
# `cols::<9>`' cuts

`[&str; 9]::try_map` with `cols`' closure (`ProverX64V3Clmul.Verifier.LayoutColsClosure04.code`): the names' words into registers
and stack slots, then the 9 searches (`Cols.Cut`), the instance `I`. The frame is the pushes, 104
bytes of locals and the return address: `F = 152`, RSP its base. Each search's cuts' registers are listed by search
(`hR`, `bR`, `tR`, `zR`): the column (ghost 50), the columns found (`40 + s'`), the names not yet searched
(`20 + 2 s'`, `21 + 2 s'`) and the loop's values; the stack slots are `locW`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Cols.N9

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutColsClosure04

set_option Elab.async false

@[expose] public section

/-- The pushed callee-saved registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 152, 8, .var 16⟩, ⟨0, 144, 8, .var 7⟩, ⟨0, 136, 8, .var 15⟩, ⟨0, 128, 8, .var 14⟩, ⟨0, 120, 8, .var 13⟩, ⟨0, 112, 8, .var 12⟩, ⟨0, 104, 8, .var 1⟩]

/-- The stack slots: the result at 24; names 1 to 6's lengths at 88, 80, 72, 64, 56 and 48, name 7 at 32 and 40, name 8 at 96 and 16. -/
def locW : List Write := [⟨0, 24, 8, .ptr 1 0⟩, ⟨0, 88, 8, .var 23⟩, ⟨0, 80, 8, .var 25⟩, ⟨0, 72, 8, .var 27⟩, ⟨0, 64, 8, .var 29⟩, ⟨0, 56, 8, .var 31⟩, ⟨0, 48, 8, .var 33⟩, ⟨0, 32, 8, .var 34⟩, ⟨0, 40, 8, .var 35⟩, ⟨0, 96, 8, .var 36⟩, ⟨0, 16, 8, .var 37⟩]

/-- Each search's head's registers. -/
def hR : Nat → List (Reg64 × Sym)
  | 0 => [(.r11, .var 20), (.rax, .var 21), (.r15, .var 22), (.rbp, .var 24), (.r10, .var 26), (.r8, .var 28), (.r12, .var 30), (.rbx, .var 32), (.r13, .var 2)]
  | 1 => [(.r15, .var 22), (.rbp, .var 24), (.r10, .var 26), (.r8, .var 28), (.r12, .var 30), (.rbx, .var 32), (.r11, .var 23), (.r13, .var 2)]
  | 2 => [(.r15, .var 50), (.rbp, .var 24), (.r10, .var 26), (.r8, .var 28), (.r12, .var 30), (.rbx, .var 32), (.r9, .var 25), (.r13, .var 2)]
  | 3 => [(.rbp, .var 50), (.r15, .var 42), (.r10, .var 26), (.r8, .var 28), (.r12, .var 30), (.rbx, .var 32), (.r9, .var 27), (.r13, .var 2)]
  | 4 => [(.r10, .var 50), (.r15, .var 42), (.rbp, .var 43), (.r8, .var 28), (.r12, .var 30), (.rbx, .var 32), (.r9, .var 29), (.r13, .var 2)]
  | 5 => [(.rdi, .var 50), (.r15, .var 42), (.rbp, .var 43), (.r10, .var 44), (.r12, .var 30), (.rbx, .var 32), (.r9, .var 31), (.r13, .var 2)]
  | 6 => [(.r8, .var 50), (.r15, .var 42), (.rbp, .var 43), (.r10, .var 44), (.rdi, .var 45), (.rbx, .var 32), (.r9, .var 33), (.r13, .var 2)]
  | 7 => [(.rbx, .var 50), (.r15, .var 42), (.rbp, .var 43), (.r10, .var 44), (.rdi, .var 45), (.r8, .var 46), (.r9, .var 34), (.r11, .var 35), (.r13, .var 2)]
  | _ => [(.r9, .var 50), (.r15, .var 42), (.rbp, .var 43), (.r10, .var 44), (.rdi, .var 45), (.r8, .var 46), (.rbx, .var 47), (.r11, .var 36), (.r13, .var 2)]

/-- Each search's byte loop's registers. -/
def bR : Nat → List (Reg64 × Sym)
  | 0 => [(.r11, .var 20), (.rax, .var 21), (.r15, .var 22), (.rbp, .var 24), (.r10, .var 26), (.r8, .var 28), (.r12, .var 30), (.rbx, .var 32), (.r9, .var 2), (.rcx, .var 52), (.r13, .var 53), (.r14, .var 54), (.rsi, .var 55)]
  | 1 => [(.r15, .var 22), (.rbp, .var 24), (.r10, .var 26), (.r8, .var 28), (.r12, .var 30), (.rbx, .var 32), (.r11, .var 23), (.r9, .var 50), (.r13, .var 2), (.rcx, .var 52), (.r14, .var 53), (.rax, .var 54), (.rsi, .var 55)]
  | 2 => [(.r15, .var 50), (.rbp, .var 24), (.r10, .var 26), (.r8, .var 28), (.r12, .var 30), (.rbx, .var 32), (.r9, .var 25), (.r13, .var 2), (.rcx, .var 52), (.rdi, .var 53), (.rax, .var 54), (.rsi, .var 55)]
  | 3 => [(.rbp, .var 50), (.r15, .var 42), (.r10, .var 26), (.r8, .var 28), (.r12, .var 30), (.rbx, .var 32), (.r9, .var 27), (.r13, .var 2), (.rcx, .var 52), (.rdi, .var 53), (.rax, .var 54), (.rsi, .var 55)]
  | 4 => [(.r10, .var 50), (.r15, .var 42), (.rbp, .var 43), (.r8, .var 28), (.r12, .var 30), (.rbx, .var 32), (.r9, .var 29), (.r13, .var 2), (.rcx, .var 52), (.rdi, .var 53), (.rax, .var 54), (.rsi, .var 55)]
  | 5 => [(.rdi, .var 50), (.r15, .var 42), (.rbp, .var 43), (.r10, .var 44), (.r12, .var 30), (.rbx, .var 32), (.r9, .var 31), (.r13, .var 2), (.rcx, .var 52), (.r8, .var 53), (.rax, .var 54), (.rsi, .var 55)]
  | 6 => [(.r8, .var 50), (.r15, .var 42), (.rbp, .var 43), (.r10, .var 44), (.rdi, .var 45), (.rbx, .var 32), (.r9, .var 33), (.r13, .var 2), (.rcx, .var 52), (.r14, .var 53), (.rax, .var 54), (.rsi, .var 55)]
  | 7 => [(.rbx, .var 50), (.r15, .var 42), (.rbp, .var 43), (.r10, .var 44), (.rdi, .var 45), (.r8, .var 46), (.r9, .var 34), (.r11, .var 35), (.r13, .var 2), (.rcx, .var 52), (.r14, .var 53), (.rax, .var 54), (.rsi, .var 55)]
  | _ => [(.r9, .var 50), (.r15, .var 42), (.rbp, .var 43), (.r10, .var 44), (.rdi, .var 45), (.r8, .var 46), (.rbx, .var 47), (.r11, .var 36), (.r13, .var 2), (.rcx, .var 52), (.r14, .var 53), (.rax, .var 54), (.rsi, .var 55)]

/-- Each search's test's registers. -/
def tR : Nat → List (Reg64 × Sym)
  | 0 => [(.r11, .var 20), (.rax, .var 21), (.r15, .var 22), (.rbp, .var 24), (.r10, .var 26), (.r8, .var 28), (.r12, .var 30), (.rbx, .var 32), (.r9, .var 2), (.r13, .var 53), (.rsi, .var 58)]
  | 1 => [(.r15, .var 22), (.rbp, .var 24), (.r10, .var 26), (.r8, .var 28), (.r12, .var 30), (.rbx, .var 32), (.r11, .var 23), (.r9, .var 50), (.r13, .var 2), (.r14, .var 53), (.rsi, .var 58)]
  | 2 => [(.r15, .var 50), (.rbp, .var 24), (.r10, .var 26), (.r8, .var 28), (.r12, .var 30), (.rbx, .var 32), (.r9, .var 25), (.r13, .var 2), (.rdi, .var 53), (.rsi, .var 58)]
  | 3 => [(.rbp, .var 50), (.r15, .var 42), (.r10, .var 26), (.r8, .var 28), (.r12, .var 30), (.rbx, .var 32), (.r9, .var 27), (.r13, .var 2), (.rdi, .var 53), (.rsi, .var 58)]
  | 4 => [(.r10, .var 50), (.r15, .var 42), (.rbp, .var 43), (.r8, .var 28), (.r12, .var 30), (.rbx, .var 32), (.r9, .var 29), (.r13, .var 2), (.rdi, .var 53), (.rsi, .var 58)]
  | 5 => [(.rdi, .var 50), (.r15, .var 42), (.rbp, .var 43), (.r10, .var 44), (.r12, .var 30), (.rbx, .var 32), (.r9, .var 31), (.r13, .var 2), (.r8, .var 53), (.rsi, .var 58)]
  | 6 => [(.r8, .var 50), (.r15, .var 42), (.rbp, .var 43), (.r10, .var 44), (.rdi, .var 45), (.rbx, .var 32), (.r9, .var 33), (.r13, .var 2), (.r14, .var 53), (.rsi, .var 58)]
  | 7 => [(.rbx, .var 50), (.r15, .var 42), (.rbp, .var 43), (.r10, .var 44), (.rdi, .var 45), (.r8, .var 46), (.r9, .var 34), (.r11, .var 35), (.r13, .var 2), (.r14, .var 53), (.rsi, .var 58)]
  | _ => [(.r9, .var 50), (.r15, .var 42), (.rbp, .var 43), (.r10, .var 44), (.rdi, .var 45), (.r8, .var 46), (.rbx, .var 47), (.r11, .var 36), (.r13, .var 2), (.r14, .var 53), (.rsi, .var 58)]

/-- Each search's zero-length test's registers. -/
def zR : Nat → List (Reg64 × Sym)
  | 0 => [(.r11, .var 20), (.rax, .var 21), (.r15, .var 22), (.rbp, .var 24), (.r10, .var 26), (.r8, .var 28), (.r12, .var 30), (.rbx, .var 32), (.r9, .var 2), (.r13, .var 53), (.rsi, .var 58)]
  | 1 => [(.r15, .var 22), (.rbp, .var 24), (.r10, .var 26), (.r8, .var 28), (.r12, .var 30), (.rbx, .var 32), (.r11, .var 23), (.r9, .var 50), (.r13, .var 2), (.r14, .var 53), (.rsi, .var 58)]
  | 2 => [(.r15, .var 50), (.rbp, .var 24), (.r10, .var 26), (.r8, .var 28), (.r12, .var 30), (.rbx, .var 32), (.r9, .var 25), (.r13, .var 2), (.rdi, .var 53), (.rsi, .var 58)]
  | 3 => [(.rbp, .var 50), (.r15, .var 42), (.r10, .var 26), (.r8, .var 28), (.r12, .var 30), (.rbx, .var 32), (.r9, .var 27), (.r13, .var 2), (.rdi, .var 53), (.rsi, .var 58)]
  | 4 => [(.r10, .var 50), (.r15, .var 42), (.rbp, .var 43), (.r8, .var 28), (.r12, .var 30), (.rbx, .var 32), (.r9, .var 29), (.r13, .var 2), (.rdi, .var 53), (.rsi, .var 58)]
  | 5 => [(.rdi, .var 50), (.r15, .var 42), (.rbp, .var 43), (.r10, .var 44), (.r12, .var 30), (.rbx, .var 32), (.r9, .var 31), (.r13, .var 2), (.r8, .var 53), (.rsi, .var 58)]
  | 6 => [(.r8, .var 50), (.r15, .var 42), (.rbp, .var 43), (.r10, .var 44), (.rdi, .var 45), (.rbx, .var 32), (.r9, .var 33), (.r13, .var 2), (.r14, .var 53), (.rsi, .var 58)]
  | 7 => [(.rbx, .var 50), (.r15, .var 42), (.rbp, .var 43), (.r10, .var 44), (.rdi, .var 45), (.r8, .var 46), (.r9, .var 34), (.r11, .var 35), (.r13, .var 2), (.r14, .var 53), (.rsi, .var 58)]
  | _ => [(.r9, .var 50), (.r15, .var 42), (.rbp, .var 43), (.r10, .var 44), (.rdi, .var 45), (.r8, .var 46), (.rbx, .var 47), (.r11, .var 36), (.r13, .var 2), (.r14, .var 53), (.rsi, .var 58)]

/-- Each search's stack slots besides `locW`: the columns found and the column on the stack. -/
def xW : Nat → List Write
  | 0 => [⟨0, 0, 8, .var 50⟩]
  | 1 => [⟨0, 0, 8, .var 40⟩, ⟨0, 8, 8, .var 50⟩]
  | 2 => [⟨0, 0, 8, .var 40⟩, ⟨0, 8, 8, .var 41⟩]
  | 3 => [⟨0, 0, 8, .var 40⟩, ⟨0, 8, 8, .var 41⟩]
  | 4 => [⟨0, 0, 8, .var 40⟩, ⟨0, 8, 8, .var 41⟩]
  | 5 => [⟨0, 0, 8, .var 40⟩, ⟨0, 8, 8, .var 41⟩]
  | 6 => [⟨0, 0, 8, .var 40⟩, ⟨0, 8, 8, .var 41⟩]
  | 7 => [⟨0, 0, 8, .var 40⟩, ⟨0, 8, 8, .var 41⟩]
  | _ => [⟨0, 0, 8, .var 40⟩, ⟨0, 8, 8, .var 41⟩]

/-- Each search's directives. -/
def dirs : Nat → Nat × Nat × Nat × Nat
  | 0 => (40, 53, 65, 65)
  | 1 => (82, 95, 107, 107)
  | 2 => (121, 133, 145, 145)
  | 3 => (158, 170, 182, 182)
  | 4 => (195, 207, 219, 219)
  | 5 => (232, 244, 256, 256)
  | 6 => (269, 281, 293, 293)
  | 7 => (307, 319, 331, 331)
  | _ => (344, 356, 368, 368)

/-- The instance. -/
def I : Inst where
  F := 152
  n := 9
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
def cuts : List Nat := [40, 53, 65, 82, 95, 107, 121, 133, 145, 158, 170, 182, 195, 207, 219, 232, 244, 256, 269, 281, 293, 307, 319, 331, 344, 356, 368]

end

end ProverAsm.Bus.X64.LayoutTables.Cols.N9
