module

public import ProverAsm.Bus.X64.LayoutTables.Cols.Cut
public meta import ProverAsm.Bus.X64.LayoutTables.Cols.Cut
public import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutColsClosure02
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutColsClosure02

/-!
# `cols::<4>`' cuts

`[&str; 4]::try_map` with `cols`' closure (`ProverX64V3Clmul.Verifier.LayoutColsClosure02.code`): the names' words into registers
and stack slots, then the 4 searches (`Cols.Cut`), the instance `I`. The frame is the pushes, 24
bytes of locals and the return address: `F = 72`, RSP its base. Each search's cuts' registers are listed by search
(`hR`, `bR`, `tR`, `zR`): the column (ghost 50), the columns found (`40 + s'`), the names not yet searched
(`20 + 2 s'`, `21 + 2 s'`) and the loop's values; the stack slots are `locW`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Cols.N4

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutColsClosure02

set_option Elab.async false

@[expose] public section

/-- The pushed callee-saved registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 72, 8, .var 16⟩, ⟨0, 64, 8, .var 7⟩, ⟨0, 56, 8, .var 15⟩, ⟨0, 48, 8, .var 14⟩, ⟨0, 40, 8, .var 13⟩, ⟨0, 32, 8, .var 12⟩, ⟨0, 24, 8, .var 1⟩]

/-- The stack slots: the columns' count at 8, the result at 16. -/
def locW : List Write := [⟨0, 8, 8, .var 2⟩, ⟨0, 16, 8, .ptr 1 0⟩]

/-- Each search's head's registers. -/
def hR : Nat → List (Reg64 × Sym)
  | 0 => [(.rsi, .var 50), (.r11, .var 20), (.r15, .var 21), (.rbx, .var 22), (.r14, .var 23), (.r9, .var 24), (.rcx, .var 25), (.rax, .var 26), (.rbp, .var 27)]
  | 1 => [(.rsi, .var 40), (.r11, .var 50), (.rbx, .var 22), (.r14, .var 23), (.r9, .var 24), (.rcx, .var 25), (.rax, .var 26), (.rbp, .var 27)]
  | 2 => [(.rsi, .var 40), (.r11, .var 41), (.rbx, .var 50), (.r9, .var 24), (.rcx, .var 25), (.rax, .var 26), (.rbp, .var 27)]
  | _ => [(.rsi, .var 40), (.r11, .var 41), (.rbx, .var 42), (.r9, .var 50), (.rax, .var 26), (.rbp, .var 27)]

/-- Each search's byte loop's registers. -/
def bR : Nat → List (Reg64 × Sym)
  | 0 => [(.rsi, .var 50), (.r8, .var 52), (.r12, .var 53), (.rbp, .var 54), (.r13, .var 55), (.r10, .var 27), (.r11, .var 20), (.r15, .var 21), (.rbx, .var 22), (.r14, .var 23), (.r9, .var 24), (.rcx, .var 25), (.rax, .var 26)]
  | 1 => [(.rsi, .var 40), (.r11, .var 50), (.r8, .var 52), (.r15, .var 53), (.r13, .var 54), (.r12, .var 55), (.rbx, .var 22), (.r14, .var 23), (.r9, .var 24), (.rcx, .var 25), (.rax, .var 26), (.rbp, .var 27)]
  | 2 => [(.rsi, .var 40), (.r11, .var 41), (.rbx, .var 50), (.r8, .var 52), (.r14, .var 53), (.r12, .var 54), (.r15, .var 55), (.r9, .var 24), (.rcx, .var 25), (.rax, .var 26), (.rbp, .var 27)]
  | _ => [(.rsi, .var 40), (.r11, .var 41), (.rbx, .var 42), (.r9, .var 50), (.r8, .var 52), (.r10, .var 53), (.r15, .var 54), (.r14, .var 55), (.rax, .var 26), (.rbp, .var 27)]

/-- Each search's test's registers. -/
def tR : Nat → List (Reg64 × Sym)
  | 0 => [(.rsi, .var 50), (.r12, .var 53), (.r13, .var 58), (.r10, .var 27), (.r11, .var 20), (.r15, .var 21), (.rbx, .var 22), (.r14, .var 23), (.r9, .var 24), (.rcx, .var 25), (.rax, .var 26)]
  | 1 => [(.rsi, .var 40), (.r11, .var 50), (.r15, .var 53), (.r12, .var 58), (.rbx, .var 22), (.r14, .var 23), (.r9, .var 24), (.rcx, .var 25), (.rax, .var 26), (.rbp, .var 27)]
  | 2 => [(.rsi, .var 40), (.r11, .var 41), (.rbx, .var 50), (.r14, .var 53), (.r15, .var 58), (.r9, .var 24), (.rcx, .var 25), (.rax, .var 26), (.rbp, .var 27)]
  | _ => [(.rsi, .var 40), (.r11, .var 41), (.rbx, .var 42), (.r9, .var 50), (.r10, .var 53), (.r14, .var 58), (.rax, .var 26), (.rbp, .var 27)]

/-- Each search's zero-length test's registers. -/
def zR : Nat → List (Reg64 × Sym)
  | 0 => [(.rsi, .var 50), (.r12, .var 53), (.r13, .var 58), (.r10, .var 27), (.r11, .var 20), (.r15, .var 21), (.rbx, .var 22), (.r14, .var 23), (.r9, .var 24), (.rcx, .var 25), (.rax, .var 26)]
  | 1 => [(.rsi, .var 40), (.r11, .var 50), (.r15, .var 53), (.r12, .var 58), (.rbx, .var 22), (.r14, .var 23), (.r9, .var 24), (.rcx, .var 25), (.rax, .var 26), (.rbp, .var 27)]
  | 2 => [(.rsi, .var 40), (.r11, .var 41), (.rbx, .var 50), (.r14, .var 53), (.r15, .var 58), (.r9, .var 24), (.rcx, .var 25), (.rax, .var 26), (.rbp, .var 27)]
  | _ => [(.rsi, .var 40), (.r11, .var 41), (.rbx, .var 42), (.r9, .var 50), (.r10, .var 53), (.r14, .var 58), (.rax, .var 26), (.rbp, .var 27)]

/-- Each search's stack slots besides `locW`: the columns found and the column on the stack. -/
def xW : Nat → List Write
  | 0 => []
  | 1 => []
  | 2 => []
  | _ => []

/-- Each search's directives. -/
def dirs : Nat → Nat × Nat × Nat × Nat
  | 0 => (20, 33, 45, 45)
  | 1 => (58, 70, 82, 82)
  | 2 => (94, 106, 118, 118)
  | _ => (130, 142, 154, 154)

/-- The instance. -/
def I : Inst where
  F := 72
  n := 4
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
def cuts : List Nat := [20, 33, 45, 58, 70, 82, 94, 106, 118, 130, 142, 154]

end

end ProverAsm.Bus.X64.LayoutTables.Cols.N4
