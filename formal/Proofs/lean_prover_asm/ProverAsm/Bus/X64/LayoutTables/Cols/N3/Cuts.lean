module

public import ProverAsm.Bus.X64.LayoutTables.Cols.Cut
public meta import ProverAsm.Bus.X64.LayoutTables.Cols.Cut
public import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutColsClosure0
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutColsClosure0

/-!
# `cols::<3>`' cuts

`[&str; 3]::try_map` with `cols`' closure (`ProverX64V3Clmul.Verifier.LayoutColsClosure0.code`, 137 directives):
the three names' words into registers, then the three searches (`Cols.Cut`), the instance `I`. The frame is the seven pushes (RAX last) and the return address: `F = 56`, RSP its base.
Region 2 of the entry is the names' 48 bytes at RSI, read-only.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Cols.N3

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutColsClosure0

set_option Elab.async false

@[expose] public section

/-- The pushed callee-saved registers, RAX and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 56, 8, .var 16⟩, ⟨0, 48, 8, .var 7⟩, ⟨0, 40, 8, .var 15⟩, ⟨0, 32, 8, .var 14⟩, ⟨0, 24, 8, .var 13⟩,
    ⟨0, 16, 8, .var 12⟩, ⟨0, 8, 8, .var 1⟩, ⟨0, 0, 8, .var 0⟩]

/-- RSP the frame's base, RDI the result, RDX the columns, RCX their count. -/
def baseR : List (Reg64 × Sym) := [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0), (.rdx, .var 3), (.rcx, .var 2)]

/-- The names not yet searched, from name `s` on: their bytes and lengths. -/
def namesR : Nat → List (Reg64 × Sym)
  | 0 => [(.r11, .var 20), (.rbx, .var 21), (.r9, .var 22), (.r10, .var 23), (.rax, .var 24), (.r8, .var 25)]
  | 1 => [(.r9, .var 22), (.r10, .var 23), (.rax, .var 24), (.r8, .var 25)]
  | _ => [(.rax, .var 24), (.r8, .var 25)]

/-- The columns found before name `s`. -/
def foundR : Nat → List (Reg64 × Sym)
  | 0 => []
  | 1 => [(.rsi, .var 40)]
  | _ => [(.rsi, .var 40), (.r11, .var 41)]

/-- Search `s`'s column. -/
def cntR : Nat → Reg64
  | 0 => .rsi
  | 1 => .r11
  | _ => .r9

/-- The byte loop's registers: the column's bytes, its length, the shorter length, the byte. -/
def loopR : Nat → List (Reg64 × Sym)
  | 0 => [(.r13, .var 52), (.r14, .var 53), (.r12, .var 54), (.r15, .var 55)]
  | 1 => [(.r12, .var 52), (.rbx, .var 53), (.r15, .var 54), (.r14, .var 55)]
  | _ => [(.r15, .var 52), (.r10, .var 53), (.r14, .var 54), (.rbx, .var 55)]

/-- The test's registers: the column's length, the common prefix. -/
def testR : Nat → List (Reg64 × Sym)
  | 0 => [(.r14, .var 53), (.r15, .var 58)]
  | 1 => [(.rbx, .var 53), (.r14, .var 58)]
  | _ => [(.r10, .var 53), (.rbx, .var 58)]

/-- Search `s`'s registers. -/
def ctxR (s : Nat) : List (Reg64 × Sym) := baseR ++ (cntR s, .var 50) :: foundR s ++ namesR s

/-- The instance: search `s`'s head, byte loop and test at `16 + 36 s`, `28 + 36 s`, `40 + 36 s`. -/
def I : Inst where
  F := 56
  n := 3
  hI s := 16 + 36 * s
  bI s := 28 + 36 * s
  tI s := 40 + 36 * s
  zI s := 40 + 36 * s
  hR := ctxR
  bR s := ctxR s ++ loopR s
  tR s := ctxR s ++ testR s
  zR s := ctxR s ++ testR s
  hW _ := pushW
  bW _ := pushW
  tW _ := pushW
  zW _ := pushW

/-- The cuts' directives. -/
def cuts : List Nat := [16, 28, 40, 52, 64, 76, 88, 100, 112]

end

end ProverAsm.Bus.X64.LayoutTables.Cols.N3
