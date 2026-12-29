module

public import ProverX64V3Clmul.Execute.Links.Env

/-!
# `walk::<Segment>::{closure#17}` (x86-64): shared terms

A register's low half, `used` raised to one past a cell, and `Option::expect`'s panic.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.ReadK

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- `Option::expect`'s panic. -/
def expectFailedLabel : Label := "_RNvNtCskADBYZwJmSU_4core6option13expect_failed"

/-- `used` raised to one past the cell `t`: `max` of `t + 1` and the word at `248`. -/
def maxS (t : Sym) : Sym :=
  let t1 := Sym.bin .add .W64 t (.lit 1)
  .ite (.and (.not (.cmp .ult .W64 t1 (.load 1 248 8))) (.not (.cmp .eq .W64 t1 (.load 1 248 8))))
    t1 (.load 1 248 8)

/-- A register's low 32 bits. -/
def t32 (r : Reg64) : Sym := .un .trunc .W32 (.reg r)

end

end ProverX64V3Clmul.Execute.SegWalk.ReadK
