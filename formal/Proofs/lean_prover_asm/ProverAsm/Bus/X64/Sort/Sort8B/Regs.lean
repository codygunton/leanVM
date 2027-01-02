module

public import ProverAsm.Bus.X64.Sort.Cells.Tac
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure02
public meta import ProverAsm.Bus.X64.Sort.Cells.Ev
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure02

/-!
# `sort8_stable<&LeafBlock>`: its walks

The two `sort4_stable` from the slice into the scratch (directives 0 to 111), and the merge of the two fours from both ends into the destination (111 to the return). `rsA`, `rsB`: the addresses that the walks go through, each a region of one word but the frame, and the eight words
that a walk writes.
-/

namespace ProverAsm.Bus.X64.Sort.Sort8B

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Bus.X64.Sort.Cells
open ProverX64V3Clmul.Bus.LeafLeafBlockClosure02

@[expose] public section

def rsA : List Rg := [{ c := 10, al := [(.reg .rsp, 72), ((.bin .sub .W64 (.reg .rsp) (.lit 8)), 64), ((.bin .sub .W64 (.bin .sub .W64 (.reg .rsp) (.lit 8)) (.lit 8)), 56), ((.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rsp) (.lit 8)) (.lit 8)) (.lit 8)), 48), ((.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rsp) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)), 40), ((.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rsp) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)), 32), ((.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rsp) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)), 24), ((.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rsp) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 24)), 0)] },
  { c := 8, al := [((.reg .rdx), 0)] },
  { ro := true, al := [((.reg .rdi), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .rdi) (.lit 8)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 3 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 2 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .rdi) (.lit 24)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .rdi) (.lit 16)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 6 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 7 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.un .trunc .W32 (.bin .add .W64 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 8 0 8) (.load 9 0 8)) (.lit 1) (.lit 0))) (.lit 2))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 4 0 8) (.load 5 0 8)) (.lit 1) (.lit 0))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 10 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 11 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.bin .xor .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 8 0 8) (.load 9 0 8)) (.lit 1) (.lit 0))) (.lit 3)) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 4 0 8) (.load 5 0 8))) (.lit 1) (.lit 0))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 15 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 14 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 17 0 8) (.load 16 0 8)) (.bin .xor .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 8 0 8) (.load 9 0 8)) (.lit 1) (.lit 0))) (.lit 3)) (.un .trunc .W32 (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 12 0 8) (.load 13 0 8)) (.un .trunc .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 4 0 8) (.load 5 0 8))) (.lit 1) (.lit 0)))) (.un .trunc .W32 (.bin .add .W64 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 8 0 8) (.load 9 0 8)) (.lit 1) (.lit 0))) (.lit 2)))))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 12 0 8) (.load 13 0 8)) (.un .trunc .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 4 0 8) (.load 5 0 8)) (.lit 1) (.lit 0)))) (.un .trunc .W32 (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 17 0 8) (.load 16 0 8)) (.un .trunc .W32 (.bin .add .W64 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 8 0 8) (.load 9 0 8)) (.lit 1) (.lit 0))) (.lit 2))) (.un .trunc .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 4 0 8) (.load 5 0 8))) (.lit 1) (.lit 0))))))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 19 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 18 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .rdi) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .rdi) (.lit 40)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 23 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 22 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .rdi) (.lit 56)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .rdi) (.lit 48)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 26 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 27 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.un .trunc .W32 (.bin .add .W64 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 28 0 8) (.load 29 0 8)) (.lit 1) (.lit 0))) (.lit 2))) (.lit 8))) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 24 0 8) (.load 25 0 8)) (.lit 1) (.lit 0))) (.lit 8))) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 30 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 31 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 24 0 8) (.load 25 0 8))) (.lit 1) (.lit 0))) (.lit 8))) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 34 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.bin .xor .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 28 0 8) (.load 29 0 8)) (.lit 1) (.lit 0))) (.lit 3)) (.lit 8))) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 36 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 37 0 8) (.load 35 0 8)) (.bin .xor .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 28 0 8) (.load 29 0 8)) (.lit 1) (.lit 0))) (.lit 3)) (.un .trunc .W32 (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 32 0 8) (.load 33 0 8)) (.un .trunc .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 24 0 8) (.load 25 0 8))) (.lit 1) (.lit 0)))) (.un .trunc .W32 (.bin .add .W64 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 28 0 8) (.load 29 0 8)) (.lit 1) (.lit 0))) (.lit 2)))))) (.lit 8))) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 32 0 8) (.load 33 0 8)) (.un .trunc .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 24 0 8) (.load 25 0 8)) (.lit 1) (.lit 0)))) (.un .trunc .W32 (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 37 0 8) (.load 35 0 8)) (.un .trunc .W32 (.bin .add .W64 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 28 0 8) (.load 29 0 8)) (.lit 1) (.lit 0))) (.lit 2))) (.un .trunc .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 24 0 8) (.load 25 0 8))) (.lit 1) (.lit 0))))))) (.lit 8))) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 39 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 38 0 8) (.lit 32)), 0)] }]

def rsB : List Rg := [{ c := 10, al := [(.reg .rsp, 0), ((.bin .add .W64 (.lit 24) (.reg .rsp)), 24), ((.bin .add .W64 (.bin .add .W64 (.lit 24) (.reg .rsp)) (.lit 8)), 32), ((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.lit 24) (.reg .rsp)) (.lit 8)) (.lit 8)), 40), ((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.lit 24) (.reg .rsp)) (.lit 8)) (.lit 8)) (.lit 8)), 48), ((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.lit 24) (.reg .rsp)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)), 56), ((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.lit 24) (.reg .rsp)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)), 64), ((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.lit 24) (.reg .rsp)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)), 72)] },
  { c := 8, al := [((.load 0 8 8), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .r9) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .rax) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .rcx) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .rsi) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 2 0 8) (.load 3 0 8)) (.lit 1) (.lit 0))) (.lit 8))) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 2 0 8) (.load 3 0 8))) (.lit 1) (.lit 0))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 6 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 7 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.bin .add .W64 (.lit 18446744073709551615) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 4 0 8) (.load 5 0 8)) (.lit 1) (.lit 0))) (.lit 8))) (.lit 56)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.bin .sub .W64 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 4 0 8) (.load 5 0 8)) (.lit 1) (.lit 0))) (.lit 8))) (.lit 24)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 10 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 11 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 2 0 8) (.load 3 0 8)) (.lit 1) (.lit 0))) (.lit 8))) (.lit 32)) (.bin .mul .W64 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 8 0 8) (.load 9 0 8)) (.lit 1) (.lit 0))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 2 0 8) (.load 3 0 8))) (.lit 1) (.lit 0))) (.lit 8))) (.bin .mul .W64 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 8 0 8) (.load 9 0 8))) (.lit 1) (.lit 0))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 14 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 15 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.bin .add .W64 (.lit 18446744073709551615) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 4 0 8) (.load 5 0 8)) (.lit 1) (.lit 0))) (.lit 8))) (.lit 56)) (.bin .mul .W64 (.bin .add .W64 (.lit 18446744073709551615) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 12 0 8) (.load 13 0 8)) (.lit 1) (.lit 0))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.bin .sub .W64 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 4 0 8) (.load 5 0 8)) (.lit 1) (.lit 0))) (.lit 8))) (.lit 24)) (.bin .mul .W64 (.bin .sub .W64 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 12 0 8) (.load 13 0 8)) (.lit 1) (.lit 0))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 18 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 19 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 2 0 8) (.load 3 0 8)) (.lit 1) (.lit 0))) (.lit 8))) (.lit 32)) (.bin .mul .W64 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 8 0 8) (.load 9 0 8)) (.lit 1) (.lit 0))) (.lit 8))) (.bin .mul .W64 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 16 0 8) (.load 17 0 8)) (.lit 1) (.lit 0))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 2 0 8) (.load 3 0 8))) (.lit 1) (.lit 0))) (.lit 8))) (.bin .mul .W64 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 8 0 8) (.load 9 0 8))) (.lit 1) (.lit 0))) (.lit 8))) (.bin .mul .W64 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 16 0 8) (.load 17 0 8))) (.lit 1) (.lit 0))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 22 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 23 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.bin .add .W64 (.lit 18446744073709551615) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 4 0 8) (.load 5 0 8)) (.lit 1) (.lit 0))) (.lit 8))) (.lit 56)) (.bin .mul .W64 (.bin .add .W64 (.lit 18446744073709551615) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 12 0 8) (.load 13 0 8)) (.lit 1) (.lit 0))) (.lit 8))) (.bin .mul .W64 (.bin .add .W64 (.lit 18446744073709551615) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 20 0 8) (.load 21 0 8)) (.lit 1) (.lit 0))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.bin .sub .W64 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 4 0 8) (.load 5 0 8)) (.lit 1) (.lit 0))) (.lit 8))) (.lit 24)) (.bin .mul .W64 (.bin .sub .W64 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 12 0 8) (.load 13 0 8)) (.lit 1) (.lit 0))) (.lit 8))) (.bin .mul .W64 (.bin .sub .W64 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 20 0 8) (.load 21 0 8)) (.lit 1) (.lit 0))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 26 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 27 0 8) (.lit 32)), 0)] }]

sym_walk wA := run code jumpTargets [111] 0 (S0 rsA)
sym_walk wB := run code jumpTargets [] 111 (S0 rsB)

end

end ProverAsm.Bus.X64.Sort.Sort8B
