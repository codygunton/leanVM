module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.Const
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.NewDef
public import ProverX64V3Clmul.KeccakGkr.Skip.Contract

/-!
# The padding rows' loop in `prove_layer`, what its walks come to (x86-64)

`4604` to `4951`: the sizes, two calls of `memset` with no byte, and for a witness with fewer blocks than the shape has, for each of the two rounds the call of `Witness::layer`, the call of `memset` and the row's loop.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Runtime (wroteAt)
open Round

@[expose] public section

/-- A frame's word with a known number. -/
def fK (o n : Nat) : Write := ⟨0, o + 16, 8, .lit n⟩

/-- The rows' words, from the witness's blocks, in two ways. -/
def rowsS : Sym := .bin .shl .W64 (.bin .mul .W64 (fL 640) (.lit 9600)) (.lit 1)
def rowsS' : Sym := .bin .mul .W64 (.lit 9600) (.bin .add .W64 (fL 640) (fL 640))

/-- The table is too short. -/
def longS : SBool := .and (.not (.cmp .ult .W64 rowsS (fL 816))) (.not (.cmp .eq .W64 rowsS (fL 816)))

/-- The shape has as many blocks as were written, or fewer. -/
def fullS : SBool := .not (.cmp .ult .W64 (.load 1 80 8) (.bin .shr .W64 (.bin .shl .W64 (.lit 1) (.un (.zext .W8) .W32 (.load 1 64 1))) (.lit 9)))

def saS : SState := sS [.got "memset"] [] [] [] [] [] [] [fK 1104 2, fK 784 1, fK 416 9600] []
def sbS : SState := sS [] [] [88] [] [(fL 1112, 1, 0)] [] [] [fK 480 2, fK 416 9600] []
def scS (s : Nat) : SState := sS [] [] [16] [(.r15, .lit s)] [(fL 736, 1, 0)] [] [] [] []
def sdS (s : Nat) : SState := sS [.got "memset"] [] [] [(.r15, .lit s)] [] [] [] [] []
def sfS (s : Nat) : SState := sS [] [] [] [(.r15, .lit (s + 1))] [] [] [] [fK 512 2] []

/-- At the second `memset`; the others are not. -/
def toSA : To where
  stop := .call "memset" 4635
  rsp := 8
  regs := [(.rdi, .bin .add .W64 (fL 464) (.lit 76800)), (.rdx, .lit 0), (.r12, .reg .r12)]
  words := [(0, 496, .lit 2)]
  fr := [(496, 504)]
def toSA1 : To := { stop := .at 9985, conds := [(longS, true)], fr := [(496, 504)] }
def toSA2 : To := { stop := .at 9985, conds := [(.cmp .ult .W64 rowsS rowsS', true)], fr := [(496, 504)] }
def toSA3 : To := { stop := .at 4621, conds := [(.cmp .eq .W64 rowsS rowsS', false)], fr := [(496, 504)] }

/-- With no padding row to write, and with them. -/
def toSB1 : To where
  stop := .at 4951
  conds := [(fullS, true)]
  words := [(0, 1048, .reg .r12)]
  fr := [(272, 280), (208, 216), (1048, 1056), (1480, 1481)]
  more S := wroteAt 0 1480 1 (.lit 1) S.mem
def toSB2 : To where
  stop := .at 4661
  conds := [(fullS, false)]
  regs := [(.r15, .lit 0)]
  words := [(0, 1048, .reg .r12), (0, 752, fL 1096), (0, 528, .lit 2), (0, 272, .load 1 80 8), (0, 208, fL 1112)]
  fr := [(752, 760), (528, 536), (272, 280), (208, 216), (1048, 1056), (1480, 1481)]
  more S := wroteAt 0 1480 1 (.lit 1) S.mem

def toSC (s : Nat) : To where
  stop := .call Skip.layerLabel 4668
  rsp := 8
  regs := [(.rdx, fL 256), (.rsi, .load 1 (8 * s) 8), (.rdi, fL 192), (.r15, .lit s)]

def toSD (s : Nat) : To where
  stop := .call "memset" 4679
  rsp := 8
  regs := [(.rbx, if s = 0 then fL 464 else .bin .add .W64 (fL 464) (.lit 38400)), (.rdx, .lit 1024), (.rdi, .ptr 0 11472), (.r12, .bin .add .W64 (.lit 240) (fL 1032)), (.r13, .reg .rax), (.r15, .lit (s + 1))]

def toSE : To where
  stop := .at 4682
  regs := [(.rax, .lit 0), (.r13, .bin .add .W64 (.lit 1984) (.reg .r13))] ++ same [.rbx, .r12, .r15]

def toSF (s : Nat) : To where
  stop := .at (if s = 1 then 4951 else 4661)
  regs := [(.r15, .lit (s + 1))]

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound
