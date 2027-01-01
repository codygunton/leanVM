module

public import ProverAsm.Bus.X64.Products.VMessage.Head

/-!
# `vertical::message`'s task: the cuts outside the `add_message` block

- `f` (directive 9, after `andq $-64, %rsp`): RSP the local area's top; the environment's
  objects it reads before the loop: the groups' count's word (region 8, ghost 36) and the
  `SplitEq`'s header (region 9, ghost 23), each at its environment word (`envAl`);
- `lc` (directive 63, `.LBB396_2`): the loop's body, group `g 29`, the head's state (`head`).
-/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Bus.X64.Products.Closure

@[expose] public section

/-- The entry, its label regions' words those of the GOT slot and the table. -/
def entryT : Cut2 :=
  Cut2.entry 48 [(Reg64.rdi.idx, 96), (Reg64.rsi.idx, 48)] elabs labW 0 [2, 3, 4, 5]

/-- The environment's objects read before the loop: the groups' count's word, the `SplitEq`'s
header. -/
def envRs : List (Nat × Nat) := [(36, 8), (23, 80)]

/-- The environment's words point to them. -/
def envAl : List (Sym × Nat × Int) := [(.load 2 0 8, 8, 0), (.load 2 8 8, 9, 0)]

/-- **After the realignment** (directive 9). -/
def f : Cut2 where
  i := 9
  rs := baseRs ++ envRs
  regs := [(.rsp, .ptr 6 5696), (.rbp, .ptr 0 40), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0), (.rdx, .var 3)]
  words := pushW ++ labW
  labels := labs
  aliases := (.ptr 6 (-8), 7, 0) :: envAl
  bounds := alignB
  ro := [2, 3, 4, 5, 8, 9]
  born := [6, 7]
  dirty := [(0, 0, 48)]

/-- **The loop's body** (directive 63): the head's state, group `g 29`. -/
def lc : Cut2 := { head with i := 63 }

/-- The local area's base after the realignment. -/
def rspF : Sym := .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551552)) (.lit 5696)

/-- The edge to `f`: the local area's base, the return slot's, the environment's objects. -/
def σF : List (Nat × Sym) :=
  [(21, rspF), (22, .bin .sub .W64 rspF (.lit 8)), (36, .load 2 0 8), (23, .load 2 8 8)]

end

end ProverAsm.Bus.X64.Products.VMessage
