module

public import ProverAsm.Bus.X64.Rms.Acc
public import ProverAsm.Bus.X64.Rms.EndRed
public import ProverAsm.Bus.X64.Products.Kit.Chain
public import ProverAsm.Bus.X64.Products.Build.Cuts
import ProverAsm.Heavy

/-!
# A tree's levels: the two products in the code itself

The last row's product of four scalars, the fourth being one, and the root's of two, as an arithmetic of the checks `Closure.factsOk`: the scalars are the atoms `.v k`, and `.p 0`, `.p 1`, `.p 2` are the products of the pairs and of these. The limbs 1 and 2 of the
one are left out of the code's products.

`rowS` and `rootS` are the templates where the two stretches begin, with the limbs as ghosts.
-/

namespace ProverAsm.Bus.X64.Products.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Rms (RD)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)

set_option Elab.async false

@[expose] public section

/-- The scalars: the fourth is one. -/
def sc4 (x : Nat → E) (k : Nat) : E := if k = 3 then 1 else x k

/-- An atom's value. -/
def pVal (x : Nat → E) : RD → E
  | .w => 0
  | .v k => sc4 x k
  | .p 0 => sc4 x 0 * sc4 x 1
  | .p 1 => sc4 x 2 * sc4 x 3
  | .p _ => sc4 x 0 * sc4 x 1 * (sc4 x 2 * sc4 x 3)

/-- A product's operands. -/
def pOps : RD → Option (List RD × List RD)
  | .p 0 => some ([.v 0], [.v 1])
  | .p 1 => some ([.v 2], [.v 3])
  | .p 2 => some ([.p 0], [.p 1])
  | _ => none

theorem limbs_one : ∀ m < 3, m ≠ 0 → lwk m (1 : E) = 0#64 := by decide +kernel

/-- **The arithmetic of the two products.** -/
def prodA (x : Nat → E) : Arith RD where
  val a _ := pVal x a
  ops := pOps
  load _ _ := none
  lane _ _ := 0
  zero a m := match a with
    | .v k => decide (k = 3 ∧ 0 < m ∧ m < 3)
    | _ => false
  zero_val a m i h := by
    cases a with
    | v k =>
      obtain ⟨rfl, h1, h2⟩ := of_decide_eq_true h
      exact limbs_one m h2 (by omega)
    | w => cases h
    | p n => cases h

theorem prodA_ok (x : Nat → E) : (prodA x).Ok := by
  intro P X Y h i
  cases P with
  | w => cases h
  | v k => cases h
  | p n =>
    rcases n with _ | _ | _ | n <;> cases h <;> simp [Arith.sum, prodA, pVal]

/-- The checks' arithmetic. -/
def A0 : Arith RD := prodA fun _ ↦ 0

/-- **The last row** (892), which region 1 begins with: RAX is its offset in words, and the limbs of its second and its third scalar are in registers. Regions 2 and 3 are the constants. -/
def rowS : Cut2 where
  i := 892
  rs := [(17, frameSize), (18, 24), (19, 32), (20, 32)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 40), (.r15, .var 26), (.r8, .var 53), (.rsi, .var 54), (.rdi, .var 55), (.r10, .var 56), (.rcx, .var 57), (.rdx, .var 58), (.rbx, .var 22), (.r12, .var 24), (.r14, .var 25), (.rbp, .var 41)]
  words := [⟨1, 0, 8, .var 50⟩, ⟨1, 8, 8, .var 51⟩, ⟨1, 16, 8, .var 52⟩, ⟨2, 0, 8, .lit 0⟩, ⟨2, 8, 8, .lit 0⟩, ⟨2, 16, 8, .var 59⟩, ⟨2, 24, 8, .lit 0⟩, ⟨3, 0, 8, .lit ProverAsm.Field.Lanes.tab0⟩, ⟨3, 8, 8, .lit ProverAsm.Field.Lanes.tab1⟩,
    ⟨3, 16, 8, .lit ProverAsm.Field.Lanes.tab0⟩, ⟨3, 24, 8, .lit ProverAsm.Field.Lanes.tab1⟩]
  labels := [(".LCPI384_4", 2), (".LCPI384_5", 3)]
  aliases := [(.bin .add .W64 (.var 26) (.bin .mul .W64 (.var 40) (.lit 8)), 1, 0)]
  bounds := [alignFact 3 32]
  ro := [1, 2, 3]

/-- The limbs of the four scalars. -/
def Frow : List (Nat × Fact RD) :=
  [(50, .lim [.v 0] 0 0), (51, .lim [.v 0] 1 0), (52, .lim [.v 0] 2 0), (53, .lim [.v 1] 0 0), (54, .lim [.v 1] 1 0), (55, .lim [.v 1] 2 0), (56, .lim [.v 2] 0 0), (57, .lim [.v 2] 1 0), (58, .lim [.v 2] 2 0), (59, .lim [.v 3] 0 0)]

/-- **The two scalars under the root** (1132). Region 1 is the constant, region 2 the root's block. -/
def rootS : Cut2 where
  i := 1132
  rs := [(17, frameSize), (18, 16)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 40), (.r15, .var 52), (.r14, .var 55), (.r12, .var 24), (.rbp, .var 41)]
  words := [fw 224 (.var 50), fw 232 (.var 51), fw 160 (.var 53), fw 168 (.var 54), ⟨1, 0, 8, .lit ProverAsm.Field.Lanes.tab0⟩, ⟨1, 8, 8, .lit ProverAsm.Field.Lanes.tab1⟩]
  labels := [(".LCPI384_6", 1)]
  bounds := alignFact 1 16 :: frameBounds [(160, 16), (224, 16)]
  ro := [1]

/-- The limbs of the two scalars. -/
def Froot : List (Nat × Fact RD) := [(50, .lim [.v 0] 0 0), (51, .lim [.v 0] 1 0), (52, .lim [.v 0] 2 0), (53, .lim [.v 1] 0 0), (54, .lim [.v 1] 1 0), (55, .lim [.v 1] 2 0)]

/-- `T` is the code's reduction in a register of the low word `lo` and the high word `hi`: the high word's nibble is a lane that `vpshufd` leaves. -/
def redJ (lo hi : Nat) (T : Sym) : Bool := (List.range 4).any fun j ↦ (ProverAsm.Bus.X64.Rms.shVars (.var hi)).any fun sh ↦ sameXor T (ProverAsm.Bus.X64.Rms.redV (fun y ↦ jn (ProverAsm.Bus.X64.ProductsInto.Kernel.shr60 y)) (.var lo) (.var hi) j sh)

/-- The ghosts that no template of the two products changes. -/
def fixP : List Nat := [17, 18, 19, 20, 22, 24, 25, 40, 41]

/-- An edge's new ghosts are none of these. -/
def fixOk (σ : List (Nat × Sym)) : Bool := fixP.all fun r ↦ (σ.lookup r).isNone

/-- **The store of the next level's last product** (989): region 1 is its place in the level's block. -/
def storeR : Cut2 where
  i := 989
  rs := [(17, frameSize), (18, 24)]
  regs := [(.rsp, .ptr 0 8), (.rax, .bin .add .W64 (.var 22) (.bin .mul .W64 (.var 22) (.lit 2))), (.rdi, .var 32), (.r12, .var 24), (.r14, .var 25)]
  vregs := [(.mm0, [.var 30, .var 31])]
  words := [fw 160 (.var 27)]
  aliases := [(.bin .add .W64 (.var 27) (.bin .mul .W64 (.bin .add .W64 (.var 22) (.bin .mul .W64 (.var 22) (.lit 2))) (.lit 8)), 1, 0)]

/-- **The store of the root** (1181): region 1 is its block. -/
def storeO : Cut2 where
  i := 1181
  rs := [(17, frameSize), (18, 24)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 32), (.rbx, .ptr 1 0), (.r12, .var 24)]
  vregs := [(.mm0, [.var 30, .var 31])]
  words := []

def wStoreR : List Want := [{ stop := some (.at 992), regs := [(.r12, .var 24), (.r14, .var 25), bpK], wrR := [(1, 0, 24)], wordsR := [(1, 0, .var 30), (1, 8, .var 31), (1, 16, .var 32)] }]

def wStoreO : List Want := [{ stop := some (.at 1183), regs := [(.rbx, .ptr 1 0), (.r12, .var 24), bpK], wrR := [(1, 0, 24)], wordsR := [(1, 0, .var 30), (1, 8, .var 31), (1, 16, .var 32)] }]

/-- The row's product at 913: limb 2 of the two first products is there, unreduced. -/
def r913 : Cut2 where
  i := 913
  rs := rowS.rs
  regs := [(.rsp, .ptr 0 8), (.rcx, .var 57), (.rsi, .var 54), (.rdx, .var 58), (.rdi, .var 55), (.rbx, .var 22), (.r12, .var 24), (.r14, .var 25), (.rbp, .var 41)]
  vregs :=
    [(.mm0, [.var 100, .var 101, .var 102, .var 103]), (.mm1, [.var 50, .lit 0, .var 56, .lit 0]), (.mm2, [jn (.var 53), .lit 0, jn (.var 59), .lit 0]), (.mm3, [.bin .clmul .W64 (.var 50) (jn (.var 53)),
    .bin .clmulhi .W64 (.var 50) (jn (.var 53)), .bin .clmul .W64 (.var 56) (jn (.var 59)), .bin .clmulhi .W64 (.var 56) (jn (.var 59))]), (.mm4, [.var 52, .lit 0, .var 58, .lit 0]), (.mm5, [.var 55]), (.mm6, [.var 51, .lit 0,
    .var 57, .lit 0]), (.mm7, [.var 54]), (.mm8, [.bin .clmul .W64 (.var 51) (.var 54), .bin .clmulhi .W64 (.var 51) (.var 54), .bin .clmul .W64 (.var 57) (.lit 0), .bin .clmulhi .W64 (.var 57) (.lit 0)])]
  words := [⟨3, 0, 8, .lit ProverAsm.Field.Lanes.tab0⟩, ⟨3, 8, 8, .lit ProverAsm.Field.Lanes.tab1⟩, ⟨3, 16, 8, .lit ProverAsm.Field.Lanes.tab0⟩, ⟨3, 24, 8, .lit ProverAsm.Field.Lanes.tab1⟩]
  labels := rowS.labels
  bounds := [alignFact 3 32]
  ro := [1, 2, 3]

/-- What its ghosts are. -/
def F913 : List (Nat × Fact RD) :=
  Frow ++ [(100, .net (.p 0) 2 0 false), (101, .net (.p 0) 2 0 true), (102, .net (.p 1) 2 0 false), (103, .net (.p 1) 2 0 true)]

/-- The row's product at 934: it is reduced, and the other two limbs are there, unreduced. -/
def r934 : Cut2 where
  i := 934
  rs := rowS.rs
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 22), (.r12, .var 24), (.r14, .var 25), (.rbp, .var 41)]
  vregs :=
    [(.mm0, [.var 120, .var 121, .var 122, .var 123]), (.mm1, [.var 124, .var 125, .var 126, .var 127]), (.mm4, [.var 128, .var 129, .var 130, .var 131]), (.mm12, [.lit ProverAsm.Field.Lanes.tab0, .lit ProverAsm.Field.Lanes.tab1,
    .lit ProverAsm.Field.Lanes.tab0, .lit ProverAsm.Field.Lanes.tab1])]
  words := []
  labels := rowS.labels
  bounds := []
  ro := [1, 2, 3]

/-- What its ghosts are. -/
def F934 : List (Nat × Fact RD) :=
  [(120, .lim [.p 0] 2 0), (122, .lim [.p 1] 2 0), (124, .net (.p 0) 1 0 false), (125, .net (.p 0) 1 0 true), (126, .net (.p 1) 1 0 false), (127, .net (.p 1) 1 0 true), (128, .net (.p 0) 0 0 false), (129, .net (.p 0) 0 0 true),
    (130, .net (.p 1) 0 0 false), (131, .net (.p 1) 0 0 true)]

/-- The row's product at 944: the two first products are reduced. -/
def r944 : Cut2 where
  i := 944
  rs := rowS.rs
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 22), (.r12, .var 24), (.r14, .var 25), (.rbp, .var 41)]
  vregs :=
    [(.mm0, [.var 140, .var 141, .var 142, .var 143]), (.mm1, [.var 144, .var 145, .var 146, .var 147]), (.mm12, [.lit ProverAsm.Field.Lanes.tab0, .lit ProverAsm.Field.Lanes.tab1, .lit ProverAsm.Field.Lanes.tab0,
    .lit ProverAsm.Field.Lanes.tab1])]
  words := []
  labels := rowS.labels
  bounds := []
  ro := [1, 2, 3]

/-- What its ghosts are. -/
def F944 : List (Nat × Fact RD) :=
  [(140, .lim [.p 0] 2 0), (142, .lim [.p 1] 2 0), (144, .lim [.p 0] 0 0), (145, .lim [.p 0] 1 0), (146, .lim [.p 1] 0 0), (147, .lim [.p 1] 1 0)]

/-- The row's product at 967: the product of these is there, unreduced. -/
def r967 : Cut2 where
  i := 967
  rs := rowS.rs
  regs := [(.rsp, .ptr 0 8), (.rax, .bin .add .W64 (.var 22) (.bin .mul .W64 (.var 22) (.lit 2))), (.rbx, .var 22), (.r12, .var 24), (.r14, .var 25), (.rbp, .var 41)]
  vregs :=
    [(.mm0, [.var 161, .var 162]), (.mm1, [.var 163, .var 164]), (.mm3, [.var 165, .var 166]), (.mm12, [.lit ProverAsm.Field.Lanes.tab0, .lit ProverAsm.Field.Lanes.tab1, .lit ProverAsm.Field.Lanes.tab0,
    .lit ProverAsm.Field.Lanes.tab1])]
  words := []
  labels := rowS.labels
  bounds := []
  ro := [1, 2, 3]

/-- What its ghosts are. -/
def F967 : List (Nat × Fact RD) :=
  [(161, .net (.p 2) 0 0 false), (162, .net (.p 2) 0 0 true), (163, .net (.p 2) 2 0 false), (164, .net (.p 2) 2 0 true), (165, .net (.p 2) 1 0 false), (166, .net (.p 2) 1 0 true)]

/-- The row's product at 989: it is reduced: RDI is its limb 2. -/
def r989 : Cut2 where
  i := 989
  rs := rowS.rs
  regs := [(.rsp, .ptr 0 8), (.rax, .bin .add .W64 (.var 22) (.bin .mul .W64 (.var 22) (.lit 2))), (.rdi, .var 182), (.r12, .var 24), (.r14, .var 25), (.rbp, .var 41)]
  vregs :=
    [(.mm0, [.var 180, .var 181])]
  words := []
  labels := rowS.labels
  bounds := []
  ro := [1, 2, 3]

/-- What its ghosts are. -/
def F989 : List (Nat × Fact RD) :=
  [(180, .lim [.p 2] 0 0), (181, .lim [.p 2] 1 0)]

/-- The root's product at 1146: limb 2 is there, unreduced. -/
def o1146 : Cut2 where
  i := 1146
  rs := rootS.rs
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 40), (.r14, .var 55), (.r15, .var 52), (.r12, .var 24), (.rbp, .var 41)]
  vregs :=
    [(.mm0, [.bin .clmul .W64 (.var 50) (.var 53), .bin .clmulhi .W64 (.var 50) (.var 53)]), (.mm1, [.bin .xor .W64 (.var 50) (.var 52), .bin .xor .W64 (.var 51) (.var 52)]), (.mm2, [.bin .xor .W64 (.var 55) (.var 53),
    .bin .xor .W64 (.var 55) (.var 54)]), (.mm3, [.var 100, .var 101]), (.mm4, [.bin .clmul .W64 (.var 51) (.var 54), .bin .clmulhi .W64 (.var 51) (.var 54)]), (.mm7, [.var 53, .var 54]), (.mm9, [.var 50, .var 51])]
  words := [⟨1, 0, 8, .lit ProverAsm.Field.Lanes.tab0⟩, ⟨1, 8, 8, .lit ProverAsm.Field.Lanes.tab1⟩]
  labels := rootS.labels
  bounds := [alignFact 1 16]
  ro := [1]

/-- What its ghosts are. -/
def F1146 : List (Nat × Fact RD) :=
  Froot ++ [(100, .net (.p 0) 2 0 false), (101, .net (.p 0) 2 0 true)]

/-- The root's product at 1171: RAX is limb 2, and the other two limbs are there, unreduced. -/
def o1171 : Cut2 where
  i := 1171
  rs := rootS.rs
  regs := [(.rsp, .ptr 0 8), (.rax, .var 120), (.rbx, .var 40), (.r12, .var 24), (.rbp, .var 41)]
  vregs :=
    [(.mm0, [.var 121, .var 122]), (.mm1, [.var 123, .var 124]), (.mm8, [.lit ProverAsm.Field.Lanes.tab0, .lit ProverAsm.Field.Lanes.tab1])]
  words := []
  labels := rootS.labels
  bounds := []
  ro := [1]

/-- What its ghosts are. -/
def F1171 : List (Nat × Fact RD) :=
  [(121, .net (.p 0) 1 0 false), (122, .net (.p 0) 1 0 true), (123, .net (.p 0) 0 0 false), (124, .net (.p 0) 0 0 true)]

/-- The root's product at 1181: they are reduced. -/
def o1181 : Cut2 where
  i := 1181
  rs := rootS.rs
  regs := [(.rsp, .ptr 0 8), (.rax, .var 120), (.rbx, .var 40), (.r12, .var 24), (.rbp, .var 41)]
  vregs :=
    [(.mm0, [.var 140, .var 141])]
  words := []
  labels := rootS.labels
  bounds := []
  ro := [1]

/-- What its ghosts are. -/
def F1181 : List (Nat × Fact RD) :=
  [(140, .lim [.p 0] 0 0), (141, .lim [.p 0] 1 0)]

end

end ProverAsm.Bus.X64.Products.Build

#guard_axioms ProverAsm.Bus.X64.Products.Build.prodA_ok
