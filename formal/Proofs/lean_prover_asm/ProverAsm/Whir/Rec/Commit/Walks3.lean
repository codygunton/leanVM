module

public import ProverAsm.Whir.Rec.Commit.Walks2
public meta import ProverAsm.Whir.Rec.Commit.Walks2

/-!
# A level's next commitment: the walks of the root and the out-of-domain point (x86-64)

From directive 2780 to 2842: the builder's `finish`, the commitment's move to `2688(%rsp)`, the span's drop, `add_root`, `sample_vec` and `eq_table`.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

def jtR : List (Nat × Nat) := [(2820, 9205), (2839, 2842)]

def cutsR : List Nat := [2842, 9205]

/-- **The codeword's record is made** (block `_420`, directive 2780): its tag in RAX, the rest at 968. -/
def atJ : Cut2 where
  i := 2780
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 18), (.r12, .label "memcpy"), (.r14, .ptr 0 296), (.r15, .ptr 0 3144)]
  words := []
  ret := 2789

/-- The builder is at 3136 (directive 2789). -/
def atJ1 : Cut2 where
  i := 2789
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.r14, .ptr 0 296), (.r15, .ptr 0 3144)]
  words := []
  ret := 2792

/-- **`finish` returned** (directive 2792): the tree at 288, the NTT at 1504, the codeword at 960. -/
def atJ2 : Cut2 where
  i := 2792
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.r15, .ptr 0 3144)]
  words := [fw 784 (.lit 0), fw 752 (.lit 2), fw 960 (.var 40), fw 968 (.var 41), fw 976 (.var 42), fw 984 (.var 43), fw 992 (.var 44), fw 1000 (.var 45), fw 1008 (.var 46), fw 1016 (.var 47), fw 1024 (.var 48), fw 1504 (.var 50), fw 1512 (.var 51), fw 1520 (.var 52), fw 1528 (.var 53), fw 1536 (.var 54), fw 1544 (.var 55), fw 288 (.var 60), fw 296 (.var 61), fw 304 (.var 62), fw 312 (.var 63), fw 320 (.var 64), fw 40 (.var 70), fw 224 (.var 71)]
  ret := 2818

/-- The address of the tree's last node, as the code forms it from the nodes' address and their number. -/
def lastNode : Sym := mkAdd64 (mkAdd64 (.var 31) (mkBin .mul .W64 (.bin .shl .W64 (.bin .sub .W64 (.var 32) (.lit 1)) (.lit 5)) (.lit 1))) (.lit 0)

/-- The span is dropped (directive 2818). Region `1`: the tree's last node. -/
def atJ3 : Cut2 where
  i := 2818
  rs := [(17, 7840), (30, 32)]
  regs := [(.rsp, .ptr 0 8), (.r15, .ptr 0 3144)]
  words := [fw 2816 (.var 31), fw 2824 (.var 32), fw 7824 (.var 24), ⟨1, 0, 8, .var 40⟩, ⟨1, 8, 8, .var 41⟩, ⟨1, 16, 8, .var 42⟩, ⟨1, 24, 8, .var 43⟩]
  aliases := [(lastNode, 1, 0)]
  ret := 2829

/-- `add_root` returned (directive 2829). -/
def atJ4 : Cut2 where
  i := 2829
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.r15, .ptr 0 3144)]
  words := [fw 160 (.var 33), fw 7824 (.var 24)]
  ret := 2833

/-- `sample_vec` returned (directive 2833): the point's `Vec` at 3136. -/
def atJ5 : Cut2 where
  i := 2833
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 3144 (.var 35), fw 3152 (.var 36)]
  ret := 2838

/-- `eq_table` returned (directive 2838). -/
def atJ6 : Cut2 where
  i := 2838
  rs := [(17, 7840), (30, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 35)]
  words := [fw 3136 (.var 34), ⟨1, 0, 8, .label "free"⟩]
  labels := [(gotLabel "free", 1)]
  ret := 2842

sym_walk wJ := run code jtR cutsR atJ.i atJ.S
sym_walk wJ1 := run code jtR cutsR atJ1.i atJ1.S
sym_walk wJ2 := run code jtR cutsR atJ2.i atJ2.S
sym_walk wJ3 := run code jtR cutsR atJ3.i atJ3.S
sym_walk wJ4 := run code jtR cutsR atJ4.i atJ4.S
sym_walk wJ5 := run code jtR cutsR atJ5.i atJ5.S
sym_walk wJ6 := run code jtR cutsR atJ6.i atJ6.S

end

end ProverAsm.Whir.Rec.Commit
