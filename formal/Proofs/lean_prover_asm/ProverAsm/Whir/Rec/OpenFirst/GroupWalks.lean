module

public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
import ProverAsm.Heavy
public meta import ProverAsm.Whir.Rec.Kit.Frame
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public import ProverAsm.Whir.Rec.Kit.Frame

/-!
# The openings of level 0: the walks that open the tree at the groups (x86-64)

From directive 3524 the code calls `CutTree::groups` (3529), and where the tree is cut (`cut` is not 0) it builds the local tree of the opened groups (3557 to 3724): it allocates the nodes (3571), makes the leaf
hasher's state (3588 to 3658), hashes the leaves (3667), climbs `cut` levels (3670 to 3692) and cuts the last level off (3711).

Region `0` is the frame with the stack argument. The numbers of the ghosts are those of `mg`.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The cuts where the walks stop. -/
def gcuts : List Nat := [3524, 3557, 3600, 3606, 3670, 3693, 3725, 7781, 7783, 8884, 8923, 9072, 5124, 9457]

def gjt : List (Nat × Nat) := [(3545, 8884), (3552, 3631), (3556, 3725), (3567, 7781), (3573, 7783), (3580, 8923), (3598, 3606), (3605, 3600), (3626, 3634), (3630, 3642), (3633, 3725), (3636, 9072), (3692, 3670),
  (3698, 3701), (3700, 3718), (3702, 3718), (3704, 5124), (3716, 3723), (3717, 9457)]

/-- A template at directive `i`: the frame with the stack argument, and regions of `rs` bytes at the ghosts from `60` on. -/
def tB (i : Nat) (rs : List Nat) (regs : List (Reg64 × NativeRustcX64.Sym)) (us : List Nat) (ws : List Write) (al : List (NativeRustcX64.Sym × Nat × Int)) (bs : List Nat := []) (vr : Bool := false) (ret : Nat := 0) : Cut2 where
  i := i
  rs := (17, 7840) :: rs.mapIdx fun j n ↦ (60 + j, n)
  regs := (.rsp, .ptr 0 8) :: regs
  words := (us.map fun o ↦ fw o (.var (1000 + o))) ++ ws
  aliases := al
  bounds := bs.map fun o ↦ alignFactAt 0 (o + 8) 16
  vregs := if vr then [(.mm0, [.lit 0])] else []
  ret := ret

/-- The opened rows are written: RBP is the number of the queries, R12 the tree's cut. -/
def t24 : Cut2 := tB 3524 [] [(.rbp, .var 18), (.r12, .var 19)] [40] [] [] (ret := 3530)
/-- `groups` returned. -/
def t30 : Cut2 := tB 3530 [] [(.r12, .var 19)] [7824, 288, 296, 304, 560, 16] [] []
/-- The tree is cut: RDX is the number of the opened leaves, R13 the cut. -/
def t57 : Cut2 := tB 3557 [] [(.rdx, .var 18)] [] [] [] (ret := 3572)

/-- The nodes' buffer is allocated, RAX its address; RBP is the number of its nodes, R15 its bytes. -/
def t72 : Cut2 := tB 3572 [] [(.rax, .var 18), (.rbp, .var 19), (.r15, .var 20), (.r13, .var 21), (.r12, .var 22)] [16, 2016] [] []
/-- The head of the loop over the zero blocks: RBP of them are left. -/
def t00 : Cut2 := tB 3600 [] [(.rbp, .var 18), (.r12, .ptr 0 1176)] [] [] [] (ret := 3604)
/-- `keccak_f` returned. -/
def t04 : Cut2 := tB 3604 [] [(.rbp, .var 18), (.r12, .ptr 0 1176)] [] [] []
/-- The zero blocks are absorbed: the state is at 1168. -/
def t06s : Cut2 := tB 3606 [] [(.rbx, .var 18), (.r13, .var 19), (.r15, .var 20)] ([96, 2016, 128, 560, 224, 440] ++ (List.range 25).map fun i ↦ 1168 + 8 * i) [] [] (ret := 3668)
/-- The leaves are hashed. -/
def t68 : Cut2 := tB 3668 [] [(.rbp, .var 18)] [] [] []
/-- The head of the loop over the levels: R12 levels are done, RBP is the number of the nodes of the last one, R15 twice the leaves' number. -/
def t70l : Cut2 := tB 3670 [] [(.rbp, .var 18), (.r15, .var 19), (.r12, .var 20), (.rbx, .var 21)] [] [] [] (ret := 3691)
/-- A level is hashed. -/
def t91 : Cut2 := tB 3691 [] [(.r12, .var 20)] [48] [] []
/-- All levels are hashed. -/
def t93l : Cut2 := tB 3693 [] [(.r15, .var 18), (.r13, .var 19), (.rbx, .var 20)] [176, 168] [] [] (ret := 3712)
/-- The last level is cut off: RAX is the buffer. -/
def t12 : Cut2 := tB 3712 [] [(.rax, .var 18)] [7824, 80, 72] [] []
/-- A refused allocation. -/
def t83 : Cut2 := tB 7783 [] [(.r12, .var 18)] [] [] [] (ret := 7787)
def t57r : Cut2 := tB 9457 [] [] [] [] [] (ret := 9461)

sym_walk x24 := run code gjt gcuts t24.i t24.S
sym_walk x30 := run code gjt gcuts t30.i t30.S
sym_walk x57 := run code gjt gcuts t57.i t57.S
sym_walk x72 := run code gjt gcuts t72.i t72.S
sym_walk x00 := run code gjt gcuts t00.i t00.S
sym_walk x04 := run code gjt gcuts t04.i t04.S
sym_walk x06 := run code gjt gcuts t06s.i t06s.S
sym_walk x68 := run code gjt gcuts t68.i t68.S
sym_walk x70 := run code gjt gcuts t70l.i t70l.S
sym_walk x91 := run code gjt gcuts t91.i t91.S
sym_walk x93 := run code gjt gcuts t93l.i t93l.S
sym_walk x12 := run code gjt gcuts t12.i t12.S
sym_walk x83 := run code gjt gcuts t83.i t83.S
sym_walk x57r := run code gjt gcuts t57r.i t57r.S

end

end ProverAsm.Whir.Rec.OpenFirst
