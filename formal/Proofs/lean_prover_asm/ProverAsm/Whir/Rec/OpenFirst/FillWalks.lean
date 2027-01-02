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
# The openings of level 0: the walks that write the opened rows (x86-64)

From directive 3293 the code allocates the scalars' buffer and, for each query, finds its leaf in the ascending leaves, writes the row's lanes from the last one on, then zeros up to 64.

Region `0` is the frame. Ghost `1000 + o` is the word `o` of the frame, for a word that the loop does not write. Ghosts from `18` on are registers, from `40` on words of the other regions, from `60` on the other
regions' addresses.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- A word of the frame that the loop does not write. -/
abbrev uw (o : Nat) : Write := fw o (.var (1000 + o))

/-- The cuts where the walks stop. -/
def fcuts : List Nat := [3332, 3335, 3365, 3370, 3379, 3392, 3440, 3450, 3459, 3477, 3490, 3498, 3513, 3521, 3524, 7613, 7616, 8374, 8445, 8931, 8996, 9202, 3416]

def fjt : List (Nat × Nat) := [(3296, 7613), (3301, 3332), (3307, 7616), (3310, 3335), (3347, 3521), (3353, 8931), (3364, 3370), (3369, 3513), (3373, 3390), (3375, 9202), (3388, 3379), (3389, 3392), (3395, 8996),
  (3400, 8445), (3402, 8374), (3409, 3416), (3412, 3428), (3415, 3477), (3427, 3413), (3433, 3450), (3448, 3440), (3454, 3477), (3476, 3459), (3480, 3365), (3482, 3490), (3493, 3365), (3510, 3498), (3512, 3365),
  (3520, 3524)]

def tA (i : Nat) (rs : List Nat) (regs : List (Reg64 × NativeRustcX64.Sym)) (us : List Nat) (ws : List Write) (al : List (NativeRustcX64.Sym × Nat × Int)) (bs : List Nat := []) (vr : Bool := false) (ret : Nat := 0) : Cut2 where
  i := i
  rs := (17, 7832) :: rs.mapIdx fun j n ↦ (60 + j, n)
  regs := (.rsp, .ptr 0 8) :: regs
  words := us.map uw ++ ws
  aliases := al
  bounds := bs.map fun o ↦ alignFactAt 0 (o + 8) 16
  vregs := if vr then [(.mm0, [.lit 0])] else []
  ret := ret

/-- The registers that stay in the loop: the leaves' number and address, the scalars' buffer, the bytes of a row's zero lanes, the next place. -/
def fR : List (Reg64 × NativeRustcX64.Sym) := [(.r12, .var 18), (.r15, .var 19), (.rax, .var 21), (.rbp, .var 22)]

def e8 (b : NativeRustcX64.Sym) (i : NativeRustcX64.Sym) : NativeRustcX64.Sym := .bin .add .W64 b (.bin .mul .W64 i (.lit 8))

/-- Three times the place in R14. -/
def tri : NativeRustcX64.Sym := .bin .add .W64 (.var 20) (.bin .mul .W64 (.var 20) (.lit 2))

/-- The zero scalar that the loop keeps in the frame. -/
abbrev zw : List Write := [fw 3136 (.lit 0), fw 3144 (.lit 0), fw 3152 (.lit 0)]

def t93 : Cut2 := tA 3293 [] [(.rbp, .var 18), (.r14, .var 19)] [736, 536] [] [] (ret := 3306)
/-- The allocation returned. From here on the loop's words are written, up to its head. -/
def t06 : Cut2 := tA 3306 [] [(.rax, .var 18), (.r13, .var 19), (.rbp, .var 20), (.r12, .var 21), (.r15, .var 22)] [16, 264, 272, 72, 368, 40] [] []
/-- The allocation was refused: the size is in RBX, the alignment in R14. -/
def t16 : Cut2 := tA 7616 [] [(.r14, .lit 8)] [] [] [] (ret := 7620)
def t70 : Cut2 := tA 3370 [8] (fR ++ [(.r13, .ptr 1 0), (.r14, .var 20)]) [] [⟨1, 0, 8, .var 40⟩] []
def t79 : Cut2 := tA 3379 [8] (fR ++ [(.r13, .var 23), (.r14, .var 20), (.rcx, .var 24), (.rbx, .var 25), (.rdx, .var 26)]) [] [⟨1, 0, 8, .var 40⟩]
  [(e8 (.var 19) (.bin .add .W64 (.bin .shr .W64 (.var 26) (.lit 1)) (.var 25)), 1, 0)]
def t92 : Cut2 := tA 3392 [8] (fR ++ [(.r13, .var 23), (.r14, .var 20), (.rcx, .var 24), (.rbx, .var 25)]) [16, 560, 136, 736, 96, 224, 672, 2632] [⟨1, 0, 8, .var 40⟩] [(e8 (.var 19) (.var 25), 1, 0)] [3136]
def t40 : Cut2 := tA 3440 [8, 24] (fR ++ [(.r13, .var 23), (.r14, .var 20), (.rcx, .var 24), (.rdx, .ptr 1 8), (.rsi, .ptr 2 8), (.rdi, .var 25), (.r9, .var 26)]) [] (zw ++ [⟨1, 0, 8, .var 40⟩]) [] [] true
def t50 : Cut2 := tA 3450 [] (fR ++ [(.r13, .var 23), (.r14, .var 20), (.rcx, .var 24), (.rdx, .var 25)]) [72, 2640] zw []
def t59 : Cut2 := tA 3459 [32, 96] (fR ++ [(.r13, .var 23), (.r14, .var 20), (.rcx, .var 24), (.rdx, .ptr 1 32), (.rsi, .ptr 2 80)]) [] (zw ++ [⟨1, 0, 8, .var 40⟩, ⟨1, 8, 8, .var 41⟩, ⟨1, 16, 8, .var 42⟩, ⟨1, 24, 8, .var 43⟩]) [] [] true
def t77 : Cut2 := tA 3477 [24] (fR ++ [(.r13, .var 23), (.r14, .var 20)]) [832, 2624] zw [(e8 (.var 21) tri, 1, 0)] [3136]
/-- The same place where a row has no zero, up to the test: there is no place to write, so the walk stops before the stores. -/
def t77z : Cut2 := tA 3477 [] (fR ++ [(.r13, .var 23), (.r14, .var 20)]) [832] zw []
def t90 : Cut2 := tA 3490 [] (fR ++ [(.r13, .var 23), (.r14, .var 20), (.rcx, .var 24)]) [920, 736] zw []
def t98 : Cut2 := tA 3498 [48] (fR ++ [(.r13, .var 23), (.r14, .var 20), (.rcx, .var 24), (.rsi, .var 25), (.rdx, .ptr 1 0)]) [] zw [] [3136]
def t65 : Cut2 := tA 3365 [] (fR ++ [(.r13, .var 23), (.r14, .var 20)]) [48] [] []
def t13 : Cut2 := tA 3513 [] [(.r14, .var 20)] [264, 272, 1648, 80] [] []

sym_walk w93 := run code fjt fcuts t93.i t93.S
sym_walk w06 := run code fjt (fcuts.filter (· != 3335)) t06.i t06.S
sym_walk w16 := run code fjt fcuts t16.i t16.S
sym_walk w70 := run code fjt fcuts t70.i t70.S
sym_walk w79 := run code fjt fcuts t79.i t79.S
sym_walk w92 := run code fjt fcuts t92.i t92.S
sym_walk w40 := run code fjt fcuts t40.i t40.S
sym_walk w50 := run code fjt fcuts t50.i t50.S
sym_walk w59 := run code fjt fcuts t59.i t59.S
sym_walk w77 := run code fjt fcuts t77.i t77.S
sym_walk w77z := run code fjt (3481 :: fcuts) t77z.i t77z.S
sym_walk w90 := run code fjt fcuts t90.i t90.S
sym_walk w98 := run code fjt fcuts t98.i t98.S
sym_walk w65 := run code fjt fcuts t65.i t65.S
sym_walk w13 := run code fjt fcuts t13.i t13.S

end

end ProverAsm.Whir.Rec.OpenFirst
