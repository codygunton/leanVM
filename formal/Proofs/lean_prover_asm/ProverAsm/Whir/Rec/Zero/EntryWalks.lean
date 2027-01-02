module

public import ProverAsm.Whir.Rec.Kit.Cuts
public import ProverAsm.Whir.Rec.Kit.Frame
public import ProverAsm.Runtime.X64.DispSite.Cfg
public import ProverAsm.Whir.Rec.Commit.EncodePlan
import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Whir.Rec.Kit.Frame
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Elf.X64.Sym.Cfg.Got
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public meta import ProverAsm.Whir.Rec.Kit.Cuts
public meta import ProverAsm.Whir.Rec.Commit.EncodePlan

/-!
# The recursive prover's entry: its walks (x86-64)

From the entry to directive 250. The code pushes six registers and makes its frame; it checks the sizes of its arguments (each check that fails leads to a panic, one of `panics`), divides the length of `A` by the
number of the terms, and computes how many blocks of a lane a task of the projection takes. Then it allocates the output of the projection's job and lays out the job's arguments.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The ends of the checks that fail. -/
def panics : List Nat := [8825, 8828, 7628, 7598, 7632, 7640, 7646, 7654, 7604, 7608, 7662, 7669, 8835]

/-- The jumps of this stretch. -/
def jtE : List (Nat × Nat) :=
  [(15, 8825), (19, 8828), (38, 7628), (43, 7598), (53, 7632), (55, 7640), (57, 7640), (84, 7646), (97, 7654), (102, 115), (106, 111), (122, 7604), (124, 7608), (136, 7662), (147, 7669), (160, 164), (179, 8835),
    (217, 223), (227, 236), (235, 239)]

/-- **The entry.** Region 1 is the stack's `Vec`, 2 the `ProverData`, 3 the configuration, 4 and 5 its first rate and its first fold. Ghosts: 23 the basis, 24 `μ`, 25 to 30 the registers to restore, 31 the number of
levels, 32 the first rate, 33 the stack's length, 34 the codeword's height, 35 the words of its rows. -/
def atA : Cut2 where
  i := 0
  rs := [(17, 7840), (18, 24), (19, 168), (20, 64), (21, 8), (22, 8)]
  regs := [(.rsp, .ptr 0 7824), (.rdi, .ptr 3 0), (.rsi, .var 24), (.rdx, .ptr 1 0), (.rcx, .var 23), (.r9, .ptr 2 0), (.rbx, .var 25), (.rbp, .var 26), (.r12, .var 27), (.r13, .var 28), (.r14, .var 29), (.r15, .var 30)]
  words := [⟨3, 8, 8, .ptr 4 0⟩, ⟨3, 16, 8, .var 31⟩, ⟨3, 32, 8, .ptr 5 0⟩, ⟨3, 40, 8, .var 31⟩, ⟨5, 0, 8, .lit 6⟩, ⟨4, 0, 8, .var 32⟩, ⟨1, 16, 8, .var 33⟩, ⟨2, 8, 8, .var 34⟩, ⟨2, 16, 8, .var 35⟩, ⟨2, 160, 8, .var 35⟩]
  ro := [1, 2, 3, 4, 5]

sym_walk wA := run code jtE (58 :: panics) atA.i atA.S

/-- The words of the basis, region `r` of a template: word `j` is variable `30 + j`. -/
def basisW (r : Nat) : List Write := (List.range 20).map fun j ↦ ⟨r, 8 * j, 8, .var (30 + j)⟩

/-- Directive 58: the first checks are done. Ghosts: 21 the stack's length, 22 the lanes' variables, 23 the number of lanes, 24 the tag, 25 and 26 the stack's capacity and its buffer. -/
def atB : Cut2 where
  i := 58
  rs := [(17, 7840), (18, 24), (19, 160), (20, 168)]
  regs := [(.rsp, .ptr 0 8), (.r15, .ptr 1 0), (.rbx, .ptr 2 0), (.r11, .lit 1), (.rsi, .var 22), (.r9, .var 23)]
  words := [fw 544 (.ptr 3 0), fw 16 (.var 21), ⟨3, 0, 8, .var 24⟩, ⟨1, 0, 8, .var 25⟩, ⟨1, 8, 8, .var 26⟩] ++ basisW 2

sym_walk wB := run code jtE ([109, 114, 115] ++ panics) atB.i atB.S

/-- Directive 110: the jump after the first division. -/
def atJ : Cut2 where
  i := 110
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8)]
  words := []

sym_walk wJ := run code [(110, 115)] [115] atJ.i atJ.S

/-- Directive 115: the length of `A` is divided by the number of the terms. `TOPOLOGY` is region 1, ghosts 23 and 24 its workers. Ghosts: 18 the length of `A`, 19 the terms, 20 the lanes, 21 the lanes' variables, 22
`low_vars`, 25 the lane's size, 26 the stack's length, 27 the sizes' quotient. -/
def atC : Cut2 where
  i := 115
  rs := [(17, 7840), (30, 20)]
  regs := [(.rsp, .ptr 0 8), (.rsi, .var 19), (.r9, .var 20), (.rcx, .var 18), (.rdx, .lit 0), (.r13, .lit 6), (.r10, .lit 64), (.rbx, .var 21), (.r15, .var 21)]
  words := [fw 3264 (.var 22), fw 184 (.var 25), fw 16 (.var 26)] ++ topoW
  labels := [(topoL, 1)]

sym_walk wC := run code jtE ([162, 166] ++ panics) atC.i atC.S

/-- Directive 163: the jump after the first division of the tasks. -/
def atK : Cut2 where
  i := 163
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8)]
  words := []

sym_walk wK := run code [(163, 167)] [167] atK.i atK.S

/-- Directive 167: 8 tasks for each thread are divided by the number of lanes: RAX the quotient, RDX the rest. -/
def atD : Cut2 where
  i := 167
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 18), (.rdx, .var 19)]
  words := []

sym_walk wD := run code [] [178] atD.i atD.S

/-- Directive 178: RAX is the quotient, rounded up, as the next power of two. Ghosts: 19 the number of blocks of a lane, 20 its logarithm. -/
def atP : Cut2 where
  i := 178
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 18), (.r13, .var 19), (.rbx, .var 20)]
  words := []

sym_walk wP := run code jtE (195 :: panics) atP.i atP.S

/-- Directive 195: R13 is the number of a lane's tasks. Ghosts: 19 the stack's length, 20 its buffer, 21 the lanes. Region 1 is the GOT slot of `malloc`. -/
def atQ : Cut2 where
  i := 195
  rs := [(17, 7832), (22, 8)]
  regs := [(.rsp, .ptr 0 8), (.r13, .var 18), (.rsi, .var 19), (.rdx, .lit 384307168202282326)]
  words := [fw 48 (.var 20), fw 464 (.var 21), ⟨1, 0, 8, .label "malloc"⟩]
  labels := [("malloc@GOTPCREL", 1)]
  ret := 231

sym_walk wQ := run code jtE [236, 218] atQ.i atQ.S

/-- Directive 231: `malloc` is back. Ghost 18 is the number of the bytes. -/
def atX : Cut2 where
  i := 231
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 176 (.var 18)]
  ret := 222

sym_walk wX := run code [(232, 8895), (235, 239), (8898, 219)] [250] atX.i atX.S

end

end ProverAsm.Whir.Rec.Zero
