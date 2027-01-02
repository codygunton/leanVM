module

public import ProverAsm.Bus.X64.BodyKit.Stage
public import ProverAsm.Bus.X64.Table.Prove.Home
public import Elf.X64.Got
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve
public meta import ProverAsm.Bus.X64.BodyKit.Stage
public meta import ProverAsm.Bus.X64.Table.Prove.Home
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve

/-!
# The edges of a form (185 to 340): the walks

The products go into the `Vec` at 1536 of the frame, 40 bytes each, an edge once (204 to 261); then those with a zero coefficient go (261 to 340). Ghost 17 of a template is the frame's start, 18 is RBP.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Form

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- **The linear part is built.** Region 1 is the table's record. Ghosts: 20 the number of terms, 21 and 22 the products' address and number. -/
def edge0T : Cut2 where
  i := 185
  rs := [(17, 3848), (19, 96)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .var 20)]
  words := [fw 320 (.ptr 1 0), ⟨1, 32, 8, .var 21⟩, ⟨1, 40, 8, .var 22⟩]
  ro := [1]

/-- **A product.** Region 1 is the product. Ghosts: 20 to 24 its words, 25 the edges' buffer, 26 their number. -/
def prodT : Cut2 where
  i := 217
  rs := [(17, 3848), (19, 40)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rbx, .ptr 1 0), (.rax, .var 25)]
  words := [⟨1, 0, 8, .var 20⟩, ⟨1, 8, 8, .var 21⟩, ⟨1, 16, 8, .var 22⟩, ⟨1, 24, 8, .var 23⟩, ⟨1, 32, 8, .var 24⟩, fw 1552 (.var 26)]
  bounds := frameBounds [(192, 16)]
  ro := [1]

/-- **The search for the edge.** Region 1 is an edge. Ghosts: 20 to 24 its words, 25 the buffer, 26 the number of edges, 27 the bytes before this one, 28 the bytes of all, 29 to 33 the words of the product's edge, 34 the product, 35 the products' end. -/
def findT : Cut2 where
  i := 239
  rs := [(17, 3848), (19, 40)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rax, .var 25), (.r13, .var 26), (.rcx, .var 27), (.rdx, .var 28), (.r12, .var 29), (.r14, .var 30), (.r15, .var 33), (.rbx, .var 34)]
  words := [⟨1, 0, 8, .var 20⟩, ⟨1, 8, 8, .var 21⟩, ⟨1, 16, 8, .var 22⟩, ⟨1, 24, 8, .var 23⟩, ⟨1, 32, 8, .var 24⟩, fw 192 (.var 31), fw 200 (.var 32), fw 480 (.var 35)]
  aliases := [(.bin .add .W64 (.var 25) (.var 27), 1, 0)]
  bounds := frameBounds [(192, 16)]

/-- **The edge is new.** Ghosts: 25 the buffer, 26 the number of edges, 29 to 33 the edge, 34 the product, 36 the capacity. -/
def newT : Cut2 where
  i := 253
  ret := 259
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rax, .var 25), (.r13, .var 26), (.r12, .var 29), (.r14, .var 30), (.r15, .var 33), (.rbx, .var 34)]
  words := [fw 1536 (.var 36)]

/-- **The buffer has grown.** -/
def newGrownT : Cut2 where
  i := 259
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r13, .var 26), (.r12, .var 29), (.r14, .var 30), (.r15, .var 33), (.rbx, .var 34)]
  words := [fw 1544 (.var 25)]

/-- **The new edge is written.** Region 1 is its place. -/
def newPutT : Cut2 where
  i := 204
  rs := [(17, 3848), (19, 40)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rax, .var 25), (.r13, .var 26), (.r12, .var 29), (.r14, .var 30), (.r15, .var 33), (.rbx, .var 34)]
  words := [fw 192 (.var 31), fw 200 (.var 32), fw 480 (.var 35)]
  aliases := [(.bin .add .W64 (.var 25) (.bin .mul .W64 (.bin .add .W64 (.var 26) (.bin .mul .W64 (.var 26) (.lit 4))) (.lit 8)), 1, 0)]
  bounds := frameBounds [(192, 16)]

/-- **All products are in.** Ghosts: 20 the number of edges, 21 that of the linear terms, 22 the buffer, 23 the number of columns. -/
def keep0T : Cut2 where
  i := 261
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18)]
  words := [fw 1552 (.var 20), fw 96 (.var 21), fw 1544 (.var 22), fw 352 (.var 23)]

/-- **Two edges, none before them zero.** Region 1 are the two. Ghosts: 20 to 29 their words, 30 the number before, 31 the number of edges but for the last bit, 32 the number of edges, 33 the buffer. -/
def twoT : Cut2 where
  i := 315
  rs := [(17, 3848), (19, 80)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rcx, .var 30), (.rdx, .var 31), (.r15, .var 32), (.rax, .var 33), (.rsi, .ptr 1 72)]
  words := (List.range 10).map fun j ↦ ⟨1, 8 * j, 8, .var (20 + j)⟩
  ro := [1]

/-- **The last edge.** Region 1 is the edge. -/
def lastT : Cut2 where
  i := 330
  rs := [(17, 3848), (19, 40)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rcx, .var 30), (.r15, .var 32), (.rax, .var 33)]
  words := (List.range 5).map fun j ↦ ⟨1, 8 * j, 8, .var (20 + j)⟩
  aliases := [(.bin .add .W64 (.var 33) (.bin .mul .W64 (.bin .add .W64 (.var 30) (.bin .mul .W64 (.var 30) (.lit 4))) (.lit 8)), 1, 0)]
  ro := [1]

/-- **The first zero edge.** -/
def gapT : Cut2 where
  i := 986
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rcx, .var 30), (.r15, .var 32), (.rax, .var 33)]
  words := []

/-- **An edge after a zero one.** Region 1 is the first free place, region 2 the edge. Ghosts: 21 to 25 its words, 30 the number of edges kept, 31 that of the edges left. -/
def dropT : Cut2 where
  i := 1002
  rs := [(17, 3848), (19, 40), (20, 40)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rcx, .var 30), (.rdx, .var 31), (.rax, .var 33), (.rsi, .ptr 2 32)]
  words := (List.range 5).map fun j ↦ ⟨2, 8 * j, 8, .var (21 + j)⟩
  aliases := [(.bin .add .W64 (.var 33) (.bin .mul .W64 (.bin .add .W64 (.var 30) (.bin .mul .W64 (.var 30) (.lit 4))) (.lit 8)), 1, 0)]
  ro := [2]

/-- **The zero edges are gone.** -/
def keptT : Cut2 where
  i := 1015
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rcx, .var 30), (.rbx, .var 31), (.r14, .var 32)]
  words := []

sym_walk wEdge0 := run code jumpTargets [217, 277] edge0T.i edge0T.S
sym_walk wProd := run code jumpTargets [239, 253] prodT.i prodT.S
sym_walk wFind := run code jumpTargets [217, 239, 253, 261] findT.i findT.S
sym_walk wNew := run code jumpTargets [204] newT.i newT.S
sym_walk wNewGrown := run code jumpTargets [204] newGrownT.i newGrownT.S
sym_walk wNewPut := run code jumpTargets [217, 261] newPutT.i newPutT.S
sym_walk wKeep0 := run code jumpTargets [277, 315, 330] keep0T.i keep0T.S
sym_walk wTwo := run code jumpTargets [315, 330, 340, 986] twoT.i twoT.S
sym_walk wLast := run code jumpTargets [340, 986] lastT.i lastT.S
sym_walk wGap := run code jumpTargets [1002, 1015] gapT.i gapT.S
sym_walk wDrop := run code jumpTargets [1002, 1015] dropT.i dropT.S
sym_walk wKept := run code jumpTargets [277, 340] keptT.i keptT.S

end

end ProverAsm.Bus.X64.Table.Prove.Form
