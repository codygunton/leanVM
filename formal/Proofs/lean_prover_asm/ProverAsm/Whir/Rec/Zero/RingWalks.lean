module

public import ProverAsm.Whir.Rec.Zero.JobWalks
public meta import ProverAsm.Whir.Rec.Zero.JobWalks
import ProverAsm.Heavy

/-!
# The walks of the lift's start: the lanes move, a ring's tables are made (x86-64)

From directive 1128 to 1333: the `LaneRounds` is copied to word 1168 of the frame, a buffer for the entries of the rings' tables is allocated, and the one ring of the basis gets its entry: a copy of its point, the two
tables of `eq`, the two `BitFold`s of its weights.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

def cutsR : List Nat := [1166, 1182, 1188, 1257, 1265, 1266, 1277, 1292, 1298, 1310, 1314, 1329, 1330, 1333, 7766, 7774, 8329, 8338, 8903]

/-- The 31 words of the `LaneRounds` at word `q`: word `j` is variable `30 + j`. -/
def laneW (q : Nat) : List Write := (List.range 31).map fun j ↦ fw (q + 8 * j) (.var (30 + j))

/-- The six rounds are done (directive 1128). -/
def atR0 : Cut2 where
  i := 1128
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8)]
  words := laneW 2176
  ret := 1182

/-- The entries' buffer is allocated, or refused (directive 1182): the ring is region 1. 20 its number of rings, 21 to 24 the point's address and length, the offset and the first term, 25 the logarithm of a lane's length, 26 the terms. -/
def atR1 : Cut2 where
  i := 1182
  rs := [(17, 7832), (18, 120), (19, 8)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 20), (.rbp, .ptr 1 0), (.r12, .var 27)]
  words := [fw 224 (.var 21), ⟨1, 88, 8, .var 22⟩, ⟨1, 96, 8, .var 23⟩, ⟨1, 104, 8, .var 24⟩, ⟨1, 112, 8, .var 28⟩, fw 1312 (.var 25), fw 560 (.var 26), ⟨2, 0, 8, .label "malloc"⟩]
  labels := [("malloc@GOTPCREL", 2)]
  ret := 1257

/-- The copy of the point is allocated, or refused (directive 1257). -/
def atR2 : Cut2 where
  i := 1257
  rs := [(17, 7832), (18, 8)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 19), (.rbp, .var 20), (.r15, .var 21)]
  words := [⟨1, 0, 8, .label "memcpy"⟩]
  labels := [("memcpy@GOTPCREL", 1)]
  ret := 1265

/-- The point is copied (directive 1265): the weights are copied to the frame next. -/
def atR3 : Cut2 where
  i := 1265
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.r12, .label "memcpy"), (.rbx, .var 18)]
  words := [fw 280 (.var 19)]
  ret := 1277

/-- The weights are in the frame (directive 1277): R13 is the window's logarithm, R15 the copy of the point. -/
def atR4 : Cut2 where
  i := 1277
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.r13, .var 18), (.r15, .var 19)]
  words := []
  ret := 1292

/-- The first table is there (directive 1292): RBX is the logarithm of its length. -/
def atR5 : Cut2 where
  i := 1292
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.r13, .var 18), (.r15, .var 19), (.rbx, .var 20)]
  words := []
  ret := 1298

/-- The second table is there (directive 1298). -/
def atR6 : Cut2 where
  i := 1298
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 1504 (.var 18), fw 1512 (.var 19), fw 1520 (.var 20), fw 1680 (.var 21), fw 1688 (.var 22), fw 1696 (.var 23)]
  ret := 1310

/-- The first `BitFold` is there (directive 1310). -/
def atR7 : Cut2 where
  i := 1310
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8)]
  words := []
  ret := 1314

/-- The second `BitFold` is there (directive 1314): the two are words 18 to 24 and 25 to 31. -/
def atR8 : Cut2 where
  i := 1314
  rs := [(17, 7832), (18, 8)]
  regs := [(.rsp, .ptr 0 8), (.r13, .var 19), (.r15, .var 20)]
  words := ((List.range 7).map fun j ↦ fw (1504 + 8 * j) (.var (30 + j))) ++ ((List.range 7).map fun j ↦ fw (1680 + 8 * j) (.var (37 + j))) ++ [fw 88 (.var 21), ⟨1, 0, 8, .label "free"⟩]
  labels := [("free@GOTPCREL", 1)]
  ret := 1329

/-- The copy of the point is freed (directive 1329): the entry is written, region 1; region 2 is the ring. -/
def atR9 : Cut2 where
  i := 1329
  rs := [(17, 7832), (18, 176), (19, 120)]
  regs := [(.rsp, .ptr 0 8), (.r13, .var 20), (.rbx, .var 21), (.rbp, .var 22), (.r12, .var 23), (.r14, .ptr 1 0)]
  words := [fw 48 (.ptr 2 112), ⟨2, 104, 8, .var 24⟩, fw 184 (.var 25), fw 464 (.var 26), fw 96 (.var 27), fw 16 (.var 28), fw 224 (.var 29), fw 8 (.var 44)] ++ (List.range 14).map fun j ↦ fw (960 + 8 * j) (.var (30 + j))

/-- The return of the refused allocation (directive 1182). -/
def atRE0 : Cut2 where
  i := 1182
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rax, .lit 0)]
  words := [fw 224 (.lit 1)]

/-- The entries' buffer was refused: R15 is the alignment. -/
def atRE1 : Cut2 where
  i := 1166
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.r15, .lit 8)]
  words := []
  ret := 1171

/-- The copy of the point was refused. -/
def atRE2 : Cut2 where
  i := 8903
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8)]
  words := []
  ret := 8907

sym_walk wR0 := run code jtZ cutsR atR0.i atR0.S
sym_walk wR1 := run code jtZ cutsR atR1.i atR1.S
sym_walk wR2 := run code jtZ cutsR atR2.i atR2.S
sym_walk wR3 := run code jtZ cutsR atR3.i atR3.S
sym_walk wR4 := run code jtZ cutsR atR4.i atR4.S
sym_walk wR5 := run code jtZ cutsR atR5.i atR5.S
sym_walk wR6 := run code jtZ cutsR atR6.i atR6.S
sym_walk wR7 := run code jtZ cutsR atR7.i atR7.S
sym_walk wR8 := run code jtZ (1203 :: cutsR) atR8.i atR8.S
sym_walk wR9 := run code jtZ (1236 :: cutsR) atR9.i atR9.S
sym_walk wRE0 := run code jtZ (1191 :: cutsR) atRE0.i atRE0.S
sym_walk wRE1 := run code jtZ cutsR atRE1.i atRE1.S
sym_walk wRE2 := run code jtZ cutsR atRE2.i atRE2.S

end

end ProverAsm.Whir.Rec.Zero
