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
# The groups of a form (340 to 282): the walks

A turn (378) counts the edges at each column, finds the last column of the most edges (the left factor, at 480 of the frame), splits the edges into those of the column, which become the right factor, and the others, and pushes the
group. Ghost 17 of a template is the frame's start, 18 is RBP.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Form

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- Four of a kind. -/
def lanes4 {α : Type} (f : Nat → α) : List α := (List.range 4).map f

/-- **The edges are ready.** Ghosts: 20 the number of edges, 21 that of the columns. -/
def grp0T : Cut2 where
  i := 340
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r15, .var 20), (.rbx, .var 21)]
  words := []

/-- **A turn.** Region 1 is the GOT slot of `calloc`. Ghosts: 21 the number of edges, 22 that of the columns, 23 that of the groups. -/
def grpT : Cut2 where
  i := 378
  ret := 383
  rs := [(17, 3848), (19, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r15, .var 21), (.rbx, .var 22), (.r12, .var 23)]
  words := [⟨1, 0, 8, .label "calloc"⟩]
  labels := [(gotLabel "calloc", 1)]
  ro := [1]

/-- **The counts have a buffer, or not.** Ghosts: 20 the buffer, 24 that of the edges. -/
def cntT : Cut2 where
  i := 383
  ret := 5620
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r15, .var 21), (.rbx, .var 22), (.r12, .var 23), (.rax, .var 20)]
  words := [fw 1544 (.var 24)]

/-- **An edge is counted** at its first column. Region 1 is the edge, region 2 the count. Ghosts: 22 and 23 the columns, 24 the count, 26 the buffer of the counts, 27 the number of columns, 28 the edges' end, 29 the number of groups, 30 that of the edges. -/
def degAT : Cut2 where
  i := 391
  ret := 5741
  rs := [(17, 3848), (19, 40), (20, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rdx, .ptr 1 0), (.rcx, .var 28), (.rbx, .var 27), (.r12, .var 29), (.r15, .var 30)]
  words := [⟨1, 0, 8, .var 22⟩, ⟨1, 8, 8, .var 23⟩, ⟨2, 0, 8, .var 24⟩, fw 192 (.var 26)]
  aliases := [(.bin .add .W64 (.var 26) (.bin .mul .W64 (.var 22) (.lit 8)), 2, 0)]
  ro := [1]

/-- **And at its second**, if it is another one. Region 1 is the count. Ghost 21 is the edge's address. -/
def degBT : Cut2 where
  i := 398
  ret := 5563
  rs := [(17, 3848), (19, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rdx, .var 21), (.rdi, .var 22), (.rax, .var 23), (.r8, .var 26), (.rcx, .var 28), (.rbx, .var 27), (.r12, .var 29), (.r15, .var 30)]
  words := [⟨1, 0, 8, .var 24⟩]
  aliases := [(.bin .add .W64 (.var 26) (.bin .mul .W64 (.var 23) (.lit 8)), 1, 0)]

/-- **The edges are counted.** Region 1 is the first count. Ghosts: 20 it, 26 the buffer, 27 the number of columns, 31 to 34 the words at 160, 1120, 1312 and 152. -/
def best0T : Cut2 where
  i := 407
  ret := 5640
  rs := [(17, 3848), (19, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rbx, .var 27), (.r12, .var 29), (.r15, .var 30)]
  words := [⟨1, 0, 8, .var 20⟩, fw 192 (.ptr 1 0), fw 160 (.var 31), fw 1120 (.var 32), fw 1312 (.var 33)]
  ro := [1]

/-- **Nine columns or more**: the vector registers are set. Region 1 is the first count, region 2 the constant of the first four columns. -/
def eight0T : Cut2 where
  i := 428
  rs := [(17, 3848), (19, 8), (21, 32)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rbx, .var 27), (.rax, .var 20), (.rsi, .var 31), (.rdi, .var 33)]
  words := [fw 192 (.ptr 1 0)] ++ lanes4 (fun j ↦ ⟨2, 8 * j, 8, .lit (j + 1)⟩) ++ lanes4 (fun j ↦ fw (896 + 8 * j) (.lit 4)) ++ lanes4 (fun j ↦ fw (1024 + 8 * j) (.lit (2 ^ 63))) ++ lanes4 fun j ↦ fw (1440 + 8 * j) (.lit 8)
  labels := [(".LCPI336_0", 2)]
  bounds := alignFactAt 2 0 32 :: frameBounds [(896, 32), (1024, 32), (1440, 32)]
  ro := [1, 2]

/-- **Eight columns are compared**, each in its lane. Region 1 are their counts. Ghosts: 21 the counts' buffer, 22 the columns before these, 23 those of all turns, 24 and 25 the number of columns less one and the number, 26 the word at 152; 30 to 37 the lanes'
columns, 40 to 47 their counts, 50 to 53 the first four of the eight columns, 54 to 61 the eight counts. -/
def eightT : Cut2 where
  i := 441
  rs := [(17, 3848), (19, 64)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rdx, .var 21), (.rax, .var 22), (.rdi, .var 23), (.rsi, .var 24), (.rbx, .var 25)]
  vregs := [(.mm0, lanes4 fun j ↦ .var (30 + j)), (.mm3, lanes4 fun j ↦ .var (34 + j)), (.mm1, lanes4 fun j ↦ .var (40 + j)), (.mm2, lanes4 fun j ↦ .var (44 + j)), (.mm4, lanes4 fun j ↦ .var (50 + j)),
    (.mm11, lanes4 fun _ ↦ .lit 4), (.mm12, lanes4 fun _ ↦ .lit (2 ^ 63)), (.mm13, lanes4 fun _ ↦ .lit 8)]
  words := (List.range 8).map (fun j ↦ ⟨1, 8 * j, 8, .var (54 + j)⟩) ++ [fw 152 (.var 26)]
  aliases := [(.bin .add .W64 (.var 21) (.bin .mul .W64 (.var 22) (.lit 8)), 1, -8)]
  ro := [1]

/-- **A column is compared.** Region 1 is its count. Ghosts: 20 it, 21 the greatest count so far, 22 its column, 23 the column, 26 the buffer, 27 the number of columns. -/
def bestT : Cut2 where
  i := 496
  rs := [(17, 3848), (19, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rbx, .var 27), (.rax, .var 21), (.r8, .var 22), (.rcx, .var 23), (.rsi, .var 26)]
  words := [⟨1, 0, 8, .var 20⟩]
  aliases := [(.bin .add .W64 (.var 26) (.bin .mul .W64 (.var 23) (.lit 8)), 1, 0)]
  ro := [1]

/-- **The left factor is found.** Ghosts: 20 it, 21 the buffer of the edges. -/
def split0T : Cut2 where
  i := 505
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r8, .var 20)]
  words := [fw 224 (.var 21)]

/-- **The search for the first edge of the column.** Region 1 is the edge. Ghosts: 20 to 24 its words, 25 the column, 26 the number of edges before, 27 that of all, 28 that of the groups, 29 the address of the next edge. -/
def hitT : Cut2 where
  i := 514
  ret := 542
  rs := [(17, 3848), (19, 40)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .ptr 1 0), (.r13, .ptr 1 40), (.r15, .var 26)]
  words := [⟨1, 0, 8, .var 20⟩, ⟨1, 8, 8, .var 21⟩, fw 480 (.var 25), fw 384 (.var 27)]
  ro := [1]

/-- **The first term of the right factor.** Region 1 is the edge, region 2 the new buffer. Ghosts: 20 to 24 the edge's words, 25 the column, 26 the number of edges before, 27 that of all, 28 that of the groups, 30 that of the columns, 31 the capacity, 32 that of the groups' `Vec`. -/
def term0T : Cut2 where
  i := 542
  rs := [(17, 3848), (33, 40), (19, 32)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .ptr 1 0), (.r13, .ptr 1 40), (.r15, .var 26), (.rbx, .var 20), (.r12, .var 21)]
  words := [⟨1, 0, 8, .var 20⟩, ⟨1, 8, 8, .var 21⟩, ⟨1, 16, 8, .var 22⟩, ⟨1, 24, 8, .var 23⟩, ⟨1, 32, 8, .var 24⟩, fw 480 (.var 25), fw 384 (.var 27), fw 32 (.var 28), fw 352 (.var 30), fw 704 (.var 31), fw 712 (.ptr 2 0), fw 1152 (.var 32)]
  ro := [1]

/-- **An edge after the first of the column.** Region 1 is the edge, region 2 the first free place. Ghosts: 21 to 25 the edge's words, 26 the column, 27 the number of edges before, 28 that of all, 29 that of the edges kept, 30 that of the terms, 31 the capacity, 32 the edges' buffer. -/
def splitT : Cut2 where
  i := 577
  ret := 606
  rs := [(17, 3848), (19, 40), (20, 40)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r13, .ptr 1 0), (.r14, .var 27), (.r15, .var 29), (.rbx, .ptr 0 712)]
  words := [⟨1, 0, 8, .var 21⟩, ⟨1, 8, 8, .var 22⟩, ⟨1, 16, 8, .var 23⟩, ⟨1, 24, 8, .var 24⟩, ⟨1, 32, 8, .var 25⟩, fw 480 (.var 26), fw 384 (.var 28), fw 256 (.var 30), fw 704 (.var 31), fw 224 (.var 32)]
  aliases := [(.bin .add .W64 (.var 32) (.bin .mul .W64 (.bin .add .W64 (.var 29) (.bin .mul .W64 (.var 29) (.lit 4))) (.lit 8)), 2, 0)]
  ro := [1]

/-- **The right factor's buffer has grown.** Ghosts: 20 it, 30 the number of terms. -/
def termGrownT : Cut2 where
  i := 606
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r13, .var 21), (.r14, .var 27), (.r15, .var 29), (.r12, .var 22), (.rbx, .ptr 0 712)]
  words := [fw 712 (.var 20), fw 256 (.var 30)]

/-- **A term is written.** Region 1 is the edge, region 2 the term's place. Ghosts: 21 to 23 the coefficient, 26 the partner, 27 the number of edges before, 28 that of all, 29 that of the edges kept, 30 that of the terms, 32 the buffer. -/
def termT : Cut2 where
  i := 560
  rs := [(17, 3848), (19, 40), (20, 32)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r13, .ptr 1 0), (.r14, .var 27), (.r15, .var 29), (.r12, .var 26), (.rsi, .var 30), (.rbx, .ptr 0 712)]
  words := [⟨1, 16, 8, .var 21⟩, ⟨1, 24, 8, .var 22⟩, ⟨1, 32, 8, .var 23⟩, fw 384 (.var 28), fw 576 (.var 32)]
  aliases := [(.bin .add .W64 (.var 32) (.bin .shl .W64 (.var 30) (.lit 5)), 2, 0)]
  ro := [1]

/-- **The edges are split.** Ghosts: 20 and 21 the right factor's buffer and capacity, 22 the number of groups, 23 that of the columns, 24 that of the edges kept, 25 the capacity of the groups' `Vec`. -/
def splitEndT : Cut2 where
  i := 621
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r15, .var 24)]
  words := [fw 712 (.var 20), fw 704 (.var 21), fw 1168 (.var 22), fw 352 (.var 23), fw 1152 (.var 25)]

/-- **Is there a place for the group?** Ghosts: 20 the right factor's capacity, 21 the number of groups, 22 the capacity of their `Vec`, 23 the number of edges kept, 24 that of the columns. -/
def room0T : Cut2 where
  i := 617
  ret := 359
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .var 20), (.r12, .var 21), (.r15, .var 23), (.rbx, .var 24)]
  words := [fw 1152 (.var 22)]

/-- **The same, after the loop.** Ghosts: 20 the right factor's capacity, 21 the number of groups, 22 the capacity of their `Vec`, 23 the number of edges kept, 24 that of the columns. -/
def roomT : Cut2 where
  i := 627
  ret := 359
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .var 20), (.r12, .var 21), (.r15, .var 23), (.rbx, .var 24)]
  words := [fw 1152 (.var 22)]

/-- **The group is pushed.** Region 1 is its place, region 2 the GOT slot of `free`. Ghosts: 21 the groups' buffer, 22 the number of groups, 23 and 24 the right factor's capacity and buffer, 25 its length, 26 the left factor, 27 the counts, 28 the number of edges kept, 29 that of the columns. -/
def pushT : Cut2 where
  i := 359
  ret := 375
  rs := [(17, 3848), (19, 32), (20, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r12, .var 22), (.r14, .var 23), (.r15, .var 28), (.rbx, .var 29)]
  words := [fw 1160 (.var 21), fw 480 (.var 26), fw 576 (.var 24), fw 256 (.var 25), fw 192 (.var 27), ⟨2, 0, 8, .label "free"⟩]
  aliases := [(.bin .add .W64 (.var 21) (.bin .shl .W64 (.var 22) (.lit 5)), 1, 0)]
  labels := [(gotLabel "free", 2)]
  ro := [2]

/-- **The counts are freed.** Ghosts: 20 the number of edges left, 21 that of the linear terms, 22 the groups' buffer, 23 the number of groups, 24 that of the columns. -/
def grpEndT : Cut2 where
  i := 375
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r15, .var 20), (.r13, .var 22), (.r12, .var 23), (.rbx, .var 24)]
  words := [fw 96 (.var 21)]

sym_walk wGrp0 := run code jumpTargets [378] grp0T.i grp0T.S
sym_walk wGrp := run code jumpTargets [] grpT.i grpT.S
sym_walk wCnt := run code jumpTargets [391] cntT.i cntT.S
sym_walk wDegA := run code jumpTargets [398] degAT.i degAT.S
sym_walk wDegB := run code jumpTargets [391, 407] degBT.i degBT.S
sym_walk wBest0 := run code jumpTargets [428, 496, 505] best0T.i best0T.S
sym_walk wEight0 := run code jumpTargets [441] eight0T.i eight0T.S
sym_walk wEight := run code jumpTargets [441, 496, 505] eightT.i eightT.S
sym_walk wBest := run code jumpTargets [496, 505] bestT.i bestT.S
sym_walk wSplit0 := run code jumpTargets [514] split0T.i split0T.S
sym_walk wHit := run code jumpTargets [514, 527] hitT.i hitT.S
sym_walk wTerm0 := run code jumpTargets [577, 617] term0T.i term0T.S
sym_walk wSplit := run code jumpTargets [560, 577, 621] splitT.i splitT.S
sym_walk wTermGrown := run code jumpTargets [560] termGrownT.i termGrownT.S
sym_walk wTerm := run code jumpTargets [577, 621] termT.i termT.S
sym_walk wSplitEnd := run code jumpTargets [627] splitEndT.i splitEndT.S
sym_walk wRoom0 := run code jumpTargets [359] room0T.i room0T.S
sym_walk wRoom := run code jumpTargets [359] roomT.i roomT.S
sym_walk wPush1 := run code jumpTargets [] pushT.i pushT.S
sym_walk wGrpEnd := run code jumpTargets [282, 378, 635] grpEndT.i grpEndT.S

end

end ProverAsm.Bus.X64.Table.Prove.Form
