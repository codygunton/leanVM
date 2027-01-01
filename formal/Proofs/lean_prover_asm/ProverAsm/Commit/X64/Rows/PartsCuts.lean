module

public import ProverAsm.Commit.X64.Rows.PlacesCuts

/-!
# `rows` of a codeword kept before its deep layers: the cuts of the output and the parts

The code allocates the output (`positions * num_ntts` words). Then it makes one part for each run of positions in one
sub-block: the run's piece of the output, the positions, and the places. A part is 48 bytes: three slices, each an
address and a length. The first part goes in a block of four, which grows when it is full.

The cuts, with their directives:

- `qd` (1174): `pd`, before the output's `malloc`. `om` (1202): after it. `ou` (1206): the output is there.
- `f1` (1342): the loop that finds the end of the first run. `f2` (1215): its end.
- `pv` (1226, and 1356 if the run is all the positions): after the `malloc` of the parts. `fs` (1228): the block is
there.
- `hd` (1269): the head of the loop over the other runs. `inr` (1277): the loop that finds the end of a run. `tl`
(1292): its end. `rsv` (1316): the block has grown. `psh` (1250): there is room for the part.
- `dn` (1368): all the parts are made. `dq` (1386): the job's words are in the frame, before the dispatch.
- `er`: a call that ends at `handle_error`.

Ghosts, with those of `PlacesCuts`: 28 the positions before the run (in the first run, its length), 38 the output's
words, 40 its address, 41 the parts, 42 their capacity, 43 the position before the one that the code reads, 44 the
positions left, 45 the words of the first run, 46 the address of the first position left, 47 the output's for it, 48 the
output's words left, 49 the number of parts, 50 the length of the run, 51 the positions up to its end, 52 its words, 53
the shift count, 54 the flag of an empty block, 55 the number of positions.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-- The jumps of the arm's second part, each with its target. -/
def jtQ : List (Nat × Nat) :=
  [(1186, 1192), (1191, 2340), (1196, 1206), (1204, 1720), (1210, 1331), (1214, 1337), (1218, 1606), (1222, 1609),
    (1227, 1358), (1241, 1363), (1248, 1269), (1268, 1322), (1272, 1292), (1282, 1289), (1285, 1277), (1287, 1292),
    (1291, 1581), (1296, 1584), (1299, 1571), (1301, 1571), (1305, 1250), (1321, 1250), (1330, 1368), (1336, 1368),
    (1347, 1215), (1350, 1342), (1357, 1228), (1362, 2340), (1723, 1188)]

def cutsQ : List Nat :=
  [1188, 1206, 1606, 1609, 1584, 1571, 1581, 1331, 1358, 1202, 1342, 1215, 1226, 1356, 1228, 1269, 1277, 1292, 1316,
    1250, 1368, 1386]

/-- A cut of the arm's second part. A read region or a born one may follow the seven. -/
def mk (i ret : Nat) (rs : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (words : List Write)
    (al : List (Sym × Nat × Int)) (born : List Nat) : Cut2 where
  i := i
  rs := rs1 ++ rs
  regs := (.rsp, .ptr 0 8) :: regs
  words := pushW ++ capW ++ words
  dirty := [(0, 0, 608)]
  born := born
  labels := labs
  ro := if born == [] then (if rs == [] then [2, 3, 4, 5, 6] else [2, 3, 4, 5, 6, 7]) else [2, 3, 4, 5, 6]
  aliases := (.ptr 0 616, 6, 0) :: al
  ret := ret

/-- The slots of the places, of the output's number of words, and of its address. -/
def outW : List Write := [⟨0, 16, 8, .var 24⟩, ⟨0, 24, 8, .var 38⟩, ⟨0, 72, 8, .var 40⟩]

/-- Those, and the vector of the parts: its capacity, its block, its length. -/
def partsW : List Write := outW ++ [⟨0, 152, 8, .var 42⟩, ⟨0, 160, 8, .var 41⟩, ⟨0, 168, 8, .var 49⟩]

def er (i ret : Nat) : Cut2 where
  i := i
  rs := rs1
  regs := [(.rsp, .ptr 0 8)]
  words := []
  dirty := [(0, 0, 608)]
  labels := labs
  ro := [2, 3, 4, 5, 6]
  aliases := [(.ptr 0 616, 6, 0)]
  ret := ret

/-- The first of them, with the error's first word in RDI (ghost 58). -/
def erD : Cut2 := { er 1188 1191 with regs := [(.rsp, .ptr 0 8), (.rdi, .var 58)] }

def qd : Cut2 := { pd with ret := 1202 }

def om : Cut2 := mk 1202 0 []
  [(.rbp, .var 21), (.r12, .var 22), (.r14, .var 9), (.r15, .var 24), (.r13, .var 38), (.rbx, .var 26), (.rax, .var 40)]
  [] [] []

def ou : Cut2 := mk 1206 0 [(32, 8)]
  [(.rbp, .var 21), (.r12, .var 22), (.r14, .var 9), (.r15, .var 24), (.r13, .var 38), (.r8, .var 26)]
  [⟨0, 72, 8, .var 40⟩] [(.var 9, 7, 0)] []

def f1 : Cut2 := mk 1342 1356 [(32, 8)]
  [(.rbp, .var 21), (.rsi, .var 22), (.r14, .var 9), (.r15, .var 24), (.r13, .lit 0), (.r8, .var 26), (.r12, .var 28),
    (.rax, .var 43)] outW [(.bin .add .W64 (.var 9) (.bin .mul .W64 (.var 28) (.lit 8)), 7, 0)] []

def f2 : Cut2 := mk 1215 1226 []
  [(.rbp, .var 21), (.rsi, .var 22), (.r14, .var 9), (.r15, .var 24), (.r12, .var 28)] outW [] []

/-- The registers after the `malloc` of the parts. -/
def pvR : List (Reg64 × Sym) :=
  [(.rbp, .var 21), (.r14, .var 9), (.r15, .var 24), (.r12, .var 28), (.r13, .var 44), (.rbx, .var 45), (.rax, .var 41)]

def pv (i : Nat) : Cut2 := mk i 0 [] pvR outW [] []

def fs : Cut2 := mk 1228 0 [(33, 48)] pvR outW [(.var 41, 7, 0)] [7]

/-- The registers in the loop over the runs. -/
def runR : List (Reg64 × Sym) :=
  [(.rdi, .var 41), (.rbp, .var 46), (.r13, .var 44), (.r12, .var 28), (.r10, .var 47), (.r9, .var 48)]

/-- The number of parts, spilled. -/
def cntW : List Write := [⟨0, 32, 8, .var 49⟩]

def hd : Cut2 := mk 1269 0 [(32, 8)] runR (partsW ++ cntW) [(.var 46, 7, 0)] []

def inr : Cut2 := mk 1277 0 [(32, 8)] (runR ++ [(.rax, .var 53), (.rcx, .var 43), (.rbx, .var 50)]) (partsW ++ cntW)
  [(.bin .add .W64 (.var 46) (.bin .mul .W64 (.var 50) (.lit 8)), 7, 0)] []

def tl : Cut2 := mk 1292 1316 [] (runR ++ [(.rbx, .var 50)]) (partsW ++ cntW) [] []

/-- The registers at a part's end, kept by the call that grows the block. -/
def pushR : List (Reg64 × Sym) :=
  [(.rbp, .var 46), (.r13, .var 44), (.r14, .var 51), (.r15, .var 52), (.rbx, .var 50)]

def rsv : Cut2 := mk 1316 0 [] (pushR ++ [(.r12, .var 48)])
  (partsW ++ cntW ++ [⟨0, 40, 8, .var 47⟩, ⟨0, 48, 8, .var 28⟩]) [] []

def psh : Cut2 := mk 1250 0 [(33, 48)]
  (pushR ++ [(.rdi, .var 41), (.rsi, .var 49), (.r10, .var 47), (.r9, .var 48), (.r12, .var 28)]) partsW
  [(.bin .add .W64 (.var 41) (.bin .shl .W64 (.bin .add .W64 (.var 49) (.bin .mul .W64 (.var 49) (.lit 2))) (.lit 4)),
    7, 0)] [7]

def dn : Cut2 := mk 1368 0 [] [(.rbp, .var 55), (.r12, .var 49), (.r13, .var 38), (.r14, .var 41), (.r15, .var 24)]
  (outW ++ [⟨0, 48, 4, .var 54⟩]) [] []

/-- The words of the job, by region offset: `rows`' captures (496), the word with their address (96), the view of the
parts (152), the closure's environment (112), and the word with its address (224). -/
def jobW : List Write :=
  [⟨0, 496, 8, .ptr 0 144⟩, ⟨0, 504, 8, .ptr 0 104⟩, ⟨0, 512, 8, .ptr 0 376⟩, ⟨0, 96, 8, .ptr 0 496⟩,
    ⟨0, 152, 8, .var 41⟩, ⟨0, 160, 8, .lit 1⟩, ⟨0, 168, 8, .var 49⟩, ⟨0, 112, 8, .ptr 0 96⟩, ⟨0, 120, 8, .ptr 0 152⟩,
    ⟨0, 224, 8, .ptr 0 112⟩]

/-- Before the dispatch. -/
def dq : Cut2 := mk 1386 1388 [] [(.rbp, .var 55), (.r12, .var 49), (.r13, .var 38), (.r14, .var 41), (.r15, .var 24)]
  (outW ++ [⟨0, 48, 4, .var 54⟩] ++ jobW) [] []

end

end ProverAsm.Commit.X64.Rows
