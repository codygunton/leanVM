module

public import ProverAsm.Commit.X64.Rows.DedupCuts

/-!
# `rows` of a codeword that keeps nothing: the cuts of `Rebuild::new` and of the buffer

After `dedup` (344) the code tests the plan and the message's length, which are `Rebuild::new`'s assertions (they fail at
899 and 906). It makes the iterator over the cosets on the frame, takes the first coset, and puts it in a block of four
records, which grows when it is full. A record is 48 bytes: the coset's sub-blocks, its number, and its rows.

The cuts, with their directives:

- `cY` (344): `cZ`, before the first call of `next`.
- `nA` (394): after that call. `nV` (404): after the `malloc` of the records.
- `nL` (438): the head of the loop, `j` records made. `nB` (443): after its call of `next`. `nG` (458): the block has grown.
  `nP` (427): there is room for the record; region 7 is its place.
- `nE` (484): all the records are made. `nM` (558): after the `malloc` of the rows built. `nT` (583): before the dispatch.

Ghosts, with those of `SubsCuts` (28 is the number of sub-blocks): 41 the records, 42 their capacity, 43 and 44 the
sub-blocks left and their number, 45 those taken, 46 to 51 the item, 48 its coset, 49 its capacity, 50 its rows, 51 their
number, 52 the number of records, 53 the offset of the next record, past 40 bytes, 54 the rows built, 55 their words,
56 the words of a sub-block, 57 the shift of a lane, 58 the sub-blocks of a coset, 59 the number of positions, 60 the log of a
sub-block's rows, 61 the rows of a lane.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-- The jumps from `Rebuild::new` to the second dispatch, each with its target. -/
def jtR : List (Nat × Nat) :=
  [(353, 899), (355, 899), (359, 899), (364, 899), (373, 906), (399, 492), (405, 1030), (423, 438), (445, 484), (449, 427),
    (458, 425), (491, 499), (545, 550), (554, 563), (559, 565), (562, 547)]

def cutsR : List Nat := [899, 906, 394, 404, 406, 438, 443, 458, 427, 484, 492, 547, 558, 583]

/-- The plan's numbers that the code adds to the frame: the log of a coset's sub-blocks, their number, the shift of a lane,
the bytes of the positions, and the registers that `next` may not keep. -/
def rebW : List Write :=
  [⟨0, 16, 8, .var 28⟩, ⟨0, 32, 8, .var 9⟩, ⟨0, 96, 8, .bin .sub .W64 (.var 25) (.var 38)⟩, ⟨0, 136, 8, .var 57⟩,
    ⟨0, 224, 8, .var 58⟩, ⟨0, 312, 8, .bin .mul .W64 (.var 21) (.lit 8)⟩, ⟨0, 320, 8, .var 58⟩]

/-- `cZ`, with the return of the first call of `next`. -/
def cY : Cut2 := { cZ with ret := 394 }

/-- A cut of `Rebuild::new` at directive `i`. -/
def rb (i ret : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 where
  i := i
  rs := rs1
  regs := (.rsp, .ptr 0 8) :: regs
  words := pushW ++ planW ++ rebW ++ words
  dirty := [(0, 0, 608)]
  labels := labs
  ro := [2, 3, 4, 5, 6]
  aliases := [(.ptr 0 616, 6, 0)]
  ret := ret

/-- The iterator at the offset `o`. -/
def iterW (o : Nat) : List Write :=
  [⟨0, o, 8, .var 43⟩, ⟨0, o + 8, 8, .var 44⟩, ⟨0, o + 16, 8, .ptr 0 96⟩, ⟨0, o + 24, 8, .ptr 0 248⟩,
    ⟨0, o + 32, 8, .ptr 0 96⟩, ⟨0, o + 40, 8, .ptr 0 224⟩, ⟨0, 248, 8, .var 45⟩]

/-- The item at the offset `o`. -/
def itemW (o : Nat) : List Write :=
  [⟨0, o, 8, .var 46⟩, ⟨0, o + 8, 8, .var 47⟩, ⟨0, o + 16, 8, .var 48⟩, ⟨0, o + 24, 8, .var 49⟩, ⟨0, o + 32, 8, .var 50⟩,
    ⟨0, o + 40, 8, .var 51⟩]

/-- The registers that `next` keeps, on the frame. -/
def saveW : List Write := [⟨0, 56, 8, .var 24⟩, ⟨0, 336, 8, .var 22⟩, ⟨0, 216, 8, .var 8⟩]

/-- The records: their capacity, their address and their number. -/
def recW : List Write := [⟨0, 112, 8, .var 42⟩, ⟨0, 120, 8, .var 41⟩, ⟨0, 128, 8, .var 52⟩]

def nA : Cut2 := rb 394 404 [(.rbx, .var 38), (.rbp, .ptr 2 0), (.r12, .var 22), (.r13, .var 8), (.r15, .var 24)]
  (iterW 264 ++ itemW 496)
def nV : Cut2 := rb 404 1034 [(.rax, .var 41), (.r14, .var 49), (.rbx, .var 50), (.r15, .var 51)]
  (iterW 264 ++ itemW 496 ++ saveW)
/-- The block of the records is there; the first record goes in it. -/
def nW : Cut2 :=
  { rb 406 0 [(.rax, .var 41), (.r14, .var 49), (.rbx, .var 50), (.r15, .var 51)] (iterW 264 ++ itemW 496 ++ saveW) with
    rs := rs1 ++ [(33, 48)]
    born := [7]
    aliases := [(.ptr 0 616, 6, 0), (.var 41, 7, 0)] }
def nRegs : List (Reg64 × Sym) := [(.rbp, .var 41), (.r13, .var 52), (.r12, .var 53)]
def nL : Cut2 := rb 438 443 nRegs (iterW 152 ++ saveW ++ recW)
def nB : Cut2 := rb 443 458 nRegs (iterW 152 ++ saveW ++ recW ++ itemW 376)
def nIt : List (Reg64 × Sym) := [(.r13, .var 52), (.r12, .var 53), (.r14, .var 49), (.r15, .var 50), (.rbx, .var 51)]
def nG : Cut2 := rb 458 0 nIt (iterW 152 ++ saveW ++ recW ++ itemW 376)
def nP : Cut2 :=
  { rb 427 0 ((.rbp, .var 41) :: nIt) (iterW 152 ++ saveW ++ recW ++ itemW 376) with
    rs := rs1 ++ [(33, 48)]
    born := [7]
    aliases := [(.ptr 0 616, 6, 0), (.bin .add .W64 (.var 41) (.var 53), 7, 40)] }
def nE : Cut2 := rb 484 558 [(.r13, .var 52)] (saveW ++ recW)

/-- The frame before the dispatch, but for the address of the rows built, which is ghost 54. -/
def bufW : List Write :=
  [⟨0, 16, 8, .var 28⟩, ⟨0, 24, 8, .var 60⟩, ⟨0, 32, 8, .var 9⟩, ⟨0, 40, 8, .var 25⟩, ⟨0, 48, 8, .var 36⟩, ⟨0, 56, 8, .var 24⟩,
    ⟨0, 64, 8, .var 39⟩, ⟨0, 72, 8, .var 23⟩, ⟨0, 80, 8, .ptr 2 0⟩, ⟨0, 96, 8, .var 25⟩, ⟨0, 104, 8, .var 22⟩,
    ⟨0, 136, 8, .var 57⟩, ⟨0, 144, 8, .var 38⟩, ⟨0, 224, 8, .var 58⟩, ⟨0, 248, 8, .var 56⟩,
    ⟨0, 312, 8, .bin .mul .W64 (.var 21) (.lit 8)⟩, ⟨0, 328, 8, .var 56⟩, ⟨0, 336, 8, .var 22⟩, ⟨0, 344, 8, .ptr 1 0⟩,
    ⟨0, 376, 8, .var 42⟩, ⟨0, 384, 8, .var 41⟩, ⟨0, 392, 8, .var 52⟩, ⟨0, 400, 8, .var 2⟩, ⟨0, 408, 8, .var 8⟩,
    ⟨0, 416, 8, .var 40⟩, ⟨0, 424, 8, .var 23⟩, ⟨0, 432, 8, .var 61⟩, ⟨0, 440, 8, .var 22⟩, ⟨0, 448, 8, .var 36⟩,
    ⟨0, 456, 8, .var 22⟩, ⟨0, 464, 8, .var 38⟩, ⟨0, 472, 8, .var 25⟩, ⟨0, 480, 8, .var 39⟩, ⟨0, 488, 8, .var 28⟩]

/-- The job's environment: the addresses of its words. -/
def envW : List Write :=
  [⟨0, 88, 8, .var 54⟩, ⟨0, 112, 8, .var 54⟩, ⟨0, 152, 8, .ptr 0 224⟩, ⟨0, 160, 8, .ptr 0 104⟩, ⟨0, 168, 8, .ptr 0 376⟩,
    ⟨0, 176, 8, .ptr 2 0⟩, ⟨0, 184, 8, .ptr 0 96⟩, ⟨0, 192, 8, .ptr 0 144⟩, ⟨0, 200, 8, .ptr 0 112⟩, ⟨0, 208, 8, .ptr 0 248⟩]

/-- A cut from the `malloc` of the rows built on, at directive `i`. -/
def bf (i ret : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 where
  i := i
  rs := rs1
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 59), (.r12, .ptr 2 0), (.r13, .var 52), (.r14, .var 55), (.r15, .lit 9223372036854775800)] ++ regs
  words := pushW ++ bufW ++ words
  dirty := [(0, 0, 608)]
  labels := labs
  ro := [2, 3, 4, 5, 6]
  aliases := [(.ptr 0 616, 6, 0)]
  ret := ret

def nM : Cut2 := bf 558 549 [(.rax, .var 54), (.rbx, .bin .mul .W64 (.var 55) (.lit 8))] []
def nT : Cut2 := bf 583 0 [] envW

end

end ProverAsm.Commit.X64.Rows
