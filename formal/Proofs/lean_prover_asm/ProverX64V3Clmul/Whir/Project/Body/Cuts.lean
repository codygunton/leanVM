module

public import ProverX64V3Clmul.Whir.Project.Steps
public import ProverX64V3Clmul.Whir.Project.Contract
public import Elf.X64.Sym.Cfg.Got
public meta import ProverX64V3Clmul.Whir.Project.Steps
public meta import ProverX64V3Clmul.Whir.Project.Contract
public meta import Elf.X64.Sym.Cfg.Got

/-!
# The closure of `Terms::project`: what all cuts have, and the cuts up to the sweeps

The frame (region `0`) has 11984 bytes: the callees' return slot, 11928 of locals, and six pushes; the local at `n(%rsp)` is at `8 + n`. The regions `1` to `32` are read only, in every cut: the GOT
slots of `malloc`, `memset`, `memcpy`; the closure's environment (`4`) and its numbers (`5`–`10`); the parts of the `Terms` (`11`–`16`) and of the ring (`17`–`19`); the code's constants (`20`–`32`).

Ghosts. Of the job: `18`–`20` the slots; `21` the environment, `22` the result's place, `23` the `Terms`, `24` the task; `25` the number of ranges, `26` the blocks of a range, `27` the blocks of a
lane, `28`, `29` the stack and its length, `30` the words of a lane, `31` the number of patterns, `32`, `33` the repeat tags, `34`, `35` the patterns and the ring, `36`–`41` the places of the
environment's numbers, `42`–`47` the parts of the `Terms`, `48`, `49` `gamma`, `50`, `51` the claims' ranges, `52` `lane_vars`, `53` the number of terms, `54`–`56` the parts of the ring, `57` its table,
`58` its `e_hi`, `59` its first term; `80`–`92` the constants. Of the task: `60`, `61` its lane and its range; `62`, `63` the range's first block and its end, `64` its length, `65` the number of dots,
`66` the range's words, `67`, `68` its repeat tags (the number and the place), `69` the number of its words. The blocks: `70` the dots, `71` the sums, `72` the pending dots, `73` the pending fold, `74`
the mass, `75` the row. From `110` on the loops' ghosts.
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Project.Walk

set_option Elab.async false

@[expose] public section

/-- The word of eight bytes. -/
def leWord (l : List UInt8) : Nat := l.foldr (fun b n ↦ b.toNat + 256 * n) 0

/-- The constants of the closure, with their regions and ghosts. -/
def cstL : List (Label × List UInt8 × Nat) := consts.take 13

def roL : List (Nat × Nat) :=
  [(18, 8), (19, 8), (20, 8), (21, 72), (36, 8), (37, 8), (38, 8), (39, 8), (40, 8), (41, 8), (42, 16), (43, 16), (44, 16), (45, 16), (46, 16), (47, 16), (54, 24), (55, 16), (56, 8)] ++
    cstL.zipIdx.map fun c ↦ (80 + c.2, c.1.2.1.length)

/-- The words of the constants. -/
def cstW : List Write := cstL.zipIdx.flatMap fun c ↦
  if c.1.2.1.length = 1 then [⟨20 + c.2, 0, 1, .lit (leWord c.1.2.1)⟩] else
    (List.range (c.1.2.1.length / 8)).map fun i ↦ ⟨20 + c.2, 8 * i, 8, .lit (leWord ((c.1.2.1.drop (8 * i)).take 8))⟩

/-- The words of the job. -/
def jobW : List Write :=
  [⟨1, 0, 8, .label "malloc"⟩, ⟨2, 0, 8, .label "memset"⟩, ⟨3, 0, 8, .label "memcpy"⟩,
    ⟨4, 0, 8, .var 36⟩, ⟨4, 8, 8, .var 37⟩, ⟨4, 16, 8, .var 38⟩, ⟨4, 24, 8, .var 28⟩, ⟨4, 32, 8, .var 29⟩, ⟨4, 40, 8, .var 39⟩, ⟨4, 48, 8, .var 40⟩, ⟨4, 56, 8, .var 23⟩, ⟨4, 64, 8, .var 41⟩,
    ⟨5, 0, 8, .var 25⟩, ⟨6, 0, 8, .var 26⟩, ⟨7, 0, 8, .var 27⟩, ⟨8, 0, 8, .var 30⟩, ⟨9, 0, 8, .lit 10⟩, ⟨10, 0, 8, .var 53⟩,
    ⟨11, 0, 8, .var 48⟩, ⟨11, 8, 8, .var 49⟩, ⟨12, 0, 8, .var 50⟩, ⟨12, 8, 8, .var 51⟩, ⟨13, 0, 8, .var 34⟩, ⟨13, 8, 8, .var 31⟩, ⟨14, 0, 8, .var 35⟩, ⟨14, 8, 8, .lit 1⟩,
    ⟨15, 0, 8, .var 32⟩, ⟨15, 8, 8, .var 33⟩, ⟨16, 0, 8, .var 52⟩, ⟨16, 8, 8, .lit 10⟩,
    ⟨17, 0, 8, .var 57⟩, ⟨17, 8, 8, .lit 3072⟩, ⟨17, 16, 8, .lit 128⟩, ⟨18, 0, 8, .var 58⟩, ⟨18, 8, 8, .var 27⟩, ⟨19, 0, 8, .var 59⟩] ++ cstW

/-- The caller's registers, in the frame. -/
def pushW : List Write :=
  [⟨0, 11976, 8, .var 7⟩, ⟨0, 11968, 8, .var 15⟩, ⟨0, 11960, 8, .var 14⟩, ⟨0, 11952, 8, .var 13⟩, ⟨0, 11944, 8, .var 12⟩, ⟨0, 11936, 8, .var 1⟩]

def L0 : Walk.Lay where
  F := 11984
  ro := roL
  labs := [(gotLabel "malloc", 1), (gotLabel "memset", 2), (gotLabel "memcpy", 3)] ++ cstL.zipIdx.map fun c ↦ (c.1.1, 20 + c.2)
  words := ⟨0, 11984, 8, .var 16⟩ :: jobW
  cal := (20, 4) :: (List.range 8).map fun i ↦ (21 + i, 5)

/-- From the pushes on. -/
def L : Walk.Lay := { L0 with words := pushW ++ L0.words }

/-- The address `n` bytes after ghost `j`. -/
def at_ (j n : Nat) : Sym := .bin .add .W64 (.var j) (.lit n)

/-- The addresses by which the code finds the parts of the job. -/
def jobA : List (Sym × Nat × Int) :=
  [(.var 21, 4, 0), (.var 36, 5, 0), (.var 37, 6, 0), (.var 38, 7, 0), (.var 39, 8, 0), (.var 40, 9, 0), (.var 41, 10, 0)] ++
  [(8, 11), (32, 12), (56, 13), (80, 14), (104, 15), (120, 16)].flatMap (fun p ↦ [(at_ 23 p.1, p.2, 0), (at_ 23 (p.1 + 8), p.2, 8)]) ++
  [(at_ 35 32, 17, 0), (at_ 35 40, 17, 8), (at_ 35 48, 17, 16), (at_ 35 64, 18, 0), (at_ 35 72, 18, 8), (at_ 35 112, 19, 0)]

/-- A cut of the closure. -/
def cut (i : Nat) (rd rb ow : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (words : List Write) (vregs : List (RegMm × List Sym) := []) (al : List (Sym × Nat × Int) := []) (ret : Nat := 0) : Cut2 :=
  L.cut i rd rb ow ((.rsp, .ptr 0 8) :: regs) words vregs (al ++ jobA) ret

def c0 : Cut2 := L0.cut 0 [] [] [] [(.rsp, .ptr 0 11984), (.rsi, .var 21), (.rdi, .var 22), (.rdx, .var 24), (.rbx, .var 1), (.rbp, .var 7), (.r12, .var 12), (.r13, .var 13), (.r14, .var 14),
  (.r15, .var 15)] [] [] jobA (ret := 4899)

/-- Before the division of the task by the number of ranges, of 64 bits or of 32. -/
def cD (b : Bool) : Cut2 :=
  cut (if b then 28 else 23) [] [] [] [(.r10, .var 21), (.rdi, .var 22), (.rcx, .var 25), (.rax, if b then .un .trunc .W32 (.var 24) else .var 24), (.rdx, .lit 0)] []

/-- After it. -/
def cQ (b : Bool) : Cut2 := cut (if b then 29 else 24) [] [] [] [(.r10, .var 21), (.rdi, .var 22), (.rax, .var 60), (.rdx, .var 61)] [] (ret := 104)

/-- The local at `n(%rsp)`. -/
def loc (n : Nat) (v : Sym) : Write := ⟨0, 8 + n, 8, v⟩

/-- The words of the task's lane before it. -/
def laneS : Sym := .bin .mul .W64 (.var 30) (.var 60)
/-- The first block's word. -/
def b0S : Sym := .bin .shl .W64 (.var 62) (.lit 10)

/-- The range's words are in the stack. -/
def c56 : Cut2 := cut 56 [] [] [] [(.r10, .var 21), (.rdi, .var 22), (.rax, .var 60), (.r14, .var 62), (.r9, .var 63), (.r12, b0S), (.r15, laneS), (.rcx, .var 27)] [loc 208 (.var 69)]

/-- The repeat tags are found. -/
def c74 : Cut2 := cut 74 [] [] [] [(.r10, .var 21), (.rdi, .var 22), (.rdx, .var 23), (.r14, .var 62), (.r9, .var 63), (.r12, b0S), (.r15, laneS), (.rbx, .var 67)]
  [loc 208 (.var 69), loc 416 (.var 68)]

/-- The number of dots. -/
def c83 : Cut2 := cut 83 [] [] [] [(.r10, .var 21), (.rdi, .var 22), (.rdx, .var 23), (.r14, .var 62), (.r9, .var 63), (.r12, b0S), (.r15, laneS), (.rbx, .var 67), (.rcx, .var 64), (.rax, .var 31),
  (.rsi, .var 65), (.r8, .lit 384307168202282325)] [loc 208 (.var 69), loc 416 (.var 68)] (ret := 104)


/-- What the setup leaves in the frame before the first allocation. -/
def w104 : List Write := [loc 416 (.var 68), loc 16 (.var 31), loc 184 (.var 64), loc 376 (.var 63), loc 504 (.var 22), loc 512 (.var 21), loc 168 (.var 23), loc 64 (.lit 1), loc 272 (.var 65)]

def r104 : List (Reg64 × Sym) := [(.rbx, .var 67), (.r14, .var 62), (.r12, b0S), (.r15, .var 66)]
def w208 : List Write := loc 208 (.var 69) :: w104

def c104 : Cut2 := cut 104 [] [] [] (r104 ++ [(.rax, .var 70)]) w208 (ret := 181)

/-- The dots' zeros, eight at a time and one at a time: the next place in RCX, what is left in RDX and RAX. -/
def w264 : List Write := loc 264 (.var 65) :: w208
def rQ : List (Reg64 × Sym) := r104 ++ [(.rbp, .var 70), (.rdi, .lit 1)]
def zero2 : List (RegMm × List Sym) := [(.mm0, [.lit 0, .lit 0])]
def f8 (i s : Nat) (R : List (Reg64 × Sym)) (W : List Write) (v : List (RegMm × List Sym)) : Cut2 :=
  cut i [] [] [(110, 8 * s)] (R ++ [(.rcx, .var 110), (.rdx, .var 111), (.rax, .var 112)]) W v [(.var 110, 33, 0)]
def f1 (i s : Nat) (R : List (Reg64 × Sym)) (W : List Write) (v : List (RegMm × List Sym)) : Cut2 :=
  cut i [] [] [(110, s)] (R ++ [(.rcx, .var 110), (.rax, .var 112)]) W v [(.var 110, 33, 0)]
/-- The last element is left. -/
def fE (i s ret : Nat) (R : List (Reg64 × Sym)) (W : List Write) : Cut2 := cut i [] [] [(110, s)] (R ++ [(.rcx, .var 110)]) W [] [(.var 110, 33, 0)] ret

def c124 : Cut2 := f8 124 24 rQ w264 zero2
def c148 : Cut2 := f1 148 24 rQ w264 zero2
def c165 : Cut2 := fE 165 24 191 rQ w264

/-- After the sums' allocation. -/
def w191 : List Write := loc 240 (.var 67) :: loc 176 (.lit 64) :: w264
def rA : List (Reg64 × Sym) := [(.r14, .var 62), (.r12, b0S), (.r15, .var 66)]
def c191 : Cut2 := cut 191 [] [] [] (rA ++ [(.rbp, .var 70), (.rax, .var 71), (.rbx, .lit 64), (.r13, .lit 1536)]) w191 (ret := 204)
/-- All sums but the last are zero. -/
def w204 : List Write := loc 152 (.var 71) :: loc 368 (.lit 64) :: w191
/-- The block is there, and the last element is not the only one. -/
def c198 : Cut2 := cut 198 [] [] [(110, 24)] (rA ++ [(.rbp, .var 70), (.rbx, .lit 64), (.r13, .lit 1536)]) w204 [] [(.var 71, 33, -1512)] (ret := 204)
def c204 : Cut2 := cut 204 [] [] [(110, 24)] (rA ++ [(.rbp, .var 70), (.rbx, .var 71), (.r13, .lit 1536)]) w204 [] [(.var 71, 33, -1512)] (ret := 217)

/-- After the pending dots' allocation. -/
def w217 : List Write := loc 8 (.var 70) :: w204
def rB : List (Reg64 × Sym) := rA ++ [(.rbp, .var 70)]
def c217 : Cut2 := cut 217 [] [] [] (rB ++ [(.rax, .var 72), (.rbx, .var 31), (.r13, .bin .shl .W64 (.var 31) (.lit 5))]) w217 (ret := 266)
def w219 : List Write := loc 136 (.var 72) :: w217
def rC : List (Reg64 × Sym) := rB ++ [(.rdi, .lit 1)]
def c236 : Cut2 := f8 236 32 rC w219 []
def c251 : Cut2 := f1 251 32 rC w219 []
def c256 : Cut2 := fE 256 32 289 rC w219

/-- After the fold's allocation, and after the mass's; `c295`, `c361`: the block is there, and its tag, or its element, is next. -/
def c289 : Cut2 := cut 289 [] [] [] (rB ++ [(.rax, .var 73), (.rbx, .lit 1544)]) w219 (ret := 299)
def c295 : Cut2 := cut 295 [] [] [(73, 8)] (rB ++ [(.rax, .var 73)]) (loc 320 (.var 73) :: w219) [] [(.var 73, 33, 0)] (ret := 299)
def w299 : List Write := loc 320 (.var 73) :: w219
def c299 : Cut2 := cut 299 [] [] [] (rB ++ [(.rax, .var 74), (.r13, .lit 24)]) w299 (ret := 3316)

def c361 : Cut2 := cut 361 [] [] [(74, 24)] (rB ++ [(.rbx, .var 67), (.rcx, .var 74), (.rsi, .var 74)]) w299 [(.mm0, [.lit 0, .lit 0])] [(.var 74, 33, 0)] (ret := 3316)

end

end ProverX64V3Clmul.Whir.Project.Body
