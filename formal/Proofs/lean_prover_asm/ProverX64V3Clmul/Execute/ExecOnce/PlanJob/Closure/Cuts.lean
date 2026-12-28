module

public import Elf.X64.Sym.Cfg.Got
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.Contract

/-!
# `Plan::new::{closure#0}` (x86-64): the cuts

The closure, ingested as `ProverX64V3Clmul.Execute.ExecutePlanClosure0`, by its cuts
(`Elf.X64.Sym.Cfg.Cut2`).

Region 0 is the frame: the 320 bytes below the entry's RSP (six pushes, 264 bytes of locals, a
callee's return slot) and the return address. A body offset `x` (from RSP after the prologue) is
frame offset `x + 8`: the ids' pointer at 16 and length at 24, the realloc failure's out pointer at
32, the names' `Vec` at 48, the captures' address at 72, the slots' address at 80, the first
iterator at 96, the `FastMap` at 168, the second iterator at 200; the flag at 15. Region 1 is the
environment (RDI, 8 bytes), regions 2 to 5 label regions: the empty table and the GOT slots of
`malloc`, `realloc` and `free`. From region 6 on a cut has windows.

The ghosts past the entry's: 22 the captures' address, 23 its second word's address; 24 the
output's address, 25 the lists' `Vec`'s address; 26, 27 that `Vec`'s length's and pointer's
addresses, 28 the `Vec`; 29 the slots; 30, 31 the lists' end and pointer; 32 `stop`, 33 the task `t`; 34, 35 `next`'s EAX and
EDX; 36 the names' length;
39 `malloc`'s result, 40 the first capacity less one, 41 its bytes; 43 the ids' pointer, 44 their
capacity, 45 their length; 46 the store's address; 47 `realloc`'s result; 48 the slot.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Shim (emptyTableLabel emptyGroupLabel)

@[expose] public section

/-- The frame's size below the entry's RSP. -/
abbrev frameSize : Nat := 320

/-- `next`'s label. -/
def nextLabel : Label := ProverX64V3Clmul.Execute.ExecutePlanNext.entryLabel

/-- `raw_vec::handle_error`. -/
def handleErrorLabel : Label := "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error"

/-- The label regions: the empty table and the GOT slots. -/
def labs : List (Label × Nat) :=
  [(emptyTableLabel, 32), (gotLabel "malloc", 8), (gotLabel "realloc", 8),
    (gotLabel "free", 8)]

/-- The label regions' words. -/
def labWords : List Write :=
  [⟨2, 0, 8, .label emptyGroupLabel⟩, ⟨2, 8, 8, .lit 0⟩, ⟨2, 16, 8, .lit 0⟩,
    ⟨2, 24, 8, .lit 0⟩, ⟨3, 0, 8, .label "malloc"⟩, ⟨4, 0, 8, .label "realloc"⟩,
    ⟨5, 0, 8, .label "free"⟩]

/-- The fact every cut past the entry has: the second iterator's first 16 bytes aligned
(`vmovaps`). -/
def baseBounds : List (Sym × Nat) := [alignFactAt 0 200 16]

/-- The read-only regions every cut has: the environment and the label regions. -/
def baseRo : List Nat := [1, 2, 3, 4, 5]

/-- The entry: the frame, the environment at RDI, the label regions. -/
def entry : Cut2 :=
  Cut2.entry frameSize [(Reg64.rdi.idx, 8)] labs labWords 0 baseRo

/-- The regions every cut past the entry has. -/
def baseRs : List (Nat × Nat) :=
  [(17, frameSize + 8), (Reg64.rdi.idx, 8), (18, 32), (19, 8), (20, 8), (21, 8)]

/-- The label regions' places. -/
def baseLabels : List (Label × Nat) :=
  [(emptyTableLabel, 2), (gotLabel "malloc", 3), (gotLabel "realloc", 4),
    (gotLabel "free", 5)]

/-- The frame's words: the return address, the six pushed registers, the out pointer
(`rsp + 32`), the captures' address. -/
def frameWords : List Write :=
  [⟨0, 320, 8, .var 16⟩, ⟨0, 312, 8, .var Reg64.rbp.idx⟩, ⟨0, 304, 8, .var Reg64.r15.idx⟩,
    ⟨0, 296, 8, .var Reg64.r14.idx⟩, ⟨0, 288, 8, .var Reg64.r13.idx⟩,
    ⟨0, 280, 8, .var Reg64.r12.idx⟩, ⟨0, 272, 8, .var Reg64.rbx.idx⟩, ⟨0, 32, 8, .ptr 0 40⟩,
    ⟨0, 72, 8, .var 22⟩]

/-- The words every cut past the entry knows. -/
def bodyWords : List Write := frameWords ++ labWords

/-- `isize::MAX / 4`, the ids' largest capacity (RBX). -/
def capMaxS : Sym := .lit 2305843009213693951

/-- `5⁻¹` modulo `2 ^ 64` (R15 outside phase two). -/
def inv5S : Sym := .lit 14757395258967641293

/-- The empty table's words (YMM0). -/
def emptyLanes : List Sym := [.label emptyGroupLabel, .lit 0, .lit 0, .lit 0]

/-- The registers every cut past the entry keeps: RSP, `stop`, the task. -/
def bodyRegs : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.r13, .var 32), (.r14, .var 33)]

/-- The ranges a cut past the entry may have changed: the frame. -/
def dirtyRs : List (Nat × Nat × Nat) := [(0, 0, frameSize)]

/-- A cut past the entry with windows `more`. -/
def bodyCut (i : Nat) (more : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (words : List Write)
    (aliases : List (Sym × Nat × Int) := []) (ro born : List Nat := [])
    (vregs : List (RegMm × List Sym) := []) (ret : Nat := 0) : Cut2 where
  i := i
  rs := baseRs ++ more
  regs := regs ++ bodyRegs
  vregs := vregs
  words := bodyWords ++ words
  bounds := baseBounds
  aliases := aliases
  labels := baseLabels
  ro := baseRo ++ ro
  born := born
  dirty := dirtyRs
  ret := ret

/-! ## A task's start -/

/-- The task loop's registers outside phase two. -/
def taskRegs : List (Reg64 × Sym) := [(.rbx, capMaxS), (.r15, inv5S)]

/-- `.LBB477_2`: task `t` (ghost 33); regions 6, 7 the captures' two words (ghosts 22, 23). -/
def task : Cut2 :=
  bodyCut 19 [(22, 8), (23, 8)] ((.rcx, .var 22) :: taskRegs) []
    (aliases := [(.var 22, 6, 0), (.bin .add .W64 (.var 22) (.lit 8), 7, 0)]) (ro := [6, 7])
    (vregs := [(.mm0, emptyLanes)])

/-- Past the captures (22): regions 6 to 9 the captures' words, the output's and the lists' `Vec`'s
addresses (ghosts 24, 25). -/
def caps : Cut2 :=
  bodyCut 22 [(22, 8), (23, 8), (24, 8), (25, 8)]
    ((.rax, .var 24) :: (.rcx, .var 25) :: taskRegs) []
    (aliases := [(.var 22, 6, 0), (.bin .add .W64 (.var 22) (.lit 8), 7, 0), (.var 24, 8, 0),
      (.var 25, 9, 0)]) (ro := [6, 7, 8, 9]) (vregs := [(.mm0, emptyLanes)])

/-- The state's words at the task's start: the names' empty `Vec`, the empty `FastMap`, the flag. -/
def initWords : List Write :=
  [⟨0, 48, 8, .lit 0⟩, ⟨0, 56, 8, .lit 8⟩, ⟨0, 64, 8, .lit 0⟩,
    ⟨0, 168, 8, .label emptyGroupLabel⟩, ⟨0, 176, 8, .lit 0⟩, ⟨0, 184, 8, .lit 0⟩,
    ⟨0, 192, 8, .lit 0⟩, ⟨0, 15, 1, .lit 0⟩]

/-- At 31: the lists' `Vec` (ghost 28, RAX), its length's and pointer's words regions 6, 7 (ghosts
27, 26); the slots in R12 (ghost 29). -/
def lists : Cut2 :=
  bodyCut 31 [(26, 8), (27, 8)]
    ((.rax, .var 28) :: (.r12, .var 29) ::
      (.rdi, .bin .shl .W64 (.var 33) (.lit 10)) :: taskRegs) initWords
    (aliases := [(.bin .add .W64 (.var 28) (.lit 8), 6, 0),
      (.bin .add .W64 (.var 28) (.lit 16), 7, 0)]) (ro := [6, 7]) (ret := 248)

/-- The lists' end `hi` (ghost 30): `min (lo + 1024, n)`. -/
def hiS : Sym :=
  .ite (.not (.cmp .ult .W64 (.bin .add .W64 (.bin .shl .W64 (.var 33) (.lit 10)) (.lit 1024))
    (.load 7 0 8))) (.load 7 0 8) (.bin .add .W64 (.bin .shl .W64 (.var 33) (.lit 10)) (.lit 1024))

/-- Past the slice's check (38): the lists' end `hi` (ghost 30, RSI) and their pointer (ghost 31, RAX). -/
def iter : Cut2 :=
  bodyCut 38 [] ((.rax, .var 31) :: (.r12, .var 29) :: (.rsi, .var 30) ::
      (.rdi, .bin .shl .W64 (.var 33) (.lit 10)) :: taskRegs) initWords (ret := 55)

/-! ## Phase one: the first hint -/

/-- After `next` (55): EAX ghost 34, EDX 35; R12 the slots. -/
def next1 : Cut2 :=
  bodyCut 55 [] ((.rax, .var 34) :: (.rdx, .var 35) :: (.r12, .var 29) :: taskRegs) [] (ret := 100)

/-- The slots' word: `72(rsp)`. -/
def slotsWord : Write := ⟨0, 80, 8, .var 29⟩

/-- The hint's number as a `u32` (EBP). -/
def numS : Sym := .un .trunc .W32 (.var 35)

/-- `.LBB477_15` (126): the front's hints left (ghost 52, RAX), the back's (53, R12). -/
def hint1 : Cut2 :=
  bodyCut 126 [] [(.rax, .var 52), (.r12, .var 53), (.rbp, numS), (.rbx, capMaxS), (.r15, inv5S)]
    [slotsWord] (ret := 134)

/-- After `malloc` (134): its result (ghost 39, RAX), the capacity less one (40, R12), the bytes
(41, R15), the hint's number in EBP (ghost 35). -/
def mal : Cut2 :=
  bodyCut 134 [] [(.rax, .var 39), (.r12, .var 40), (.r15, .var 41), (.rbp, numS),
    (.rbx, capMaxS)] [slotsWord] (ret := 253)

/-- Past the null test (136): region 6 the ids' first `u32` (ghost 39). -/
def first : Cut2 :=
  bodyCut 136 [(39, 4)] [(.rax, .ptr 6 0), (.r12, .var 40), (.r15, .var 41), (.rbp, numS),
    (.rbx, capMaxS)] [slotsWord] (born := [6])

/-! ## Phase two -/

/-- The ids' words: pointer (ghost 43), length (45). -/
def idsWords : List Write := [slotsWord, ⟨0, 16, 8, .var 43⟩, ⟨0, 24, 8, .var 45⟩]

/-- The phase two registers: the second iterator, the ids' pointer and capacity. -/
def p2Regs : List (Reg64 × Sym) :=
  [(.r15, .ptr 0 200), (.rbp, .var 43), (.r12, .var 44), (.rbx, capMaxS)]

/-- `.LBB477_19` (164): the call of `next` on the second iterator. -/
def loop : Cut2 := bodyCut 164 [] p2Regs idsWords (ret := 168)

/-- After `next` (168). -/
def next2 : Cut2 := bodyCut 168 [] ((.rax, .var 34) :: (.rdx, .var 35) :: p2Regs) idsWords (ret := 100)

/-- The ids' next `u32`: `ptr + 4 len`. -/
def storeS : Sym := .bin .add .W64 (.var 43) (.bin .mul .W64 (.var 45) (.lit 4))

/-- `.LBB477_18` (159): the hint's number in EDX (ghost 51); region 6 the ids' next `u32` (ghost
46). -/
def store : Cut2 :=
  bodyCut 159 [(46, 4)] ((.rdx, .var 51) :: p2Regs) idsWords
    (aliases := [(.var 46, 6, 0), (storeS, 6, 0)]) (born := [6])

/-- `.LBB477_27` (198): the growth's lower bound plus one (ghost 50, RAX), `back`'s count `0`. -/
def hint2 : Cut2 :=
  bodyCut 198 [] ((.rax, .var 50) :: (.rcx, .lit 0) :: (.rdx, .var 35) :: (.rdi, inv5S) :: p2Regs)
    idsWords (ret := 243)

/-- Past the capacity's check (212): the new capacity (ghost 54, R12), the number in EDX. -/
def grow : Cut2 :=
  bodyCut 212 [] [(.r12, .var 54), (.rdx, .var 35), (.rbp, .var 43), (.rbx, capMaxS)] idsWords
    (ret := 219)

/-- After `realloc` (219): its result (ghost 47, RAX), the new capacity (44, R12), its bytes (41,
R15), the number (35, R13D), the task in RBX, `stop` in R14. -/
def grown : Cut2 where
  i := 219
  rs := baseRs
  regs := [(.rsp, .ptr 0 8), (.rax, .var 47), (.r12, .var 44), (.r15, .var 41),
    (.r13, numS), (.rbx, .var 33), (.r14, .var 32), (.rbp, .var 43)]
  bounds := baseBounds
  words := bodyWords ++ idsWords
  labels := baseLabels
  ro := baseRo
  dirty := dirtyRs
  ret := 243

/-! ## The task's end -/

/-- `.LBB477_12` (100): the ids' capacity (ghost 44, R12), the flag (ghost 49, EBP). -/
def freed : Cut2 :=
  bodyCut 100 [] ([(.r12, .var 44), (.rbp, .var 49)] ++ taskRegs) [slotsWord]

/-- Task `t`'s slot: `slots + 56 t`. -/
def slotS : Sym := .bin .add .W64 (.var 29) (.bin .mul .W64 (.var 33) (.lit 56))

/-- Before the slot's writes (105): region 6 the slot (ghost 48); RCX the names' length (ghost 36). -/
def slot : Cut2 where
  i := 105
  rs := baseRs ++ [(48, 56)]
  regs := [(.rsp, .ptr 0 8), (.r13, .var 32), (.r14, .bin .add .W64 (.var 33) (.lit 1)),
    (.rax, .bin .mul .W64 (.var 33) (.lit 56)), (.rcx, .var 36), (.rdx, .var 29), (.r12, .var 44), (.rbp, .var 49)] ++ taskRegs
  words := bodyWords ++ [slotsWord]
  bounds := baseBounds
  aliases := [(slotS, 6, 0)]
  labels := baseLabels
  ro := baseRo
  dirty := dirtyRs

/-- The cuts of the walks. -/
def cuts : List Nat := [19, 22, 31, 38, 55, 100, 105, 126, 134, 136, 159, 164, 168, 198, 212, 219]

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure
