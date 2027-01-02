module

public import ProverAsm.Bus.X64.Products.Kit.Want
public import ProverAsm.Bus.X64.Products.Kit.PathWant
public import ProverAsm.Bus.X64.Products.Kit.Stops
public import ProverAsm.Contract.Bus.Callees
public import Elf.X64.Got
public import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `SplitEq::new` in `prove_products_with`: its code

`SplitEq::new` is inlined twice, with other registers and other words of the frame: before the first round of a step (2773) and after each round but the last (5433). `SpC` is one such place from the first call of
`eq_table` to the return of the second; `firstC` and `roundC` are the two.

| cut | place | state |
|---|---|---|
| `low` | `i1` | `eq_table` of the low coordinates returned |
| `given` | `ip` | `posix_memalign` of the block for the low factors eight at a time returned |
| `lanes` | `head` | the head of the copy of those factors, their lanes in columns |
| `high` | `hi` | they are copied; `eq_table` of the high coordinates comes |
| | `i2` | it returned |

The ghosts are the same at all cuts: 18 the base of the coordinates' address, 19 a count of coordinates, 20 the number of the low ones, 21 and 22 the address and the length of the low factors, 23 the number of their groups
of eight, 24 the address of the block for these, 25 and 26 RAX and RCX, 27 and 28 the two regions of a turn of the copy, 29 the GOT slot of `posix_memalign`, 30 to 53 the 24 words that a turn copies.
-/

namespace ProverAsm.Bus.X64.Products.Split

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Bus.X64.Products.Kit
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

@[expose] public section

/-! ## The numbers and addresses that the code computes -/

/-- The least of the number `l` of the coordinates and three. -/
def minS (l : Sym) : Sym := .ite (.cmp .ult .W64 l (.lit 3)) l (.lit 3)

/-- Half of them, rounded up. -/
def halfS (l : Sym) : Sym := .bin .sub .W64 l (.bin .shr .W64 l (.lit 1))

/-- **The number of the low ones.** -/
def lowS (l : Sym) : Sym := .ite (.or (.cmp .ult .W64 (minS l) (halfS l)) (.cmp .eq .W64 (minS l) (halfS l))) (halfS l) (minS l)

/-- The number of the groups of eight, and the bytes of the block for them. -/
def eightsS : Sym := .bin .shr .W64 (.var 22) (.lit 3)

@[inherit_doc eightsS] def bytesS : Sym := .bin .add .W64 (.bin .shl .W64 eightsS (.lit 6)) (.bin .mul .W64 (.bin .shl .W64 eightsS (.lit 6)) (.lit 2))

/-- The word `v`, as the code puts it together from its halves. -/
def joinS (v : Sym) : Sym := .bin .or .W64 (.un .trunc .W32 v) (.bin .shl .W64 (.bin .shr .W64 v (.lit 32)) (.lit 32))

/-! ## The places -/

/-- Registers, or words of the frame, with the number of the ghost that each has. -/
abbrev Held := List (Reg64 × Nat)
@[inherit_doc Held] abbrev HeldW := List (Nat × Nat)

/-- **One place of `SplitEq::new`**: its directives, and what the registers and the words of the frame have at its cuts. The low factors' `Vec` is at 1472, the high ones' at 672, where `posix_memalign` gives its block before. -/
structure SpC where
  i1 : Nat
  ip : Nat
  head : Nat
  hi : Nat
  i2 : Nat
  /-- Where the call of `handle_error` returns to, for a refused block. -/
  ie : Nat
  cuts : List Nat
  /-- The words that are there before the first call. -/
  preW : HeldW
  lowR : Held
  givenR : Held
  /-- The words from `low` on. -/
  midW : HeldW
  headR : Held
  highR : Held
  lastR : Held
  lastW : HeldW
  /-- The high coordinates' address and number. -/
  hiA : Sym
  hiN : Sym
  /-- The ranges that the code writes. -/
  wr : List (Nat × Nat)

/-- The place before the first round of a step. -/
def firstC : SpC where
  i1 := 2792
  ip := 2807
  head := 3110
  hi := 3144
  i2 := 3155
  ie := 9189
  cuts := [3110, 3144]
  preW := [(272, 20)]
  lowR := [(.r12, 18), (.rbx, 19)]
  givenR := [(.r12, 18), (.rbx, 19), (.r14, 23)]
  midW := [(272, 20), (280, 21), (288, 22), (128, 23), (1472, 22)]
  headR := [(.r12, 18), (.rbx, 19), (.r15, 24), (.rdx, 21)]
  highR := [(.r12, 18), (.rbx, 19), (.r15, 24)]
  lastR := [(.r12, 22), (.r14, 20), (.r15, 24)]
  lastW := [(280, 21), (288, 22), (128, 23)]
  hiA := .bin .add .W64 (.lit 24) (.bin .add .W64 (.var 18) (.bin .mul .W64 (.bin .add .W64 (.var 20) (.bin .mul .W64 (.var 20) (.lit 2))) (.lit 8)))
  hiN := .bin .sub .W64 (.var 19) (.var 20)
  wr := [(128, 136), (160, 168), (272, 296), (672, 696), (1472, 1496)]

/-- The place after a round. -/
def roundC : SpC where
  i1 := 5454
  ip := 5468
  head := 6194
  hi := 6228
  i2 := 6237
  ie := 9291
  cuts := [6194, 6228]
  preW := []
  lowR := [(.r12, 18), (.r14, 19), (.r15, 20)]
  givenR := [(.r12, 18), (.r15, 20), (.rbx, 21)]
  midW := [(160, 19), (224, 22), (128, 23), (1472, 22)]
  headR := [(.r12, 18), (.r14, 24), (.r15, 20), (.rbx, 21)]
  highR := [(.r12, 18), (.r14, 24), (.r15, 20), (.rbx, 21)]
  lastR := [(.r12, 22), (.r14, 24), (.r15, 20), (.rbx, 21)]
  lastW := [(224, 22), (128, 23)]
  hiA := .bin .add .W64 (.var 18) (.bin .mul .W64 (.bin .add .W64 (.var 20) (.bin .mul .W64 (.var 20) (.lit 2))) (.lit 8))
  hiN := .bin .sub .W64 (.var 19) (.var 20)
  wr := [(96, 104), (128, 136), (160, 168), (224, 232), (672, 696), (1472, 1496)]

namespace SpC

/-- The registers and words as a template has them, each a ghost. -/
def regs (l : Held) : List (Reg64 × Sym) := l.map fun x ↦ (x.1, .var x.2)
@[inherit_doc regs] def words (l : HeldW) : List Write := l.map fun x ↦ fw x.1 (.var x.2)

/-- The registers and words as a path has them, with the value `v i` for the ghost `i`. -/
def regsBy (v : Nat → Sym) (l : Held) : List (Reg64 × Sym) := l.map fun x ↦ (x.1, v x.2)
@[inherit_doc regsBy] def wordsBy (v : Nat → Sym) (l : HeldW) : List (Nat × Sym) := l.map fun x ↦ (x.1, v x.2)

/-- RBP and R13 stay as they are. -/
def both : List (Reg64 × Sym) := [(.rbp, .reg .rbp), (.r13, .reg .r13)]

/-- The number of the groups as the code computes it. -/
def vCount : Nat → Sym := fun i ↦ if i = 23 then eightsS else .var i

/-- The same where there is no group: the block's address is `64`. -/
def vNone : Nat → Sym := fun i ↦ if i = 23 then eightsS else if i = 24 then .lit 64 else .var i

variable (C : SpC)

/-- The words of the frame after the first `eq_table`. -/
def lowW : HeldW := [(1472, 22), (1480, 21), (1488, 22)] ++ C.preW

/-- After the first `eq_table`. Region 1 is the GOT slot of `posix_memalign`. -/
def low : Cut2 where
  i := C.i1
  rs := [(17, frameSize), (29, 8)]
  regs := (.rsp, .ptr 0 8) :: regs C.lowR
  words := ⟨1, 0, 8, .label "posix_memalign"⟩ :: words C.lowW
  labels := [(gotLabel "posix_memalign", 1)]
  ro := [1]
  ret := C.ip

/-- After `posix_memalign`, whose block is at 672. -/
def given : Cut2 where
  i := C.ip
  rs := [(17, frameSize)]
  regs := (.rsp, .ptr 0 8) :: (.rax, .var 25) :: regs C.givenR
  words := fw 672 (.var 24) :: words C.midW
  ret := C.ie

/-- **The head of the copy of the low factors**: region 1 is the eight factors of this turn, region 2 the 192 bytes for them. RAX is 160 more than their offset, and RCX the number of the turns that are left. -/
def lanes : Cut2 where
  i := C.head
  rs := [(17, frameSize), (27, 192), (28, 192)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 25), (.rcx, .var 26)] ++ regs C.headR
  words := (List.range 24).map fun i ↦ ⟨1, 8 * i, 8, .var (30 + i)⟩
  aliases := [(.bin .add .W64 (.var 21) (.var 25), 1, 160), (.bin .add .W64 (.var 24) (.var 25), 2, 160)]
  bounds := [alignFactAt 2 0 32]
  ro := [1]

/-- The low factors are copied. -/
def high : Cut2 where
  i := C.hi
  rs := [(17, frameSize)]
  regs := (.rsp, .ptr 0 8) :: regs C.highR
  words := words C.midW
  ret := C.i2

/-! ## What the walks give -/

/-- Whether `x` is zero. -/
def zeroC (x : Sym) : SBool := .cmp .eq .W64 x (.lit 0)

def wLow : List Want :=
  [{ stop := some (.at C.hi), conds := [(zeroC eightsS, true)], regs := both ++ regsBy vNone C.highR, wr := C.wr, words := wordsBy vNone C.midW },
    { call := true, stop := some (.call "posix_memalign" C.ip), conds := [(zeroC eightsS, false)], regs := [(.rdi, .ptr 0 ((672 + 8 : Nat) : Int)), (.rsi, .lit 64), (.rdx, bytesS)] ++ both ++ regsBy vCount C.givenR, wr := C.wr
      words := (672, .lit 0) :: wordsBy vCount C.midW }]

/-- Whether `posix_memalign` gave an error, and whether it gave no block. -/
def errC : SBool := .not (.cmp .eq .W32 (.bin .and .W32 (.var 25) (.var 25)) (.lit 0))
@[inherit_doc errC] def nullC : SBool := zeroC (.bin .and .W64 (.var 24) (.var 24))

/-- The label of the code for a refused allocation. -/
def errL : Label := "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error"

def wGiven : List Want :=
  let e (c : SBool) : Want := { call := true, stop := some (.call errL C.ie), conds := [(c, true)], regs := (.rdi, .lit 64) :: both }
  [e errC, e nullC, { stop := some (.at C.head), conds := [(errC, false)], regs := [(.rax, .lit 160), (.rcx, .var 23)] ++ both ++ regs C.headR }]

/-- The turns that are left after this one. -/
def nextS : Sym := .bin .sub .W64 (.var 26) (.lit 1)

/-- The lanes that a turn writes: the limb `k` of the factor `4 h + j`. -/
def laneW : List (Nat × Nat × Sym) := (List.range 2).flatMap fun h ↦ (List.range 3).flatMap fun k ↦ (List.range 4).map fun j ↦ (2, 96 * h + (32 * k + 8 * j), joinS (.var (30 + (3 * (4 * h + j) + k))))

def wLanes : List Want :=
  let w : Want := { wrR := [(2, 0, 192)], wordsR := laneW }
  [{ w with stop := some (.at C.head), conds := [(.not (zeroC nextS), true)], regs := [(.rax, .bin .add .W64 (.lit 192) (.var 25)), (.rcx, nextS)] ++ both ++ regs C.headR },
    { w with stop := some (.at C.hi), conds := [(.not (zeroC nextS), false)], regs := both ++ regs C.highR }]

def wHigh : List Want :=
  [{ call := true, stop := some (.call ProverX64V3Clmul.Field.MultilinearEqTable.entryLabel C.i2), regs := [(.rdi, .ptr 0 ((672 + 8 : Nat) : Int)), (.rsi, C.hiA), (.rdx, C.hiN)] ++ both ++ regs C.lastR }]

/-- The ghosts of the registers are numbered below `n`, and a call keeps the registers. -/
def below (l : Held) (n : Nat) : Bool := l.all fun x ↦ Nat.ble 18 x.2 && Nat.blt x.2 n && calleeSaved x.1
/-- The ghosts of the words are numbered below `n`, and the words are off the ranges `L`. -/
def belowW (l : HeldW) (n : Nat) (L : List (Nat × Nat)) : Bool := l.all fun x ↦ Nat.ble 18 x.2 && Nat.blt x.2 n && clear L x.1 8 && Nat.ble (x.1 + 8) 3072

/-- **What the kernel checks for a place**: its walks, and that the calls keep what the next cut reads. -/
structure Ok : Prop where
  low : walkOk code jumpTargets C.cuts C.low C.wLow = true ∧ stays C.wr C.wLow = true
  given : walkOk code jumpTargets C.cuts C.given C.wGiven = true ∧ stays C.wr C.wGiven = true
  lanes : walkOk code jumpTargets C.cuts C.lanes C.wLanes = true ∧ stays C.wr C.wLanes = true
  high : walkOk code jumpTargets C.cuts C.high C.wHigh = true ∧ stays C.wr C.wHigh = true
  regs : (below C.lowR 21 && below C.givenR 24 && below C.lastR 25 && (C.headR.all fun x ↦ Nat.ble 18 x.2 && Nat.blt x.2 25) && C.highR.all fun x ↦ Nat.ble 18 x.2 && Nat.blt x.2 25) = true
  words : (belowW C.preW 21 [(1472, 1496)] && belowW C.midW 24 [(672, 680)] && belowW C.lastW 24 [(672, 696)]) = true
  last : C.lastW ⊆ C.midW
  wr : within [(672, 680)] C.wr = true ∧ within [(672, 696)] C.wr = true ∧ within [(1472, 1496)] C.wr = true
  call : (ProverAsm.Bus.X64.Products.Kit.calls.any fun c ↦ c == (C.ip - 1, some "posix_memalign@GOTPCREL")) = true ∧ 0 < C.ip

end SpC

end

end ProverAsm.Bus.X64.Products.Split
