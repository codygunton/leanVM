module

public import ProverAsm.Bus.X64.Products.Kit.Want
public import ProverAsm.Bus.X64.Products.Kit.PathWant
public import ProverAsm.Bus.X64.Products.One.Walks
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith
public meta import ProverAsm.Bus.X64.Products.Kit.Want
public meta import ProverAsm.Bus.X64.Products.Kit.PathWant
public meta import ProverAsm.Bus.X64.Products.One.Walks
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# A step of two levels: the three trees' first states, `LayerState::new` (x86-64)

From 2039 to the call of `memcpy` (2331). The code is there three times, once for each tree (`New`). It takes the level that the step reads out of the tree's `Vec` of levels, pads it with ones to a multiple of four,
and writes the tree's state to the frame.

| template | directive | from there |
|---|---|---|
| `atTake` | 2039 | the point's `Vec`; the level's number |
| `atH t` | 2053, 2149, 2241 | the level's `Vec` goes to 1472 |
| `atGrown t` | 8612, 8625, 8639 | `do_reserve_and_handle` has returned |
| `atF t c` | 2074, 2170, 2262 | `c` ones are missing |
| `atFill t c` | 2105, 2202, 2294 | they are written |
| `atJ t` | 2121, 2218, 2310 | the state is written |
-/

namespace ProverAsm.Bus.X64.Products.Two

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Kit
open ProverAsm.Bus.X64.Products.One (oneL)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- **The code for one tree**: the directives of its cuts, and the registers of the padded length and of the number of ones that are missing. -/
structure New where
  h : Nat
  f : Nat
  fill : Nat
  j : Nat
  grown : Nat
  rR : Reg64
  rX : Reg64

/-- The three trees'. -/
def new : Nat → New
  | 0 => ⟨2053, 2074, 2105, 2121, 8612, .rbx, .r14⟩
  | 1 => ⟨2149, 2170, 2202, 2218, 8625, .rbx, .r14⟩
  | _ => ⟨2241, 2262, 2294, 2310, 8639, .r15, .rbx⟩

/-- **The start**: ghosts 20 and 21 are the point's capacity and buffer, 22 its length, 23 the number of levels left, 24 the first tree's number of levels, 25 the address of the first `Vec` of levels. -/
def atTake : Cut2 where
  i := 2039
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 22), (.r14, .var 23)]
  words := [fw 80 (.var 20), fw 32 (.var 21), fw 2640 (.var 24), fw 2632 (.var 25)]

/-- **The level's header** is region 1. Ghosts: 20 the address of the `Vec` of levels, 21 three times the level's number, 22 to 24 the level's capacity, buffer and length. -/
def atH (t : Nat) : Cut2 where
  i := (new t).h
  rs := [(17, frameSize), (18, 24)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 20), (.r15, .var 21)]
  words := [⟨1, 0, 8, .var 22⟩, ⟨1, 8, 8, .var 23⟩, ⟨1, 16, 8, .var 24⟩]
  aliases := [(.bin .add .W64 (.var 20) (.bin .mul .W64 (.var 21) (.lit 8)), 1, 0)]
  bounds := frameBounds [(1472, 16)]
  ret := (new t).grown

/-- **The buffer has grown**: ghost 20 is the level's length. -/
def atGrown (t : Nat) : Cut2 where
  i := (new t).grown
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 1488 (.var 20), fw 128 (.var 21), fw 160 (.var 22)]

/-- The address after the stored scalars. -/
def placeS : Sym := .bin .add .W64 (.var 21) (.bin .shl .W64 (.bin .add .W64 (.var 20) (.bin .mul .W64 (.var 20) (.lit 2))) (.lit 3))

/-- **`c` ones are missing**: region 1 is their place, region 2 the constant one; ghosts 20 and 21 are the level's length and buffer. -/
def atF (t c : Nat) : Cut2 where
  i := (new t).f
  rs := [(17, frameSize), (18, 24 * c), (19, 24)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 20), (.r12, .var 20), ((new t).rX, .lit c)]
  words := [fw 1480 (.var 21), ⟨2, 0, 8, .lit 1⟩, ⟨2, 8, 8, .lit 0⟩]
  labels := [(oneL, 2)]
  aliases := [(placeS, 1, 0)]
  ro := [2]

/-- **The ones are written**, all but the last in a loop. -/
def atFill (t c : Nat) : Cut2 where
  i := (new t).fill
  rs := [(17, frameSize), (18, 24 * c), (19, 24)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 20), (.rcx, .ptr 1 0), (.rdx, .lit (c - 1)), ((new t).rX, .lit c)]
  words := [⟨2, 0, 8, .lit 1⟩, ⟨2, 8, 8, .lit 0⟩]
  labels := [(oneL, 2)]
  ro := [2]

/-- **The tree's state is written**: ghosts 20 the padded length, 21 three times the level's number, 22 the width, 23 the number of levels left, 24 and 25 the level's capacity and buffer, 26 the depth, 27 and 28 the number
of levels of the next tree and the address of its `Vec`. Region 1 is the GOT slot of `memcpy`. -/
def atJ (t : Nat) : Cut2 where
  i := (new t).j
  rs := [(17, frameSize), (18, 8)]
  regs := [(.rsp, .ptr 0 8), ((new t).rR, .var 20)] ++ if t = 0 then [(.r15, .var 21)] else if t = 1 then [(.r15, .var 21), (.rdi, .var 22)] else [(.r14, .var 23), (.rdi, .var 22)]
  words := [⟨1, 0, 8, .label "memcpy"⟩, fw 1472 (.var 24), fw 1480 (.var 25), fw 128 (.var 23), fw 120 (.var 26)] ++ if t < 2 then [fw (2664 + 24 * t) (.var 27), fw (2656 + 24 * t) (.var 28)] else []
  labels := [(gotLabel "memcpy", 1)]
  bounds := frameBounds [(1472, 16), (1216, 16), (672, 16)]
  ro := [1]
  ret := 2332

/-- The targets of the jumps, and the starts of the panics. -/
def cuts : List Nat := [2053, 2074, 2089, 2105, 2121, 2149, 2170, 2186, 2202, 2218, 2241, 2262, 2278, 2294, 2310, 9125, 9128, 9131]

/-! ## What the walks give -/

/-- The registers that every walk keeps. -/
def both : List (Reg64 × Sym) := [(.rbp, .reg .rbp), (.r13, .reg .r13)]

/-- The registers that the code for the tree `t` and the trees after it read. -/
def live : Nat → List (Reg64 × Sym)
  | 0 => [(.r15, .reg .r15)]
  | 1 => [(.r15, .reg .r15), (.rdi, .reg .rdi)]
  | _ => [(.r14, .reg .r14), (.rdi, .reg .rdi)]

/-- `live`, where the template `atH` gives R15. -/
def liveH (t : Nat) : List (Reg64 × Sym) := (live t).map fun r ↦ if r.1 = .r15 then (.r15, .var 21) else r

/-- The length as a multiple of four. -/
def roundS : Sym := .bin .and .W64 (.bin .add .W64 (.bin .add .W64 (.lit 3) (.var 24)) (.ite (.cmp .ult .W64 (.var 24) (.lit 1)) (.lit 1) (.lit 0))) (.lit 1152921504606846972)

/-- The number of ones that are missing, and the room for them. -/
def missS : Sym := .bin .sub .W64 roundS (.var 24)
@[inherit_doc missS] def roomS : Sym := .bin .sub .W64 (.var 22) (.var 24)

/-- No scalar is missing; the buffer is too small. -/
def noneC : SBool := .or (.cmp .ult .W64 roundS (.var 24)) (.cmp .eq .W64 roundS (.var 24))
@[inherit_doc noneC] def growC : SBool := .and (.not (.cmp .ult .W64 missS roomS)) (.not (.cmp .eq .W64 missS roomS))

/-- From `atH`: no one is missing; the buffer grows; there is room. -/
def wantsH (t : Nat) : List Want :=
  let p := new t
  let w (wr : List (Nat × Nat)) : Want := { wr := (1472, 1496) :: wr, wrR := [(1, 0, 24)], words := [(1472, .var 22), (1480, .var 23), (1488, .var 24)], wordsR := [(1, 0, .lit 0), (1, 8, .lit 8), (1, 16, .lit 0)] }
  [{ w [] with stop := some (.at p.j), conds := [(noneC, true)], regs := (p.rR, roundS) :: both ++ liveH t },
    { w [(160, 168), (224, 232)] with
      call := true, stop := some (.call ProverAsm.Statement.RawVec.coreReserveSym p.grown), conds := [(growC, true), (noneC, false)]
      regs := [(.rdi, .ptr 0 ((1472 + 8 : Nat) : Int)), (.rsi, .var 24), (.rdx, missS), (.rcx, .lit 8), (.r8, .lit 24), (p.rR, roundS), (p.rX, missS), (.r12, .var 24)] ++ both ++ (liveH t).filter (fun r ↦ r.1 ≠ .rdi ∧ r.1 ≠ .r14)
      words := [(1472, .var 22), (1480, .var 23), (1488, .var 24)] ++ if t = 0 then [] else [(160, .reg .rdi)] },
    { w [] with stop := some (.at p.f), conds := [(growC, false), (noneC, false)], regs := [(.rax, .var 24), (.r12, .var 24), (p.rX, missS), (p.rR, roundS)] ++ both ++ liveH t }]

/-- From `atGrown`. -/
def wantsG (t : Nat) : List Want :=
  let p := new t
  [{ stop := some (.at p.f), regs := [(.rax, .var 20), (.r12, .reg .r12), (p.rX, .reg p.rX), (p.rR, .reg p.rR)] ++ both ++ (if t = 0 then [(.r15, .reg .r15)] else if t = 1 then [(.r15, .reg .r15), (.rdi, .var 22)] else [(.r14, .var 21), (.rdi, .var 22)]) }]

/-- The ones at their place. -/
def onesAt (c : Nat) : List (Nat × Nat × Sym) := (List.range (3 * c)).map fun i ↦ (1, 8 * i, .lit (if i % 3 = 0 then 1 else 0))

/-- From `atF`: one is written, or the loop starts. -/
def wantsF (t c : Nat) : List Want :=
  let p := new t
  if c = 1 then [{ stop := some (.at p.j), regs := (p.rR, .bin .add .W64 (.var 20) (.lit 1)) :: both ++ live t, wrR := [(1, 0, 24)], wordsR := onesAt 1 }]
  else [{ stop := some (.at p.fill), regs := [(.rax, .var 20), (.rcx, placeS), (.rdx, .bin .and .W32 (.un .not .W32 (.un .trunc .W32 (.var 20))) (.lit 3)), (p.rX, .lit c)] ++ both ++ live t }]

/-- From `atFill`. -/
def wantsL (t c : Nat) : List Want :=
  let p := new t
  [{ stop := some (.at p.j), regs := (p.rR, .bin .add .W64 (.bin .sub .W64 (.bin .add .W64 (.lit c) (.var 20)) (.lit 1)) (.lit 1)) :: both ++ live t, wrR := [(1, 0, 24 * c)], wordsR := onesAt c }]

/-- The ranges of the frame that the padding writes. -/
def padL : List (Nat × Nat) := [(1472, 1496), (160, 168), (224, 232)]

/-- The number of the level: two below the number of levels left. Three times that. -/
def lessS : Sym := .bin .add .W64 (.var 23) (.lit 18446744073709551614)
@[inherit_doc lessS] def tripS : Sym := .bin .add .W64 lessS (.bin .mul .W64 lessS (.lit 2))

/-- The level is not one of the `v` levels. -/
def overC (v : Nat) : SBool := .not (.cmp .ult .W64 lessS (.var v))

/-- From `atTake`: the bounds check's panic is not reached. -/
def wantsT : List Want :=
  [{ dead := true, conds := [(overC 24, true)] },
    { stop := some (.at 2053), wr := [(128, 136), (488, 512), (2584, 2592)], regs := [(.rax, .var 25), (.r15, tripS)] ++ both
      words := [(128, .var 23), (488, .var 20), (496, .var 21), (504, .var 22), (2584, lessS)] }]

/-- The state of the tree `t`, as `LayerState::new` writes it: the scalars, no group, no spare group, no run of ones, the width. -/
def madeW (t : Nat) (w : Sym) : List (Nat × Sym) :=
  let o := 672 + 104 * t
  [(o, .var 24), (o + 8, .var 25), (o + 16, .var 20), (o + 24, .lit 0), (o + 32, .lit 64), (o + 40, .lit 0), (o + 48, .lit 0), (o + 56, .lit 64), (o + 64, .lit 0), (o + 72, .lit 0), (o + 80, .lit 8), (o + 88, .lit 0), (o + 96, w)]

/-- The number of rounds, and the width `2` to it. -/
def rowsS : Sym := .bin .sub .W64 (.var 26) (.var 23)
@[inherit_doc rowsS] def widS : Sym := .bin .shl .W64 (.lit 1) rowsS

/-- The ranges that the code from `atJ` writes. -/
def madeL (t : Nat) : List (Nat × Nat) := [(1216, 1240), (1488, 1496), (672 + 104 * t, 776 + 104 * t)] ++ if t = 0 then [(2288, 2296)] else []

/-- From `atJ`: the next tree's code, or the call of `memcpy` for the three states. -/
def wantsJ (t : Nat) : List Want :=
  if t = 2 then [{ call := true, stop := some (.call "memcpy" 2332), wr := madeL t, regs := [(.rdi, .ptr 0 ((1808 + 8 : Nat) : Int)), (.rsi, .ptr 0 ((672 + 8 : Nat) : Int)), (.rdx, .lit 312), (.r14, .var 23)] ++ both, words := madeW t (.var 22) }]
  else
    [{ dead := true, conds := [(overC 27, true)] },
      { stop := some (.at (new (t + 1)).h), wr := madeL t
        regs := [(.rax, .var 28), (.r15, .var 21), (.rdi, if t = 0 then widS else .var 22)] ++ both ++ if t = 1 then [(.r14, .var 23)] else []
        words := madeW t (if t = 0 then widS else .var 22) ++ if t = 0 then [(2288, rowsS)] else [] }]

end

end ProverAsm.Bus.X64.Products.Two
