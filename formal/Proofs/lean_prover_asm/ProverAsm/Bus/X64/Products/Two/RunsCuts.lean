module

public import ProverAsm.Bus.X64.Products.Two.Cuts
public import ProverAsm.Contract.Bus.Callees
public meta import ProverAsm.Bus.X64.Products.Two.Cuts

/-!
# A step of two levels: the loops that carry a tree's runs of ones to the step's level (2341 to 2665)

`coarsen(ones, n)` is inlined once for each tree, always with the same directives and with other registers. `Co` is one such place; `co` has the three.

| cut | place | state |
|---|---|---|
| `h`, `he` | `head` | no run is kept yet; a run is left, or none |
| `ok`, `null` | `ret1` | `malloc` of four runs returned, or was refused |
| `l`, `le` | `loop` | some runs are kept; a run is left, or none |
| `p`, `gr` | `push` | a run is to be kept; the `Vec` has room, or is full |
| `r`, `rz` | `ret2` | `realloc` returned, or was refused |
| `fin` | `fin` | the `Vec` is complete; it goes into the tree's state |
-/

namespace ProverAsm.Bus.X64.Products.Two

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Bus.X64.Products.Kit
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- One place of the loops: its directives, its registers, the frame's word for the runs' end. -/
structure Co where
  head : Nat
  ret1 : Nat
  loop : Nat
  push : Nat
  ret2 : Nat
  fin : Nat
  /-- The head of what comes after it. -/
  nxt : Nat
  /-- The next run, and the run after it. -/
  next : Reg64
  after : Reg64
  /-- The first kept run's lower bound. -/
  lo1 : Reg64
  len : Reg64
  /-- The shift and its mask in the second loop. -/
  sh : Reg64
  ma : Reg64
  cap : Reg64
  oEnd : Nat
  /-- The register that has the runs' end in the second loop, if there is one. -/
  rEnd : Option Reg64
  sym : Label

/-- The three places. -/
def co : Nat → Co
  | 0 => ⟨2341, 2358, 2366, 2379, 2402, 2426, 2446, .r15, .r14, .r14, .r9, .rsi, .rdi, .r15, 2928, none, "realloc"⟩
  | 1 => ⟨2446, 2463, 2473, 2486, 2511, 2536, 2556, .r14, .r15, .r15, .r9, .rsi, .rdi, .r14, 2600, some .rcx, rustReallocLabel⟩
  | _ => ⟨2556, 2573, 2583, 2597, 2622, 2648, 2665, .r14, .r15, .r15, .rdi, .rcx, .rdx, .r14, 2920, none, rustReallocLabel⟩

/-- The cuts where a walk stops. The last is the capacity panic; the three before it are the calls of `__rust_alloc` for an empty `Vec`. None of the four is reached. -/
def runCuts : List Nat := [2341, 2366, 2379, 2426, 2446, 2473, 2486, 2536, 2556, 2583, 2597, 2648, 2665, 2403, 2512, 2623, 8724]

/-- The frame's words that the loops keep: the shift, ghost 21, its mask, ghost 22, and the runs' end, ghost 20. -/
def keptW (C : Co) : List Write := [fw 160 (.var 21), fw 224 (.var 22), fw C.oEnd (.var 20)]

/-- **The first loop's head with a run left** in region 1, its bounds ghosts 23 and 24. The bytes that are left are ghost 25. Region 2 is the GOT slot of `malloc`. -/
def atRun (C : Co) : Cut2 where
  i := C.head
  rs := [(17, frameSize), (18, 16), (19, 8)]
  regs := [(.rsp, .ptr 0 8), (.rcx, .ptr 1 0), (.rax, .var 25), (.rsi, .var 21), (.rdi, .var 22)]
  words := [⟨1, 0, 8, .var 23⟩, ⟨1, 8, 8, .var 24⟩, ⟨2, 0, 8, .label "malloc"⟩]
  labels := [(gotLabel "malloc", 2)]
  ro := [1, 2]
  ret := C.ret1

/-- **No run is left** in the first loop: none was kept. -/
def atNone (C : Co) : Cut2 where
  i := C.head
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rax, .lit 0), (.rsi, .var 21), (.rdi, .var 22)]
  words := []

/-- **`malloc` returned** the block in region 1. The kept run is ghosts 30 and 31, the next run ghost 26. -/
def atOk (C : Co) : Cut2 where
  i := C.ret1
  rs := [(17, frameSize), (18, 64)]
  regs := [(.rsp, .ptr 0 8), (.rax, .ptr 1 0), (C.lo1, .var 30), (.r12, .var 31), (C.next, .var 26)]
  words := keptW C
  ret := 8692

/-- **`malloc` was refused.** -/
def atNull (C : Co) : Cut2 where
  i := C.ret1
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rax, .lit 0)]
  words := []
  ret := 8692

/-- The registers that the second loop keeps: the block ghost 27, the number of the kept runs ghost 28, the capacity ghost 29. -/
def vecR (C : Co) : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rax, .var 27), (C.len, .var 28), (.r8, .var 29), (C.sh, .var 21), (C.ma, .var 22)] ++ C.rEnd.toList.map fun r ↦ (r, .var 20)

/-- **The second loop's head with a run left.** -/
def atLoop (C : Co) : Cut2 where
  i := C.loop
  rs := [(17, frameSize), (18, 16)]
  regs := (C.next, .ptr 1 0) :: vecR C
  words := [⟨1, 0, 8, .var 23⟩, ⟨1, 8, 8, .var 24⟩] ++ keptW C
  ro := [1]

/-- **The second loop's head with no run left.** -/
def atEnd (C : Co) : Cut2 where
  i := C.loop
  rs := [(17, frameSize)]
  regs := (C.next, .var 20) :: vecR C
  words := keptW C

/-- The place of the run that comes next in the `Vec`. -/
def slotA : List (Sym × Nat × Int) := [(.bin .add .W64 (.var 27) (.bin .shl .W64 (.var 28) (.lit 4)), 1, 0)]

/-- **A run to keep**, ghosts 30 and 31, and room for it in region 1. -/
def atPush (C : Co) : Cut2 where
  i := C.push
  rs := [(17, frameSize), (18, 16)]
  regs := [(C.after, .var 26), (.rbx, .var 30), (.r12, .var 31)] ++ vecR C
  words := keptW C
  aliases := slotA
  ret := C.ret2

/-- **A run to keep, and no room for it.** Region 1 is the GOT slot of `realloc`. -/
def atFull (C : Co) : Cut2 where
  i := C.push
  rs := [(17, frameSize), (18, 8)]
  regs := [(C.after, .var 26), (.rbx, .var 30), (.r12, .var 31), (.rsp, .ptr 0 8), (.rax, .var 27), (C.len, .var 28), (.r8, .var 28)]
  words := [⟨1, 0, 8, .label "realloc"⟩]
  labels := [(gotLabel "realloc", 1)]
  ro := [1]
  ret := C.ret2

/-- What the call of `realloc` keeps: the new capacity is ghost 29. -/
def growR (C : Co) : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (C.after, .var 26), (.rbx, .var 30), (.r12, .var 31), (C.cap, .var 29)]

/-- **`realloc` returned** the block at ghost 27, with room in region 1. -/
def atGrew (C : Co) : Cut2 where
  i := C.ret2
  rs := [(17, frameSize), (18, 16)]
  regs := (.rax, .var 27) :: growR C
  words := fw 56 (.var 28) :: keptW C
  aliases := slotA
  ret := 8732

/-- **`realloc` was refused.** -/
def atStuck (C : Co) : Cut2 where
  i := C.ret2
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rax, .lit 0)]
  words := []
  ret := 8732

/-- **The `Vec` is complete**: it goes into the state of the tree `t`, which has no run yet. -/
def atFin (t : Nat) : Cut2 where
  i := (co t).fin
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 27), ((co t).len, .var 28), (.r8, .var 29)] ++ if t < 2 then [(.rsi, .var 21), (.rdi, .var 22)] else []
  words := [fw (1880 + 104 * t) (.lit 0)] ++ if t < 2 then [fw (2896 - 8 * t) (.var 23), fw ([480, 632].getD t 0) (.var 24)] else [fw 128 (.var 23)]

/-- **The shift**, from the number of levels left, ghost 20: ghosts 23 and 24 are the bytes and the address of the first tree's runs. -/
def atShift : Cut2 where
  i := 2332
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.r14, .var 20)]
  words := [fw 2904 (.var 23), fw 1720 (.var 24)]

/-! ## What the walks give -/

/-- A run at the step's level: the first bound divided and rounded up, the second rounded down. -/
def loS : Sym := .bin .sub .W64 (.bin .sub .W64 (.bin .shr .W64 (.var 23) (.var 21)) (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 (.bin .and .W64 (.un .not .W64 (.var 22)) (.var 23)) (.lit 1)) (.lit 1) (.lit 0))
@[inherit_doc loS] def hiS : Sym := .bin .shr .W64 (.var 24) (.var 21)

/-- Whether it is empty. -/
def skipC : SBool := .not (.cmp .ult .W64 loS hiS)

/-- Whether the word `x` is zero, as `test` has it. -/
def zeroC (x : Sym) : SBool := .cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)

/-- The registers at the second loop's head, with the next run at `q`, the `Vec`'s address `a`, its length `n` and its capacity `c`. -/
def loopR (C : Co) (q a n c : Sym) : List (Reg64 × Sym) := [(C.next, q), (.rax, a), (C.len, n), (.r8, c), (C.sh, .var 21), (C.ma, .var 22)] ++ (C.rEnd.toList.map fun r ↦ (r, .var 20)) ++ both

def wRun (C : Co) : List Want :=
  [{ dead := true, conds := [(zeroC (.var 25), true)] },
    { stop := some (.at C.head), conds := [(skipC, true)], regs := [(.rcx, .ptr 1 16), (.rax, .bin .add .W64 (.lit 18446744073709551600) (.var 25)), (.rsi, .var 21), (.rdi, .var 22)] ++ both },
    { call := true, stop := some (.call "malloc" C.ret1), conds := [(skipC, false)], regs := [(.rdi, .lit 64), (C.lo1, loS), (.r12, hiS), (C.next, .ptr 1 16)] ++ both }]

/-- The end, with the `Vec`'s capacity `c`, its address `a` and its length `n`. -/
def finR (C : Co) (a n c : Sym) : List (Reg64 × Sym) := [(.rax, a), (C.len, n), (.r8, c)] ++ both

def wNone (C : Co) : List Want := [{ stop := some (.at C.fin), regs := (if C.sh = .rsi then [(.rsi, .var 21), (.rdi, .var 22)] else []) ++ finR C (.lit 8) (.lit 0) (.lit 0) }]

/-- The leaf where the run is stored. -/
def stored (C : Co) (conds : List (SBool × Bool)) (q a n c : Sym) : Want := { stop := some (.at C.loop), conds := conds, regs := loopR C q a n c, wrR := [(1, 0, 16)], wordsR := [(1, 0, .var 30), (1, 8, .var 31)] }

def wOk (C : Co) : List Want := [{ dead := true, conds := [(zeroC (.ptr 1 0), true)] }, stored C [] (.var 26) (.ptr 1 0) (.lit 1) (.lit 4)]

/-- The label of the code for a refused allocation. -/
def errL : Label := "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error"

def wNull : List Want := [{ call := true, stop := some (.call errL 8692), regs := (.rdi, .lit 8) :: both, wr := [(1184, 1192)] }]

def wLoop (C : Co) : List Want :=
  [{ dead := true, conds := [(.cmp .eq .W64 (.ptr 1 0) (.var 20), true)] }, { stop := some (.at C.loop), conds := [(skipC, true)], regs := loopR C (.ptr 1 16) (.var 27) (.var 28) (.var 29) },
    { stop := some (.at C.push), conds := [(skipC, false)]
      regs := [(C.after, .ptr 1 16), (.rbx, loS), (.r12, hiS), (.rax, .var 27), (C.len, .var 28), (.r8, .var 29), (C.sh, .var 21), (C.ma, .var 22)] ++ (C.rEnd.toList.map fun r ↦ (r, .var 20)) ++ both }]

def wEnd (C : Co) : List Want := [{ stop := some (.at C.fin), regs := [(C.sh, .var 21), (C.ma, .var 22)] ++ finR C (.var 27) (.var 28) (.var 29) }, { dead := true, conds := [(.cmp .eq .W64 (.var 20) (.var 20), false)] }]

/-- Whether the `Vec` has room. -/
def roomC (c : Sym) : SBool := .not (.cmp .eq .W64 (.var 28) c)

def wPush (C : Co) : List Want := [stored C [] (.var 26) (.var 27) (.bin .add .W64 (.var 28) (.lit 1)) (.var 29), { dead := true, conds := [(roomC (.var 29), false)] }]

/-- The doubled capacity, and the new one, which is four at least. -/
def twiceS : Sym := .ite (zeroC (.var 28)) (.lit 1) (.bin .add .W64 (.var 28) (.var 28))
@[inherit_doc twiceS] def capS : Sym := .ite (.not (.cmp .ult .W64 twiceS (.lit 5))) twiceS (.lit 4)

/-- The greatest capacity. R13 has the one after it. -/
def maxS : Sym := .bin .add .W64 (.reg .r13) (.lit 18446744073709551615)

/-- Whether the doubled capacity is above the greatest one. -/
def tooC : SBool := .and (.not (.cmp .ult .W64 twiceS maxS)) (.not (.cmp .eq .W64 twiceS maxS))

def wFull (C : Co) : List Want :=
  [{ dead := true, conds := [(roomC (.var 28), true)] }, { dead := true, conds := [(tooC, true)] }, { dead := true, conds := [(zeroC (.var 28), true)] },
    { call := true, stop := some (.call C.sym C.ret2), wr := [(40, 64), (96, 104)], words := [(56, .var 28)]
      regs := [(.rdi, .var 27), (C.after, .var 26), (.rbx, .var 30), (.r12, .var 31), (C.cap, capS)] ++ both ++
        if C.rEnd = none ∧ C.cap = .r15 then [(.rsi, .bin .shl .W64 capS (.lit 4))] else [(.rsi, .bin .shl .W64 (.var 28) (.lit 4)), (.rdx, .lit 8), (.rcx, .bin .shl .W64 capS (.lit 4))] }]

def wGrew (C : Co) : List Want := [{ dead := true, conds := [(zeroC (.var 27), true)] }, stored C [] (.var 26) (.var 27) (.bin .add .W64 (.var 28) (.lit 1)) (.var 29)]

def wStuck : List Want := [{ call := true, stop := some (.call errL 8732), regs := (.rdi, .lit 8) :: both, wr := [(640, 648), (672, 680), (1472, 1480)] }]

def wFin (t : Nat) : List Want :=
  [{ stop := some (.at (co t).nxt), wr := [(1880 + 104 * t, 1904 + 104 * t)], words := [(1880 + 104 * t, .var 29), (1888 + 104 * t, .var 27), (1896 + 104 * t, .var 28)]
     regs := both ++ if t < 2 then [(.rax, .var 23), (.rcx, .var 24), (.rsi, .var 21), (.rdi, .var 22)] else [(.r14, .var 23)] }]

/-- The shift as the code computes it, and its mask. -/
def shiftS : Sym := .bin .and .W32 (.un .trunc .W32 (.var 20)) (.lit 62)
@[inherit_doc shiftS] def maskS : Sym := .bin .shl .W64 (.lit 18446744073709551615) shiftS

def wShift : List Want := [{ stop := some (.at 2341), wr := [(160, 168), (224, 232)], words := [(160, shiftS), (224, maskS)], regs := [(.rax, .var 23), (.rcx, .var 24), (.rsi, shiftS), (.rdi, maskS)] ++ both }]

/-- The ranges that the loops for the tree `t` write. -/
def runL (t : Nat) : List (Nat × Nat) := [(40, 64), (96, 104), (1880 + 104 * t, 1904 + 104 * t)]

end

end ProverAsm.Bus.X64.Products.Two
