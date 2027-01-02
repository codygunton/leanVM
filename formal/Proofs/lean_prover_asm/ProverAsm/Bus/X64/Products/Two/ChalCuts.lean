module

public import ProverAsm.Bus.X64.Products.Two.RunsCuts
public meta import ProverAsm.Bus.X64.Products.Two.RunsCuts

/-!
# A step of two levels: the room for the challenges (2665 to 2689 or 2773)

| cut | directive | state |
|---|---|---|
| `atRoom` | 2665 | the number of the rounds is at 2288; `malloc` of a scalar for each |
| `atGiven` | 2674 | its answer |
-/

namespace ProverAsm.Bus.X64.Products.Two

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Kit

set_option Elab.async false

@[expose] public section

/-- **The room for the challenges**: ghost 20 is the number of levels left, ghost 21 the number of rounds, ghost 22 the depth. Region 1 is the GOT slot of `malloc`. -/
def atRoom : Cut2 where
  i := 2665
  rs := [(17, frameSize), (18, 8)]
  regs := [(.rsp, .ptr 0 8), (.r14, .var 20)]
  words := [⟨1, 0, 8, .label "malloc"⟩, fw 2288 (.var 21), fw 2608 (.lit 384307168202282325), fw 120 (.var 22)]
  labels := [(gotLabel "malloc", 1)]
  ro := [1]
  ret := 2674

/-- **`malloc`'s answer** is ghost 23. -/
def atGiven : Cut2 where
  i := 2674
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.r14, .var 20), (.rax, .var 23)]
  words := [fw 2288 (.var 21), fw 120 (.var 22)]
  ret := 8692

/-- **`malloc` was refused.** -/
def atNoRoom : Cut2 where
  i := 2674
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rax, .lit 0)]
  words := []
  ret := 8692

/-! ## What the walks give -/

/-- Too many rounds. -/
def manyC : SBool := .and (.not (.cmp .ult .W64 (.var 21) (.lit 384307168202282325))) (.not (.cmp .eq .W64 (.var 21) (.lit 384307168202282325)))

/-- The bytes for the challenges. -/
def sizeS : Sym := .bin .add .W64 (.bin .mul .W64 (.var 21) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 21) (.lit 8)) (.lit 2))

/-- Whether the step is not from the root. -/
def deepC : SBool := .not (.cmp .eq .W64 (.var 22) (.var 20))

/-- The empty `Vec` with the capacity `c` and the address `a`, and the two next places. -/
def roomW (conds : List (SBool × Bool)) (b : Bool) (c a : Sym) : Want :=
  { stop := some (.at (if b then 2773 else 2689)), conds := (deepC, b) :: conds, regs := both, wr := [(1192, 1200), (2184, 2208)], words := [(2184, c), (2192, a), (2200, .lit 0)] }

def wRoom : List Want :=
  [{ dead := true, conds := [(manyC, true)] }, roomW [(zeroC sizeS, true)] true (.lit 0) (.lit 8), roomW [(zeroC sizeS, true)] false (.lit 0) (.lit 8),
    { call := true, stop := some (.call "malloc" 2674), conds := [(zeroC sizeS, false)], regs := (.rdi, sizeS) :: (.r14, .var 20) :: both }]

def wGiven : List Want := [{ dead := true, conds := [(zeroC (.var 23), true)] }, roomW [] true (.var 21) (.var 23), roomW [] false (.var 21) (.var 23)]

/-- The cuts where a walk stops. -/
def roomCuts : List Nat := [2689, 2773, 8686]

/-- Whether an even number of levels, ghost 23, is left. -/
def evenC : SBool := .cmp .eq .W8 (.bin .and .W8 (.var 23) (.lit 1)) (.lit 0)

/-- From `One.atPar` with an even number. -/
def wEven : List Want := [{ stop := some (.at 2039), regs := [(.rbx, .reg .rbx), (.r14, .var 23)] ++ both }, { dead := true, conds := [(evenC, false)] }]

end

end ProverAsm.Bus.X64.Products.Two
