module

public import ProverAsm.Bus.X64.Products.Round.Vert.Cuts
public import ProverAsm.Bus.X64.Products.Defs

/-!
# The vertical fold: the loop over the tasks on one thread, its code

| template | directive | from there |
|---|---|---|
| `ser0` | 7718 | the environment is copied to 1344 and the three messages are zero |
| `serC` | 7774 | the task in RBX is called, with its messages at 672 |
| `serR` | 7780 | the task returned; its messages are added |
-/

namespace ProverAsm.Bus.X64.Products.Vert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Kit
open ProverAsm.Bus.X64.Products.Build (staysB)
open ProverAsm.Bus.X64.Products.Frame (messageOff)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- The word `i` of the three messages. -/
def msgO (i : Nat) : Nat := messageOff.getD i 0

/-- The places of the three messages. -/
def wrM : List (Nat × Nat) := messageOff.map fun o ↦ (o, o + 8)

/-- Ghosts: 20 the number of the tasks, from 21 on the environment's words. -/
def ser0 : Cut2 where
  i := 7718
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.r14, .var 20)]
  words := (List.range 7).map fun i ↦ fw (2128 + 8 * i) (.var (21 + i))

/-- Ghosts: 20 the task, 21 the number of the tasks. -/
def serC : Cut2 where
  i := 7774
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 20), (.r14, .var 21)]
  words := []
  ret := 7780

/-- Ghosts: 20 and 21 as before, from 22 on the messages so far, from 58 on the task's. -/
def serR : Cut2 where
  i := 7780
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 20), (.r14, .var 21)]
  words := ((List.range 36).map fun i ↦ fw (msgO i) (.var (22 + i))) ++ (List.range 36).map fun i ↦ fw (672 + 8 * i) (.var (58 + i))
  bounds := frameBounds [(128, 16)]

/-! ## What the walks give -/

def wSer0 : List Want :=
  [{ dead := true, conds := [(zero (.var 20), true)] },
    { stop := some (.at 7774), conds := [(zero (.var 20), false)], regs := [(.rbp, .reg .rbp), (.rbx, .lit 0), (.r14, .var 20)], wr := (1344, 1400) :: wrM
      words := ((List.range 7).map fun i ↦ (1344 + 8 * i, .var (21 + i))) ++ (List.range 36).map fun i ↦ (msgO i, .lit 0) }]

def wSerC : List Want :=
  [{ call := true, stop := some (.call ProverAsm.Bus.X64.Products.vFoldLabel 7780)
     regs := [(.rbp, .reg .rbp), (.rdi, .ptr 0 ((672 + 8 : Nat) : Int)), (.rsi, .ptr 0 ((1344 + 8 : Nat) : Int)), (.rdx, .var 20), (.rbx, .var 20), (.r14, .var 21)] }]

def wSerR : List Want :=
  let w : Want := { regs := [(.rbp, .reg .rbp), (.rbx, .bin .add .W64 (.var 20) (.lit 1)), (.r14, .var 21)], wr := (128, 144) :: wrM
                    words := (List.range 36).map fun i ↦ (msgO i, .bin .xor .W64 (.var (22 + i)) (.var (58 + i))) }
  let c : SBool := .not (.cmp .eq .W64 (.var 21) (.bin .add .W64 (.var 20) (.lit 1)))
  [{ w with stop := some (.at 7774), conds := [(c, true)] }, { w with stop := some (.at 8350), conds := [(c, false)] }]

end

public section

theorem ser0_ok : walkOk code jumpTargets [7774, 7903] ser0 wSer0 = true ∧ staysB wrV wSer0 = true := by decide +kernel
theorem serC_ok : walkOk code jumpTargets [] serC wSerC = true ∧ staysB wrV wSerC = true := by decide +kernel
theorem serR_ok : walkOk code jumpTargets [7774, 8350] serR wSerR = true ∧ staysB wrV wSerR = true := by decide +kernel

end

end ProverAsm.Bus.X64.Products.Vert
