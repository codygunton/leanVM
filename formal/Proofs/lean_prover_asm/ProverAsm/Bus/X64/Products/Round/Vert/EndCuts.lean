module

public import ProverAsm.Bus.X64.Products.Round.Vert.Cuts

/-!
# The vertical fold: its end, the code

| template | directive | from there |
|---|---|---|
| `vecFree` | 8350, 8356, 8362, 8368 | the three coarsened runs and the list of the tasks are freed |
| `swap t` | 8374, 8408, 8441 | the tree's new groups take the place of the old ones, which are the spare ones now; its scalars are freed |
| `empty t` | 8388, 8421, 8454 | the tree has no scalars and half the rows; its runs are coarsened |
| `vecFree` | 8398, 8431, 8464 | the old runs are freed |
| `runs t` | 8402, 8435, 8468 | the new runs are the tree's |
-/

namespace ProverAsm.Bus.X64.Products.Vert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Kit
open ProverAsm.Bus.X64.Products.Build (staysB)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- **The `Vec` at `o` of the frame is freed**, if it has a block; `n` is next. Ghosts: 20 its capacity, 21 its address. Region 1 is the GOT slot of `free`. -/
def vecFree (i o n : Nat) : Cut2 where
  i := i
  rs := [(17, frameSize), (18, 8)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw o (.var 20), fw (o + 8) (.var 21), ⟨1, 0, 8, .label "free"⟩]
  labels := [(gotLabel "free", 1)]
  ro := [1]
  ret := n

def swapI (t : Nat) : Nat := [8374, 8408, 8441, 8474].getD t 0
def emptyI (t : Nat) : Nat := [8388, 8421, 8454].getD t 0
def backI (t : Nat) : Nat := [8398, 8431, 8464].getD t 0
def runsI (t : Nat) : Nat := [8402, 8435, 8468].getD t 0

/-- The place of the state of the tree `t`. -/
abbrev trO (t : Nat) : Nat := 1808 + 104 * t

/-- Ghosts: 20 and 21 the scalars' capacity and address, 22 to 27 the six words of the groups and of the spare ones. -/
def swap (t : Nat) : Cut2 where
  i := swapI t
  rs := [(17, frameSize), (18, 8)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw (trO t) (.var 20), fw (trO t + 8) (.var 21), fw (trO t + 24) (.var 22), fw (trO t + 32) (.var 23), fw (trO t + 40) (.var 24), fw (trO t + 48) (.var 25), fw (trO t + 56) (.var 26), fw (trO t + 64) (.var 27), ⟨1, 0, 8, .label "free"⟩]
  labels := [(gotLabel "free", 1)]
  ro := [1]
  ret := emptyI t

/-- Ghosts: 20 and 21 the runs' address and length, 22 the rows. -/
def empty (t : Nat) : Cut2 where
  i := emptyI t
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw (trO t + 80) (.var 20), fw (trO t + 88) (.var 21), fw (trO t + 96) (.var 22)]
  ret := backI t

/-- Ghosts: 20 to 22 the new runs' `Vec`. -/
def runs (t : Nat) : Cut2 where
  i := runsI t
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 672 (.var 20), fw 680 (.var 21), fw 688 (.var 22)]

/-! ## What the walks give -/

def nilC (a : Sym) : SBool := .cmp .eq .W64 a (.lit 0)

def wFree (n : Nat) : List Want :=
  [{ stop := some (.at n), conds := [(nilC (.var 20), true)], regs := [(.rbp, .reg .rbp)] },
    { call := true, stop := some (.call "free" n), conds := [(nilC (.var 20), false)], regs := [(.rbp, .reg .rbp), (.rdi, .var 21)] }]

def wSwap (t : Nat) : List Want :=
  let w : Want := { regs := [(.rbp, .reg .rbp)], wr := [(trO t + 24, trO t + 72)]
                    words := [(trO t + 24, .var 25), (trO t + 32, .var 26), (trO t + 40, .var 27), (trO t + 48, .var 22), (trO t + 56, .var 23), (trO t + 64, .var 24)] }
  [{ w with stop := some (.at (emptyI t)), conds := [(nilC (.var 20), true)] }, { w with call := true, stop := some (.call "free" (emptyI t)), conds := [(nilC (.var 20), false)], regs := [(.rbp, .reg .rbp), (.rdi, .var 21)] }]

def wEmpty (t : Nat) : List Want :=
  [{ call := true, stop := some (.call "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3gkr7coarsen" (backI t)), regs := [(.rbp, .reg .rbp), (.rdi, .ptr 0 ((672 + 8 : Nat) : Int)), (.rsi, .var 20), (.rdx, .var 21)]
     wr := [(trO t, trO t + 24), (trO t + 96, trO t + 104)], words := [(trO t, .lit 0), (trO t + 8, .lit 8), (trO t + 16, .lit 0), (trO t + 96, .bin .shr .W64 (.var 22) (.lit 1))] }]

def wRuns (t : Nat) : List Want :=
  [{ stop := some (.at (swapI (t + 1))), regs := [(.rbp, .reg .rbp)], wr := [(trO t + 72, trO t + 96)], words := [(trO t + 72, .var 20), (trO t + 80, .var 21), (trO t + 88, .var 22)] }]

/-- The four `Vec`s that are freed first: the directive and the place. -/
def drops : List (Nat × Nat) := [(8350, 992), (8356, 1016), (8362, 1040), (8368, 648)]

end

public section

theorem drop_ok : ∀ x ∈ drops, walkOk code jumpTargets [x.1 + 6] (vecFree x.1 x.2 (x.1 + 6)) (wFree (x.1 + 6)) = true ∧ staysB wrV (wFree (x.1 + 6)) = true := by decide +kernel
theorem swap_ok : ∀ t < 3, walkOk code jumpTargets [emptyI t] (swap t) (wSwap t) = true ∧ staysB wrV (wSwap t) = true := by decide +kernel
theorem empty_ok : ∀ t < 3, walkOk code jumpTargets [] (empty t) (wEmpty t) = true ∧ staysB wrV (wEmpty t) = true := by decide +kernel
theorem back_ok : ∀ t < 3, walkOk code jumpTargets [runsI t] (vecFree (backI t) (trO t + 72) (runsI t)) (wFree (runsI t)) = true ∧ staysB wrV (wFree (runsI t)) = true := by decide +kernel
theorem runs_ok : ∀ t < 3, walkOk code jumpTargets [swapI (t + 1)] (runs t) (wRuns t) = true ∧ staysB wrV (wRuns t) = true := by decide +kernel

end

end ProverAsm.Bus.X64.Products.Vert
