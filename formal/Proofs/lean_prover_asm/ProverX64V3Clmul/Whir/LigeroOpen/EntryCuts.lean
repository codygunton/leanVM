module

public import ProverX64V3Clmul.Whir.LigeroOpen.Cuts
public import ProverX64V3Clmul.Whir.Open.HeapWalk.Calls
public meta import ProverX64V3Clmul.Whir.LigeroOpen.Cuts
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# `LigeroWitness::open`: the cuts from the entry to the call of `rows`

`c0` the entry, `c16` the return of `CutTree::group_positions`, `c26` the call of `rows`.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.Whir.LigeroWitnessOpen (code)

set_option Elab.async false

@[expose] public section

/-- The cuts' common part at the entry: no register is saved. -/
def Le : Lay := { L with words := [⟨0, 656, 8, .var 16⟩, ⟨1, 0, 8, .label "malloc"⟩, ⟨2, 0, 8, .label "free"⟩, ⟨3, 0, 8, .label "memcpy"⟩] }

def c0 : Cut2 := Le.cut 0 [(4, 176)] [] [] [(.rsp, .ptr 0 656), (.rbx, .var 1), (.rbp, .var 7), (.r12, .var 12), (.r13, .var 13), (.r14, .var 14), (.r15, .var 15), (.rdi, .var 5), (.rsi, .var 4), (.rdx, .var 3), (.rcx, .var 2)]
  [⟨4, 144, 8, .var 28⟩] (aliases := [(.var 4, 4, 0)]) (ret := 16)

def c16 : Cut2 := L.cut 16 [] [] [] [(.rsp, .ptr 0 8), (.r15, .var 4), (.r14, .var 2), (.r13, .var 3)] [fw 152 (.var 28), fw 280 (.var 23), fw 288 (.var 22), fw 296 (.var 24)]

def c26 : Cut2 := L.cut 26 [] [] [] [(.rsp, .ptr 0 8), (.r15, .var 4), (.r14, .var 2), (.r13, .var 3), (.rbp, .var 22), (.rdi, .ptr 0 264), (.rsi, .bin .add .W64 (.var 4) (.lit 72)), (.rdx, .var 4), (.rcx, .lit 8), (.r8, .lit 0), (.r9, .var 22)]
  [fw 0 (.var 24), fw 72 (.var 24), fw 152 (.var 28), fw 280 (.var 23), fw 288 (.var 22)] (ret := 27)

sym_walk w0 := run code [] [16] c0.i c0.S
sym_walk w16 := run code [] [26] c16.i c16.S
sym_walk w26 := run code [] [27] c26.i c26.S

def m0 : List (Nat × Nat × Nat) := [(0, 288, 23), (0, 296, 22), (0, 304, 24)]

theorem e0 : callC 656 [] [] c0 c16 w0.S0 [] [(0, 288, 312)] m0 = true := by decide +kernel
theorem r0 : w0.S0.reg .rsp = some (.ptr 0 0) ∧ w0.S0.reg .rdi = some (.ptr 0 288) ∧ w0.S0.reg .rsi = some (.var 28) ∧ w0.S0.reg .rdx = some (.var 3) ∧ w0.S0.reg .rcx = some (.var 2) := by decide +kernel
theorem e16 : edgeC 656 [] c16 c26 w16.S0 = true := by decide +kernel
/-- What `rows` is called with. -/
theorem r26 : w26.S0.reg .rsp = some (.ptr 0 0) ∧ w26.S0.reg .rdi = some (.ptr 0 264) ∧ w26.S0.reg .rsi = some (.bin .add .W64 (.var 4) (.lit 72)) ∧ w26.S0.reg .rdx = some (.var 4) ∧ w26.S0.reg .rcx = some (.lit 8) ∧
    w26.S0.reg .r8 = some (.lit 0) ∧ w26.S0.reg .r9 = some (.var 22) ∧ w26.S0.reg .r15 = some (.var 4) ∧ w26.S0.reg .r14 = some (.var 2) ∧ w26.S0.reg .r13 = some (.var 3) ∧ w26.S0.reg .rbp = some (.var 22) := by decide +kernel
/-- The call writes no known word. -/
theorem k26 : c26.words.all (fun w ↦ w.n == 8 && (List.range 8).all fun i ↦ (findWrite w.r (w.off + i) w26.S0.mem).isNone) = true := by decide +kernel

end

end ProverX64V3Clmul.Whir.LigeroOpen
