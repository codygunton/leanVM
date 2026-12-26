module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.EraseLeaves
public meta import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.EraseLeaves
public meta import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.States
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `Mem::spread` (x86-64): the leaves of the entry, the loop's head, the free and the ends

- `wEnt` (`0`): the six pushes, `malloc(4)` through its GOT slot; `wNull`, `wAlloc` (`14`): null
  to `handle_alloc_error`, else the stack `[c]` (capacity `1` at `24(%rsp)`, the pointer at `32`),
  `out` at `48`, `v`'s lanes at `88`, `80`, `72`, RBP `1`, to the pop (`34`);

- `wHead` (`29`): RAX the stack's pointer (`8(%rsp)`); to `222` on an empty stack, else `34`;
- `wFree` (`215`): `free` of the moved `Vec` (its pointer at `16(%rsp)`) through its GOT slot,
  unless of capacity `0`; `wFreed` (`221`): back to `29`;
- `wOk` (`222`): `-1` at the result, the pushed registers popped; `ret`, or a tail call of `free`
  of the stack (its pointer at `32(%rsp)`) unless of capacity `0`;
- `wErr` (`238`): the error copied to the result; `free` of the moved `Vec` unless of capacity `0`;
  `wErrEnd` (`253`): the pushed registers popped; `ret`, or the tail call of `free` of the stack.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Execute.MemSpread

set_option Elab.async false

public section

sym_walk wEnt := run code (jumpTable code) cuts 0 entS
sym_walk wNull := run code (jumpTable code) cuts 14 nullS
sym_walk wAlloc := run code (jumpTable code) cuts 14 allocS
sym_walk wFree := run code (jumpTable code) cuts 215 freeS
sym_walk wFreed := run code (jumpTable code) cuts 221 plainS
sym_walk wHead := run code (jumpTable code) cuts 29 plainS
sym_walk wOk := run code (jumpTable code) cuts 222 outS

end

@[expose] public section

/-- The pushed registers' frame slots. -/
def pushSlots : List (Reg64 × Nat) :=
  [(.rbx, 304), (.r12, 312), (.r13, 320), (.r14, 328), (.r15, 336), (.rbp, 344)]

/-- The writes hold the pushed registers at their slots. -/
def pushesOk (ws : List Write) : Bool :=
  pushSlots.all fun p ↦ (List.range 8).all fun i ↦ findWrite 0 (p.2 + i) ws == some (.reg p.1, i)

/-- The frame's writes are below `lim`. -/
def frameBelow (ws : List Write) (lim : Nat) : Bool := ws.all fun w ↦ w.r == 0 && decide (w.off + w.n ≤ lim)

/-- The allocation's test, `RAX` null. -/
def nullTest : SBool := .cmp .eq .W64 (.bin .and .W64 (.ptr 3 0) (.ptr 3 0)) (.lit 0)

/-- The stack `[c]`'s frame writes and its cell. -/
def allocW : List Write :=
  [⟨0, 80, 8, .load 2 16 8⟩, ⟨0, 88, 8, .load 2 8 8⟩, ⟨0, 96, 8, .load 2 0 8⟩, ⟨0, 40, 8, .ptr 3 0⟩,
    ⟨0, 32, 8, .lit 1⟩, ⟨3, 0, 4, .un .trunc .W32 (.reg .rbp)⟩, ⟨0, 56, 8, .reg .rbx⟩]

theorem wEnt_eq : run code (jumpTable code) cuts 0 entS = some [⟨[], wEnt.S0, .callAt (.load 3 0 8) 14⟩] := by
  rw [wEnt]

theorem wEnt_S0 : wEnt.S0.reg .rsp = some (.ptr 0 0) ∧ wEnt.S0.reg .rbx = some (.reg .rdi) ∧
    wEnt.S0.reg .rbp = some (.un .trunc .W32 (.reg .rdx)) ∧ wEnt.S0.reg .rdi = some (.lit 4) ∧
    wEnt.S0.reg .r12 = some (.ptr 1 0) ∧ wEnt.S0.reg .r15 = some (.ptr 2 0) ∧
    frameBelow wEnt.S0.mem 352 = true ∧ pushesOk wEnt.S0.mem = true := by
  decide +kernel

theorem wNull_eq : run code (jumpTable code) cuts 14 nullS = some
    [⟨[], wNull.S0, .call "_RNvNtCsgFX3jaOk65H_5alloc5alloc18handle_alloc_error" 276⟩] := by
  rw [wNull]

theorem wAlloc_eq : run code (jumpTable code) cuts 14 allocS = some
    [⟨[(nullTest, true)], wAlloc.S0, .call "_RNvNtCsgFX3jaOk65H_5alloc5alloc18handle_alloc_error" 276⟩,
     ⟨[(nullTest, false)], wAlloc.S1, .at 34⟩] := by
  rw [wAlloc]
  rfl

theorem wAlloc_S1 : bodyOk wAlloc.S1 = true ∧ wAlloc.S1.reg .rax = some (.ptr 3 0) ∧
    wAlloc.S1.reg .rbp = some (.lit 1) ∧ wAlloc.S1.mem = allocW := by
  decide +kernel

/-- The registers `Mem::spread` pushes, popped from their frame slots. -/
def popsOk (S : SState) : Bool :=
  S.reg .rbx == some (.load 0 304 8) && S.reg .r12 == some (.load 0 312 8) &&
    S.reg .r13 == some (.load 0 320 8) && S.reg .r14 == some (.load 0 328 8) &&
    S.reg .r15 == some (.load 0 336 8) && S.reg .rbp == some (.load 0 344 8)

theorem wHead_S0 : bodyOk wHead.S0 = true ∧ wHead.S0.mem = [] ∧ keepsAll wHead.S0 [.rbp] = true ∧
    wHead.S0.reg .rax = some (.load 0 16 8) := by
  decide +kernel

theorem wFree_S0 : bodyOk wFree.S0 = true ∧ wFree.S0.mem = [] ∧ keepsAll wFree.S0 [.rbp] = true := by
  decide +kernel

theorem wFree_S1 : wFree.S1.reg .rsp = some (.ptr 0 0) ∧ wFree.S1.reg .r12 = some (.ptr 1 0) ∧
    wFree.S1.reg .r15 = some (.ptr 2 0) ∧ wFree.S1.reg .rdi = some (.load 0 24 8) ∧
    keepsAll wFree.S1 [.rbp] = true ∧ wFree.S1.mem = [⟨0, 0, 8, .retAddr⟩] := by
  decide +kernel

theorem wFreed_S0 : bodyOk wFreed.S0 = true ∧ wFreed.S0.mem = [] ∧
    keepsAll wFreed.S0 [.rbp] = true := by
  decide +kernel

theorem wOk_S0 : popsOk wOk.S0 = true ∧ wOk.S0.reg .rsp = some (.ptr 0 360) ∧
    wOk.S0.mem = [⟨3, 0, 8, .lit 18446744073709551615⟩] := by
  decide +kernel

theorem wOk_S1 : popsOk wOk.S1 = true ∧ wOk.S1.reg .rsp = some (.ptr 0 352) ∧
    wOk.S1.reg .rdi = some (.load 0 40 8) ∧
    wOk.S1.mem = [⟨3, 0, 8, .lit 18446744073709551615⟩] := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
