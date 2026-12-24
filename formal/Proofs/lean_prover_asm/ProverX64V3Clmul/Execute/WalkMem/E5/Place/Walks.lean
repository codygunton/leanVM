module

public import ProverX64V3Clmul.Execute.WalkMem.E5.Out.LoopWalks
public import ProverX64V3Clmul.Execute.WalkMem.Callee.ShuntNextSpec
public meta import ProverX64V3Clmul.Execute.WalkMem.E5.Out.LoopWalks

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): the placed write's walks

The placed write (`keccakWrite`'s `some c` branch) collects the output's cells through the
adapter's `next` (`Callee.ShuntNextSpec`), from `.LBB484_860` (5750):

| directive | what |
|---|---|
| `5750` | `wP0`: the base to `1484(%rsp)`; a placed write (`1348`'s bit `0`): the residual `464(%rsp)` `Ok` (`-1`), the iterator at `1968(%rsp)` (`&72(%rsp)`, `&1484(%rsp)`, `0`, `(pb + 35) >> 4`, `&464(%rsp)`), `next(1968(%rsp))`, back at `5769`; else on to `5808` |
| `5769` | `wP1`: EAX `1`, on to `5771` (the first cell in EDX); else `6077` |
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Place

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E5.Out (placedC)

@[expose] public section

/-- The placed write's start's frame writes: the return address, the residual, the base, the
iterator. -/
def limP0 : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 472, 480), (0, 1492, 1496), (0, 1976, 2008)]

/-- The iterator's end, the placed cells (`(pb + 35) >> 4`, `pb` at `1296(%rsp)`). -/
def nP : Sym := .bin .shr .W32 (.bin .add .W32 (.lit 35) (.load 0 1304 8)) (.lit 4)

/-- `next`'s result is not `Some` (`cmpl $1, %eax; jne`). -/
def noneC : SBool := (SBool.cmp .eq .W32 (.reg .rax) (.lit 1)).not

end

set_option Elab.async false

sym_walk wP0 := run code jt [5808] 5750 E5.Pre.sNone
sym_walk wP1 := run code jt [5771, 6077] 5769 E5.Pre.sNone

/-- **The placed write's start** (`wP0`): no placed write, `5808`; else `next`'s call. -/
public theorem p0_eq : run code jt [5808] 5750 E5.Pre.sNone =
    some [⟨[(placedC, true)], wP0.S0, .at 5808⟩,
      ⟨[(placedC, false)], wP0.S1, .call Callee.shuntNextLabel 5769⟩] :=
  wP0

/-- **`next`'s call** (`wP0`'s second leaf): the frame writes `limP0`; RSP `R - 8`, RDI the
iterator `1968(%rsp)`; its fields, the residual `Ok`, the base at `1484(%rsp)`. -/
public theorem p0_leaf : writesWithin wP0.S1 limP0 = true ∧ frameFree false [] limP0 = true ∧
    wP0.S1.reg .rsp = some (.ptr 0 0) ∧ wP0.S1.reg .rdi = some (.ptr 0 1976) ∧
    (∀ t < 8, findWrite 0 (1976 + t) wP0.S1.mem = some (.ptr 0 80, t)) ∧
    (∀ t < 8, findWrite 0 (1984 + t) wP0.S1.mem = some (.ptr 0 1492, t)) ∧
    (∀ t < 4, findWrite 0 (1992 + t) wP0.S1.mem = some (.lit 0, t)) ∧
    (∀ t < 4, findWrite 0 (1996 + t) wP0.S1.mem = some (nP, t)) ∧
    (∀ t < 8, findWrite 0 (2000 + t) wP0.S1.mem = some (.ptr 0 472, t)) ∧
    (∀ t < 8, findWrite 0 (472 + t) wP0.S1.mem = some (.lit 18446744073709551615, t)) ∧
    (∀ t < 4, findWrite 0 (1492 + t) wP0.S1.mem = some (.un .trunc .W32 (.reg .rcx), t)) := by
  decide +kernel

/-- **`next`'s return** (`wP1`): nothing written, RSP `R`, RDX kept; `None` to `6077`, `Some` to
`5771`. -/
public theorem p1_eq : run code jt [5771, 6077] 5769 E5.Pre.sNone =
    some [⟨[(noneC, true)], wP1.S0, .at 6077⟩, ⟨[(noneC, false)], wP1.S0, .at 5771⟩] :=
  wP1

public theorem p1_leaf : writesWithin wP1.S0 [] = true ∧ wP1.S0.reg .rsp = some (.ptr 0 8) ∧
    wP1.S0.reg .rdx = some (.reg .rdx) := by
  decide +kernel

end ProverX64V3Clmul.Execute.WalkMem.E5.Place
