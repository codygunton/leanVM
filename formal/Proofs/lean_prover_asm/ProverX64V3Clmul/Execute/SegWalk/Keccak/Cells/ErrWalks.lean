module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Cells.ErrCuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Keccak.Cells.ErrCuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.ErrKit.Out
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the cells: the error paths' walks

`wE1`, `wE2` from 4756 and 4771 to `ExecError::new`; `wA1`, `wA2` from its return to the error
exit (9604, 9616) or the niche's other branch, which the error's capacity excludes. The leaves'
checks are decided here (`decide +kernel`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

set_option Elab.async false

sym_walk wE1 := run code jtE [] E1.i E1.S
sym_walk wA1 := run code jtE [9604, 4765] 4761 A1.S
sym_walk wE2 := run code jtE [] E2.i E2.S
sym_walk wA2 := run code jtE [9616, 4742] 4776 A2.S

open ProverX64V3Clmul.Execute.SegWalk.CellsKit (niche frameBytes)
open ProverX64V3Clmul.Execute.SegWalk.Keccak.ErrKit (resErrAt climErrAt dirtyK)

@[expose] public section

/-- The first call leaf's writes: the return slot, the fault's tag at `1536(%rsp)`. -/
def limC1 : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 1544, 1548)]

/-- The second call leaf's writes: the return slot, the fault's tag at `528(%rsp)`. -/
def limC2 : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 536, 540)]

/-- The niche's test, `je`'s form. -/
def nicheEq : SBool := .cmp .eq .W64 (.var 40) (.lit 18446744073709551615)

end

public section

theorem wE1_leaves : run code jtE [] E1.i E1.S = some
    [⟨[], wE1.S0, .call execErrorNewLabel 4761⟩] := by
  rw [wE1]; rfl

theorem wA1_leaves : run code jtE [9604, 4765] 4761 A1.S = some
    [⟨[(niche, true)], wA1.S0, .at 9604⟩, ⟨[(niche, false)], wA1.S0, .at 4765⟩] := by
  rw [wA1]; rfl

theorem wE2_leaves : run code jtE [] E2.i E2.S = some
    [⟨[], wE2.S0, .call execErrorNewLabel 4776⟩] := by
  rw [wE2]; rfl

theorem wA2_leaves : run code jtE [9616, 4742] 4776 A2.S = some
    [⟨[(nicheEq, true)], wA2.S0, .at 4742⟩, ⟨[(nicheEq, false)], wA2.S0, .at 9616⟩] := by
  rw [wA2]; rfl

/-- **The first call**: the error at `528(%rsp)`, the fault at `1536(%rsp)` holding
`OutOfMemory`'s tag `6`. -/
theorem ok_call1 :
    callOk2 [] [] (resErrAt 528) E1 A1 1 wE1.S0 limC1 (climErrAt 528) [] = true ∧
    writesWithin wE1.S0 limC1 = true ∧
    (E1.dirty ++ limC1 ++ climErrAt 528).all (covered [] (exOf [] (resErrAt 528)) E1 A1) = true ∧
    limC1.all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ frameBytes + 8)) = true ∧
    wE1.S0.reg .rsp = some (.ptr 0 0) ∧ wE1.S0.reg .rdi = some (.ptr 0 ((528 + 8 : Nat) : Int)) ∧
    wE1.S0.reg .rcx = some (.ptr 0 ((1536 + 8 : Nat) : Int)) ∧
    wE1.S0.reg .rsi = some (.var 31) ∧
    ∀ i < 4, findWrite 0 (1536 + 8 + i) wE1.S0.mem = some (.lit 6, i) := by
  decide +kernel

/-- **The second call**: the error at `848(%rsp)`, the fault at `528(%rsp)`. -/
theorem ok_call2 :
    callOk2 [] [] (resErrAt 848) E2 A2 1 wE2.S0 limC2 (climErrAt 848) [] = true ∧
    writesWithin wE2.S0 limC2 = true ∧
    (E2.dirty ++ limC2 ++ climErrAt 848).all (covered [] (exOf [] (resErrAt 848)) E2 A2) = true ∧
    limC2.all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ frameBytes + 8)) = true ∧
    wE2.S0.reg .rsp = some (.ptr 0 0) ∧ wE2.S0.reg .rdi = some (.ptr 0 ((848 + 8 : Nat) : Int)) ∧
    wE2.S0.reg .rcx = some (.ptr 0 ((528 + 8 : Nat) : Int)) ∧
    wE2.S0.reg .rsi = some (.var 31) ∧
    ∀ i < 4, findWrite 0 (528 + 8 + i) wE2.S0.mem = some (.lit 6, i) := by
  decide +kernel

/-- **The first exit's leaf**: no write, RCX the error's first word, EAX its `u32` at `8`; the
path's dirty ranges the handler's writes. -/
theorem ok_exit1 : writesWithin wA1.S0 [] = true ∧ wA1.S0.reg .rsp = some (.ptr 0 8) ∧
    wA1.S0.reg .r15 = some (.var 15) ∧ wA1.S0.reg .rcx = some (.var 40) ∧
    wA1.S0.reg .rax = some (.load 0 (528 + 16) 4) ∧ dirtyK dl1 = true := by
  decide +kernel

/-- **The second exit's leaf**: RAX the error's first word, R14D its `u32` at `8`. -/
theorem ok_exit2 : writesWithin wA2.S0 [] = true ∧ wA2.S0.reg .rsp = some (.ptr 0 8) ∧
    wA2.S0.reg .r15 = some (.var 15) ∧ wA2.S0.reg .rax = some (.var 40) ∧
    wA2.S0.reg .r14 = some (.load 0 (848 + 16) 4) ∧ dirtyK dl2 = true := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Cells
