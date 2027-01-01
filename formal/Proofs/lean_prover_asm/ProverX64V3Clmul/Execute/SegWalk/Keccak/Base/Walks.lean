module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Base.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Keccak.Base.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Cuts
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.ErrKit.Out

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the base: the walks

`wE` from the entry (6260): below `MAX_CELLS` to 6768 (`S0`... per the leaves), past it to
`ExecError::new`'s call; `wA` after the call (6764): the niche's `jne` to 10506, its fall to 6768.
The leaves' checks are here (`decide +kernel`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Base

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

set_option Elab.async false

sym_walk wE := run code jt [6768] E.i E.S

-- Both sides of the test of the base, without the call.
sym_walk wEB := run code jt [6756, 6768] E.i E.S

sym_walk wA := run code jt [10506, 6768] 6764 A.S

public section

open ProverX64V3Clmul.Execute.SegWalk.CellsKit (cellLt cellS niche frameBytes)
open ProverX64V3Clmul.Execute.SegWalk.Keccak.ErrKit (resErrAt climErrAt dirtyK)

/-- The call leaf's writes: the return slot, the fault's tag. -/
def limC : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 1544, 1548)]

theorem wE_leaves : run code jt [6768] E.i E.S = some
    [⟨[((cellLt (cellS 33)).not, true)], wE.S0, .call execErrorNewLabel 6764⟩,
      ⟨[((cellLt (cellS 33)).not, false)], wE.S1, .at 6768⟩] := by
  rw [wE]; rfl

/-- **The test of the base** (6260): past `MAX_CELLS` to 6756, else to 6768. -/
theorem wEB_leaves : run code jt [6756, 6768] E.i E.S = some
    [⟨[((cellLt (cellS 33)).not, true)], wEB.S0, .at 6756⟩,
      ⟨[((cellLt (cellS 33)).not, false)], wEB.S1, .at 6768⟩] := by
  rw [wEB]; rfl

theorem ok_test : (writesWithin wEB.S0 [] = true ∧ wEB.S0.reg .rsp = some (.ptr 0 8) ∧ wEB.S0.reg .r15 = some (.var 15)) ∧
    writesWithin wEB.S1 [] = true ∧ wEB.S1.reg .rsp = some (.ptr 0 8) ∧ wEB.S1.reg .r15 = some (.var 15) ∧ wEB.S1.reg .rcx = some (cellS 33) := by
  decide +kernel

theorem wA_leaves : run code jt [10506, 6768] 6764 A.S = some
    [⟨[(niche, true)], wA.S0, .at 10506⟩, ⟨[(niche, false)], wA.S0, .at 6768⟩] := by
  rw [wA]; rfl

/-- **Past `MAX_CELLS`**: the call of `ExecError::new`, the error at `528(%rsp)`, the fault at
`1536(%rsp)` holding `OutOfMemory`'s tag `6`. -/
theorem ok_call :
    callOk2 [] [] (resErrAt 528) E A 1 wE.S0 limC (climErrAt 528) [] = true ∧
    writesWithin wE.S0 limC = true ∧
    (E.dirty ++ limC ++ climErrAt 528).all (covered [] (exOf [] (resErrAt 528)) E A) = true ∧
    limC.all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ frameBytes + 8)) = true ∧
    wE.S0.reg .rsp = some (.ptr 0 0) ∧ wE.S0.reg .rdi = some (.ptr 0 ((528 + 8 : Nat) : Int)) ∧
    wE.S0.reg .rcx = some (.ptr 0 ((1536 + 8 : Nat) : Int)) ∧
    wE.S0.reg .rsi = some (.var 31) ∧
    ∀ i < 4, findWrite 0 (1536 + 8 + i) wE.S0.mem = some (.lit 6, i) := by
  decide +kernel

/-- **Below `MAX_CELLS`**: no write, RCX the cell. -/
theorem ok_below : writesWithin wE.S1 [] = true ∧ wE.S1.reg .rsp = some (.ptr 0 8) ∧
    wE.S1.reg .r15 = some (.var 15) ∧ wE.S1.reg .rcx = some (cellS 33) := by
  decide +kernel

/-- **The error exit's leaf**: no write, RAX the error's first word, ECX its `u32` at `8`; the
path's dirty ranges the handler's writes, off the rows' tables. -/
theorem ok_exit : writesWithin wA.S0 [] = true ∧ wA.S0.reg .rsp = some (.ptr 0 8) ∧
    wA.S0.reg .r15 = some (.var 15) ∧ wA.S0.reg .rax = some (.var 40) ∧
    wA.S0.reg .rcx = some (.load 0 (528 + 16) 4) ∧ dirtyK dl = true := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Base
