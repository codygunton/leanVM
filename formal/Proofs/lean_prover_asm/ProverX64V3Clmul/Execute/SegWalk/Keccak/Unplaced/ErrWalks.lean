module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.ErrCuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.ErrCuts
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
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the unplaced write: the error path's walks

`wEr` from the entry (7348) to `ExecError::new`'s call; `wEa` after the call (7356): the niche's
`jne` to 10166, its fall to 7360. The leaves' checks are here (`decide +kernel`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (niche frameBytes)
open ProverX64V3Clmul.Execute.SegWalk.Keccak.ErrKit (resErrAt climErrAt dirtyK)

set_option Elab.async false

sym_walk wEr := run code jt [] eE.i eE.S

sym_walk wEa := run code jt [10166, 7360] 7356 eA.S

@[expose] public section

/-- The call leaf's writes: the return slot, the fault's tag. -/
def limEr : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 1944, 1948)]

end

public section

theorem wEr_leaves : run code jt [] eE.i eE.S = some
    [⟨[], wEr.S0, .call execErrorNewLabel 7356⟩] := by
  rw [wEr]; rfl

theorem wEa_leaves : run code jt [10166, 7360] 7356 eA.S = some
    [⟨[(niche, true)], wEa.S0, .at 10166⟩, ⟨[(niche, false)], wEa.S0, .at 7360⟩] := by
  rw [wEa]; rfl

/-- **The call of `ExecError::new`**, the error at `1536(%rsp)`, the fault at `1936(%rsp)`
holding `OutOfMemory`'s tag `6`. -/
theorem ok_eCall :
    callOk2 [] [] (resErrAt 1536) eE eA 1 wEr.S0 limEr (climErrAt 1536) [] = true ∧
    writesWithin wEr.S0 limEr = true ∧
    (eE.dirty ++ limEr ++ climErrAt 1536).all (covered [] (exOf [] (resErrAt 1536)) eE eA) =
      true ∧
    limEr.all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ frameBytes + 8)) = true ∧
    wEr.S0.reg .rsp = some (.ptr 0 0) ∧ wEr.S0.reg .rdi = some (.ptr 0 ((1536 + 8 : Nat) : Int)) ∧
    wEr.S0.reg .rcx = some (.ptr 0 ((1936 + 8 : Nat) : Int)) ∧
    wEr.S0.reg .rsi = some (.var 31) ∧
    ∀ i < 4, findWrite 0 (1936 + 8 + i) wEr.S0.mem = some (.lit 6, i) := by
  decide +kernel

/-- **The error exit's leaf**: no write, RAX the error's first word, EBX its `u32` at `8`; the
path's dirty ranges the handler's writes, off the rows' tables. -/
theorem ok_eExit : writesWithin wEa.S0 [] = true ∧ wEa.S0.reg .rsp = some (.ptr 0 8) ∧
    wEa.S0.reg .r15 = some (.var 15) ∧ wEa.S0.reg .rax = some (.var 40) ∧
    wEa.S0.reg .rbx = some (.load 0 (1536 + 16) 4) ∧ dirtyK eDl = true := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced
