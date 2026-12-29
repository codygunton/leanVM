module

public import ProverX64V3Clmul.Ntt.RowsDisp.Quiet
public import ProverX64V3Clmul.Ntt.RowsDisp.Windows
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Ntt.RowsDisp.Site
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows
import ProverAsm.Heavy

/-!
# The three dispatches of `rows`

A site's walk goes from its first directive, before `POOL` is read, to the store that opens the dispatch. It stops at
the slow paths: `POOL`'s setup, a taken lock, a panic in progress, the poison byte. The window is in `Windows.lean`.

| site | job | walk | `drain`'s call | end of the wait |
|---|---|---|---|---|
| `br1Site` | `built_rows` for a codeword kept before its deep layers | 1402 to 1432 | 1444 | 1465 |
| `br2Site` | `built_rows` for a codeword built again | 2037 to 2066 | 2078 | 2099 |
| `runSite` | `Rebuild::run` | 605 to 634 | 645 | 665 |
-/

namespace ProverX64V3Clmul.Ntt.RowsDisp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)

set_option Elab.async false

@[expose] public section

sym_walk wBr1Pub := run code jtD [1432, 1617, 1621, 1629, 1637] 1402 poS

/-- **The site of `built_rows` for a codeword kept before its deep layers.** -/
def br1Site : PubSite where
  vtl := builtRowsAVtableLabel
  tramp := (rowsVtables.lookup builtRowsAVtableLabel).getD ""
  env := 224
  wr := [(0, 8), (32, 8), (40, 8), (64, 4)]
  start := 1402
  opens := 1432
  cuts := [1432, 1617, 1621, 1629, 1637]
  nR := .r12
  saved := [.rbx]
  pR := .r14
  cert := br1Cert
  head := br1Head
  fin := br1Fin
  out := 20
  lockO := 40
  flagO := 64
  slots := [(8, .r15)]
  saves := [(32, .r14)]
  pre := []

sym_walk wBr2Pub := run code jtD [2066, 2278, 2282, 2290, 2298] 2037 poS

/-- **The site of `built_rows` for a codeword built again.** -/
def br2Site : PubSite where
  vtl := builtRowsBVtableLabel
  tramp := (rowsVtables.lookup builtRowsBVtableLabel).getD ""
  env := 96
  wr := [(0, 8), (48, 8), (40, 4)]
  start := 2037
  opens := 2066
  cuts := [2066, 2278, 2282, 2290, 2298]
  nR := .r12
  saved := [.rbx]
  pR := .r14
  cert := br2Cert
  head := br2Head
  fin := br2Fin
  out := 20
  lockO := 48
  flagO := 40
  slots := [(48, .r15)]
  saves := []
  pre := []

sym_walk wRunPub := run code jtD [634, 923, 926, 933, 941] 605 poS

/-- **The site of `Rebuild::run`.** -/
def runSite : PubSite where
  vtl := rebuildRunVtableLabel
  tramp := (rowsVtables.lookup rebuildRunVtableLabel).getD ""
  env := 152
  wr := [(0, 8), (16, 8), (216, 8), (136, 4)]
  start := 605
  opens := 634
  cuts := [634, 923, 926, 933, 941]
  nR := .r13
  saved := [.r12]
  pR := .rbp
  cert := runCert
  head := runHead
  fin := runFin
  out := 19
  lockO := 216
  flagO := 136
  slots := []
  saves := [(16, .r14)]
  pre := [(64, 8), (320, 8)]

end

public section

theorem br1Site_ok : br1Site.Ok where
  env := by decide
  wr := by decide
  slot := ⟨(0, 8), by decide, rfl, Nat.le_refl _⟩
  lock := ⟨_, wBr1Pub, by decide +kernel⟩
  noRd := rfl
  noWr := rfl
  check := br1_check
  fixed := br1_fixed
  pool := ⟨by simp [Open.callee, br1Site], br1_regs.1⟩
  saved := fun r hr => by
    have hr : r ∈ [Reg64.rbx] := hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨by simp [Open.callee], 1, by decide, rfl, br1_regs.2⟩
  slots := by decide
  saves := by decide
  pre := by decide
  wait := by decide +kernel
  after := by decide +kernel
  last := by decide +kernel
  lockO := by decide
  flag := by decide

theorem br2Site_ok : br2Site.Ok where
  env := by decide
  wr := by decide
  slot := ⟨(0, 8), by decide, rfl, Nat.le_refl _⟩
  lock := ⟨_, wBr2Pub, by decide +kernel⟩
  noRd := rfl
  noWr := rfl
  check := br2_check
  fixed := br2_fixed
  pool := ⟨by simp [Open.callee, br2Site], br2_regs.1⟩
  saved := fun r hr => by
    have hr : r ∈ [Reg64.rbx] := hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨by simp [Open.callee], 1, by decide, rfl, br2_regs.2⟩
  slots := by decide
  saves := by decide
  pre := by decide
  wait := by decide +kernel
  after := by decide +kernel
  last := by decide +kernel
  lockO := by decide
  flag := by decide

theorem runSite_ok : runSite.Ok where
  env := by decide
  wr := by decide
  slot := ⟨(0, 8), by decide, rfl, Nat.le_refl _⟩
  lock := ⟨_, wRunPub, by decide +kernel⟩
  noRd := rfl
  noWr := rfl
  check := run_check
  fixed := run_fixed
  pool := ⟨by simp [Open.callee, runSite], run_regs.1⟩
  saved := fun r hr => by
    have hr : r ∈ [Reg64.r12] := hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨by simp [Open.callee], 12, by decide, rfl, run_regs.2⟩
  slots := by decide
  saves := by decide
  pre := by decide
  wait := by decide +kernel
  after := by decide +kernel
  last := by decide +kernel
  lockO := by decide
  flag := by decide

end

#guard_axioms br1Site_ok
#guard_axioms br2Site_ok
#guard_axioms runSite_ok

end ProverX64V3Clmul.Ntt.RowsDisp
