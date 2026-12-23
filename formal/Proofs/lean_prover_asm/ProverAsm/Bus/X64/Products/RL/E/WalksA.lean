module

public import ProverAsm.Bus.X64.Products.RL.E.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.RL.E.Step
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `gkr::prove_products_with`: `RL`'s part e's walks, the serial fold and the slots

Per cut `c`, the walk `w<c>` (stopping at `stopsE`) and the check of its leaves (`eOk`: `walkOk`,
and `limsOk`'s ranges):
every leaf at a cut of `eTgts` passes `edgeOk2`, every call returning to one `callOk2` with
its callee's results and ranges (`callee`), every other leaf is at the call of a stop entry
(`eStops`); decided on the compiled walk. The states are shared (`sym_walk_shared`).
-/

namespace ProverAsm.Bus.X64.Products.RL.E

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

sym_walk_shared wVe := run code jumpTargets stopsE (CD.ve).i (CD.ve).S
sym_walk_shared wSl := run code jumpTargets stopsE (sl).i (sl).S
sym_walk_shared wSf := run code jumpTargets stopsE (sf).i (sf).S
sym_walk_shared wTi0 := run code jumpTargets stopsE (ti0).i (ti0).S
sym_walk_shared wTq := run code jumpTargets stopsE (tq).i (tq).S
sym_walk_shared wPm := run code jumpTargets stopsE (pm).i (pm).S
sym_walk_shared wZs := run code jumpTargets stopsE (zs).i (zs).S
sym_walk_shared wZ4 := run code jumpTargets stopsE (z4).i (z4).S
sym_walk_shared wZ1 := run code jumpTargets stopsE (z1).i (z1).S
sym_walk_shared wZj := run code jumpTargets stopsE (zj).i (zj).S
sym_walk_shared wTi8535 := run code jumpTargets stopsE (ti 8535).i (ti 8535).S
sym_walk_shared wTi8539 := run code jumpTargets stopsE (ti 8539).i (ti 8539).S
sym_walk_shared wC944 := run code jumpTargets stopsE (c944).i (c944).S
sym_walk_shared wC967 := run code jumpTargets stopsE (c967).i (c967).S
sym_walk_shared wC947 := run code jumpTargets stopsE (c947).i (c947).S
sym_walk_shared wPb := run code jumpTargets stopsE (pb).i (pb).S

theorem okVe : eOk (CD.ve) (run code jumpTargets stopsE (CD.ve).i (CD.ve).S) = true := by
  rw [wVe]; decide +kernel

theorem okSl : eOk (sl) (run code jumpTargets stopsE (sl).i (sl).S) = true := by
  rw [wSl]; decide +kernel

theorem okSf : eOk (sf) (run code jumpTargets stopsE (sf).i (sf).S) = true := by
  rw [wSf]; decide +kernel

theorem okTi0 : eOk (ti0) (run code jumpTargets stopsE (ti0).i (ti0).S) = true := by
  rw [wTi0]; decide +kernel

theorem okTq : eOk (tq) (run code jumpTargets stopsE (tq).i (tq).S) = true := by
  rw [wTq]; decide +kernel

theorem okPm : eOk (pm) (run code jumpTargets stopsE (pm).i (pm).S) = true := by
  rw [wPm]; decide +kernel

theorem okZs : eOk (zs) (run code jumpTargets stopsE (zs).i (zs).S) = true := by
  rw [wZs]; decide +kernel

theorem okZ4 : eOk (z4) (run code jumpTargets stopsE (z4).i (z4).S) = true := by
  rw [wZ4]; decide +kernel

theorem okZ1 : eOk (z1) (run code jumpTargets stopsE (z1).i (z1).S) = true := by
  rw [wZ1]; decide +kernel

theorem okZj : eOk (zj) (run code jumpTargets stopsE (zj).i (zj).S) = true := by
  rw [wZj]; decide +kernel

theorem okTi8535 : eOk (ti 8535) (run code jumpTargets stopsE (ti 8535).i (ti 8535).S) = true := by
  rw [wTi8535]; decide +kernel

theorem okTi8539 : eOk (ti 8539) (run code jumpTargets stopsE (ti 8539).i (ti 8539).S) = true := by
  rw [wTi8539]; decide +kernel

theorem okC944 : eOk (c944) (run code jumpTargets stopsE (c944).i (c944).S) = true := by
  rw [wC944]; decide +kernel

theorem okC967 : eOk (c967) (run code jumpTargets stopsE (c967).i (c967).S) = true := by
  rw [wC967]; decide +kernel

theorem okC947 : eOk (c947) (run code jumpTargets stopsE (c947).i (c947).S) = true := by
  rw [wC947]; decide +kernel

theorem okPb : eOk (pb) (run code jumpTargets stopsE (pb).i (pb).S) = true := by
  rw [wPb]; decide +kernel

/-! ### The walks between `Plain` cuts that write only the stack and `IN_TASK`'s byte (`RL.stackOk`) -/

theorem soTi0 : stackOk ti0 [tq] (run code jumpTargets stopsE (ti0).i (ti0).S) = true := by
  rw [wTi0]; decide +kernel

theorem soTi8535 : stackOk (ti 8535) [c944] (run code jumpTargets stopsE (ti 8535).i (ti 8535).S) = true := by
  rw [wTi8535]; decide +kernel

theorem soTi8539 : stackOk (ti 8539) [c947] (run code jumpTargets stopsE (ti 8539).i (ti 8539).S) = true := by
  rw [wTi8539]; decide +kernel

theorem soSf : stackOk sf [sl, cutF 8350] (run code jumpTargets stopsE (sf).i (sf).S) = true := by
  rw [wSf]; decide +kernel

theorem soZj : stackOk zj [c944] (run code jumpTargets stopsE (zj).i (zj).S) = true := by
  rw [wZj]; decide +kernel

theorem soC944 : stackOk c944 [c967, c947] (run code jumpTargets stopsE (c944).i (c944).S) = true := by
  rw [wC944]; decide +kernel

/-! ### The walks with stops and calls (`RL.walkR`, `callR`) -/

theorem weTq : walkR tq [zs] [pm] (fun C => callee C.i) [] eStops (run code jumpTargets stopsE (tq).i (tq).S) = true := by
  rw [wTq]; decide +kernel

theorem lbTq : lbOk pm "posix_memalign" (run code jumpTargets stopsE (tq).i (tq).S) = true := by
  rw [wTq]; decide +kernel

/-- `c967` (no panic leaf): to `j969` with no chunk, else `drain_into_slots` (the vertical fold's trampoline) on
the job's view (RDI 1680), all its chunks (RSI `0`, RDX 1401), back at `j969`. -/
theorem weC967 : walkR c967 [j969] [j969] (fun C => callee C.i) [] []
    (run code jumpTargets stopsE (c967).i (c967).S) = true := by
  rw [wC967]; decide +kernel

theorem glC967 : glOk eKeep c967 [j969] [j969] (fun C => callee C.i)
    (run code jumpTargets stopsE (c967).i (c967).S) = true := by
  rw [wC967]; decide +kernel

theorem lbC967 : lbOk j969 (trampoline 0) (run code jumpTargets stopsE (c967).i (c967).S) = true := by
  rw [wC967]; decide +kernel

theorem crC967 : callR c967 j969 (fun C => callee C.i) [(.rdi, .ptr 8 1680), (.rsi, .lit 0), (.rdx, BIN.v 1401)]
    (run code jumpTargets stopsE (c967).i (c967).S) = true := by
  rw [wC967]; decide +kernel

theorem cdC967 : cdOk (callN j969.i) (c1401, false) (run code jumpTargets stopsE (c967).i (c967).S) = true := by
  rw [wC967]; decide +kernel

/-- `sl` (no panic leaf): `vertical::fold`'s task on the chunk (RDX 1402), its environment at 1344 (RSI), its results at
672 (RDI), back at `sf`. -/
theorem weSl : walkR sl [] [sf] (fun C => callee C.i) [] [] (run code jumpTargets stopsE (sl).i (sl).S) = true := by
  rw [wSl]; decide +kernel

theorem glSl : glOk eKeep sl [] [sf] (fun C => callee C.i) (run code jumpTargets stopsE (sl).i (sl).S) = true := by
  rw [wSl]; decide +kernel

theorem lbSl : lbOk sf vFoldLabel (run code jumpTargets stopsE (sl).i (sl).S) = true := by
  rw [wSl]; decide +kernel

theorem crSl : callR sl sf (fun C => callee C.i) [(.rdi, .ptr 8 672), (.rsi, .ptr 8 1344), (.rdx, BIN.v 1402)]
    (run code jumpTargets stopsE (sl).i (sl).S) = true := by
  rw [wSl]; decide +kernel

/-- The leaf at the call writes only its return slot. -/
theorem liC967 : limIn (callN j969.i) [(9, 0, 8)] (run code jumpTargets stopsE (c967).i (c967).S) = true := by
  rw [wC967]; decide +kernel

theorem crTq : callR tq pm (fun C => callee C.i) [(.rdi, .ptr 8 672), (.rsi, .lit 128), (.rdx, r384 sN)]
    (run code jumpTargets stopsE (tq).i (tq).S) = true := by
  rw [wTq]; decide +kernel

/-- `tq`'s slots: with none (to `zs`) the capacity `0` and the count `sN`, `0`; at `posix_memalign` the
count `sN`, not `0`; both at most `slotsMax`; `TOPOLOGY`'s two counts at 1404 and 1405. -/
theorem slTq :
    (lkOk (atN zs.i) (fun l => σOf [] tq zs l.S) 1408 (some (.lit 0)) (run code jumpTargets stopsE (tq).i (tq).S) &&
      lkOk (atN zs.i) (fun l => σOf [] tq zs l.S) 1403 (some sN) (run code jumpTargets stopsE (tq).i (tq).S) &&
      cdOk (atN zs.i) (cZero sN, true) (run code jumpTargets stopsE (tq).i (tq).S) &&
      cdOk (atN zs.i) (cMax sN, false) (run code jumpTargets stopsE (tq).i (tq).S) &&
      lkOk (callN pm.i) (fun l => σOf (exOf (callee pm.i).res (callee pm.i).resM) tq pm l.S) 1403 (some sN)
        (run code jumpTargets stopsE (tq).i (tq).S) &&
      cdOk (callN pm.i) (cZero sN, false) (run code jumpTargets stopsE (tq).i (tq).S) &&
      cdOk (callN pm.i) (cMax sN, false) (run code jumpTargets stopsE (tq).i (tq).S) &&
      lkOk (atN zs.i) (fun l => σOf [] tq zs l.S) 1404 (some (.load 21 0 8)) (run code jumpTargets stopsE (tq).i (tq).S) &&
      lkOk (atN zs.i) (fun l => σOf [] tq zs l.S) 1405 (some (.load 21 8 8)) (run code jumpTargets stopsE (tq).i (tq).S) &&
      lkOk (callN pm.i) (fun l => σOf (exOf (callee pm.i).res (callee pm.i).resM) tq pm l.S) 1404 (some (.load 21 0 8))
        (run code jumpTargets stopsE (tq).i (tq).S) &&
      lkOk (callN pm.i) (fun l => σOf (exOf (callee pm.i).res (callee pm.i).resM) tq pm l.S) 1405 (some (.load 21 8 8))
        (run code jumpTargets stopsE (tq).i (tq).S)) = true := by
  rw [wTq]; decide +kernel

/-! ### `pm`: `posix_memalign`'s outcome, to the tags' setup or `handle_alloc_error` -/

theorem wePm : walkR pm [zs] [] (fun C => callee C.i) [] eStops (run code jumpTargets stopsE (pm).i (pm).S) = true := by
  rw [wPm]; decide +kernel

theorem glPm : glOk glKeep pm [zs] [] (fun C => callee C.i) (run code jumpTargets stopsE (pm).i (pm).S) = true := by
  rw [wPm]; decide +kernel

/-- `pm` to `zs`: the status `0`, the capacity the count, the count, `TOPOLOGY`'s two and the block kept. -/
theorem slPm :
    (lkOk (atN zs.i) (fun l => σOf [] pm zs l.S) 1408 (some (.var 1403)) (run code jumpTargets stopsE (pm).i (pm).S) &&
      lkOk (atN zs.i) (fun l => σOf [] pm zs l.S) 1403 none (run code jumpTargets stopsE (pm).i (pm).S) &&
      lkOk (atN zs.i) (fun l => σOf [] pm zs l.S) 1407 none (run code jumpTargets stopsE (pm).i (pm).S) &&
      cdOk (atN zs.i) (cSt, false) (run code jumpTargets stopsE (pm).i (pm).S) &&
      lkOk (atN zs.i) (fun l => σOf [] pm zs l.S) 1404 none (run code jumpTargets stopsE (pm).i (pm).S) &&
      lkOk (atN zs.i) (fun l => σOf [] pm zs l.S) 1405 none (run code jumpTargets stopsE (pm).i (pm).S)) = true := by
  rw [wPm]; decide +kernel

/-! ### The slots' tags (`zOk`, `zLk`) -/

theorem zoZs : zOk zs [zj, z4, z1] (run code jumpTargets stopsE (zs).i (zs).S) = true := by
  rw [wZs]; decide +kernel

theorem zoZ4 : zOk z4 [zj, z4, z1] (run code jumpTargets stopsE (z4).i (z4).S) = true := by
  rw [wZ4]; decide +kernel

theorem zoZ1 : zOk z1 [zj, z1] (run code jumpTargets stopsE (z1).i (z1).S) = true := by
  rw [wZ1]; decide +kernel

theorem zlZs : zLk zs zsSpec (run code jumpTargets stopsE (zs).i (zs).S) = true := by
  rw [wZs]; decide +kernel

theorem zlZ4 : zLk z4 z4Spec (run code jumpTargets stopsE (z4).i (z4).S) = true := by
  rw [wZ4]; decide +kernel

theorem zlZ1 : zLk z1 z1Spec (run code jumpTargets stopsE (z1).i (z1).S) = true := by
  rw [wZ1]; decide +kernel

/-! ### The walks keep the trees' groups' and the slots' ghosts (`glOk`) -/

theorem glTi0 : glOk eKeep ti0 [tq] [] (fun _ => {}) (run code jumpTargets stopsE (ti0).i (ti0).S) = true := by
  rw [wTi0]; decide +kernel

theorem glTi8535 : glOk eKeep (ti 8535) [c944] [] (fun _ => {}) (run code jumpTargets stopsE (ti 8535).i (ti 8535).S) = true := by
  rw [wTi8535]; decide +kernel

theorem glTi8539 : glOk eKeep (ti 8539) [c947] [] (fun _ => {}) (run code jumpTargets stopsE (ti 8539).i (ti 8539).S) = true := by
  rw [wTi8539]; decide +kernel

theorem glSf : glOk eKeep sf [sl, cutF 8350] [] (fun _ => {}) (run code jumpTargets stopsE (sf).i (sf).S) = true := by
  rw [wSf]; decide +kernel

theorem glZj : glOk eKeep zj [c944] [] (fun _ => {}) (run code jumpTargets stopsE (zj).i (zj).S) = true := by
  rw [wZj]; decide +kernel

theorem glC944 : glOk eKeep c944 [c967, c947] [] (fun _ => {}) (run code jumpTargets stopsE (c944).i (c944).S) = true := by
  rw [wC944]; decide +kernel

theorem glTq : glOk glKeep tq [zs] [pm] (fun C => callee C.i) (run code jumpTargets stopsE (tq).i (tq).S) = true := by
  rw [wTq]; decide +kernel

/-- A leaf at a stop entry's call (`eStops`). -/
def atStopE : Stop → Bool
  | .at m => eStops.contains m
  | _ => false

/-- `tq`'s stops: every leaf at a stop entry's call (`handle_error`, `.LBB384_1090`) has the slots'
count `sN` above `slotsMax` (the overflow of `384 sN`). -/
theorem ovTq : cdOk atStopE (cMax sN, true) (run code jumpTargets stopsE (tq).i (tq).S) = true := by
  rw [wTq]; decide +kernel

end

end ProverAsm.Bus.X64.Products.RL.E
