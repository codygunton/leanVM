module

public import ProverAsm.Bus.X64.Products.RL.E.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.RL.E.Step
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `gkr::prove_products_with`: `RL`'s part e's walks, the pool's dispatch and the reduction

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

sym_walk_shared wLk8544 := run code jumpTargets stopsE (lk 8544).i (lk 8544).S
sym_walk_shared wC1019 := run code jumpTargets stopsE (c1019).i (c1019).S
sym_walk_shared wLk8033 := run code jumpTargets stopsE (lk 8033).i (lk 8033).S
sym_walk_shared wPz1 := run code jumpTargets stopsE (pz1).i (pz1).S
sym_walk_shared wSk := run code jumpTargets stopsE (sk).i (sk).S
sym_walk_shared wSk2 := run code jumpTargets stopsE (sk2).i (sk2).S
sym_walk_shared wC952 := run code jumpTargets stopsE (c952).i (c952).S
sym_walk_shared wDrn := run code jumpTargets stopsE (drn).i (drn).S
sym_walk_shared wCx := run code jumpTargets stopsE (cx).i (cx).S
sym_walk_shared wWt := run code jumpTargets stopsE (wt).i (wt).S
sym_walk_shared wC957 := run code jumpTargets stopsE (c957).i (c957).S
sym_walk_shared wLk8560 := run code jumpTargets stopsE (lk2 8560).i (lk2 8560).S
sym_walk_shared wLk8086 := run code jumpTargets stopsE (lk2 8086).i (lk2 8086).S
sym_walk_shared wC1021 := run code jumpTargets stopsE (c1021).i (c1021).S
sym_walk_shared wPz2 := run code jumpTargets stopsE (pz2).i (pz2).S
sym_walk_shared wC1024 := run code jumpTargets stopsE (c1024).i (c1024).S
sym_walk_shared wPz3 := run code jumpTargets stopsE (pz3).i (pz3).S
sym_walk_shared wC962 := run code jumpTargets stopsE (c962).i (c962).S
sym_walk_shared wFw1 := run code jumpTargets stopsE (fw1).i (fw1).S
sym_walk_shared wC964 := run code jumpTargets stopsE (c964).i (c964).S
sym_walk_shared wPz4 := run code jumpTargets stopsE (pz4).i (pz4).S
sym_walk_shared wC965 := run code jumpTargets stopsE (c965).i (c965).S
sym_walk_shared wFw2 := run code jumpTargets stopsE (fw2).i (fw2).S
sym_walk_shared wJ969 := run code jumpTargets stopsE (j969).i (j969).S
sym_walk_shared wRd := run code jumpTargets stopsE (rd).i (rd).S
sym_walk_shared wC975 := run code jumpTargets stopsE (c975).i (c975).S

theorem okLk8544 : eOk (lk 8544) (run code jumpTargets stopsE (lk 8544).i (lk 8544).S) = true := by
  rw [wLk8544]; decide +kernel

theorem okC1019 : eOk (c1019) (run code jumpTargets stopsE (c1019).i (c1019).S) = true := by
  rw [wC1019]; decide +kernel

theorem okLk8033 : eOk (lk 8033) (run code jumpTargets stopsE (lk 8033).i (lk 8033).S) = true := by
  rw [wLk8033]; decide +kernel

theorem okPz1 : eOk (pz1) (run code jumpTargets stopsE (pz1).i (pz1).S) = true := by
  rw [wPz1]; decide +kernel

theorem okSk : eOk (sk) (run code jumpTargets stopsE (sk).i (sk).S) = true := by
  rw [wSk]; decide +kernel

theorem okSk2 : eOk (sk2) (run code jumpTargets stopsE (sk2).i (sk2).S) = true := by
  rw [wSk2]; decide +kernel

theorem okC952 : eOk (c952) (run code jumpTargets stopsE (c952).i (c952).S) = true := by
  rw [wC952]; decide +kernel

theorem okDrn : eOk (drn) (run code jumpTargets stopsE (drn).i (drn).S) = true := by
  rw [wDrn]; decide +kernel

theorem okCx : eOk (cx) (run code jumpTargets stopsE (cx).i (cx).S) = true := by
  rw [wCx]; decide +kernel

theorem okWt : eOk (wt) (run code jumpTargets stopsE (wt).i (wt).S) = true := by
  rw [wWt]; decide +kernel

theorem okC957 : eOk (c957) (run code jumpTargets stopsE (c957).i (c957).S) = true := by
  rw [wC957]; decide +kernel

theorem okLk8560 : eOk (lk2 8560) (run code jumpTargets stopsE (lk2 8560).i (lk2 8560).S) = true := by
  rw [wLk8560]; decide +kernel

theorem okLk8086 : eOk (lk2 8086) (run code jumpTargets stopsE (lk2 8086).i (lk2 8086).S) = true := by
  rw [wLk8086]; decide +kernel

theorem okC1021 : eOk (c1021) (run code jumpTargets stopsE (c1021).i (c1021).S) = true := by
  rw [wC1021]; decide +kernel

theorem okPz2 : eOk (pz2) (run code jumpTargets stopsE (pz2).i (pz2).S) = true := by
  rw [wPz2]; decide +kernel

theorem okC1024 : eOk (c1024) (run code jumpTargets stopsE (c1024).i (c1024).S) = true := by
  rw [wC1024]; decide +kernel

theorem okPz3 : eOk (pz3) (run code jumpTargets stopsE (pz3).i (pz3).S) = true := by
  rw [wPz3]; decide +kernel

theorem okC962 : eOk (c962) (run code jumpTargets stopsE (c962).i (c962).S) = true := by
  rw [wC962]; decide +kernel

theorem okFw1 : eOk (fw1) (run code jumpTargets stopsE (fw1).i (fw1).S) = true := by
  rw [wFw1]; decide +kernel

theorem okC964 : eOk (c964) (run code jumpTargets stopsE (c964).i (c964).S) = true := by
  rw [wC964]; decide +kernel

theorem okPz4 : eOk (pz4) (run code jumpTargets stopsE (pz4).i (pz4).S) = true := by
  rw [wPz4]; decide +kernel

theorem okC965 : eOk (c965) (run code jumpTargets stopsE (c965).i (c965).S) = true := by
  rw [wC965]; decide +kernel

theorem okFw2 : eOk (fw2) (run code jumpTargets stopsE (fw2).i (fw2).S) = true := by
  rw [wFw2]; decide +kernel

theorem okJ969 : eOk (j969) (run code jumpTargets stopsE (j969).i (j969).S) = true := by
  rw [wJ969]; decide +kernel

theorem okRd : eOk (rd) (run code jumpTargets stopsE (rd).i (rd).S) = true := by
  rw [wRd]; decide +kernel

theorem okC975 : eOk (c975) (run code jumpTargets stopsE (c975).i (c975).S) = true := by
  rw [wC975]; decide +kernel

/-! ### `j969` and the reduction (`zOk`, `zLk`): to `c975`, or the slots' reduction (`rd`) -/

theorem zoJ969 : zOk eWs eKeep hsOf j969 [c975, rd] (run code jumpTargets stopsE (j969).i (j969).S) = true := by
  rw [wJ969]; decide +kernel

theorem zlJ969 : zLk eWs j969 j969Spec (run code jumpTargets stopsE (j969).i (j969).S) = true := by
  rw [wJ969]; decide +kernel

theorem zoRd : zOk eWs eKeep hsOf rd [rd, c975] (run code jumpTargets stopsE (rd).i (rd).S) = true := by
  rw [wRd]; decide +kernel

theorem zlRd : zLk eWs rd rdSpec (run code jumpTargets stopsE (rd).i (rd).S) = true := by
  rw [wRd]; decide +kernel

/-! ### `c975`: the teardown, or `free` of the slots' block -/

theorem weC975 : walkR c975 [cutF 8350] [cutF 8350] (fun C => callee C.i) [] eStops
    (run code jumpTargets stopsE (c975).i (c975).S) = true := by
  rw [wC975]; decide +kernel

theorem crC975 : callR c975 (cutF 8350) (fun C => callee C.i) [(.rdi, .var 1407)]
    (run code jumpTargets stopsE (c975).i (c975).S) = true := by
  rw [wC975]; decide +kernel

theorem lbC975 : lbOk (cutF 8350) "free" (run code jumpTargets stopsE (c975).i (c975).S) = true := by
  rw [wC975]; decide +kernel

theorem glC975 : glOk eKeep c975 [cutF 8350] [cutF 8350] (fun C => callee C.i)
    (run code jumpTargets stopsE (c975).i (c975).S) = true := by
  rw [wC975]; decide +kernel

/-- `c975`: to the teardown with the capacity `0`, to `free` with it not. -/
theorem slC975 : (cdOk (atN 8350) (cCap, true) (run code jumpTargets stopsE (c975).i (c975).S) &&
    cdOk (callN 8350) (cCap, false) (run code jumpTargets stopsE (c975).i (c975).S)) = true := by
  rw [wC975]; decide +kernel

end

end ProverAsm.Bus.X64.Products.RL.E
