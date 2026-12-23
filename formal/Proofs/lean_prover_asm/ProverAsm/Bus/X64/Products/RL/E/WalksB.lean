module

public import ProverAsm.Bus.X64.Products.RL.E.Step
public import ProverAsm.Heavy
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

theorem okLk8544 : eOk (lk 8544) (run code jumpTargets stopsE (lk 8544).i (lk 8544).S) = true := by
  heavy_decide

theorem okC1019 : eOk (c1019) (run code jumpTargets stopsE (c1019).i (c1019).S) = true := by
  heavy_decide

theorem okLk8033 : eOk (lk 8033) (run code jumpTargets stopsE (lk 8033).i (lk 8033).S) = true := by
  heavy_decide

theorem okPz1 : eOk (pz1) (run code jumpTargets stopsE (pz1).i (pz1).S) = true := by
  heavy_decide

theorem okSk : eOk (sk) (run code jumpTargets stopsE (sk).i (sk).S) = true := by
  heavy_decide

theorem okSk2 : eOk (sk2) (run code jumpTargets stopsE (sk2).i (sk2).S) = true := by
  heavy_decide

theorem okC952 : eOk (c952) (run code jumpTargets stopsE (c952).i (c952).S) = true := by
  heavy_decide

theorem okDrn : eOk (drn) (run code jumpTargets stopsE (drn).i (drn).S) = true := by
  heavy_decide

theorem okCx : eOk (cx) (run code jumpTargets stopsE (cx).i (cx).S) = true := by
  heavy_decide

theorem okWt : eOk (wt) (run code jumpTargets stopsE (wt).i (wt).S) = true := by
  heavy_decide

theorem okC957 : eOk (c957) (run code jumpTargets stopsE (c957).i (c957).S) = true := by
  heavy_decide

theorem okLk8560 : eOk (lk2 8560) (run code jumpTargets stopsE (lk2 8560).i (lk2 8560).S) = true := by
  heavy_decide

theorem okLk8086 : eOk (lk2 8086) (run code jumpTargets stopsE (lk2 8086).i (lk2 8086).S) = true := by
  heavy_decide

theorem okC1021 : eOk (c1021) (run code jumpTargets stopsE (c1021).i (c1021).S) = true := by
  heavy_decide

theorem okPz2 : eOk (pz2) (run code jumpTargets stopsE (pz2).i (pz2).S) = true := by
  heavy_decide

theorem okC1024 : eOk (c1024) (run code jumpTargets stopsE (c1024).i (c1024).S) = true := by
  heavy_decide

theorem okPz3 : eOk (pz3) (run code jumpTargets stopsE (pz3).i (pz3).S) = true := by
  heavy_decide

theorem okC962 : eOk (c962) (run code jumpTargets stopsE (c962).i (c962).S) = true := by
  heavy_decide

theorem okFw1 : eOk (fw1) (run code jumpTargets stopsE (fw1).i (fw1).S) = true := by
  heavy_decide

theorem okC964 : eOk (c964) (run code jumpTargets stopsE (c964).i (c964).S) = true := by
  heavy_decide

theorem okPz4 : eOk (pz4) (run code jumpTargets stopsE (pz4).i (pz4).S) = true := by
  heavy_decide

theorem okC965 : eOk (c965) (run code jumpTargets stopsE (c965).i (c965).S) = true := by
  heavy_decide

theorem okFw2 : eOk (fw2) (run code jumpTargets stopsE (fw2).i (fw2).S) = true := by
  heavy_decide

theorem okJ969 : eOk (j969) (run code jumpTargets stopsE (j969).i (j969).S) = true := by
  heavy_decide

theorem okRd : eOk (rd) (run code jumpTargets stopsE (rd).i (rd).S) = true := by
  heavy_decide

/-! ### `j969`: to the slots' reduction (`rd`), the teardown, or `free` of the slots' block -/

theorem weJ969 : walkR j969 [cutF 8350] [cutF 8350] (fun C => callee C.i) [rd.i] eStops
    (run code jumpTargets stopsE (j969).i (j969).S) = true := by
  heavy_decide

theorem crJ969 : callR j969 (cutF 8350) (fun C => callee C.i) [(.rdi, .var 1407)]
    (run code jumpTargets stopsE (j969).i (j969).S) = true := by
  heavy_decide

theorem lbJ969 : lbOk (cutF 8350) "free" (run code jumpTargets stopsE (j969).i (j969).S) = true := by
  heavy_decide

theorem glJ969 : glOk eKeep j969 [cutF 8350] [cutF 8350] (fun C => callee C.i)
    (run code jumpTargets stopsE (j969).i (j969).S) = true := by
  heavy_decide

/-- `j969`: to the teardown with the capacity `0`, to `free` with it not. -/
theorem slJ969 : (cdOk (atN 8350) (cCap, true) (run code jumpTargets stopsE (j969).i (j969).S) &&
    cdOk (callN 8350) (cCap, false) (run code jumpTargets stopsE (j969).i (j969).S)) = true := by
  heavy_decide

end

end ProverAsm.Bus.X64.Products.RL.E
