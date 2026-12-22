module

public import ProverAsm.Bus.X64.Products.RL.E.Cuts
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.RL.E.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `gkr::prove_products_with`: `RL`'s part e's walks, the pool's dispatch and the reduction

Per cut `c`, the walk `w<c>` (stopping at `stopsE`) and the check of its leaves (`walkOk`):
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

theorem okLk8544 : walkOk callee eStops (lk 8544) eTgts (run code jumpTargets stopsE (lk 8544).i (lk 8544).S) = true := by
  heavy_decide

theorem okC1019 : walkOk callee eStops (c1019) eTgts (run code jumpTargets stopsE (c1019).i (c1019).S) = true := by
  heavy_decide

theorem okLk8033 : walkOk callee eStops (lk 8033) eTgts (run code jumpTargets stopsE (lk 8033).i (lk 8033).S) = true := by
  heavy_decide

theorem okPz1 : walkOk callee eStops (pz1) eTgts (run code jumpTargets stopsE (pz1).i (pz1).S) = true := by
  heavy_decide

theorem okSk : walkOk callee eStops (sk) eTgts (run code jumpTargets stopsE (sk).i (sk).S) = true := by
  heavy_decide

theorem okSk2 : walkOk callee eStops (sk2) eTgts (run code jumpTargets stopsE (sk2).i (sk2).S) = true := by
  heavy_decide

theorem okC952 : walkOk callee eStops (c952) eTgts (run code jumpTargets stopsE (c952).i (c952).S) = true := by
  heavy_decide

theorem okDrn : walkOk callee eStops (drn) eTgts (run code jumpTargets stopsE (drn).i (drn).S) = true := by
  heavy_decide

theorem okCx : walkOk callee eStops (cx) eTgts (run code jumpTargets stopsE (cx).i (cx).S) = true := by
  heavy_decide

theorem okWt : walkOk callee eStops (wt) eTgts (run code jumpTargets stopsE (wt).i (wt).S) = true := by
  heavy_decide

theorem okC957 : walkOk callee eStops (c957) eTgts (run code jumpTargets stopsE (c957).i (c957).S) = true := by
  heavy_decide

theorem okLk8560 : walkOk callee eStops (lk2 8560) eTgts (run code jumpTargets stopsE (lk2 8560).i (lk2 8560).S) = true := by
  heavy_decide

theorem okLk8086 : walkOk callee eStops (lk2 8086) eTgts (run code jumpTargets stopsE (lk2 8086).i (lk2 8086).S) = true := by
  heavy_decide

theorem okC1021 : walkOk callee eStops (c1021) eTgts (run code jumpTargets stopsE (c1021).i (c1021).S) = true := by
  heavy_decide

theorem okPz2 : walkOk callee eStops (pz2) eTgts (run code jumpTargets stopsE (pz2).i (pz2).S) = true := by
  heavy_decide

theorem okC1024 : walkOk callee eStops (c1024) eTgts (run code jumpTargets stopsE (c1024).i (c1024).S) = true := by
  heavy_decide

theorem okPz3 : walkOk callee eStops (pz3) eTgts (run code jumpTargets stopsE (pz3).i (pz3).S) = true := by
  heavy_decide

theorem okC962 : walkOk callee eStops (c962) eTgts (run code jumpTargets stopsE (c962).i (c962).S) = true := by
  heavy_decide

theorem okFw1 : walkOk callee eStops (fw1) eTgts (run code jumpTargets stopsE (fw1).i (fw1).S) = true := by
  heavy_decide

theorem okC964 : walkOk callee eStops (c964) eTgts (run code jumpTargets stopsE (c964).i (c964).S) = true := by
  heavy_decide

theorem okPz4 : walkOk callee eStops (pz4) eTgts (run code jumpTargets stopsE (pz4).i (pz4).S) = true := by
  heavy_decide

theorem okC965 : walkOk callee eStops (c965) eTgts (run code jumpTargets stopsE (c965).i (c965).S) = true := by
  heavy_decide

theorem okFw2 : walkOk callee eStops (fw2) eTgts (run code jumpTargets stopsE (fw2).i (fw2).S) = true := by
  heavy_decide

theorem okJ969 : walkOk callee eStops (j969) eTgts (run code jumpTargets stopsE (j969).i (j969).S) = true := by
  heavy_decide

theorem okRd : walkOk callee eStops (rd) eTgts (run code jumpTargets stopsE (rd).i (rd).S) = true := by
  heavy_decide

end

end ProverAsm.Bus.X64.Products.RL.E
