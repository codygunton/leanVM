module

public import ProverX64V3Clmul.PlanNew.NextCuts
public meta import ProverX64V3Clmul.PlanNew.NextCuts
public meta import Elf.X64.Sym.WalkCmd

/-!
# The hints' iterator: its walks

Each cut's walk (`ProverX64V3Clmul.PlanNew.NextCuts`), from the cut's template to the next cuts.
-/

namespace ProverX64V3Clmul.PlanNew

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.ExecutePlanNext

set_option Elab.async false

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S
sym_walk w16 := run code (jumpTable code) cuts c16.i c16.S
sym_walk w22 := run code (jumpTable code) cuts c22.i c22.S
sym_walk w27 := run code (jumpTable code) cuts c27.i c27.S
sym_walk w50 := run code (jumpTable code) cuts c50.i c50.S
sym_walk w89 := run code (jumpTable code) cuts c89.i c89.S
sym_walk w105 := run code (jumpTable code) cuts c105.i c105.S
sym_walk w113 := run code (jumpTable code) cuts c113.i c113.S
sym_walk w125 := run code (jumpTable code) cuts c125.i c125.S
sym_walk w146 := run code (jumpTable code) cuts c146.i c146.S
sym_walk w157 := run code (jumpTable code) cuts c157.i c157.S
sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S
sym_walk w162 := run code (jumpTable code) cuts c162.i c162.S
sym_walk w184 := run code (jumpTable code) cuts c184.i c184.S
sym_walk w190 := run code (jumpTable code) cuts c190.i c190.S
sym_walk w204 := run code (jumpTable code) cuts c204.i c204.S
sym_walk w211 := run code (jumpTable code) cuts c211.i c211.S
sym_walk w231 := run code (jumpTable code) cuts c231.i c231.S
sym_walk w237 := run code (jumpTable code) cuts c237.i c237.S
sym_walk w244 := run code (jumpTable code) cuts c244.i c244.S
sym_walk w256 := run code (jumpTable code) cuts c256.i c256.S
sym_walk w263 := run code (jumpTable code) cuts c263.i c263.S
sym_walk w266 := run code (jumpTable code) cuts c266.i c266.S
sym_walk w281 := run code (jumpTable code) cuts c281.i c281.S
sym_walk w297 := run code (jumpTable code) cuts c297.i c297.S
sym_walk w302 := run code (jumpTable code) cuts c302.i c302.S
sym_walk w306 := run code (jumpTable code) cuts c306.i c306.S

end ProverX64V3Clmul.PlanNew
