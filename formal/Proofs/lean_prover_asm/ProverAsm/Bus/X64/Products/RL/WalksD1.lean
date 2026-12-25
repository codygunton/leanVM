module

public import ProverAsm.Bus.X64.Products.RL.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Div
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Div
public meta import ProverAsm.Bus.X64.Products.RL.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `gkr::prove_products_with`: `RL`'s walks, the fold's dispatch, tree 1

The symbolic walks of `RL`'s cuts (`RL/Cuts.lean`), of the last round's fold's dispatch for tree 1 (`stopsD ++ stopsF`). A walk that reaches a division goes on after it from `afterDiv 380 381` of its state.
-/

namespace ProverAsm.Bus.X64.Products.RL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

@[expose] public section

sym_walk wD1_5635 := run code jumpTargets (stopsD ++ stopsF) (dp 1 5635).i (dp 1 5635).S
sym_walk wD1_5635_2 := run code jumpTargets (stopsD ++ stopsF) 5663 (afterDiv 380 381 wD1_5635.S2)
sym_walk wD1_5635_3 := run code jumpTargets (stopsD ++ stopsF) 5651 (afterDiv 380 381 wD1_5635.S3)
sym_walk wD1_6108 := run code jumpTargets (stopsD ++ stopsF) (dp 1 6108).i (dp 1 6108).S
sym_walk wD1_6108_1 := run code jumpTargets (stopsD ++ stopsF) 5663 (afterDiv 380 381 wD1_6108.S1)
sym_walk wD1_6108_2 := run code jumpTargets (stopsD ++ stopsF) 5651 (afterDiv 380 381 wD1_6108.S2)
sym_walk wD1_5664 := run code jumpTargets (stopsD ++ stopsF) (d637 1).i (d637 1).S
sym_walk wD1_5664_0 := run code jumpTargets (stopsD ++ stopsF) 5696 (afterDiv 380 381 wD1_5664.S0)
sym_walk wD1_5664_1 := run code jumpTargets (stopsD ++ stopsF) 5690 (afterDiv 380 381 wD1_5664.S1)
sym_walk wD1_5697 := run code jumpTargets (stopsD ++ stopsF) (d640 1).i (d640 1).S
sym_walk wD1_5697_0 := run code jumpTargets (stopsD ++ stopsF) 5709 (afterDiv 380 381 wD1_5697.S0)
sym_walk wD1_5697_1 := run code jumpTargets (stopsD ++ stopsF) 5704 (afterDiv 380 381 wD1_5697.S1)
sym_walk wD1_5709 := run code jumpTargets (stopsD ++ stopsF) (d643 1).i (d643 1).S
sym_walk wD1_5718 := run code jumpTargets (stopsD ++ stopsF) (dj 1).i (dj 1).S
sym_walk wD1_6111 := run code jumpTargets (stopsD ++ stopsF) (dq 1 6111).i (dq 1 6111).S
sym_walk wD1_6114 := run code jumpTargets (stopsD ++ stopsF) (dq 1 6114).i (dq 1 6114).S
sym_walk wD1_5737 := run code jumpTargets (stopsD ++ stopsF) (pb 1).i (pb 1).S
sym_walk wD1_6118 := run code jumpTargets (stopsD ++ stopsF) (dlk 1 6118).i (dlk 1 6118).S
sym_walk wD1_6124 := run code jumpTargets (stopsD ++ stopsF) (dlk 1 6124).i (dlk 1 6124).S
sym_walk wD1_5772 := run code jumpTargets (stopsD ++ stopsF) (dr 1 5772).i (dr 1 5772).S
sym_walk wD1_5775 := run code jumpTargets (stopsD ++ stopsF) (dcx 1).i (dcx 1).S
sym_walk wD1_5785 := run code jumpTargets (stopsD ++ stopsF) (dw 1).i (dw 1).S
sym_walk wD1_6133 := run code jumpTargets (stopsD ++ stopsF) (dm 1 6133).i (dm 1 6133).S
sym_walk wD1_6139 := run code jumpTargets (stopsD ++ stopsF) (dm 1 6139).i (dm 1 6139).S
sym_walk wD1_6152 := run code jumpTargets (stopsD ++ stopsF) (du 1 6152).i (du 1 6152).S
sym_walk wD1_6171 := run code jumpTargets (stopsD ++ stopsF) (du 1 6171).i (du 1 6171).S
sym_walk wD1_6179 := run code jumpTargets (stopsD ++ stopsF) (dv 1).i (dv 1).S
sym_walk wD1_6164 := run code jumpTargets (stopsD ++ stopsF) (dz 1).i (dz 1).S
sym_walk wD1_6087 := run code jumpTargets (stopsD ++ stopsF) (dk 1).i (dk 1).S
sym_walk wD1_6105 := run code jumpTargets (stopsD ++ stopsF) (dk2 1).i (dk2 1).S
sym_walk wD1_5840 := run code jumpTargets (stopsD ++ stopsF) (ds 1 5840).i (ds 1 5840).S
sym_walk wD1_5840_1 := run code jumpTargets (stopsD ++ stopsF) 5872 (afterDiv 380 381 wD1_5840.S1)
sym_walk wD1_5840_2 := run code jumpTargets (stopsD ++ stopsF) 5854 (afterDiv 380 381 wD1_5840.S2)
sym_walk wD1_5887 := run code jumpTargets (stopsD ++ stopsF) (ds 1 5887).i (ds 1 5887).S
sym_walk wD1_6106 := run code jumpTargets (stopsD ++ stopsF) (dStub 1 6106).i (dStub 1 6106).S
sym_walk wD1_6109 := run code jumpTargets (stopsD ++ stopsF) (dStub 1 6109).i (dStub 1 6109).S
sym_walk wD1_6112 := run code jumpTargets (stopsD ++ stopsF) (dStub 1 6112).i (dStub 1 6112).S
sym_walk wD1_6115 := run code jumpTargets (stopsD ++ stopsF) (dStub 1 6115).i (dStub 1 6115).S
sym_walk wD1_6122 := run code jumpTargets (stopsD ++ stopsF) (dStub 1 6122).i (dStub 1 6122).S
sym_walk wD1_5769 := run code jumpTargets (stopsD ++ stopsF) (dStub 1 5769).i (dStub 1 5769).S
sym_walk wD1_6130 := run code jumpTargets (stopsD ++ stopsF) (dStub 1 6130).i (dStub 1 6130).S
sym_walk wD1_6137 := run code jumpTargets (stopsD ++ stopsF) (dStub 1 6137).i (dStub 1 6137).S
sym_walk wD1_6144 := run code jumpTargets (stopsD ++ stopsF) (dStub 1 6144).i (dStub 1 6144).S
sym_walk wD1_6156 := run code jumpTargets (stopsD ++ stopsF) (dStub 1 6156).i (dStub 1 6156).S
sym_walk wD1_6168 := run code jumpTargets (stopsD ++ stopsF) (dStub 1 6168).i (dStub 1 6168).S
sym_walk wD1_6176 := run code jumpTargets (stopsD ++ stopsF) (dStub 1 6176).i (dStub 1 6176).S

end

end ProverAsm.Bus.X64.Products.RL
