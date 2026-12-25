module

public import ProverAsm.Bus.X64.Products.RL.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Div
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Div
public meta import ProverAsm.Bus.X64.Products.RL.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `gkr::prove_products_with`: `RL`'s walks, the fold's dispatch, tree 2

The symbolic walks of `RL`'s cuts (`RL/Cuts.lean`), of the last round's fold's dispatch for tree 2 (`stopsD ++ stopsF`). A walk that reaches a division goes on after it from `afterDiv 380 381` of its state.
-/

namespace ProverAsm.Bus.X64.Products.RL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

@[expose] public section

sym_walk wD2_5635 := run code jumpTargets (stopsD ++ stopsF) (dp 2 5635).i (dp 2 5635).S
sym_walk wD2_5635_2 := run code jumpTargets (stopsD ++ stopsF) 5663 (afterDiv 380 381 wD2_5635.S2)
sym_walk wD2_5635_3 := run code jumpTargets (stopsD ++ stopsF) 5651 (afterDiv 380 381 wD2_5635.S3)
sym_walk wD2_6108 := run code jumpTargets (stopsD ++ stopsF) (dp 2 6108).i (dp 2 6108).S
sym_walk wD2_6108_1 := run code jumpTargets (stopsD ++ stopsF) 5663 (afterDiv 380 381 wD2_6108.S1)
sym_walk wD2_6108_2 := run code jumpTargets (stopsD ++ stopsF) 5651 (afterDiv 380 381 wD2_6108.S2)
sym_walk wD2_5664 := run code jumpTargets (stopsD ++ stopsF) (d637 2).i (d637 2).S
sym_walk wD2_5664_0 := run code jumpTargets (stopsD ++ stopsF) 5696 (afterDiv 380 381 wD2_5664.S0)
sym_walk wD2_5664_1 := run code jumpTargets (stopsD ++ stopsF) 5690 (afterDiv 380 381 wD2_5664.S1)
sym_walk wD2_5697 := run code jumpTargets (stopsD ++ stopsF) (d640 2).i (d640 2).S
sym_walk wD2_5697_0 := run code jumpTargets (stopsD ++ stopsF) 5709 (afterDiv 380 381 wD2_5697.S0)
sym_walk wD2_5697_1 := run code jumpTargets (stopsD ++ stopsF) 5704 (afterDiv 380 381 wD2_5697.S1)
sym_walk wD2_5709 := run code jumpTargets (stopsD ++ stopsF) (d643 2).i (d643 2).S
sym_walk wD2_5718 := run code jumpTargets (stopsD ++ stopsF) (dj 2).i (dj 2).S
sym_walk wD2_6111 := run code jumpTargets (stopsD ++ stopsF) (dq 2 6111).i (dq 2 6111).S
sym_walk wD2_6114 := run code jumpTargets (stopsD ++ stopsF) (dq 2 6114).i (dq 2 6114).S
sym_walk wD2_5737 := run code jumpTargets (stopsD ++ stopsF) (pb 2).i (pb 2).S
sym_walk wD2_6118 := run code jumpTargets (stopsD ++ stopsF) (dlk 2 6118).i (dlk 2 6118).S
sym_walk wD2_6124 := run code jumpTargets (stopsD ++ stopsF) (dlk 2 6124).i (dlk 2 6124).S
sym_walk wD2_5772 := run code jumpTargets (stopsD ++ stopsF) (dr 2 5772).i (dr 2 5772).S
sym_walk wD2_5775 := run code jumpTargets (stopsD ++ stopsF) (dcx 2).i (dcx 2).S
sym_walk wD2_5785 := run code jumpTargets (stopsD ++ stopsF) (dw 2).i (dw 2).S
sym_walk wD2_6133 := run code jumpTargets (stopsD ++ stopsF) (dm 2 6133).i (dm 2 6133).S
sym_walk wD2_6139 := run code jumpTargets (stopsD ++ stopsF) (dm 2 6139).i (dm 2 6139).S
sym_walk wD2_6152 := run code jumpTargets (stopsD ++ stopsF) (du 2 6152).i (du 2 6152).S
sym_walk wD2_6171 := run code jumpTargets (stopsD ++ stopsF) (du 2 6171).i (du 2 6171).S
sym_walk wD2_6179 := run code jumpTargets (stopsD ++ stopsF) (dv 2).i (dv 2).S
sym_walk wD2_6164 := run code jumpTargets (stopsD ++ stopsF) (dz 2).i (dz 2).S
sym_walk wD2_6087 := run code jumpTargets (stopsD ++ stopsF) (dk 2).i (dk 2).S
sym_walk wD2_6105 := run code jumpTargets (stopsD ++ stopsF) (dk2 2).i (dk2 2).S
sym_walk wD2_5840 := run code jumpTargets (stopsD ++ stopsF) (ds 2 5840).i (ds 2 5840).S
sym_walk wD2_5840_1 := run code jumpTargets (stopsD ++ stopsF) 5872 (afterDiv 380 381 wD2_5840.S1)
sym_walk wD2_5840_2 := run code jumpTargets (stopsD ++ stopsF) 5854 (afterDiv 380 381 wD2_5840.S2)
sym_walk wD2_5887 := run code jumpTargets (stopsD ++ stopsF) (ds 2 5887).i (ds 2 5887).S
sym_walk wD2_6106 := run code jumpTargets (stopsD ++ stopsF) (dStub 2 6106).i (dStub 2 6106).S
sym_walk wD2_6109 := run code jumpTargets (stopsD ++ stopsF) (dStub 2 6109).i (dStub 2 6109).S
sym_walk wD2_6112 := run code jumpTargets (stopsD ++ stopsF) (dStub 2 6112).i (dStub 2 6112).S
sym_walk wD2_6115 := run code jumpTargets (stopsD ++ stopsF) (dStub 2 6115).i (dStub 2 6115).S
sym_walk wD2_6122 := run code jumpTargets (stopsD ++ stopsF) (dStub 2 6122).i (dStub 2 6122).S
sym_walk wD2_5769 := run code jumpTargets (stopsD ++ stopsF) (dStub 2 5769).i (dStub 2 5769).S
sym_walk wD2_6130 := run code jumpTargets (stopsD ++ stopsF) (dStub 2 6130).i (dStub 2 6130).S
sym_walk wD2_6137 := run code jumpTargets (stopsD ++ stopsF) (dStub 2 6137).i (dStub 2 6137).S
sym_walk wD2_6144 := run code jumpTargets (stopsD ++ stopsF) (dStub 2 6144).i (dStub 2 6144).S
sym_walk wD2_6156 := run code jumpTargets (stopsD ++ stopsF) (dStub 2 6156).i (dStub 2 6156).S
sym_walk wD2_6168 := run code jumpTargets (stopsD ++ stopsF) (dStub 2 6168).i (dStub 2 6168).S
sym_walk wD2_6176 := run code jumpTargets (stopsD ++ stopsF) (dStub 2 6176).i (dStub 2 6176).S

end

end ProverAsm.Bus.X64.Products.RL
