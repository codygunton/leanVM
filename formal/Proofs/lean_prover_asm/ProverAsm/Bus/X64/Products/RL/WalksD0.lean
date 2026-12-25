module

public import ProverAsm.Bus.X64.Products.RL.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Div
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Div
public meta import ProverAsm.Bus.X64.Products.RL.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `gkr::prove_products_with`: `RL`'s walks, the fold's dispatch, tree 0

The symbolic walks of `RL`'s cuts (`RL/Cuts.lean`), of the last round's fold's dispatch for tree 0 (`stopsD ++ stopsF`). A walk that reaches a division goes on after it from `afterDiv 380 381` of its state.
-/

namespace ProverAsm.Bus.X64.Products.RL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

@[expose] public section

sym_walk wD0_5635 := run code jumpTargets (stopsD ++ stopsF) (dp 0 5635).i (dp 0 5635).S
sym_walk wD0_5635_2 := run code jumpTargets (stopsD ++ stopsF) 5663 (afterDiv 380 381 wD0_5635.S2)
sym_walk wD0_5635_3 := run code jumpTargets (stopsD ++ stopsF) 5651 (afterDiv 380 381 wD0_5635.S3)
sym_walk wD0_6108 := run code jumpTargets (stopsD ++ stopsF) (dp 0 6108).i (dp 0 6108).S
sym_walk wD0_6108_1 := run code jumpTargets (stopsD ++ stopsF) 5663 (afterDiv 380 381 wD0_6108.S1)
sym_walk wD0_6108_2 := run code jumpTargets (stopsD ++ stopsF) 5651 (afterDiv 380 381 wD0_6108.S2)
sym_walk wD0_5664 := run code jumpTargets (stopsD ++ stopsF) (d637 0).i (d637 0).S
sym_walk wD0_5664_0 := run code jumpTargets (stopsD ++ stopsF) 5696 (afterDiv 380 381 wD0_5664.S0)
sym_walk wD0_5664_1 := run code jumpTargets (stopsD ++ stopsF) 5690 (afterDiv 380 381 wD0_5664.S1)
sym_walk wD0_5697 := run code jumpTargets (stopsD ++ stopsF) (d640 0).i (d640 0).S
sym_walk wD0_5697_0 := run code jumpTargets (stopsD ++ stopsF) 5709 (afterDiv 380 381 wD0_5697.S0)
sym_walk wD0_5697_1 := run code jumpTargets (stopsD ++ stopsF) 5704 (afterDiv 380 381 wD0_5697.S1)
sym_walk wD0_5709 := run code jumpTargets (stopsD ++ stopsF) (d643 0).i (d643 0).S
sym_walk wD0_5718 := run code jumpTargets (stopsD ++ stopsF) (dj 0).i (dj 0).S
sym_walk wD0_6111 := run code jumpTargets (stopsD ++ stopsF) (dq 0 6111).i (dq 0 6111).S
sym_walk wD0_6114 := run code jumpTargets (stopsD ++ stopsF) (dq 0 6114).i (dq 0 6114).S
sym_walk wD0_5737 := run code jumpTargets (stopsD ++ stopsF) (pb 0).i (pb 0).S
sym_walk wD0_6118 := run code jumpTargets (stopsD ++ stopsF) (dlk 0 6118).i (dlk 0 6118).S
sym_walk wD0_6124 := run code jumpTargets (stopsD ++ stopsF) (dlk 0 6124).i (dlk 0 6124).S
sym_walk wD0_5772 := run code jumpTargets (stopsD ++ stopsF) (dr 0 5772).i (dr 0 5772).S
sym_walk wD0_5775 := run code jumpTargets (stopsD ++ stopsF) (dcx 0).i (dcx 0).S
sym_walk wD0_5785 := run code jumpTargets (stopsD ++ stopsF) (dw 0).i (dw 0).S
sym_walk wD0_6133 := run code jumpTargets (stopsD ++ stopsF) (dm 0 6133).i (dm 0 6133).S
sym_walk wD0_6139 := run code jumpTargets (stopsD ++ stopsF) (dm 0 6139).i (dm 0 6139).S
sym_walk wD0_6152 := run code jumpTargets (stopsD ++ stopsF) (du 0 6152).i (du 0 6152).S
sym_walk wD0_6171 := run code jumpTargets (stopsD ++ stopsF) (du 0 6171).i (du 0 6171).S
sym_walk wD0_6179 := run code jumpTargets (stopsD ++ stopsF) (dv 0).i (dv 0).S
sym_walk wD0_6164 := run code jumpTargets (stopsD ++ stopsF) (dz 0).i (dz 0).S
sym_walk wD0_6087 := run code jumpTargets (stopsD ++ stopsF) (dk 0).i (dk 0).S
sym_walk wD0_6105 := run code jumpTargets (stopsD ++ stopsF) (dk2 0).i (dk2 0).S
sym_walk wD0_5840 := run code jumpTargets (stopsD ++ stopsF) (ds 0 5840).i (ds 0 5840).S
sym_walk wD0_5840_1 := run code jumpTargets (stopsD ++ stopsF) 5872 (afterDiv 380 381 wD0_5840.S1)
sym_walk wD0_5840_2 := run code jumpTargets (stopsD ++ stopsF) 5854 (afterDiv 380 381 wD0_5840.S2)
sym_walk wD0_5887 := run code jumpTargets (stopsD ++ stopsF) (ds 0 5887).i (ds 0 5887).S
sym_walk wD0_6106 := run code jumpTargets (stopsD ++ stopsF) (dStub 0 6106).i (dStub 0 6106).S
sym_walk wD0_6109 := run code jumpTargets (stopsD ++ stopsF) (dStub 0 6109).i (dStub 0 6109).S
sym_walk wD0_6112 := run code jumpTargets (stopsD ++ stopsF) (dStub 0 6112).i (dStub 0 6112).S
sym_walk wD0_6115 := run code jumpTargets (stopsD ++ stopsF) (dStub 0 6115).i (dStub 0 6115).S
sym_walk wD0_6122 := run code jumpTargets (stopsD ++ stopsF) (dStub 0 6122).i (dStub 0 6122).S
sym_walk wD0_5769 := run code jumpTargets (stopsD ++ stopsF) (dStub 0 5769).i (dStub 0 5769).S
sym_walk wD0_6130 := run code jumpTargets (stopsD ++ stopsF) (dStub 0 6130).i (dStub 0 6130).S
sym_walk wD0_6137 := run code jumpTargets (stopsD ++ stopsF) (dStub 0 6137).i (dStub 0 6137).S
sym_walk wD0_6144 := run code jumpTargets (stopsD ++ stopsF) (dStub 0 6144).i (dStub 0 6144).S
sym_walk wD0_6156 := run code jumpTargets (stopsD ++ stopsF) (dStub 0 6156).i (dStub 0 6156).S
sym_walk wD0_6168 := run code jumpTargets (stopsD ++ stopsF) (dStub 0 6168).i (dStub 0 6168).S
sym_walk wD0_6176 := run code jumpTargets (stopsD ++ stopsF) (dStub 0 6176).i (dStub 0 6176).S

end

end ProverAsm.Bus.X64.Products.RL
