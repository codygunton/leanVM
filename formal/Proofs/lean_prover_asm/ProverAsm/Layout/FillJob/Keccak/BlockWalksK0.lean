module

public import ProverAsm.Layout.FillJob.Keccak.BlockWalksK00
public import ProverAsm.Layout.FillJob.Keccak.BlockWalksK01

/-!
# `KECCAK`'s block closure: the walks of the groups 0 to 3

One walk from each group's cuts `cGr q`, `cM1 q` and `cA q`, their edges (`edge_A_B_j`) and the checks of their leaves
(`Keccak.BlockWalksKDefs`), in the module of the walks, so the kernel reads the walks' states from this module.
-/
