module

public import ProverAsm.Whir.Rec.OpenFirst.Order.Cuts
public meta import ProverAsm.Whir.Rec.OpenFirst.Order.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
import ProverAsm.Heavy

/-!
# The opened leaves are sorted and made unique: the walks (x86-64)

`wI`: the code from the cut at directive `I` to the next cuts, each path with its conditions and its state.
-/

namespace ProverAsm.Whir.Rec.OpenFirst.Order

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The targets of the jumps of this code. -/
def jt : List (Nat × Nat) := [(6965, 7504), (6967, 7011), (6971, 7062), (6976, 7058), (6980, 6973), (6982, 7060), (6987, 6992), (6991, 6842), (6995, 6988), (6998, 6988), (7003, 6988), (7010, 6988), (7013, 7064), (7016, 7521), (7021, 7037), (7036, 4870), (7041, 7030), (7051, 7022), (7055, 7047), (7057, 7024), (7066, 7127), (7073, 7079), (7076, 7069), (7078, 7102), (7081, 7102), (7086, 7097), (7090, 7093), (7101, 7109), (7104, 3748), (7108, 7102), (7112, 7117), (7115, 7105), (7116, 7123), (7122, 7105), (7126, 7105), (7132, 7142), (7141, 7067), (7146, 7162), (7152, 7158), (7156, 7148), (7157, 7160), (7166, 7137), (7172, 7133), (7176, 7168), (7177, 7135), (7508, 7067)]

sym_walk w6963 := run code jt cuts c6963.i c6963.S

sym_walk w7508 := run code jt cuts c7508.i c7508.S

sym_walk w7142 := run code jt cuts c7142.i c7142.S

sym_walk w7148 := run code jt cuts c7148.i c7148.S

sym_walk w7153 := run code jt cuts c7153.i c7153.S

sym_walk w7160 := run code jt cuts c7160.i c7160.S

sym_walk w7168 := run code jt cuts c7168.i c7168.S

sym_walk w7173 := run code jt cuts c7173.i c7173.S

sym_walk w7135 := run code jt cuts c7135.i c7135.S

sym_walk w7069 := run code jt cuts c7069.i c7069.S

sym_walk w7087 := run code jt cuts c7087.i c7087.S

sym_walk w7109 := run code jt cuts c7109.i c7109.S

sym_walk w7117 := run code jt cuts c7117.i c7117.S

sym_walk w7120 := run code jt cuts c7120.i c7120.S

sym_walk w7123 := run code jt cuts c7123.i c7123.S

end

end ProverAsm.Whir.Rec.OpenFirst.Order
