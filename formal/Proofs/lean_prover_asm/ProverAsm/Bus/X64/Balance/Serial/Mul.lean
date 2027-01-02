module

public import ProverAsm.Bus.X64.Balance.Serial.Cuts
import ProverAsm.Heavy
public meta import ProverAsm.Bus.X64.Balance.Serial.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance

/-!
# The products of the last elements in the serial pass: the walks (x86-64)
-/

namespace ProverAsm.Bus.X64.Balance.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit ProverAsm.Bus.X64.Balance
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

set_option Elab.async false

@[expose] public section

sym_walk m1 := run code jtS [2782, 2890] (ma 2735 .rbx .r15).i (ma 2735 .rbx .r15).S
sym_walk m2 := run code jtS [2833, 2890] (mb 2782 24 .rbx .r15).i (mb 2782 24 .rbx .r15).S
sym_walk m3 := run code jtS [2890] (mb 2833 48 .rbx .r15).i (mb 2833 48 .rbx .r15).S
sym_walk n1 := run code jtS [2979, 2615] (ma 2932 .r9 .rbx).i (ma 2932 .r9 .rbx).S
sym_walk n2 := run code jtS [3031, 2615] (mb 2979 24 .r9 .rbx).i (mb 2979 24 .r9 .rbx).S
sym_walk n3 := run code jtS [2615] (mb 3031 48 .r9 .rbx).i (mb 3031 48 .r9 .rbx).S

end

end ProverAsm.Bus.X64.Balance.Serial
