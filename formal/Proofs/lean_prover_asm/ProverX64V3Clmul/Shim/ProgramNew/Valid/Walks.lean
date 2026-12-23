module

public import ProverX64V3Clmul.Shim.ProgramNew.Valid.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.ProgramNew.Valid.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Isa.ProgramNew

/-!
# `Program::new`'s check: the walks

From `valid0`, the head and each check's cut to the next cuts (`cutsV`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Valid

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew

set_option Elab.async false

@[expose] public section

sym_walk wV0 := run code jumpTargets cutsV valid0.i valid0.S
sym_walk wHead := run code jumpTargets cutsV head.i head.S
sym_walk wJt := run code jumpTargets cutsV jt.i jt.S
sym_walk w102 := run code jumpTargets cutsV (chk label_102Offset).i (chk label_102Offset).S
sym_walk w104 := run code jumpTargets cutsV (chk label_104Offset).i (chk label_104Offset).S
sym_walk w106 := run code jumpTargets cutsV (chk label_106Offset).i (chk label_106Offset).S
sym_walk w118 := run code jumpTargets cutsV (chk label_118Offset).i (chk label_118Offset).S
sym_walk w126 := run code jumpTargets cutsV (chk label_126Offset).i (chk label_126Offset).S
sym_walk w121 := run code jumpTargets cutsV (chk label_121Offset).i (chk label_121Offset).S

end

end ProverX64V3Clmul.Shim.ProgramNew.Valid
