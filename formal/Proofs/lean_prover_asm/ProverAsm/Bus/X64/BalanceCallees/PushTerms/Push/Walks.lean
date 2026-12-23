module

public import ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push.Cuts
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Call2
public meta import ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafPushTerms

/-!
# `leaf::push_terms`' walks
-/

namespace ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.LeafPushTerms

set_option Elab.async false

sym_walk wEntry := run code jumpTargets cuts entry.i entry.S
sym_walk wConst := run code jumpTargets cuts (arm 17).i (arm 17).S
sym_walk wIndex := run code jumpTargets cuts (arm 52).i (arm 52).S
sym_walk wScaled := run code jumpTargets cuts (arm 55).i (arm 55).S
sym_walk wProd := run code jumpTargets cuts (arm 91).i (arm 91).S
sym_walk wCol := run code jumpTargets cuts (arm 127).i (arm 127).S
sym_walk wPub := run code jumpTargets cuts (arm 132).i (arm 132).S
sym_walk wSum := run code jumpTargets cuts (arm 154).i (arm 154).S
sym_walk wDone := run code jumpTargets cuts done.i done.S
sym_walk wHead := run code jumpTargets cuts sumHead.i sumHead.S
sym_walk wNext := run code jumpTargets cuts sumNext.i sumNext.S

end ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push
