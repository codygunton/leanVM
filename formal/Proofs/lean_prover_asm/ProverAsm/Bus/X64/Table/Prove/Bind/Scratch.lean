module
public import ProverAsm.Bus.X64.Table.Prove.Bind.FewWalks
public meta import ProverAsm.Bus.X64.Table.Prove.Bind.FewWalks
import all ProverAsm.Bus.X64.Table.Prove.Bind.FewWalks
namespace ProverAsm.Bus.X64.Table.Prove.Bind
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
#check wPairHead
#check wPairEnd
#check wOneHead
#check wLaneEnd
#eval [Reg64.r10, .r11, .rcx, .rsi, .rdi, .rdx, .r13].map fun r ↦ repr (wPairHead.S1.reg r)
#eval [Reg64.r10, .rcx, .rdx].map fun r ↦ repr (wOneHead.S1.reg r)
#eval repr wOneHead.S1.vregs
#eval repr (wOneHead.S1.mem.map fun w ↦ (w.off, w.n, match w.v with | .bin .. => w.v | _ => .lit 0))
#eval [Reg64.rcx, .r13, .rdx].map fun r ↦ repr (wLaneEnd.S0.reg r)
#eval [Reg64.rcx, .r13, .rdx, .rsi].map fun r ↦ repr (wPairEnd.S0.reg r)
#eval repr wPairEnd.S0.mem
#eval repr (wPair.S0.mem.map fun w ↦ (w.r, w.off, w.n))
#eval repr (wLane4.S0.mem.map fun w ↦ (w.r, w.off, w.n))
#eval repr (wPairHead.S1.mem.map fun w ↦ (w.r, w.off, w.n))
end ProverAsm.Bus.X64.Table.Prove.Bind
