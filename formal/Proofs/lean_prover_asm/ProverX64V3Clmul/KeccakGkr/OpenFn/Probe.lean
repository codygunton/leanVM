import ProverX64V3Clmul.KeccakGkr.OpenFn.Draw
import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenOpen
namespace ProverX64V3Clmul.KeccakGkr.OpenFn
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr.OpenOpen
def sh (x : Option (List Leaf)) (rs : List Reg64) (ws : List (Nat × Nat)) := x.map (·.map fun lf => (repr lf.stop, rs.map (fun r => repr (lf.S.reg r)), repr lf.S.mem, repr lf.conds))
#eval sh (run code jumpTargets [8] 0 (init [48] [(.rsp, .ptr 0 48)])) [.rsp, .rbx,.r9] []
#eval sh (run code jumpTargets [38] 16 (vS [288,8,8] [1,2] [(.rsp, .ptr 0 16), (.rbx, .ptr 1 0),(.r14,.lit 12),(.rax,.lit 1)] [⟨1,8,8,.var 1⟩,⟨1,16,8,.var 2⟩,⟨1,24,8,.var 3⟩,⟨2,0,8,.var 4⟩] [] [(.ptr 0 896,2,0)])) [.rcx,.rax,.rdx] []
#eval sh (run code jumpTargets [38] 16 (vS [288] [] [(.rsp, .ptr 0 16), (.rbx, .ptr 1 0),(.r14,.lit 12),(.rax,.lit 0)] [])) [.rdi,.rsi,.r14] []
