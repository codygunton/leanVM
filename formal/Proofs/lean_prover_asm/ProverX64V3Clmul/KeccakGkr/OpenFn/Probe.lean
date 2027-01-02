import ProverX64V3Clmul.KeccakGkr.OpenFn.Draw
import ProverX64V3Clmul.KeccakGkr.OpenFn.RunArr
import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenOpen
namespace ProverX64V3Clmul.KeccakGkr.OpenFn
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr.OpenOpen
def sh (x : Option (List Leaf)) (rs : List Reg64) := x.map (·.map fun lf => (repr lf.stop, rs.map (fun r => repr (lf.S.reg r)), repr lf.S.mem, repr lf.conds))
def gS0 (ss ro : List Nat) (known : List (Reg64 × Sym)) (ws : List Write) (al : List (Sym × Nat × Int) := []) (bd : List (Sym × Nat) := []) : SState :=
  withB bd (withV [] (vS ss ro ((.rsp, .ptr 0 16) :: known) ws [] al))
def argAl (r : Nat) : List (Sym × Nat × Int) := [(.ptr 0 896, r, 0), (.ptr 0 904, r + 1, 0), (.ptr 0 912, r + 2, 0)]
#eval sh (run code jumpTargets [38] 16 (gS0 [288,8,8,8] [1,2,3,4] [(.rbx, .ptr 1 0),(.r14,.lit 12),(.rax,.lit 1)] [⟨1,8,8,.var 0⟩,⟨1,16,8,.var 1⟩,⟨1,24,8,.var 2⟩,⟨2,0,8,.var 3⟩] (argAl 2) [frAl])) [.rcx,.rax,.rdx,.r12]
#eval sh (run code jumpTargets [38] 32 (gS0 [8,8,8] [1,2,3] [(.r14,.lit 12)] [⟨1,0,8,.var 0⟩] (argAl 1))) [.rcx,.rax,.rdx,.r12]
#eval sh (run code jumpTargets [] 39 (gS0 [8,8,8] [1,2,3] [(.r14,.lit 12),(.rax,.lit 2)] [⟨1,0,8,.var 0⟩,⟨2,0,8,.var 1⟩,⟨3,0,8,.var 2⟩] (argAl 1))) [.rdi,.rsi,.rdx,.rcx,.r8,.r9,.r13,.rbp]
#eval sh (run code jumpTargets [73] 50 (gS0 [] [] [(.r12,.var 0)] [⟨0,680,8,.var 1⟩,⟨0,688,8,.lit 4096⟩])) [.r8,.r15,.rbx,.rdi,.rax,.rcx,.r14]
