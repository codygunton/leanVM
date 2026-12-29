module

public import ProverAsm.Runtime.OpenSite
public import ProverAsm.Runtime.QuietKit
public import ProverAsm.Heavy
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecuteOnce

/-!
# Part of `DispWindow` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.ExecOnce.DispWindow`:
`openCert`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.Window

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)

@[expose] public section

/-- The window: `drain`'s call, the read of a worker's flag, the loop's register, the labels. -/
def openCert : Open.Cert := ⟨299, 430, [.rbp], [], [], [(".LExecuteExecuteOnce_45", 297),
    (".LExecuteExecuteOnce_69", 418),
  (".LExecuteExecuteOnce_70", 425), (".LExecuteExecuteOnce_71", 429), (".LExecuteExecuteOnce_560", 3157)]⟩

end

end ProverX64V3Clmul.Execute.ExecOnce.Window
