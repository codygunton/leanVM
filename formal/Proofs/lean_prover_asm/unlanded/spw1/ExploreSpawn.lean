module

public import ProverAsm.Runtime.X64.Spawn.HooksDropWalks
public meta import ProverAsm.Runtime.X64.Spawn.HooksDropWalks
public import ProverAsm.Runtime.X64.Spawn.GetenvWalks
public meta import ProverAsm.Runtime.X64.Spawn.GetenvWalks
public import ProverAsm.Runtime.X64.Spawn.CStrFromVecWalks
public meta import ProverAsm.Runtime.X64.Spawn.CStrFromVecWalks
public import ProverAsm.Runtime.X64.Spawn.ThreadNewWalks
public meta import ProverAsm.Runtime.X64.Spawn.ThreadNewWalks
public meta import Lean.Elab.Command

/-! Exploration only (not committed, SpawnFns): the walks' leaves. -/

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime.Spawn

public meta section

/-- A walk's leaves, the registers that changed only. -/
def show_ (n : String) (o : Option (List Leaf)) : IO Unit := do
  IO.println s!"== {n}"
  match o with
  | none => IO.println "  none"
  | some lv => for lf in lv do
    IO.println s!" stop {repr lf.stop}\n   conds {repr lf.conds}\n   mem {repr lf.S.mem}"
    for (r, v) in allRegs.zip lf.S.regs do
      if v != some (.reg r) then IO.println s!"   {repr r} := {repr v}"

end

#eval show_ "hooks" (run ProverX64V3Clmul.Runtime.SpawnHooksDrop.code ProverX64V3Clmul.Runtime.SpawnHooksDrop.jumpTargets [] 0 HooksDrop.entryS)

section
open ProverX64V3Clmul.Runtime.Getenv0 ProverAsm.Runtime.Spawn.Getenv
#eval show_ "env 0" (run code jumpTargets [60] 0 (cut 0 [(.rsp, .ptr 0 48), (.rdi, .ptr 1 0)]))
#eval show_ "env 19" (run code jumpTargets [64] 19 (cut 1 body))
#eval show_ "env 24" (run code jumpTargets [64] 24 (cut 1 body))
#eval show_ "env 29" (run code jumpTargets [72] 29 (cut 1 body))
#eval show_ "env 36" (run code jumpTargets [64] 36 (cut 1 body))
#eval show_ "env 72" (run code jumpTargets [] 72 (cut 1 body))
end

section
open ProverX64V3Clmul.Runtime.CStringFromVec ProverAsm.Runtime.Spawn.CStrFromVec
#eval show_ "cstr 0" (run code jumpTargets [11, 33] 0 entryS)
#eval show_ "cstr 11" (run code jumpTargets [28] 11 zeroS)
#eval show_ "cstr 22" (run code jumpTargets [] 22 backS)
#eval show_ "cstr 33" (run code jumpTargets [] 33 atS)
#eval show_ "cstr 41" (run code jumpTargets [] 41 (grownS 0))
#eval show_ "cstr 41f" (run code jumpTargets [] 41 failS)
end

section
open ProverX64V3Clmul.Runtime.ThreadNew ProverAsm.Runtime.Spawn.ThreadNew
#eval show_ "tn 0" (run code jumpTargets [13, 26] 0 entryS)
#eval show_ "tn 79" (run code jumpTargets [] 79 frameS)
#eval show_ "tn 85" (run code jumpTargets [] 85 mallocS)
#eval show_ "tn 90" (run code jumpTargets [118] 90 blockS)
#eval show_ "tn 90n" (run code jumpTargets [92] 90 frameS)
#eval show_ "tn 106" (run code jumpTargets [] 106 frameS)
end
