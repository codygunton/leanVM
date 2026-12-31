import Elf.X64.Sym.WalkCmd
import Bridge.ProverX64V3Clmul.Code.Isa.HashKeccakHash
open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Isa.HashKeccakHash
namespace KH
def withMemcpy (rsp : Nat) : SState :=
  (init [536, 8] [(.rsp, .ptr 0 rsp)]
    (aliases := [(.label "memcpy@GOTPCREL", 1, 0)])).withKnownBytes 1 0 8 (.label "memcpy")
def entryS : SState := withMemcpy 528
def loopS : SState := init [536, 136] [(.rsp, .ptr 0 8), (.r12, .ptr 1 0)]
def backS : SState := withMemcpy 8
def padAddr : Sym := .bin .add .W64 (.bin .add .W64 (.reg .rsp) (.reg .r14)) (.lit 208)
def padS : SState := init [1] [] (aliases := [(padAddr, (0, 0))])
def lastAddr : Sym := .bin .add .W64 (.reg .rsp) (.lit 343)
def lastS : SState := init [1] [] (aliases := [(lastAddr, (0, 0))])
def finS : SState := init [536] [(.rsp, .ptr 0 8)]
def outS : SState := init [536, 32] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]
def shw (o : Option (List Leaf)) : IO Unit := match o with
  | none => IO.println "NONE"
  | some l => for lf in l do
      IO.println s!"--- stop {repr lf.stop}\nconds {repr lf.conds}"
      for (r, i) in lf.S.regs.zipIdx do IO.println s!"reg {i}: {repr r}"
      for w in lf.S.mem do IO.println s!"w {repr w}"
#eval code.length
#eval (code.zipIdx.filterMap fun (d, i) => match d with | .label l => some (i, l) | .align _ _ => some (i, "ALIGN") | _ => none)
#eval jumpTargets
#eval IO.println "ENTRY"
#eval shw (run code jumpTargets [39] 0 entryS)
#eval IO.println "LOOP"
#eval shw (run code jumpTargets [] 39 loopS)
#eval IO.println "BACK"
#eval shw (run code jumpTargets [39] 57 backS)
#eval IO.println "PAD"
#eval shw (run code jumpTargets [82] 81 padS)
#eval IO.println "LAST"
#eval shw (run code jumpTargets [83] 82 lastS)
#eval IO.println "FIN"
#eval shw (run code jumpTargets [] 83 finS)
#eval IO.println "OUT"
#eval shw (run code jumpTargets [] 103 outS)
end KH
