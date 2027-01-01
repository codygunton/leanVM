module

public import ProverX64V3Clmul.Runtime.RealRun.CutState
public import ProverX64V3Clmul.Runtime.RealRun.Rows.P05P0910

/-!
# C11.04: Prove's own code after `cpu::prove` returned a proof

`WriteProveResult` (`Shim/ProveJoin/ProofReturns.lean`): from the return of `cpu::prove` with a proof, Prove writes the length and the bytes, or only the length, and returns.

**Four stops**: `call`, Prove's entry; `cpu::prove`, the entry of its call; `ret<cpu::prove`, the return of this call; `ret<call`, Prove's return. All are on the calling thread.

**Ghosts**: `b`, `x`, `R`, `M`, `tb`, `off`, `t`, `Sw`: as in the row P.05, whose checks at `call` this row takes. `So`: the stack of `execute_once`, as there. `m`: the state at `cpu::prove`. `f`: the state at `ret<cpu::prove`. `bytes`: the proof in the result's slot there.
`σ`, `program`, `bl`: the runtime's state at `cpu::prove`, and the program that `start` made.

**Open**: `hknown` (the program in memory, the loaded executor's objects, the caller's blocks and the entry restarted after `start`) has no check; of `hback` the model `C` and what the call leaves of the runtime have none. So the row is no pass.

**What a run shows beside the premises** (`+`): the result's slot has the form of a proof, and at Prove's return the output has its length and bytes, with status 0. The standard traces have a buffer that is large enough: status 3 is not seen.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

def cpuCall : String := "cpu::prove"
def cpuRet : String := "ret<cpu::prove"
def proveRet : String := "ret<call"

/-- The names of P.05's premises in this text. -/
def proofKeys : List (String × String) := [("ExecOnlyAt", "ExecOnlyAt"), ("LegalCall", "hcall")]

/-- The word `i` of `cpu::prove`'s result at its return. -/
def resultWord (m f : Stop) (i : Nat) : Nat := wordVal f (m.reg .rdi + BitVec.ofNat 64 (8 * i)) 8

def proofReturnStops : List StopReq :=
  [{ id := "call", sym := some proveSym, directive := some 0 }, { id := cpuCall, sym := some "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5prove", directive := some 0, after := some "call", sameThread := true },
    { id := cpuRet, after := some cpuCall, ret := true }, { id := proveRet, after := some "call", ret := true }]

def rowC11_04 : Row where
  id := "C11.04"
  thm := "ProverX64V3Clmul.Shim.ProveJoin.WriteProveResult"
  work := ["C11.04"]
  stops := proofReturnStops
  premises := ((proveCallPremises "hlib").filter fun p ↦ ["ListPlaced", "Placed", "BuildRunLink", "ExecOnlyAt", "LegalCall"].contains p.name || p.name.startsWith "hlib" || p.name.startsWith "+ ").map (fun p ↦
      p.renameTo (proofKeys ++ [("hlib.contracts.Contracts.eq_cell", "hlib.contracts.Contracts.eq_hAdd")])) ++ [
    .notChecked "hknown.AtProve" "open: no check reads the program that start made, and the shared memory, at this call",
    .notChecked "hknown.ProgramApart" "open: no check reads the program's blocks at this call",
    .notChecked "hknown.ExecLoaded" "open: no check reads the loaded objects at this call",
    .notChecked "hknown.EntryBlocks" "open: no check compares the caller's blocks at this call",
    .notChecked "hknown.CallRestart" "open: the entry restarted after start is no state of the run",
    -- `sameOff_of` (`CutStateOf.lean`) with no free region: the two memories agree on the buffer.
    { name := "hbuf", stops := ["call", cpuCall], check := fun c ↦ c.at "call" fun s ↦ c.at cpuCall fun m ↦
      (verdictOf (sameOffB s m [] (outBuf s).1 (outBuf s).2) "a byte of the output's buffer changed before cpu::prove's call", s!"buf = {(outBuf s).1.toNat}, cap = {(outBuf s).2}") },
    { name := "hback.BackFrom", stops := [cpuCall, cpuRet], proved := false, check := fun c ↦ c.at cpuCall fun m ↦ c.at cpuRet fun f ↦
      (verdictOf (f.pc == wordVal m (m.reg .rsp) 8 && f.reg .rsp == m.reg .rsp + 8#64) s!"pc {f.pc}, rsp {(f.reg .rsp).toNat}; rsp at the call {(m.reg .rsp).toNat}", "") },
    .notChecked "hback.exists" "open: no check gives the model of the callees, nor what the call leaves of the runtime",
    { name := "+ the result's slot has a proof", stops := [cpuCall, cpuRet], check := fun c ↦ c.at cpuCall fun m ↦ c.at cpuRet fun f ↦
      let w := resultWord m f; let b := (BitVec.ofNat 64 (w 2), w 1)
      (verdictOf (w 0 == 2 ^ 64 - 1 && decide (w 3 ≤ w 1) && decide (0 < w 1) && (f.liveBV.getD []).contains b && !(m.liveBV.getD []).contains b) s!"words {(List.range 4).map w}", s!"{w 3} bytes, capacity {w 1}") },
    { name := "+ at the return: status 0, the length, and the proof's bytes", stops := ["call", cpuCall, cpuRet, proveRet], check := fun c ↦ c.at "call" fun s ↦ c.at cpuCall fun m ↦ c.at cpuRet fun f ↦ c.at proveRet fun e ↦
      let n := resultWord m f 3; let rax := (e.reg .rax).toNat % 2 ^ 32
      (verdictOf (rax == 0 && decide (n ≤ (outBuf s).2) && wordVal e (s.reg .rsi + 16#64) 8 == n && wordVal e (s.reg .rsi + 24#64) 8 == 0 &&
        (let a := readBytes f.dataRegions (resultWord m f 2) n; a.isSome && readBytes e.dataRegions (outBuf s).1.toNat n == a)) s!"status {rax}, length {wordVal e (s.reg .rsi + 16#64) 8} for {n}", s!"{n} bytes") }]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
