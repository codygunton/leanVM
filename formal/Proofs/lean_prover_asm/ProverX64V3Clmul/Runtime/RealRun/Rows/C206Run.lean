module

public import ProverX64V3Clmul.Runtime.RealRun.CutState
public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.RunClosure1Closure0
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.Closure1Closure1
public import Bridge.ProverX64V3Clmul.Code.Keccak.WitnessXor
public import Bridge.ProverAsm.Statement.Keccak.Contracts

/-!
# C2.06:run on a record: the KECCAK witness's run and its dispatch

**`runDispatch`** (`Layout/X64/Build/D3/RunTarget.lean`): the four placements, `BuildPreAt none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0` at the build's start, the stacks, the library's contracts, and
`At3 none k rt S σ0 T pool wp cell sc a it m0 l fr Ex σ inp col pad nInputs nLog padLen s` at the KECCAK stage's start.

**Two stops** of one thread: `pe_build`: directive 118 of `prove_execution` (`m0`), the first arrival; `pe_cut`: directive 1856 (`s`), the first arrival after `pe_build`.

**Ghosts**: `k`, `kR`, `kL`, `kLin`: on the host. `S''`: the least that the linear map's stack allows (`runStack`); `Sd = S'' + 2728`; `S`: the mapped stack below RSP. The others: as `BuildState.lean` and `CutState.lean` say, both stops seen by
`Stop.quiet`, so that the workers' stacks are the runtime's.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.X64
open ProverAsm.Statement.Commit (off)

@[expose] public section

def proveExecutionSym : String := "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu15prove_execution"
def runClosureSym : String := "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCNvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul7witness3runs_0E0BG_"

/-- `S''`: the least that `le#4` allows. The library's budget is 2048. -/
def runStack : Nat := 40984 - 1328

/-- A check at the cut, by its parts. -/
def atCut (key : String) (parts : Host → Rec → Stop → Stop → CutArgs → Parts) : Premise :=
  { name := key, stops := ["pe_build", "pe_cut"], check := fun c ↦ c.at "pe_build" fun s0 ↦ c.at "pe_cut" fun s ↦ c.onHost fun h ↦ letI : Host := h
      let s0 := s0.quiet; let s := s.quiet; let A := cutArgs s0 s
      let g := s!"S = {buildStack s0}, inp {A.inp.toNat}, col {A.col.toNat}, pad {A.pad.toNat}, nInputs {A.nInputs}, nLog {A.nLog}, padLen {A.padLen}; fr: {(freedOf s0 s).length} blocks; {(s.liveBV.getD []).length} live blocks"
      if decide (2 ≤ s0.threadCount) && !s0.startedB then (.notChecked "a worker has not started: its record is not known", g)
      else match (parts h c.rcd s0 s A).filter (!·.2 ()) with
        | [] => (.holds, g)
        | bad => (.fails (", ".intercalate (bad.map (·.1))), g) }

/-- A word of the frame at the cut. -/
def cutWord (key : String) (o : Nat) (v : Host → Stop → CutArgs → Nat) : Premise :=
  atCut key fun h _ s0 s A ↦ [(s!"the word at {o} is {wordVal s (off (s0.reg .rsp) o) 8}", fun _ ↦ wordAtB s (off (s0.reg .rsp) o) 8 (v h s0 A))]

/-- A register at the cut. -/
def cutReg (key : String) (r : Reg64) (v : Stop → CutArgs → Nat) : Premise :=
  atCut key fun _ _ s0 s A ↦ [(s!"the register is {(s.reg r).toNat}, not {v s0 A}", fun _ ↦ decide ((s.reg r).toNat = v s0 A))]

/-- `IN_TASK` of the thread. -/
def inTaskOf (h : Host) (s0 : Stop) : BitVec 64 := letI : Host := h; s0.tbs 0 + addrOf inTaskDtpoffLabel

/-- **C2.06:run**, the dispatch. -/
def c206Run : Row where
  id := "C2.06:run"
  thm := "Deployment.C2.Target.runDispatch"
  work := ["C2.06"]
  stops := [
    { id := "pe_build", sym := some proveExecutionSym, directive := some 118 },
    { id := "pe_cut", sym := some proveExecutionSym, directive := some 1856, after := some "pe_build", sameThread := true }]
  premises := [
    placedPremise "Placed" ProverX64V3Clmul.Prove.CpuProveExecution.code, codeAt proveExecutionSym "pe_build",
    placedPremise "Placed#2" ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code, codeAt runClosureSym "pe_build",
    placedPremise "Placed#3" ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code, codeAt "_RNCINvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul7witness5blockNCNCNvB4_3runs_0s_0Es_0B6_" "pe_build",
    placedPremise "Placed#4" ProverX64V3Clmul.Keccak.WitnessXor.code,
    codeAt "_RINvNtCs98BHyqgxN8V_20keccak256_x86v3clmul9positions6linearAyj8_NvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul7witness3xorEB14_" "pe_build",
    buildPremise "BuildPreAt" "pe_build" Stop.quiet,
    atStop "pe_build" "le" (fun _ ↦ decide (2048 ≤ runStack)) (fun _ ↦ "") s!"rt.budget = 2048, S'' = {runStack}",
    atStop "pe_build" "le#2" (fun _ ↦ true) (fun _ ↦ "") s!"Sd = S'' + 2728 = {runStack + 2728}",
    atStop "pe_build" "le#3" (fun s ↦ decide (runStack + 2728 + 768 ≤ buildStack s)) (fun s ↦ s!"S = {buildStack s}"),
    atStop "pe_build" "le#4" (fun _ ↦ decide (ProverAsm.Statement.Keccak.linearStack ≤ runStack + 1328)) (fun _ ↦ s!"linearStack = {ProverAsm.Statement.Keccak.linearStack}"),
    .notChecked "DrainSpecMachine" "the contract of drain on the machine of the workers, over all states",
    .notChecked "LoneLib" "contracts of the C library over all states",
    atStop "pe_build" "HoleUnmapped" (fun s ↦ fits s.dataRegions && holeB s) (fun _ ↦ "a data region in the hole"),
    atCut "At3.pc" fun h _ _ s _ ↦ letI : Host := h; [(s!"pc {s.pc}", fun _ ↦ (placeOf ProverX64V3Clmul.Prove.CpuProveExecution.code).any fun k ↦ pcB s (k + 1856))],
    cutReg "At3.rsp" .rsp fun s0 _ ↦ (s0.reg .rsp).toNat,
    atCut "At3.df" fun _ _ _ s _ ↦ [("DF", fun _ ↦ dfB s)],
    cutReg "At3.rax" .rax fun s0 _ ↦ (s0.reg .rsp + 304#64).toNat,
    cutReg "At3.rbx" .rbx fun _ A ↦ 2 ^ A.nLog / 512,
    cutReg "At3.rbp" .rbp fun _ A ↦ 2 ^ A.nLog,
    cutReg "At3.r12" .r12 fun _ A ↦ A.nInputs,
    cutReg "At3.r15" .r15 fun _ A ↦ (A.nInputs + 511) / 512,
    atCut "At3.past" fun h R s0 s _ ↦ letI : Host := h; pastParts R s0 s (buildStack s0) (takenOf s0),
    cutWord "At3.taskW" 128 fun h s0 _ ↦ (inTaskOf h s0).toNat,
    atCut "At3.clear" fun h _ s0 s _ ↦ [("IN_TASK", fun _ ↦ wordAtB s (inTaskOf h s0) 1 0)],
    cutWord "At3.colW" 1680 fun _ _ A ↦ A.col.toNat,
    cutWord "At3.inpW" 912 fun _ _ A ↦ A.inp.toNat,
    cutWord "At3.depth" 304 fun _ _ _ ↦ 12,
    cutWord "At3.padW" 848 fun _ _ A ↦ A.pad.toNat,
    cutWord "At3.lenW" 856 fun _ _ A ↦ A.padLen,
    atCut "At3.nine" fun _ _ _ _ A ↦ [("9 ≤ nLog", fun _ ↦ decide (9 ≤ A.nLog))],
    atCut "At3.colNoWrap" fun _ _ _ _ A ↦ [("col", fun _ ↦ noWrapB A.colR.1 A.colR.2)],
    atCut "At3.colB" fun h R s0 s A ↦ letI : Host := h; jobByteParts R s0 s (buildStack s0) A.colR ++ [("LooseF", fun _ ↦ looseB R s0 (freedOf s0 s) A.colR)],
    atCut "At3.inpNoWrap" fun _ _ _ _ A ↦ [("inp", fun _ ↦ noWrapB A.inpR.1 A.inpR.2)],
    atCut "At3.inpB" fun h R s0 s A ↦ letI : Host := h
      if A.nInputs = 0 then [] else jobByteParts R s0 s (buildStack s0) A.inpR ++ [("off the frame, IN_TASK and col", fun _ ↦ regionsApartB [A.inpR] [(s0.reg .rsp, 2888), (inTaskOf h s0, 1), A.colR])],
    atCut "At3.padB" fun h R s0 s A ↦ letI : Host := h
      if !A.past then [] else ("padLen", fun _ ↦ decide (A.padLen = 512 * 50)) :: ("NoWrap", fun _ ↦ noWrapB A.padR.1 A.padR.2) :: ("off col", fun _ ↦ apartB A.colR.1 A.colR.2 A.padR.1 A.padR.2) ::
        jobByteParts R s0 s (buildStack s0) A.padR ++ [("LooseF", fun _ ↦ looseB R s0 (freedOf s0 s) A.padR)],
    atCut "At3.padNe" fun _ _ _ _ A ↦ [("pad is 0", fun _ ↦ !A.past || decide (A.pad ≠ 0))],
    atCut "At3.padIn" fun _ _ _ s A ↦ [("a padding word", fun _ ↦ padInB s A)]]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
