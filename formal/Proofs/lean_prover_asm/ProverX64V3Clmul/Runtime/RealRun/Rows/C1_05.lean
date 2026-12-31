module

public import ProverX64V3Clmul.Runtime.RealRun.PoolKit
public import ProverAsm.Contract.Commit.MleEvalPar
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearMleEval
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearMleEvalPar
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearPackedEq
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFoldLadder
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFillEqTable
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFillEqDoubling
public import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure02

/-!
# C1.05: `mle_eval`

`Deployment.C1.Target.mleEval_spec_libc_holds`: from `MleEvalPre`, `mle_eval` returns the table's multilinear at the point, or stops. It is the example of a row with a pool.

**The call**: the first one from `mle_eval_par`, which jumps to `mle_eval` for a small table, on the dispatching thread. The other calls are in claims, on any thread, with `IN_TASK` set and the pool not idle: there
`MleEvalPre` is false, and `MleEvalTaskSpec` is their contract.

The variables: `S0` is chosen, 2048, and `S` is the least that the theorem allows, `evalStack (calleeStack S0)`. `table` is the RDX words at RSI, `point` the R8 scalars at RCX. The rest is of `Pool.lean`: `σ`, `T`,
`pool`, `wp`, `cell`, `sc`; `tb` is `sc.tbs 0` and `off` is `sc.off`, and `rt` is free.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64 ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.MleEvalPar

@[expose] public section

/-- `evalStack (calleeStack S0)`. -/
def mleEvalStack (S0 : Nat) : Nat := 1600 + (max S0 24 + 152 + drainFrame)

/-- `MleEvalPre`'s `rs`. -/
def mleEvalAreas : Areas := fun h s ↦ letI : Host := h
  [(s.reg .rdi, 24), (s.reg .rsi, 8 * (s.reg .rdx).toNat), (s.reg .rcx, 24 * (s.reg .r8).toNat), (s.tbs 0 + addrOf inTaskDtpoffLabel, 1)]

/-- `MleEvalPre`'s `ro`. -/
def mleEvalRo : Areas := fun h _ ↦ letI : Host := h
  tableRegions oodTables ++ vtableRegions (dispatchVtables fillEqVtables) ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel]

/-- The directive of `mle_eval_par` that jumps to `mle_eval`. -/
def mleEvalSite : Nat := (ProverX64V3Clmul.Field.MultilinearMleEvalPar.code.findIdx? fun
  | .instr i => i.usedLabels.contains mleEvalLabel
  | _ => false).getD 0

def rowC1_05 : Row :=
  let site := s!"{mleEvalParLabel}@{mleEvalSite}"; let e := s!"{mleEvalLabel}=<{site}"; let S := mleEvalStack 2048; let pre := fun (k : String) ↦ "pre.MleEvalPre." ++ k
  let libc := fun (k : String) ↦ Premise.notChecked k "a contract of the C library over all states"
  let both : Areas := fun h s ↦ mleEvalAreas h s ++ mleEvalRo h s
  let args := fun (s : Stop) ↦ s!"rdi {s.reg .rdi} rsi {s.reg .rsi} rdx {s.reg .rdx} rcx {s.reg .rcx} r8 {s.reg .r8} rsp {s.reg .rsp}"
  { id := "C1.05", thm := "Deployment.C1.Target.mleEval_spec_libc_holds", 
    stops := [{ id := site, sym := some mleEvalParLabel, directive := some mleEvalSite }, { id := e, sym := some mleEvalLabel, after := some site, sameThread := true }]
    premises := [
      placedAt "Placed" e ProverX64V3Clmul.Field.MultilinearMleEval.code,
      placedAt "Placed#2" e ProverX64V3Clmul.Field.MultilinearPackedEq.code,
      placedAt "Placed#3" e ProverX64V3Clmul.Field.MultilinearFoldLadder.code,
      placedAt "Placed#4" e ProverX64V3Clmul.Field.MultilinearFillEqTable.code,
      placedAt "Placed#5" e ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code,
      placedAt "Placed#6" e ProverX64V3Clmul.Pool.Closure0Closure02.code,
      .notChecked "le" "rt is free: its budget is the C library's stack, and S0 = 2048 is chosen",
      libc "MallocSpec", libc "PosixMemalignSpec", libc "FreeSpec", libc "TlsGetAddrSpec",
      .notChecked "PltJmp" "a contract of the linker's jump over all states",
      .notChecked "DrainSpec" "a contract over all states",
      atStop e "le#2" (fun _ ↦ decide (mleEvalStack 2048 ≤ S)) (fun _ ↦ "") s!"S0 = 2048, S = {S}",
      atStop e "tbs & off" (fun _ ↦ true) (fun _ ↦ "") "tb and off are chosen as sc.tbs 0 and sc.off",
      atStop e (pre "df") dfB fun _ ↦ "df is set",
      atStop e (pre "eq_hMod") (fun s ↦ decide ((s.reg .rsp).toNat % 16 = 8)) args,
      rtPrePremise (pre "RtPre") e S,
      poolReadyPremise (pre "PoolReady") e,
      atStop e s!"{pre "KsAt"} & {pre "toNat"}" (fun s ↦ let t := ksOf s (s.reg .rsi) (s.reg .rdx).toNat; ksAtB s (s.reg .rsi) t && decide ((s.reg .rdx).toNat = t.length)) args
        "table: the words at RSI",
      atStop e s!"{pre "BytesAt"} & {pre "toNat#2"}" (fun s ↦ let p := esOf s (s.reg .rcx) (s.reg .r8).toNat; esAtB s (s.reg .rcx) p && decide ((s.reg .r8).toNat = p.length)) args
        "point: the scalars at RCX",
      atStop e (pre "le") (fun s ↦ decide ((s.reg .r8).toNat ≤ 63)) args,
      atStop e (pre "Mapped") (fun s ↦ mappedAtB s (s.reg .rdi) 24) args,
      atHost e (pre "TablesAt") (fun h s ↦ letI : Host := h; tablesAtB s S oodTables) fun _ ↦ args,
      atHost e (pre "VtablesAt") (fun h s ↦ letI : Host := h; vtablesAtB s fillEqVtables) fun _ ↦ args,
      rodataPremise (pre "RodataSafe") e fun h s ↦ letI : Host := h; mleEvalRo h s ++ [(TranscriptTier.panicCountAddr, 8)],
      regionsRoPremise (pre "RegionsRo") e S mleEvalAreas mleEvalRo,
      scratchPremise (pre "ScratchPre") e both,
      panicFreePremise (pre "PanicFree") e S fun h s ↦ letI : Host := h; both h s ++ s.scratches.regions s.threadCount,
      sharedPremise (pre "SharedApart") e S both mleEvalRo,
      scratchStackPremise (pre "forall") e S,
      onIndex (pre "Mapped#2") e inTaskTlsIndexLabel fun h s ↦ letI : Host := h; mappedAtB s (addrOf inTaskTlsIndexLabel) 16,
      onIndex (pre "WordAt") e inTaskTlsIndexLabel fun h s ↦ letI : Host := h; wordAtB s (addrOf inTaskTlsIndexLabel + 8#64) 8 0,
      atHost e (pre "WordAt#2") (fun h s ↦ letI : Host := h; wordAtB s (s.tbs 0 + addrOf inTaskDtpoffLabel) 1 0) fun _ ↦ args] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
