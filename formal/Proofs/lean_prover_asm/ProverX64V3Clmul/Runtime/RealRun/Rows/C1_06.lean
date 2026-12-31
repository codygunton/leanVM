module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.C1_05
public import ProverX64V3Clmul.Mle.EvalPar.Closed
public import Bridge.ProverX64V3Clmul.Code.Field.MleEvalParClosure0
public import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1

/-!
# C1.06: `mle_eval_par`

`Deployment.C1.Target.mleEvalPar_spec_libc`: from `MleEvalParPre`, `mle_eval_par` returns the table's multilinear at the point, or stops.

**The call**: the first arrival at the entry of `mle_eval_par`, which the dispatching thread makes (`mle_eval_par` is not a job of the pool, so it is never in a claim).

The variables are those of `C1.05`: `S0` is chosen, 2048, and `S` is the least that the theorem allows, `closedStack S0`. `table` is the RDX words at RSI, `point` the R8 scalars at RCX. The rest is of `Pool.lean`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64 ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.MleEvalPar
  ProverX64V3Clmul.Mle.EvalPar

@[expose] public section

/-- `MleEvalParPre`'s `ro`. -/
def mleEvalParRo : Areas := fun h _ ↦ letI : Host := h
  tableRegions oodTables ++ vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables)) ++
    tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel]

/-- The premises of `MleEvalParPre` on `rs`, the placements and the stack, at the stop `e`, for the keys with the prefix `pre`. -/
def mleEvalParPremises (e : String) (S : Nat) (pre : String → String) : List Premise :=
  let both : Areas := fun h s ↦ mleEvalAreas h s ++ mleEvalParRo h s
  let args := fun (s : Stop) ↦ s!"rdi {s.reg .rdi} rsi {s.reg .rsi} rdx {s.reg .rdx} rcx {s.reg .rcx} r8 {s.reg .r8} rsp {s.reg .rsp}"
  [ atStop e (pre "df") dfB fun _ ↦ "df is set",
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
    atHost e (pre "VtablesAt") (fun h s ↦ letI : Host := h; vtablesAtB s (mleEvalVtables ++ fillEqVtables)) fun _ ↦ args,
    rodataPremise (pre "RodataSafe") e fun h s ↦ letI : Host := h; mleEvalParRo h s ++ [(TranscriptTier.panicCountAddr, 8)],
    regionsRoPremise (pre "RegionsRo") e S mleEvalAreas mleEvalParRo,
    scratchPremise (pre "ScratchPre") e both,
    panicFreePremise (pre "PanicFree") e S fun h s ↦ letI : Host := h; both h s ++ s.scratches.regions s.threadCount,
    sharedPremise (pre "SharedApart") e S both mleEvalParRo,
    scratchStackPremise (pre "forall") e S,
    onIndex (pre "Mapped#2") e inTaskTlsIndexLabel fun h s ↦ letI : Host := h; mappedAtB s (addrOf inTaskTlsIndexLabel) 16,
    onIndex (pre "WordAt") e inTaskTlsIndexLabel fun h s ↦ letI : Host := h; wordAtB s (addrOf inTaskTlsIndexLabel + 8#64) 8 0,
    atHost e (pre "WordAt#2") (fun h s ↦ letI : Host := h; wordAtB s (s.tbs 0 + addrOf inTaskDtpoffLabel) 1 0) fun _ ↦ args,
    onIndex (pre "TlsIndexAt") e workerIdTlsIndexLabel fun h s ↦ letI : Host := h
      mappedAtB s (addrOf workerIdTlsIndexLabel) 16 && noWrapB (addrOf workerIdTlsIndexLabel) 16 && wordAtB s (addrOf workerIdTlsIndexLabel + 8#64) 8 0 ]

def rowC1_06 : Row :=
  let e := mleEvalParLabel; let S := closedStack 2048
  let libc := fun (k : String) ↦ Premise.notChecked k "a contract of the C library over all states"
  { id := "C1.06", thm := "Deployment.C1.Target.mleEvalPar_spec_libc", work := ["C1.06"]
    stops := [{ id := e, sym := some e }]
    premises := [
      placedAt "Placed" e ProverX64V3Clmul.Field.MultilinearMleEvalPar.code,
      placedAt "Placed#2" e ProverX64V3Clmul.Pool.Closure0Closure1.code,
      placedAt "Placed#3" e ProverX64V3Clmul.Field.MleEvalParClosure0.code,
      placedAt "Placed#4" e ProverX64V3Clmul.Field.MultilinearMleEval.code,
      placedAt "Placed#5" e ProverX64V3Clmul.Field.MultilinearPackedEq.code,
      placedAt "Placed#6" e ProverX64V3Clmul.Field.MultilinearFoldLadder.code,
      placedAt "Placed#7" e ProverX64V3Clmul.Field.MultilinearFillEqTable.code,
      placedAt "Placed#8" e ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code,
      placedAt "Placed#9" e ProverX64V3Clmul.Pool.Closure0Closure02.code,
      .notChecked "le" "free: rt (its budget is the C library's stack, and S0 = 2048 is chosen)",
      libc "MallocSpec", libc "PosixMemalignSpec", libc "FreeSpec", libc "TlsGetAddrSpec",
      .notChecked "PltJmp" "a contract of the linker's jump over all states",
      .notChecked "DrainSpec" "a contract over all states",
      atStop e "le#2" (fun _ ↦ decide (closedStack 2048 ≤ S)) (fun _ ↦ "") s!"S0 = 2048, S = {S}",
      atStop e "tbs & off" (fun _ ↦ true) (fun _ ↦ "") "tb and off are chosen as sc.tbs 0 and sc.off"] ++
      mleEvalParPremises e S (fun k ↦ "pre.MleEvalParPre." ++ k) }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
