module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2L0
public import ProverX64V3Clmul.Ntt.Transform.Cuts

/-!
# The keyed checks of `transform`'s entry (C4.04, C4.06)

`Call.Entry` at `transform`'s entry, the parts that the record decides: the direction flag, RSP modulo 16, `RtPre` and `PoolReady` on `Stop.σP`, the tables and
vtables, `fsz ≤ c.S`, the stack argument's word apart from the source and the result, and the words of the arguments that `TransformPre` ties to the
registers: the window's words at RDX (`w` at `0`, `numNtts` at `16`), the source's `msgPtr` at `R8 + 8`. `c.S` is `libStackW2`.

What stays open, and why: `Entry.pre.pre.exists` (the `NttAt`, the window, the source, the region, scratch and shared-memory conjuncts, `SinkAdmissible`)
and `Entry.pre.pre.Ready`, `forall`, `forall#2`, `forall#3` speak of the sink's job `c.j` and its byte set `c.J`, ghosts that no run fixes (C4.06's
`readJobP`, `readJ` are the theorem's choice); `Entry.itOk` to `Entry.clear` are sets over all bytes of the call's `inTask` and shared regions, whose
definitions the call's ghosts `j`, `J`, `H` enter.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64

@[expose] public section

/-- The entry premises of `Call.Entry` at the stop `e` that the record decides. -/
def transformEntry (e : String) : List Premise :=
  let S := libStackW2
  [ dfK e "Entry.pre.pre.df",
    rspK e "Entry.pre.pre.eq_hMod" 8,
    rtPrePremise "Entry.pre.pre.RtPre" e S,
    poolReadyPremise "Entry.pre.pre.PoolReady" e,
    atHost e "Entry.pre.pre.TablesAt" (fun h s ↦ letI : Host := h; tablesAtB s S transformTables) fun _ s ↦ s!"rsp {s.reg .rsp}, S = {S}",
    atHost e "Entry.pre.pre.VtablesAt" (fun h s ↦ letI : Host := h; vtablesAtB s transformVtables) fun _ s ↦ s!"rsp {s.reg .rsp}",
    atStop e "Entry.pre.stack" (fun _ ↦ decide (ProverX64V3Clmul.Ntt.Transform.fsz ≤ S)) (fun _ ↦ s!"fsz {ProverX64V3Clmul.Ntt.Transform.fsz}, S {S}"),
    atStop e "Entry.pre.argSrc" (fun s ↦ apartB (s.reg .rsp + 8#64) 8 (s.reg .r8) 32) argsText "the stack argument's word at rsp + 8",
    atStop e "Entry.pre.argRes" (fun s ↦ apartB (s.reg .rsp + 8#64) 8 (s.reg .rdi) 48) argsText "the stack argument's word at rsp + 8",
    atStop e "Entry.lanes" (fun s ↦ decide (wordVal s (s.reg .rdx + 16#64) 8 ≤ 4096)) argsText "numNtts: the window's word at rdx + 16",
    atStop e "Entry.msgNe" (fun s ↦ decide (wordVal s (s.reg .r8 + 8#64) 8 ≠ 0)) argsText "msgPtr: the source's word at r8 + 8",
    atStop e "Entry.winNe" (fun s ↦ decide (wordVal s (s.reg .rdx) 8 ≠ 0)) argsText "w: the window's word at rdx" ]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
