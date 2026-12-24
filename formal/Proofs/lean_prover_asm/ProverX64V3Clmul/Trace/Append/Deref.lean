module

public import ProverX64V3Clmul.Trace.Append.Copy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.States

/-!
# The `DEREF` table's walks, in `RowSet::append` (x86-64)

The `DEREF` table's resize and copy are the `SET` table's code but for the table's constants
(`derefTab`): `derefTab_rszOk` and `derefTab_copyOk` check, by `sym_walk`, that its walks give the
`SET` table's leaves adapted to it, so that `resize_spec` and `copy_spec` hold for it.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Execute.RowSetAppend

set_option Elab.async false

sym_walk derefWRszW := run derefTab.seg (jumpTable derefTab.seg) cutsR 0 (rszS derefTab.H)
theorem derefWRsz : run derefTab.seg (jumpTable derefTab.seg) cutsR 0 (rszS derefTab.H) = some (rszL derefTab) := derefWRszW.trans rfl
sym_walk derefWR72W := run derefTab.seg (jumpTable derefTab.seg) cutsR 17 (rsz72S derefTab.H)
theorem derefWR72 : run derefTab.seg (jumpTable derefTab.seg) cutsR 17 (rsz72S derefTab.H) = some (r72L derefTab) := derefWR72W.trans rfl
sym_walk derefWMalW := run derefTab.seg (jumpTable derefTab.seg) cutsR 26 malS
theorem derefWMal : run derefTab.seg (jumpTable derefTab.seg) cutsR 26 malS = some (malL derefTab) := derefWMalW.trans rfl
sym_walk derefWMalPostW := run derefTab.seg (jumpTable derefTab.seg) cutsR 30 (malPostS derefTab.H)
theorem derefWMalPost : run derefTab.seg (jumpTable derefTab.seg) cutsR 30 (malPostS derefTab.H) = some (malPostL derefTab) := derefWMalPostW.trans rfl
sym_walk derefWRsvW := run derefTab.rsv (jumpTable derefTab.rsv) [] 0 frS
theorem derefWRsv : run derefTab.rsv (jumpTable derefTab.rsv) [] 0 frS = some rsvB := derefWRsvW.trans rfl
sym_walk derefWRsvPostW := run derefTab.rsv (jumpTable derefTab.rsv) [] 7 (rsvPostS derefTab.H)
theorem derefWRsvPost : run derefTab.rsv (jumpTable derefTab.rsv) [] 7 (rsvPostS derefTab.H) = some (rsvPostL derefTab) := derefWRsvPostW.trans rfl
sym_walk derefWFailW := run derefTab.fail (jumpTable derefTab.fail) [] 0 frS
theorem derefWFail : run derefTab.fail (jumpTable derefTab.fail) [] 0 frS = some (failL derefTab) := derefWFailW.trans rfl
sym_walk derefWDstW := run derefTab.seg (jumpTable derefTab.seg) derefTab.cutsC derefTab.iDst dstS
theorem derefWDst : run derefTab.seg (jumpTable derefTab.seg) derefTab.cutsC derefTab.iDst dstS = some (dstL derefTab) := derefWDstW.trans rfl
sym_walk derefWDstPostW := run derefTab.seg (jumpTable derefTab.seg) derefTab.cutsC derefTab.iRet frS
theorem derefWDstPost : run derefTab.seg (jumpTable derefTab.seg) derefTab.cutsC derefTab.iRet frS = some (dstPostL derefTab) := derefWDstPostW.trans rfl
sym_walk derefWV16W := run derefTab.seg (jumpTable derefTab.seg) derefTab.cutsC derefTab.iV16 v16S
theorem derefWV16 : run derefTab.seg (jumpTable derefTab.seg) derefTab.cutsC derefTab.iV16 v16S = some (v16L derefTab) := derefWV16W.trans rfl
sym_walk derefWV4W := run derefTab.seg (jumpTable derefTab.seg) derefTab.cutsC derefTab.iV4 v4S
theorem derefWV4 : run derefTab.seg (jumpTable derefTab.seg) derefTab.cutsC derefTab.iV4 v4S = some (v4L derefTab) := derefWV4W.trans rfl
sym_walk derefWRemW := run derefTab.seg (jumpTable derefTab.seg) derefTab.cutsC derefTab.iRem frS
theorem derefWRem : run derefTab.seg (jumpTable derefTab.seg) derefTab.cutsC derefTab.iRem frS = some (remL derefTab) := derefWRemW.trans rfl
sym_walk derefWS1W := run derefTab.seg (jumpTable derefTab.seg) derefTab.cutsC derefTab.iS1 s1S
theorem derefWS1 : run derefTab.seg (jumpTable derefTab.seg) derefTab.cutsC derefTab.iS1 s1S = some (s1L derefTab) := derefWS1W.trans rfl
sym_walk derefWS4W := run derefTab.seg (jumpTable derefTab.seg) derefTab.cutsC derefTab.iS4 s4S
theorem derefWS4 : run derefTab.seg (jumpTable derefTab.seg) derefTab.cutsC derefTab.iS4 s4S = some (s4L derefTab) := derefWS4W.trans rfl
sym_walk derefWFail2W := run derefTab.fail2 (jumpTable derefTab.fail2) [] 0 frS
theorem derefWFail2 : run derefTab.fail2 (jumpTable derefTab.fail2) [] 0 frS = some fail2B := derefWFail2W.trans rfl

@[expose] public section

/-- **The `DEREF` table's resize walks.** -/
theorem derefTab_rszOk : derefTab.RszOk :=
  ⟨derefWRsz, derefWR72, derefWMal, derefWMalPost, derefWRsv, derefWRsvPost, derefWFail, rfl, rfl, rfl, by decide, by decide, by decide⟩

/-- **The `DEREF` table's copy walks.** -/
theorem derefTab_copyOk : derefTab.CopyOk :=
  ⟨derefWDst, derefWDstPost, derefWV16, derefWV4, derefWRem, derefWS1, derefWS4, derefWFail2, rfl⟩

end

end ProverX64V3Clmul.Trace.Append
