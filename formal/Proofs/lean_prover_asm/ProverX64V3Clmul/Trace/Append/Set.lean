module

public import ProverX64V3Clmul.Trace.Append.Copy
public meta import ProverX64V3Clmul.Trace.Append.Copy

/-!
# The `SET` table's walks, in `RowSet::append` (x86-64)

The `SET` table's resize and copy are the `SET` table's code but for the table's constants
(`setTab`): `setTab_rszOk` and `setTab_copyOk` check, by the kernel, that its walks give the
`SET` table's leaves adapted to it, so that `resize_spec` and `copy_spec` hold for it.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Execute.RowSetAppend

set_option Elab.async false

walk_eq setWRsz : run setTab.seg (jumpTable setTab.seg) cutsR 0 (rszS setTab.H) = some (rszL setTab)
walk_eq setWR72 : run setTab.seg (jumpTable setTab.seg) cutsR 17 (rsz72S setTab.H) = some (r72L setTab)
walk_eq setWMal : run setTab.seg (jumpTable setTab.seg) cutsR 26 malS = some (malL setTab)
walk_eq setWMalPost : run setTab.seg (jumpTable setTab.seg) cutsR 30 (malPostS setTab.H) = some (malPostL setTab)
walk_eq setWRsv : run setTab.rsv (jumpTable setTab.rsv) [] 0 frS = some rsvB
walk_eq setWRsvPost : run setTab.rsv (jumpTable setTab.rsv) [] 7 (rsvPostS setTab.H) = some (rsvPostL setTab)
walk_eq setWFail : run setTab.fail (jumpTable setTab.fail) [] 0 frS = some (failL setTab)
walk_eq setWDst : run setTab.seg (jumpTable setTab.seg) setTab.cutsC setTab.iDst dstS = some (dstL setTab)
walk_eq setWDstPost : run setTab.seg (jumpTable setTab.seg) setTab.cutsC setTab.iRet frS = some (dstPostL setTab)
walk_eq setWV16 : run setTab.seg (jumpTable setTab.seg) setTab.cutsC setTab.iV16 v16S = some (v16L setTab)
walk_eq setWV4 : run setTab.seg (jumpTable setTab.seg) setTab.cutsC setTab.iV4 v4S = some (v4L setTab)
walk_eq setWRem : run setTab.seg (jumpTable setTab.seg) setTab.cutsC setTab.iRem frS = some (remL setTab)
walk_eq setWS1 : run setTab.seg (jumpTable setTab.seg) setTab.cutsC setTab.iS1 s1S = some (s1L setTab)
walk_eq setWS4 : run setTab.seg (jumpTable setTab.seg) setTab.cutsC setTab.iS4 s4S = some (s4L setTab)
walk_eq setWFail2 : run setTab.fail2 (jumpTable setTab.fail2) [] 0 frS = some fail2B

@[expose] public section

/-- **The `SET` table's resize walks.** -/
theorem setTab_rszOk : setTab.RszOk :=
  ⟨setWRsz, setWR72, setWMal, setWMalPost, setWRsv, setWRsvPost, setWFail, rfl, rfl, rfl, by decide, by decide⟩

/-- **The `SET` table's copy walks.** -/
theorem setTab_copyOk : setTab.CopyOk :=
  ⟨setWDst, setWDstPost, setWV16, setWV4, setWRem, setWS1, setWS4, setWFail2, rfl⟩

end

end ProverX64V3Clmul.Trace.Append
