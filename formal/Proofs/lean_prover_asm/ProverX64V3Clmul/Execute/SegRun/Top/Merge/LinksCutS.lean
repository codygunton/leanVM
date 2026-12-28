module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksCuts

/-!
# `merge`'s links in `segments::run` (x86-64): the insert's writes at a slot that is its own mirror

hashbrown's `set_ctrl` writes a slot's control byte twice, at the slot and at its mirror
(`((slot - 16) & mask) + 16`). From slot `16` of a table of more than 16 buckets on the two are one byte, so
`cInsWrite`, whose regions `16` and `17` are the two bytes, does not hold there: `cInsWriteS` has one region for both.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `2928` at a slot (ghost 79, RDX) that is its own mirror: its control byte (region 16), its bucket (region 17, 32
bytes, ending at `slotEnd`); ESI the old control byte (ghost 83). -/
def cInsWriteS : Cut2 :=
  lk 2928 ((.rdx, .var 79) :: (.rsi, .var 83) :: insRegs) (rs := [(46, 1), (48, 32)])
    (al := [(.bin .add .W64 mlCtrl (.var 79), 16, 0), (.bin .add .W64 mlCtrl mirror, 16, -16),
      (slotEnd, 17, 32),
      (.bin .add .W64 mlCtrl (.un .neg .W64 (.bin .shl .W64 (.var 79) (.lit 5))), 17, 32)])

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
