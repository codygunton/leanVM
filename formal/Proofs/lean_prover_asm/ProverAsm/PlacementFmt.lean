module

public import ProverAsm.Placement
public import ProverAsm.Runtime.X64.Fmt.Placed
import ProverAsm.Heavy

/-!
# The code of `format!` is placed

`fmtPlaced_of_allPlaced`: `FmtPlaced`, which `format_inner`'s proof takes, from the image's placement `AllPlaced`.
-/

namespace ProverAsm.Placement

open NativeRustcX64 ProverAsm.Statement.X64

public section

/-- **The thirteen functions of `format!` are placed**, from the image's placement. -/
theorem fmtPlaced_of_allPlaced [Host] (hP : AllPlaced) : ProverAsm.Runtime.X64.Fmt.FmtPlaced where
  inner := Runtime.placed_of_FormatInner hP
  write := Runtime.placed_of_FmtWrite hP
  writeStr := Runtime.placed_of_StringWriteStr hP
  reserve := Runtime.placed_of_ReserveAlloc hP
  grow := Isa.placed_of_RawVecInnerFinishGrow hP
  pad := Runtime.placed_of_FmtPad hP
  padIntegral := Runtime.placed_of_FmtPadIntegral hP
  writePrefix := Runtime.placed_of_FmtWritePrefix hP
  strVerifier := Runtime.placed_of_FmtStrVerifier hP
  strCore := Runtime.placed_of_FmtStrCore hP
  string := Runtime.placed_of_FmtString hP
  usize := Runtime.placed_of_FmtUsize hP
  u32 := Runtime.placed_of_FmtU32 hP

end

#guard_axioms fmtPlaced_of_allPlaced

end ProverAsm.Placement
