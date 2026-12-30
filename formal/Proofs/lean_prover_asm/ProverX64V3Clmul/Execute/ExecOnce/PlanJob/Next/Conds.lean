module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.Walks

/-!
# `next` (x86-64): the probe's and the insert's walks, their conditions named

The walks of `Next.Walks` with the masks of a group written as the ghosts' (`hitT`, `emptyT`, `specT`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.ExecutePlanNext (code)

@[expose] public section

/-- `test m, m` of a 32-bit mask. -/
def isZ32 (m : Sym) : SBool := .cmp .eq .W32 (.bin .and .W32 m m) (.lit 0)

/-- No match is left (`blsr` on 16 bits). -/
def lastS : SBool := .cmp .eq .W16
  (.bin .and .W16 (.un .trunc .W32 (.bin .add .W64 (.var 44) (.lit 18446744073709551615))) (.var 44)) (.lit 0)

/-- `bcmp` gave `0`. -/
def sameS : SBool := isZ32 (.reg .rax)

/-- The slot's byte is full. -/
def fullS : SBool := (SBool.msb .W8 (.bin .and .W8 byteT byteT)).not

end

public section

theorem vGroup : run code ExecutePlanNext.jumpTargets cuts group.i group.S = some
    [⟨[((isZ32 (emptyT (.load 7 0 8) (.load 7 8 8))).not, true), (isZ32 (hitT (.load 7 0 8) (.load 7 8 8)), true)], wGroup.S0, .at 204⟩,
      ⟨[((isZ32 (emptyT (.load 7 0 8) (.load 7 8 8))).not, false), (isZ32 (hitT (.load 7 0 8) (.load 7 8 8)), true)], wGroup.S1, .at 125⟩,
      ⟨[(isZ32 (hitT (.load 7 0 8) (.load 7 8 8)), false)], wGroup.S2, .at 139⟩] := wGroup

theorem vGroup0 : run code ExecutePlanNext.jumpTargets cuts group0.i group0.S = some
    [⟨[((isZ32 (emptyT (.load 7 0 8) (.load 7 8 8))).not, true), (isZ32 (hitT (.load 7 0 8) (.load 7 8 8)), true)], wGroup0.S0, .at 204⟩,
      ⟨[((isZ32 (emptyT (.load 7 0 8) (.load 7 8 8))).not, false), (isZ32 (hitT (.load 7 0 8) (.load 7 8 8)), true)], wGroup0.S1, .at 125⟩,
      ⟨[(isZ32 (hitT (.load 7 0 8) (.load 7 8 8)), false)], wGroup0.S2, .at 139⟩] := wGroup0

theorem vHits : run code ExecutePlanNext.jumpTargets cuts hits.i hits.S = some
    [⟨[(lastS.not, true), ((SBool.cmp .eq .W64 (.load 7 8 8) (.var 32)).not, true)], wHits.S0, .at 139⟩,
      ⟨[((isZ32 (emptyT (.var 42) (.var 43))).not, true), (lastS.not, false), ((SBool.cmp .eq .W64 (.load 7 8 8) (.var 32)).not, true)],
        wHits.S1, .at 204⟩,
      ⟨[((isZ32 (emptyT (.var 42) (.var 43))).not, false), (lastS.not, false), ((SBool.cmp .eq .W64 (.load 7 8 8) (.var 32)).not, true)],
        wHits.S2, .at 125⟩,
      ⟨[((SBool.cmp .eq .W64 (.load 7 8 8) (.var 32)).not, false)], wHits.S3, .call "bcmp" 157⟩] := wHits

theorem vCompared : run code ExecutePlanNext.jumpTargets cuts compared.i compared.S = some
    [⟨[((SBool.cmp .ult .W64 (.load 5 16 8) (.load 7 16 4)).or (.cmp .eq .W64 (.load 5 16 8) (.load 7 16 4)), true), (sameS, true)],
        wCompared.S0, .call "_RNvNtCskADBYZwJmSU_4core9panicking18panic_bounds_check" 261⟩,
      ⟨[((SBool.cmp .ult .W64 (.load 5 16 8) (.load 7 16 4)).or (.cmp .eq .W64 (.load 5 16 8) (.load 7 16 4)), false), (sameS, true)],
        wCompared.S1, .at 190⟩,
      ⟨[(lastS.not, true), (sameS, false)], wCompared.S2, .at 139⟩,
      ⟨[((isZ32 (emptyT (.var 42) (.var 43))).not, true), (lastS.not, false), (sameS, false)], wCompared.S3, .at 204⟩,
      ⟨[((isZ32 (emptyT (.var 42) (.var 43))).not, false), (lastS.not, false), (sameS, false)], wCompared.S4, .at 125⟩] := wCompared

theorem vSlot0 : run code ExecutePlanNext.jumpTargets cuts slot0.i slot0.S = some
    [⟨[(isZ32 (specT (.load 7 0 8) (.load 7 8 8)), true)], wSlot0.S0, .at 263⟩,
      ⟨[(isZ32 (specT (.load 7 0 8) (.load 7 8 8)), false)], wSlot0.S1, .at 226⟩] := wSlot0

theorem vSlotNext : run code ExecutePlanNext.jumpTargets cuts slotNext.i slotNext.S = some
    [⟨[((isZ32 (specT (.load 7 0 8) (.load 7 8 8))).not, true)], wSlotNext.S0, .at 226⟩,
      ⟨[((isZ32 (specT (.load 7 0 8) (.load 7 8 8))).not, false)], wSlotNext.S0, .at 263⟩] := wSlotNext

theorem vSlotHit : run code ExecutePlanNext.jumpTargets cuts slotHit.i slotHit.S = some
    [⟨[(fullS, true)], wSlotHit.S0, .at 302⟩, ⟨[(fullS, false)], wSlotHit.S0, .at 234⟩] := wSlotHit

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next
