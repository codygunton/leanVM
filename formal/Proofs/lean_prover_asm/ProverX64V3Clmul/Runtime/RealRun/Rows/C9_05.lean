module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit

/-!
# C9.05

`Deployment.C9.Target.layer_spec`. TODO: one sentence on what the theorem says and at which place of the run the row checks it.

The variables, and how each is read from the record (TODO):

- `k : ℕ`: TODO
- `S : ℕ`: TODO
- `w : BitVec 64`: TODO
- `V : WitV`: TODO
- `bound : ℕ`: TODO

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):

- the contract alone
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

def rowC9_05 : Row where
  id := "C9.05"
  thm := "Deployment.C9.Target.layer_spec"
  work := ["C9.05"]
  stops := [{ id := "_RNvMs1_NtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul7witnessNtB5_7Witness5layer", sym := some "_RNvMs1_NtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul7witnessNtB5_7Witness5layer" }]
  premises := [
      -- `Placed` [plain]: Placed code k
        -- `Placed.IsInfixAt` [plain]: IsInfixAt prog k
        -- `Placed.forall` [plain]: ∀ (j : ℕ) (h : j < length), labelFirst k j code[j]
      .todo "Placed",
      -- `le` [plain]: 16 ≤ S
      .todo "le",
      -- `pre.StackOk` [plain]: StackOk m S
        -- `pre.StackOk.le` [plain]: S ≤ (rspOf m).toNat
        -- `pre.StackOk.le#2` [plain]: (rspOf m).toNat + 8 ≤ 2 ^ 64
        -- `pre.StackOk.Mapped` [plain]: Mapped m.dmem (rspOf m - ofNat 64 S) (S + 8)
      .todo "pre.StackOk",
      -- `pre.reg` [plain]: reg m rdi = w
      .todo "pre.reg",
      -- `pre.lt` [plain]: (reg m rdx).toNat < bound
      .todo "pre.lt",
      -- `pre.WitAt` [plain]: WitAt w V m.dmem
        -- `pre.WitAt.Mapped` [plain]: Mapped m.dmem w 88
        -- `pre.WitAt.NoWrap` [plain]: NoWrap w 88
        -- `pre.WitAt.WordAt` [plain]: WordAt m.dmem (w + 8#64) extsPtr
        -- `pre.WitAt.WordAt#2` [plain]: WordAt m.dmem (w + 16#64) (ofNat 64 length)
        -- `pre.WitAt.WordAt#3` [plain]: WordAt m.dmem (w + 80#64) (ofNat 64 written)
        -- `pre.WitAt.lt` [plain]: written < 2 ^ 64
        -- `pre.WitAt.lt#2` [plain]: 40 * length < 2 ^ 64
        -- `pre.WitAt.NoWrap#2` [plain]: NoWrap extsPtr (40 * length)
        -- `pre.WitAt.Mapped#2` [plain]: Mapped m.dmem extsPtr (40 * length)
        -- `pre.WitAt.forall` [plain]: ∀ (i : ℕ) (hi : i < length), ExtHdr m.dmem (extsPtr + ofNat 64 (40 * i)) exts[i] ∧ ExtOk m.dmem exts[i]
        -- `pre.WitAt.match_1` [plain]: match pad with | none => WordAt m.dmem (w + 24#64) noneCap | some e => (∃ c, c ≠ noneCap ∧ WordAt m.dmem (w + 24#64) c) ∧ ExtHdr
        --   m.dmem (w + 24#64) e ∧ ExtOk m.dmem e
      .todo "pre.WitAt",
      -- `pre.forall` [plain]: ∀ (p : BitVec 64), scratchRet m S p → ¬WitFp w V p
      .todo "pre.forall",
      -- `pre.df` [plain]: m.df = false
      .todo "pre.df"]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
