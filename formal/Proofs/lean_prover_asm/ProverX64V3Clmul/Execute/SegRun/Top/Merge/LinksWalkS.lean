module

public import Elf.X64.Sym.WalkCmd
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksCutS
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksLeaves
import all ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksWalks
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksCutS

/-!
# `merge`'s links in `segments::run` (x86-64): the insert's writes, their leaf

`wInsWriteS`: the walk from `cInsWriteS`; `PutLeaf`: what the insert's leaf writes and leaves in the registers, with
the bucket and the mirror at the regions `rb` and `rm`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

open ProverX64V3Clmul.Execute.SegmentsRun

set_option Elab.async false

sym_walk wInsWriteS := run code jumpTargets linkCuts cInsWriteS.i cInsWriteS.S

@[expose] public section

/-- **The insert's writes**: `growth_left` and `items`, the slot's bucket (region `rb`), its control byte (region `16`)
and the mirror (region `rm`). -/
def PutLeaf (S : SState) (rb rm : Nat) : Prop :=
  LeafR S 8 [(.r13, bktL (.var 79)), (.r14, .var 80)] ∧
    writesWithin S [(3, 712, 728), (16, 0, 1), (rm, 0, 1), (rb, 0, 32)] = true ∧
    (∀ i < 8, findWrite 3 (712 + i) S.mem = some (.bin .sub .W64 (.load 3 712 8) lowBitL, i)) ∧
    (∀ i < 8, findWrite 3 (720 + i) S.mem = some (.bin .sub .W64 (.load 3 720 8) (.load 15 8 8), i)) ∧
    (∀ i < 4, findWrite rb (0 + i) S.mem = some (.un .trunc .W32 (.var 80), i)) ∧
    (∀ i < 8, findWrite rb (8 + i) S.mem = some (.lit 0, i)) ∧
    (∀ i < 8, findWrite rb (16 + i) S.mem = some (.lit 4, i)) ∧
    (∀ i < 8, findWrite rb (24 + i) S.mem = some (.lit 0, i)) ∧
    findWrite 16 0 S.mem = some (.un .trunc .W8 (.load 0 656 8), 0) ∧
    findWrite rm 0 S.mem = some (.un .trunc .W8 (.load 0 656 8), 0)

instance (S : SState) (rb rm : Nat) : Decidable (PutLeaf S rb rm) := inferInstanceAs (Decidable (_ ∧ _))

end

public section

theorem wInsWrite_put : PutLeaf wInsWrite.S0 18 17 ∧ PutLeaf wInsWriteS.S0 17 16 := by decide +kernel

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
