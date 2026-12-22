module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.EraseLeaves
public meta import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.EraseLeaves
import ProverAsm.Heavy

/-!
# `Mem::spread` (x86-64): the leaves of the loop's head, the free and the ends

- `wHead` (`29`): RAX the stack's pointer (`8(%rsp)`); to `222` on an empty stack, else `34`;
- `wFree` (`215`): `free` of the moved `Vec` (its pointer at `16(%rsp)`) through its GOT slot,
  unless of capacity `0`; `wFreed` (`221`): back to `29`;
- `wOk` (`222`): `-1` at the result, the pushed registers popped; `ret`, or a tail call of `free`
  of the stack (its pointer at `32(%rsp)`) unless of capacity `0`;
- `wErr` (`238`): the error copied to the result; `free` of the moved `Vec` unless of capacity `0`;
  `wErrEnd` (`253`): the pushed registers popped; `ret`, or the tail call of `free` of the stack.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Execute.MemSpread

@[expose] public section

/-- The registers `Mem::spread` pushes, popped from their frame slots. -/
def popsOk (S : SState) : Bool :=
  S.reg .rbx == some (.load 0 304 8) && S.reg .r12 == some (.load 0 312 8) &&
    S.reg .r13 == some (.load 0 320 8) && S.reg .r14 == some (.load 0 328 8) &&
    S.reg .r15 == some (.load 0 336 8) && S.reg .rbp == some (.load 0 344 8)

theorem wHead_S0 : bodyOk wHead.S0 = true ∧ wHead.S0.mem = [] ∧ keepsAll wHead.S0 [.rbp] = true ∧
    wHead.S0.reg .rax = some (.load 0 16 8) := by
  heavy_decide

theorem wFree_S0 : bodyOk wFree.S0 = true ∧ wFree.S0.mem = [] ∧ keepsAll wFree.S0 [.rbp] = true := by
  heavy_decide

theorem wFree_S1 : wFree.S1.reg .rsp = some (.ptr 0 0) ∧ wFree.S1.reg .r12 = some (.ptr 1 0) ∧
    wFree.S1.reg .r15 = some (.ptr 2 0) ∧ wFree.S1.reg .rdi = some (.load 0 24 8) ∧
    keepsAll wFree.S1 [.rbp] = true ∧ wFree.S1.mem = [⟨0, 0, 8, .retAddr⟩] := by
  heavy_decide

theorem wFreed_S0 : bodyOk wFreed.S0 = true ∧ wFreed.S0.mem = [] ∧
    keepsAll wFreed.S0 [.rbp] = true := by
  heavy_decide

theorem wOk_S0 : popsOk wOk.S0 = true ∧ wOk.S0.reg .rsp = some (.ptr 0 360) ∧
    wOk.S0.mem = [⟨3, 0, 8, .lit 18446744073709551615⟩] := by
  heavy_decide

theorem wOk_S1 : popsOk wOk.S1 = true ∧ wOk.S1.reg .rsp = some (.ptr 0 352) ∧
    wOk.S1.reg .rdi = some (.load 0 40 8) ∧
    wOk.S1.mem = [⟨3, 0, 8, .lit 18446744073709551615⟩] := by
  heavy_decide

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
