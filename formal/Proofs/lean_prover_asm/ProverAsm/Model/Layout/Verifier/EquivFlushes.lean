module

public import ProverAsm.Model.Layout.Verifier.Tables
public meta import ProverAsm.Model.Layout.Verifier.Form
public meta import ProverAsm.Model.Layout.Verifier.Tables
public meta import Spec.Verifier.Layout
import ProverAsm.Heavy

/-!
# The verifier's tables and words are the specification's

The prover's calls into `verifier::layout` and `verifier::keccak` (`Tables.lean`, `Words.lean`)
against `Spec/Verifier/Layout.lean`:

- `tablesRs_eq`: `layout::tables()` is `tables`, table by table: the opcode, the columns, the padding
  row (`Table.padding`) and the flushes, each form the specification's with its terms in the
  `BTreeMap`'s key order (`FormRs.ofForm`, whose value is the form's, `FormRs.evaluate_ofForm`);
  `tablesFlushesRs_eq`: the coordinates the prover's `tables::flushes` makes of them;
- `globalColumnBasesRs_eq`, `tableLogFloorsRs_eq`, `tableWidthsRs_eq`, `gpowRs_eq` and the
  separators: the constants;
- `outputWordsRs_eq`, `inputWordsRs_eq`: a step's words, for every state, and the windows, words and
  lookups they read, on every index the Rust reads.

The tables are concrete: the kernel compares them (`decide +kernel`, so that no native axiom enters
the x64 footprint). The words hold for every state: their windows are compared on every
word by `decide`, and the rest is the same fold.

Part 6 of 6 of `ProverAsm.Model.Layout.Verifier.Equiv`, split so that the parts build side by side; `ProverAsm.Model.Layout.Verifier.Equiv` imports them.
-/

@[expose] public section

namespace ProverAsm.Model.Layout.Verifier

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

theorem flushesXorRs_eq : flushesArithRs opXorRs false = FlushesRs.ofFlushes (flushesArith opXor false) := by
  heavy_decide

theorem flushesMulRs_eq : flushesArithRs opMulRs true = FlushesRs.ofFlushes (flushesArith opMul true) := by
  heavy_decide

theorem flushesSetRs_eq : flushesSetRs = FlushesRs.ofFlushes flushesSet := by heavy_decide

theorem flushesDerefRs_eq : flushesDerefRs = FlushesRs.ofFlushes flushesDeref := by heavy_decide

theorem flushesJumpRs_eq : flushesJumpRs = FlushesRs.ofFlushes flushesJump := by heavy_decide

theorem keccakColumnsRs_eq : keccakColumnsRs = keccakColumns := by heavy_decide

/-- The `KECCAK` padding row: the output words of the zero state permuted, from `KECCAK_OUT`. -/
theorem keccakPaddingRs_eq :
    keccakPaddingRs = Table.padding ⟨opKeccak, keccakColumns, flushesKeccak⟩ := by
  heavy_decide

/-- The other tables' padding rows are zero. -/
theorem paddingRs_eq :
    [List.replicate arithColumnsRs.length 0, List.replicate arithColumnsRs.length 0,
      List.replicate setColumnsRs.length 0, List.replicate derefColumnsRs.length 0,
      List.replicate jumpColumnsRs.length 0] =
    [Table.padding ⟨opXor, arithColumns, flushesArith opXor false⟩,
      Table.padding ⟨opMul, arithColumns, flushesArith opMul true⟩,
      Table.padding ⟨opSet, setColumns, flushesSet⟩,
      Table.padding ⟨opDeref, derefColumns, flushesDeref⟩,
      Table.padding ⟨opJump, jumpColumns, flushesJump⟩] := by
  heavy_decide

/-- `TABLE_WIDTHS` is `tableWidths`. -/
theorem tableWidthsRs_eq : tableWidthsRs = tableWidths := by
  heavy_decide

/-- **`GLOBAL_COLUMN_BASES` is `globalColumnBases`.** -/
theorem globalColumnBasesRs_eq : globalColumnBasesRs = globalColumnBases := by
  heavy_decide

end ProverAsm.Model.Layout.Verifier

end
