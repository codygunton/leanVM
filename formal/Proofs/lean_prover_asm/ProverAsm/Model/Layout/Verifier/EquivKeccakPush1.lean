module

public import ProverAsm.Model.Layout.Verifier.EquivChunk
import ProverAsm.Heavy
public meta import ProverAsm.Model.Layout.Verifier.Form
public meta import ProverAsm.Model.Layout.Verifier.Tables
public meta import ProverAsm.Model.Layout.Verifier.EquivChunk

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

Part 3 of 6 of `ProverAsm.Model.Layout.Verifier.Equiv`, split so that the parts build side by side; `ProverAsm.Model.Layout.Verifier.Equiv` imports them.
-/

@[expose] public section

namespace ProverAsm.Model.Layout.Verifier

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

theorem keccakPush4 :
    chunk flushesKeccakRs.push 4 = chunk (FlushesRs.ofFlushes flushesKeccak).push 4 := by
  heavy_decide

theorem keccakPush5 :
    chunk flushesKeccakRs.push 5 = chunk (FlushesRs.ofFlushes flushesKeccak).push 5 := by
  heavy_decide

theorem keccakPush6 :
    chunk flushesKeccakRs.push 6 = chunk (FlushesRs.ofFlushes flushesKeccak).push 6 := by
  heavy_decide

theorem keccakPush7 :
    chunk flushesKeccakRs.push 7 = chunk (FlushesRs.ofFlushes flushesKeccak).push 7 := by
  heavy_decide

theorem keccakPush_length : flushesKeccakRs.push.length = 32 := by heavy_decide

theorem keccakOfPush_length : (FlushesRs.ofFlushes flushesKeccak).push.length = 32 := by
  heavy_decide

end ProverAsm.Model.Layout.Verifier

end
