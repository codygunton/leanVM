module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Cuts2

/-!
# `segments::run`'s serial part (x86-64): `predict`'s end, more templates

`Serial.Cuts2`'s templates at 1049, 1051 and 1086 keep only what both ends of `predict` have. Here `Some`'s own
(`sf`, `sq`, `sv'`: the prediction's words, then the `Prediction` itself at body offset `328`), and the state at `Checks 3` (`ck`).

Ghosts: 220 to 225 iteration 2's frame and `next_free`, the pc, the stream, the stride and `dnf`, 4 bytes each; 230 to
234 the segment count, `n - 6`, `reach` and the `Stop::At` template's two words.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `Some`: the prediction's words before it is put together. -/
def someW : List Write :=
  a2bW ++ [⟨0, 224, 8, .var 132⟩, ⟨0, 164, 4, dnfS⟩, ⟨0, 216, 8, .var 140⟩, ⟨0, 272, 8, .var 141⟩,
    ⟨0, 104, 4, .var 146⟩, ⟨0, 968, 8, .var 108⟩, ⟨0, 1752, 8, .var 150⟩, ⟨0, 1760, 8, .var 151⟩,
    ⟨0, 1768, 8, .var 152⟩]

/-- `Some`, after iteration 1's cursors' `free` (1049): RBP the pc, R14 the stream. -/
def sf : Cut2 :=
  sc 1049 ((.rbp, lo32 47) :: (.r14, .un .trunc .W32 (.var 51)) :: (.r13, .ptr 4 0) :: a2R) someW

/-- `Some` at the test (1051): the pc and the stream in the frame. -/
def sq : Cut2 :=
  sc 1051 ((.r13, .ptr 4 0) :: a2R) (someW ++ [⟨0, 68, 4, .var 222⟩, ⟨0, 64, 4, .var 223⟩])

/-- The `Prediction` at body offset `328`. -/
def prW : List Write :=
  [⟨0, 336, 8, .var 108⟩, ⟨0, 344, 8, .var 109⟩, ⟨0, 352, 8, .var 108⟩, ⟨0, 360, 4, .var 220⟩,
    ⟨0, 364, 4, .var 221⟩, ⟨0, 368, 8, .var 141⟩, ⟨0, 376, 8, .var 140⟩, ⟨0, 384, 8, .var 132⟩,
    ⟨0, 392, 8, .var 150⟩, ⟨0, 400, 8, .var 151⟩, ⟨0, 408, 8, .var 152⟩, ⟨0, 416, 4, .var 222⟩,
    ⟨0, 420, 4, .var 223⟩, ⟨0, 424, 4, .var 224⟩, ⟨0, 428, 4, .var 225⟩]

/-- The qualification (1086) with the `Prediction`. -/
def sv' : Cut2 := sc 1086 ((.r13, .ptr 4 0) :: a2R) (w3W ++ prW)

/-- `Checks 3` (1123). -/
def ck : Cut2 :=
  sc 1123 ((.r13, .ptr 4 0) :: (.r14, .lit 3) :: a2R)
    (w3W ++ prW ++ [⟨0, 80, 8, .var 230⟩, ⟨0, 488, 8, .var 231⟩, ⟨0, 264, 8, .var 232⟩,
      ⟨0, 136, 8, .var 233⟩, ⟨0, 144, 8, .var 234⟩])
    (vregs := [(.mm0, [.var 233, .var 234])])

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred
