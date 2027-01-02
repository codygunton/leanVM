import ProverX64V3Clmul.Runtime.Threads.Pool.Openings

/-!
# The exit of each opening's wait (threads; the seam's ruling (a1))

The primed contract's `out` is named from outside the site's certificates: **the label after the site's wait
loop**. From the opening's entry store at index `i` of a code `F`, the wait loop is the loop of the first `pause`
at or after `i`: its back jump is the first conditional jump at or after the `pause` whose target label lies
between `i` and the `pause`; the exit is the directive just after that jump, a label (`exitOf`).

- `exits`: the exit of each of the 71 openings (`Pool/Sites.lean`), checked against the code by the kernel
  (`exits_ok`).
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64

@[expose] public section

/-- `pause`. -/
def isPause : Directive → Bool
  | .instr (.regular _ _ .pause) => true
  | _ => false

/-- The target of a conditional jump. -/
def jccTarget : Directive → Option Label
  | .instr (.regular _ _ (.jcc _ l)) => some l
  | _ => none

/-- Whether `d` is the label `l`. -/
def isLabelOf (l : Label) : Directive → Bool
  | .label l' => l' == l
  | _ => false

/-- Whether `d` is a label. -/
def isLabel : Directive → Bool
  | .label _ => true
  | _ => false

/-- **The exit of the wait of the opening whose entry store is at `i` of `F`**: the index of the label after the
wait loop's back jump (see the module's text). -/
def exitOf (F : List Directive) (i : Nat) : Option Nat :=
  match (F.drop i).findIdx? isPause with
  | none => none
  | some a =>
    let p := i + a
    let body := (F.drop i).take (a + 1)
    match (F.drop p).findIdx? (fun d ↦ (jccTarget d).any fun l ↦ body.any (isLabelOf l)) with
    | none => none
    | some b => if (F[p + b + 1]?).any isLabel then some (p + b + 1) else none

/-- **The exit of each opening**, in `openings`' order: the index of the label after its wait loop, in the same
function's code. -/
def exits : List Nat :=
  [213, 273, 821, 1091, 1481, 198, 631, 1041, 1484, 2174, 680, 2630, 5266, 7173, 292, 1126, 1951, 2249, 2526, 2532,
    2292, 4289, 5211, 806, 3596, 3910, 5790, 6848, 8076, 177, 428, 444, 340, 447, 320, 2083, 3793, 4024, 351, 988,
    1636, 2279, 2924, 3569, 366, 678, 1097, 1306, 127, 131, 341, 683, 2417, 333, 1471, 1665, 2005, 3018, 5021, 6003,
    6175, 6458, 6862, 326, 121, 382, 665, 1465, 2099, 280, 220]

end

/-- **The table is the code's**: each opening's exit, computed from its entry store (two past its first store), is
the table's, the kernel checking each of the 71. -/
theorem exits_ok : exits.length = openings.length ∧
    (openings.zip exits).all (fun x ↦ exitOf x.1.1 (x.1.2.1 + 2) == some x.2) = true := by decide +kernel

end ProverAsm.Threads.Pool
