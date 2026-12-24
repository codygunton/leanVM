module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.Edge
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaCuts
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldCuts

/-!
# The merge's first half in `segments::run` (x86-64): its cuts by directive

`cutOf i`: the template of the first half's cut at directive `i`, for `probe`, which shows each
leaf's edge check with the guessed ghosts (`Edge.autoσ`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The first half's cuts by directive. -/
def cutOf : Nat → Option Cut2
  | 2241 => some cHead | 2259 => some cAllocA | 2275 => some cVecA | 2306 => some cOneA
  | 2317 => some cSteps | 2339 => some cAllocB | 2363 => some cVecB16 | 2413 => some cVecB4
  | 2430 => some cOneB | 2437 => some cCmp | 2456 => some cBcmp | 2462 => some cSeedsIn
  | 2476 => some cScan | 2481 => some cGroup | 2488 => some cBucket | 2499 => some cPage
  | 2502 => some cCell | 2528 => some cHeld0 | 2543 => some cArgsRet | 2551 => some cHeldLoop
  | 2570 => some cOvProbe0 | 2572 => some cOvProbe | 2584 => some cOvCand
  | 2624 => some cArgProbe0 | 2626 => some cArgProbe | 2637 => some cArgCand
  | 2668 => some cCmpCells | 2683 => some cEndScan | 2695 => some cScanDone
  | 2698 => some cDelta0 | 2726 => some cDeltaTest | 2729 => some cDeltaScan
  | 2741 => some cDeltaBucket | 2714 => some cDeltaPage | 2716 => some cDeltaCell
  | 2717 => some cDeltaSub | 2722 => some cDeltaNext | 2758 => some cEnsure | 2767 => some cLinks0
  | 4339 => some cFailA | 4332 => some cFailB
  | _ => none

/-- The ranges of `lim` in the base regions (below `13`). -/
def baseLim (lim : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) := lim.filter (·.1 < 13)

/-- A call's memory results and the ranges it writes, by its return's directive:
`Prediction::args` (back at `2543`) writes its map at the frame's words `1024` to `1056`. -/
def callMem : Nat → List (Nat × Nat × Nat) × List (Nat × Nat × Nat)
  | 2543 => ([(0, 1032, 67), (0, 1040, 68), (0, 1056, 69)], [(0, 1032, 1064)])
  | _ => ([], [])

/-- `σ` with each ghost once (its first value) and without identities. -/
def simpσ (σ : List (Nat × Sym)) : List (Nat × Sym) :=
  (σ.foldl (fun acc q ↦ if acc.any (·.1 == q.1) then acc else acc ++ [q]) []).filter
    fun q ↦ q.2 != .var q.1

/-- One line per leaf: `EDGE|state|kind|directive|σ|lim's windows|res|resM|clim|check|covered`. -/
def records (lv : Option (List Leaf)) (A : Cut2) (p : Nat) : String :=
  match lv with
  | none => "the walk fails"
  | some lv =>
    let states := lv.foldl (fun acc lf => if acc.contains lf.S then acc else acc ++ [lf.S]) []
    let one (s : String) : String := s.replace "\n" " "
    "\n".intercalate (lv.map fun lf =>
      let k := states.idxOf lf.S
      let lim := Edge.autoLim lf.S
      match lf.stop with
      | .at i => match cutOf i with
        | some B =>
          let σ := simpσ (Edge.autoσ B lf.S p)
          s!"EDGE|{k}|at|{i}|{one (reprStr σ)}|{one (reprStr lim)}|||" ++
            s!"|{edgeOk2 σ A B p lf.S lim}|{(A.dirty ++ lim).all (covered σ [] A B)}"
        | none => s!"EDGE|{k}|stop|{i}|||||||"
      | .call _ i => match cutOf i with
        | some B =>
          let res : List (Reg64 × Nat) := match B.regs.find? (·.1 == .rax) with
            | some (_, .var j) => [(.rax, j)]
            | _ => []
          let (resM, clim) := callMem i
          let σ := simpσ ((Edge.autoσ B lf.S p).filter fun q =>
            !(res.any (·.2 == q.1)) && !(resM.any (·.2.2 == q.1)))
          s!"EDGE|{k}|call|{i}|{one (reprStr σ)}|{one (reprStr lim)}|{one (reprStr res)}|" ++
            s!"{one (reprStr resM)}|{one (reprStr clim)}|{callOk2 σ res resM A B p lf.S lim clim []}|"
        | none => s!"EDGE|{k}|call?|{i}|||||||"
      | st => s!"EDGE|{k}|other|0|{one (reprStr st)}||||||")

/-- Each leaf of a walk from `A`: its state's index, its stop, and its edge check with the guessed
ghosts (regions from `p` new). -/
def probe (lv : Option (List Leaf)) (A : Cut2) (p : Nat) : String :=
  match lv with
  | none => "the walk fails"
  | some lv =>
    let states := lv.foldl (fun acc lf => if acc.contains lf.S then acc else acc ++ [lf.S]) []
    "\n".intercalate (lv.map fun lf =>
      let k := states.idxOf lf.S
      match lf.stop with
      | .at i => match cutOf i with
        | some B => s!"S{k} at {i}: " ++
          Edge.diag (Edge.autoσ B lf.S p) A B p lf.S (Edge.autoLim lf.S)
        | none => s!"S{k} at {i}: no cut; conds {reprStr lf.conds}"
      | .call l i => match cutOf i with
        | some B =>
          let res : List (Reg64 × Nat) := match B.regs.find? (·.1 == .rax) with
            | some (_, .var j) => [(.rax, j)]
            | _ => []
          let (resM, clim) := callMem i
          let σ := (Edge.autoσ B lf.S p).filter fun q =>
            !(res.any (·.2 == q.1)) && !(resM.any (·.2.2 == q.1))
          s!"S{k} call {l} back {i}: " ++
            Edge.diagCall σ res resM A B p lf.S (Edge.autoLim lf.S) clim
        | none => s!"S{k} call {l} back {i}: no cut"
      | .callAt t i => s!"S{k} callAt {reprStr t} back {i}"
      | _ => s!"S{k} other {reprStr lf.stop}")

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
