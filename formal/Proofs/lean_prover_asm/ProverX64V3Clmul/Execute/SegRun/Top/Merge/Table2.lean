module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.Table
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.TailCuts

/-!
# The merge's second half in `segments::run` (x86-64): its cuts by directive

`cutOf2 i`: the template of the second half's cut at directive `i` (and the cuts it reaches:
`2241`, the next output's head, and `4339`, `FailA`), for the edge checks' records (`Edge.autoσ`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The second half's cuts by directive. -/
def cutOf2 : Nat → Option Cut2
  | 2767 => some cTake | 2822 => some (iterT 2822) | 2829 => some cIterGroup | 2848 => some cItem
  | 2882 => some cMlProbe | 2894 => some cMlCand | 2914 => some cInsProbe0
  | 2916 => some cInsProbe | 2924 => some (insSlotT 2924) | 2928 => some cInsWrite
  | 2949 => some (entryT 2949) | 2957 => some cCopy | 2965 => some cCopied
  | 2968 => some (iterT 2968) | 2974 => some (iterT 2974) | 2983 => some cReserved
  | 2990 => some cInsProbeN | 3001 => some cRehashed | 3006 => some cInsFirst
  | 3009 => some (insSlotT 3009) | 3022 => some cEvents0 | 3070 => some cEv | 3222 => some cCl2
  | 3120 => some (evPg 3120 .rax) | 3187 => some (evPg 3187 .rcx) | 3209 => some (evPg 3209 .r8)
  | 3220 => some (evPg 3220 .r8) | 3246 => some (evPg 3246 .rcx) | 3269 => some (evPg 3269 .rax)
  | 3311 => some (evPg 3311 .rcx) | 3334 => some (evPg 3334 .rax)
  | 3122 => some (evCl 3122 .rdx .rcx) | 3189 => some (evCl 3189 .rcx .rax)
  | 3211 => some (evCl 3211 .rcx .rdx) | 3248 => some (evCl 3248 .rcx .rdx)
  | 3271 => some (evCl 3271 .rdx .rcx) | 3313 => some (evCl 3313 .rcx .rdx)
  | 3336 => some (evCl 3336 .rdx .rcx)
  | 3064 => some (evJ 3064) | 3152 => some (evJ 3152) | 3166 => some (evJ 3166)
  | 3291 => some (evJ 3291) | 3373 => some (evJ 3373) | 3383 => some (evJ 3383)
  | 3394 => some (evJ 3394) | 3411 => some (evJ 3411) | 3419 => some (evJ 3419)
  | 3437 => some (evJ 3437) | 3449 => some (evJ 3449) | 3467 => some (evJ 3467)
  | 3480 => some cCounts0 | 3500 => some cCountGroup | 3511 => some cCountBucket
  | 3536 => some cCountPg | 3539 => some cCountCell | 3584 => some cCurs4 | 3607 => some cCurs1
  | 3496 => some (evJ 3496) | 3526 => some (evJ 3526) | 3550 => some (evJ 3550)
  | 3551 => some (evJ 3551) | 3614 => some (evJ 3614) | 3620 => some (evJ 3620)
  | 4339 => some cFailA
  | _ => none

/-- A call's memory results and the ranges it writes, by its return's directive. -/
def callMem2 : Nat → List (Nat × Nat × Nat) × List (Nat × Nat × Nat)
  | 3001 => ([(3, 696, 90), (3, 704, 91)], [(3, 696, 728)])
  | 2983 => ([], [(16, 8, 32)])
  | 3064 | 3152 | 3291 | 3373 | 3394 | 3411 | 3419 | 3437 | 3449 | 3467 | 3550 =>
    ([(3, 8, 65), (3, 16, 66), (3, 736, 64)], [(3, 0, 768)])
  | _ => ([], [])

/-- `records` for the second half, with each failed check's `Edge.diag`; the regions new at an edge
from `min p` (the target's region count) on, the count last on each line. -/
def records2 (lv : Option (List Leaf)) (A : Cut2) (p : Nat) : String :=
  match lv with
  | none => "the walk fails"
  | some lv =>
    let states := lv.foldl (fun acc lf => if acc.contains lf.S then acc else acc ++ [lf.S]) []
    let one (s : String) : String := s.replace "\n" " "
    "\n".intercalate (lv.map fun lf =>
      let k := states.idxOf lf.S
      let lim := Edge.autoLim A lf.S
      let ext := lim.drop Serial.writable.length
      match lf.stop with
      | .at i => match cutOf2 i with
        | some B =>
          let p := min p B.rs.length
          let σ := simpσ (Edge.autoσ B lf.S p)
          let ok := edgeOk2 σ A B p lf.S lim
          s!"EDGE|{k}|at|{i}|{one (reprStr σ)}|{one (reprStr ext)}|||" ++
            s!"|{ok}|{(A.dirty ++ lim).all (covered σ [] A B)}|{p}" ++
            (if ok then "" else "\nDIAG " ++ one (Edge.diag σ A B p lf.S lim))
        | none => s!"EDGE|{k}|stop|{i}|||||||\nCONDS {one (reprStr lf.conds)}"
      | .call _ i => match cutOf2 i with
        | some B =>
          let p := min p B.rs.length
          let res : List (Reg64 × Nat) := match B.regs.find? (·.1 == .rax) with
            | some (_, .var j) => [(.rax, j)]
            | _ => []
          let (resM, clim) := callMem2 i
          let σ := simpσ ((Edge.autoσ B lf.S p).filter fun q =>
            !(res.any (·.2 == q.1)) && !(resM.any (·.2.2 == q.1)))
          let ok := callOk2 σ res resM A B p lf.S lim clim []
          s!"EDGE|{k}|call|{i}|{one (reprStr σ)}|{one (reprStr ext)}|{one (reprStr res)}|" ++
            s!"{one (reprStr resM)}|{one (reprStr clim)}|{ok}||{p}" ++
            (if ok then "" else "\nDIAG " ++ one (Edge.diagCall σ res resM A B p lf.S lim clim))
        | none => s!"EDGE|{k}|call?|{i}|||||||"
      | _ => s!"EDGE|{k}|other|0|||||||")

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
