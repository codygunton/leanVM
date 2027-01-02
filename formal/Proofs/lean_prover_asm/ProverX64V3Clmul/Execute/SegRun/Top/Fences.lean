module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaCuts
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EventCuts
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadCuts
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldCuts
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksCuts
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsCuts
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.TailCuts
public import ProverAsm.Runtime.X64.At2But
public import ProverAsm.Heavy
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public meta import ProverAsm.Runtime.X64.PlacedBut
public meta import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaCuts
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EventCuts
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadCuts
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldCuts
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksCuts
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsCuts
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.TailCuts

/-!
# The end of the merge in `segments::run`, for walks (x86-64)

3626 is the instruction at 3625 (`finish`'s entry), which is a label. For each list of cuts of the merge: the directives from which the code comes to it with no cut between (`FenceAt`). A walk that starts elsewhere finds the same leaves where this instruction is data, so the merge's theorems ask
`segments::run` placed but for 3626 (`PlacedBut`), and hold at the host with data at 3625. `segments::run` has no indirect jump.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentsRun (code jumpTargets)

@[expose] public section

/-- From here a path comes to 3626 with no cut at all. This list serves each walk that starts elsewhere. -/
def near3626 : List Nat := List.range' 2023 1 ++ List.range' 2066 107 ++ List.range' 2175 10 ++ List.range' 2196 6 ++ List.range' 2456 4 ++ List.range' 2462 65 ++ List.range' 2528 6 ++ List.range' 2543 149 ++ List.range' 2695 62 ++ List.range' 2758 6 ++ List.range' 2767 190 ++ List.range' 2965 6 ++ List.range' 2974 1 ++ List.range' 2985 11 ++ List.range' 3001 18 ++ List.range' 3022 32 ++ List.range' 3057 1 ++ List.range' 3064 82 ++ List.range' 3152 2 ++ List.range' 3166 2 ++ List.range' 3169 22 ++ List.range' 3192 41 ++ List.range' 3234 50 ++ List.range' 3291 7 ++ List.range' 3299 67 ++ List.range' 3373 13 ++ List.range' 3394 11 ++ List.range' 3411 1 ++ List.range' 3419 13 ++ List.range' 3437 6 ++ List.range' 3449 6 ++ List.range' 3456 4 ++ List.range' 3467 78 ++ List.range' 3550 67 ++ List.range' 3620 7 ++ List.range' 4401 4 ++ List.range' 4407 4 ++ List.range' 4419 3 ++ List.range' 4429 2 ++ List.range' 4434 4 ++ List.range' 4440 4

theorem near3626_ok : fenceOk 3626 code jumpTargets [] near3626 = true := by heavy_decide

instance (priority := low) fence3626 {cuts : List Nat} : FenceAt 3626 code jumpTargets cuts := FenceAt.all ⟨near3626, near3626_ok, code_noInd⟩

/-! The walks that start in `near3626`, each list of cuts with its own check. -/

instance : FenceAt 3626 code jumpTargets headCuts := ⟨List.range' 2023 1 ++ List.range' 2066 107 ++ List.range' 2175 10 ++ List.range' 2196 6 ++ List.range' 2462 65 ++ List.range' 2528 6 ++ List.range' 2543 149 ++ List.range' 2695 62 ++ List.range' 2758 6 ++ List.range' 2767 190 ++ List.range' 2965 6 ++ List.range' 2974 1 ++ List.range' 2985 11 ++ List.range' 3001 18 ++ List.range' 3022 32 ++ List.range' 3057 1 ++ List.range' 3064 82 ++ List.range' 3152 2 ++ List.range' 3166 2 ++ List.range' 3169 22 ++ List.range' 3192 41 ++ List.range' 3234 50 ++ List.range' 3291 7 ++ List.range' 3299 67 ++ List.range' 3373 13 ++ List.range' 3394 11 ++ List.range' 3411 1 ++ List.range' 3419 13 ++ List.range' 3437 6 ++ List.range' 3449 6 ++ List.range' 3456 4 ++ List.range' 3467 78 ++ List.range' 3550 67 ++ List.range' 3620 7 ++ List.range' 4401 4 ++ List.range' 4407 4 ++ List.range' 4419 3 ++ List.range' 4429 2 ++ List.range' 4434 4 ++ List.range' 4440 4, by heavy_decide, code_noInd⟩

instance : FenceAt 3626 code jumpTargets seedCuts := ⟨List.range' 2023 1 ++ List.range' 2066 107 ++ List.range' 2175 10 ++ List.range' 2196 6 ++ List.range' 2528 6 ++ List.range' 2543 149 ++ List.range' 2695 62 ++ List.range' 2758 6 ++ List.range' 2767 190 ++ List.range' 2965 6 ++ List.range' 2974 1 ++ List.range' 2985 11 ++ List.range' 3001 18 ++ List.range' 3022 32 ++ List.range' 3057 1 ++ List.range' 3064 82 ++ List.range' 3152 2 ++ List.range' 3166 2 ++ List.range' 3169 22 ++ List.range' 3192 41 ++ List.range' 3234 50 ++ List.range' 3291 7 ++ List.range' 3299 67 ++ List.range' 3373 13 ++ List.range' 3394 11 ++ List.range' 3411 1 ++ List.range' 3419 13 ++ List.range' 3437 6 ++ List.range' 3449 6 ++ List.range' 3456 4 ++ List.range' 3467 78 ++ List.range' 3550 67 ++ List.range' 3620 7 ++ List.range' 4401 4 ++ List.range' 4407 4 ++ List.range' 4419 3 ++ List.range' 4429 2 ++ List.range' 4434 4 ++ List.range' 4440 4, by heavy_decide, code_noInd⟩

instance : FenceAt 3626 code jumpTargets heldCuts := ⟨List.range' 2023 1 ++ List.range' 2066 107 ++ List.range' 2175 10 ++ List.range' 2196 6 ++ List.range' 2698 59 ++ List.range' 2758 6 ++ List.range' 2767 190 ++ List.range' 2965 6 ++ List.range' 2974 1 ++ List.range' 2985 11 ++ List.range' 3001 18 ++ List.range' 3022 32 ++ List.range' 3057 1 ++ List.range' 3064 82 ++ List.range' 3152 2 ++ List.range' 3166 2 ++ List.range' 3169 22 ++ List.range' 3192 41 ++ List.range' 3234 50 ++ List.range' 3291 7 ++ List.range' 3299 67 ++ List.range' 3373 13 ++ List.range' 3394 11 ++ List.range' 3411 1 ++ List.range' 3419 13 ++ List.range' 3437 6 ++ List.range' 3449 6 ++ List.range' 3456 4 ++ List.range' 3467 78 ++ List.range' 3550 67 ++ List.range' 3620 7 ++ List.range' 4401 4 ++ List.range' 4407 4 ++ List.range' 4419 3 ++ List.range' 4429 2 ++ List.range' 4434 4 ++ List.range' 4440 4, by heavy_decide, code_noInd⟩

instance : FenceAt 3626 code jumpTargets deltaCuts := ⟨List.range' 2023 1 ++ List.range' 2066 107 ++ List.range' 2175 10 ++ List.range' 2196 6 ++ List.range' 2767 190 ++ List.range' 2965 6 ++ List.range' 2974 1 ++ List.range' 2985 11 ++ List.range' 3001 18 ++ List.range' 3022 32 ++ List.range' 3057 1 ++ List.range' 3064 82 ++ List.range' 3152 2 ++ List.range' 3166 2 ++ List.range' 3169 22 ++ List.range' 3192 41 ++ List.range' 3234 50 ++ List.range' 3291 7 ++ List.range' 3299 67 ++ List.range' 3373 13 ++ List.range' 3394 11 ++ List.range' 3411 1 ++ List.range' 3419 13 ++ List.range' 3437 6 ++ List.range' 3449 6 ++ List.range' 3456 4 ++ List.range' 3467 78 ++ List.range' 3550 67 ++ List.range' 3620 7 ++ List.range' 4401 4 ++ List.range' 4407 4 ++ List.range' 4419 3 ++ List.range' 4429 2 ++ List.range' 4434 4 ++ List.range' 4440 4, by heavy_decide, code_noInd⟩

instance : FenceAt 3626 code jumpTargets linkCuts := ⟨List.range' 2023 1 ++ List.range' 2066 107 ++ List.range' 2175 10 ++ List.range' 2196 6 ++ List.range' 3022 11 ++ List.range' 3064 82 ++ List.range' 3152 2 ++ List.range' 3166 2 ++ List.range' 3169 22 ++ List.range' 3192 41 ++ List.range' 3234 50 ++ List.range' 3291 7 ++ List.range' 3299 67 ++ List.range' 3373 13 ++ List.range' 3394 11 ++ List.range' 3411 1 ++ List.range' 3419 13 ++ List.range' 3437 6 ++ List.range' 3449 6 ++ List.range' 3456 4 ++ List.range' 3467 78 ++ List.range' 3550 67 ++ List.range' 3620 7 ++ List.range' 4401 4 ++ List.range' 4407 4 ++ List.range' 4419 3 ++ List.range' 4429 2 ++ List.range' 4434 4 ++ List.range' 4440 4, by heavy_decide, code_noInd⟩

instance : FenceAt 3626 code jumpTargets evCuts := ⟨List.range' 2023 1 ++ List.range' 2066 107 ++ List.range' 2175 10 ++ List.range' 2196 6 ++ List.range' 3480 65 ++ List.range' 3550 67 ++ List.range' 3620 7 ++ List.range' 4401 4 ++ List.range' 4407 4 ++ List.range' 4419 3 ++ List.range' 4429 2 ++ List.range' 4434 4 ++ List.range' 4440 4, by heavy_decide, code_noInd⟩

instance : FenceAt 3626 code jumpTargets tailCuts := ⟨List.range' 3625 2, by heavy_decide, code_noInd⟩

instance : FenceAt 3626 code jumpTargets [3620] := ⟨List.range' 2023 1 ++ List.range' 2066 107 ++ List.range' 2175 10 ++ List.range' 2196 6 ++ List.range' 3620 7 ++ List.range' 4401 4 ++ List.range' 4407 4 ++ List.range' 4419 3 ++ List.range' 4429 2 ++ List.range' 4434 4 ++ List.range' 4440 4, by heavy_decide, code_noInd⟩

instance : FenceAt 3626 code jumpTargets [2241, 3625] := ⟨List.range' 3625 2, by heavy_decide, code_noInd⟩

instance : FenceAt 3626 code jumpTargets [2170, 2176] := ⟨List.range' 2023 1 ++ List.range' 2066 90 ++ List.range' 2176 9 ++ List.range' 2196 6 ++ List.range' 2456 4 ++ List.range' 2462 65 ++ List.range' 2528 6 ++ List.range' 2543 149 ++ List.range' 2695 62 ++ List.range' 2758 6 ++ List.range' 2767 190 ++ List.range' 2965 6 ++ List.range' 2974 1 ++ List.range' 2985 11 ++ List.range' 3001 18 ++ List.range' 3022 32 ++ List.range' 3057 1 ++ List.range' 3064 82 ++ List.range' 3152 2 ++ List.range' 3166 2 ++ List.range' 3169 22 ++ List.range' 3192 41 ++ List.range' 3234 50 ++ List.range' 3291 7 ++ List.range' 3299 67 ++ List.range' 3373 13 ++ List.range' 3394 11 ++ List.range' 3411 1 ++ List.range' 3419 13 ++ List.range' 3437 6 ++ List.range' 3449 6 ++ List.range' 3456 4 ++ List.range' 3467 78 ++ List.range' 3550 67 ++ List.range' 3620 7 ++ List.range' 4401 4 ++ List.range' 4407 4 ++ List.range' 4419 3 ++ List.range' 4429 2 ++ List.range' 4434 4 ++ List.range' 4440 4, by heavy_decide, code_noInd⟩

instance : FenceAt 3626 code jumpTargets [2189, 2196, 4355] := ⟨List.range' 2023 1 ++ List.range' 2066 90 ++ List.range' 2196 6 ++ List.range' 2456 4 ++ List.range' 2462 65 ++ List.range' 2528 6 ++ List.range' 2543 149 ++ List.range' 2695 62 ++ List.range' 2758 6 ++ List.range' 2767 190 ++ List.range' 2965 6 ++ List.range' 2974 1 ++ List.range' 2985 11 ++ List.range' 3001 18 ++ List.range' 3022 32 ++ List.range' 3057 1 ++ List.range' 3064 82 ++ List.range' 3152 2 ++ List.range' 3166 2 ++ List.range' 3169 22 ++ List.range' 3192 41 ++ List.range' 3234 50 ++ List.range' 3291 7 ++ List.range' 3299 67 ++ List.range' 3373 13 ++ List.range' 3394 11 ++ List.range' 3411 1 ++ List.range' 3419 13 ++ List.range' 3437 6 ++ List.range' 3449 6 ++ List.range' 3456 4 ++ List.range' 3467 78 ++ List.range' 3550 67 ++ List.range' 3620 7 ++ List.range' 4401 4 ++ List.range' 4407 4 ++ List.range' 4419 3 ++ List.range' 4429 2 ++ List.range' 4434 4 ++ List.range' 4440 4, by heavy_decide, code_noInd⟩

instance : FenceAt 3626 code jumpTargets [2189, 4355] := ⟨List.range' 2023 1 ++ List.range' 2066 107 ++ List.range' 2175 10 ++ List.range' 2196 6 ++ List.range' 2456 4 ++ List.range' 2462 65 ++ List.range' 2528 6 ++ List.range' 2543 149 ++ List.range' 2695 62 ++ List.range' 2758 6 ++ List.range' 2767 190 ++ List.range' 2965 6 ++ List.range' 2974 1 ++ List.range' 2985 11 ++ List.range' 3001 18 ++ List.range' 3022 32 ++ List.range' 3057 1 ++ List.range' 3064 82 ++ List.range' 3152 2 ++ List.range' 3166 2 ++ List.range' 3169 22 ++ List.range' 3192 41 ++ List.range' 3234 50 ++ List.range' 3291 7 ++ List.range' 3299 67 ++ List.range' 3373 13 ++ List.range' 3394 11 ++ List.range' 3411 1 ++ List.range' 3419 13 ++ List.range' 3437 6 ++ List.range' 3449 6 ++ List.range' 3456 4 ++ List.range' 3467 78 ++ List.range' 3550 67 ++ List.range' 3620 7 ++ List.range' 4401 4 ++ List.range' 4407 4 ++ List.range' 4419 3 ++ List.range' 4429 2 ++ List.range' 4434 4 ++ List.range' 4440 4, by heavy_decide, code_noInd⟩

instance : FenceAt 3626 code jumpTargets [2147, 2158] := ⟨List.range' 2147 9 ++ List.range' 2158 15 ++ List.range' 2175 10 ++ List.range' 2196 6 ++ List.range' 2456 4 ++ List.range' 2462 65 ++ List.range' 2528 6 ++ List.range' 2543 149 ++ List.range' 2695 62 ++ List.range' 2758 6 ++ List.range' 2767 190 ++ List.range' 2965 6 ++ List.range' 2974 1 ++ List.range' 2985 11 ++ List.range' 3001 18 ++ List.range' 3022 32 ++ List.range' 3057 1 ++ List.range' 3064 82 ++ List.range' 3152 2 ++ List.range' 3166 2 ++ List.range' 3169 22 ++ List.range' 3192 41 ++ List.range' 3234 50 ++ List.range' 3291 7 ++ List.range' 3299 67 ++ List.range' 3373 13 ++ List.range' 3394 11 ++ List.range' 3411 1 ++ List.range' 3419 13 ++ List.range' 3437 6 ++ List.range' 3449 6 ++ List.range' 3456 4 ++ List.range' 3467 78 ++ List.range' 3550 67 ++ List.range' 3620 7, by heavy_decide, code_noInd⟩

instance : FenceAt 3626 code jumpTargets [2147, 2156, 2241, 3625, 4952] := ⟨List.range' 3625 2, by heavy_decide, code_noInd⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
