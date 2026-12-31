module

public import ProverAsm.Contract.Prove.LayoutPlaced
public import ProverAsm.Runtime.X64.PoolInit.DropInit
import ProverAsm.Heavy

/-!
# The drop functions of a refused thread, from the lists of the ingested functions (x86-64)

`dropsPlaced_of_lists`: where each function of the two lists of the statement is in the program, `DropsPlaced` holds. A body is found by its
place in the list, as in `runCode`.
-/

namespace ProverAsm.Contract.Prove.PlacedCode

open NativeRustcX64 ProverAsm.Statement.X64 ProverAsm.Runtime.X64.PoolInit

public section

variable [Host]

private theorem placed_at (h : ListPlaced) (a : Nat) {b : Nat} {dir : List (String × Program)} {l : String} {F : Program}
    (ha : proverDirs[a]? = some dir) (hb : dir[b]? = some (l, F)) : ∃ k, Placed F k :=
  h (l, F) (List.mem_flatten.mpr ⟨dir, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩)

/-- **The drop functions that the pool's setup calls after a refused thread are in the program**, where the two lists are. -/
theorem dropsPlaced_of_lists (h : ListPlaced) (h' : MorePlaced) : DropsPlaced where
  init := h' (ProverX64V3Clmul.Runtime.ThreadInitDrop.entryLabel, _) (List.mem_of_getElem? (i := 12) rfl)
  thread := h' (ProverX64V3Clmul.Runtime.ThreadInnerDropSlow.entryLabel, _) (List.mem_of_getElem? (i := 13) rfl)
  packet := placed_at h 11 (b := 4) rfl rfl
  value := placed_at h 11 (b := 16) rfl rfl
  closure := placed_at h 8 (b := 7) rfl rfl
  child := placed_at h 11 (b := 39) rfl rfl
  vec := placed_at h 11 (b := 54) rfl rfl
  hooks := placed_at h 10 (b := 54) rfl rfl

end

#guard_axioms dropsPlaced_of_lists

end ProverAsm.Contract.Prove.PlacedCode
