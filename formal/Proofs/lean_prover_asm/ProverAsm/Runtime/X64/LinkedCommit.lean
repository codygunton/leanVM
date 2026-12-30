module

public import ProverAsm.Runtime.X64.LinkedChecks
public import ProverAsm.Contract.Prove.LateStartRo
import ProverAsm.Heavy

/-!
# `CommitLinkRo` from a check on the sections of a layout

**`commitOk secs`** is a `Bool` on the addresses of the labels in the sections `secs`: the jobs' vtables and the round constants are pairwise apart, and the commitment's tables are apart from them, and all from the two vtables of a thread's start.
Two tables may have one address. **`commitLinkRo_of_ok`**: with `structuralOkExt` it gives `CommitLinkRo` on the host of the layout.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime
open ProverAsm.Statement (tableRegions vtableRegions dispatchVtables)
open ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.EntryImage

@[expose] public section

/-- The commitment's tables, by name. -/
def commitTabNames : List (Label × Nat) := commitTables.map fun t ↦ (t.1, t.2.length)

/-- The vtables of the commitment's jobs and the round constants, by name. -/
def commitJobNames : List (Label × Nat) := dispatchVtables (commitVtables ++ transformVtables) ++ [(ProverAsm.Statement.Keccak.rcLabel, 192)]

/-- Each object is apart from those after it. -/
def pairOk (tab : List (Nat × Nat)) : List (Label × Nat) → Bool
  | [] => true
  | p :: ps => ps.all (apartOk tab p) && pairOk tab ps

/-- **The check of `CommitLinkRo`** on the addresses of the labels `tab`. -/
def commitTabOk (tab : List (Nat × Nat)) : Bool :=
  pairOk tab commitJobNames && (commitTabNames.all fun p ↦ commitJobNames.all (apartOk tab p)) && (commitTabNames ++ commitJobNames).all fun p ↦ threadNames.all (apartOk tab p)

/-- **The check of `CommitLinkRo`** on the sections `secs` of a layout. -/
def commitOk (secs : List (FlatSec Instr ConstExpr)) : Bool := commitTabOk (labelTab secs)

end

public section

variable {spec : X64ElfSpec} {lay : X64ElfLayout} {X secs : List (FlatSec Instr ConstExpr)}

private theorem apart_of (hX : lay.structuralOkExt spec X = true) (hs : secs ⊆ lay.rawSectionsExt spec X) {p p' : Label × Nat} (h : apartOk (labelTab secs) p p' = true) :
    letI : Host := mkX64HostExt spec lay X hX
    Apart (addrOf p.1) p.2 (addrOf p'.1) p'.2 := by
  unfold apartOk at h
  split at h
  · next a b ha hb =>
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    unfold Apart
    rw [labelAt_addr hX (addrIn_at hs ha) (Nat.le_of_ble_eq_true h1), labelAt_addr hX (addrIn_at hs hb) (Nat.le_of_ble_eq_true h2)]
    exact h3.imp Nat.le_of_ble_eq_true Nat.le_of_ble_eq_true
  · cases h

private theorem pair_of (hX : lay.structuralOkExt spec X = true) (hs : secs ⊆ lay.rawSectionsExt spec X) :
    letI : Host := mkX64HostExt spec lay X hX
    ∀ {ps : List (Label × Nat)}, pairOk (labelTab secs) ps = true → (ps.map fun p ↦ (addrOf p.1, p.2)).Pairwise fun r r' : BitVec 64 × Nat ↦ Apart r.1 r.2 r'.1 r'.2
  | [], _ => .nil
  | p :: ps, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    refine .cons (fun r hr ↦ ?_) (pair_of hX hs h2)
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hr
    exact apart_of hX hs (List.all_eq_true.mp h1 p' hp')

/-- **`CommitLinkRo` on the host of a layout, from the check.** -/
theorem commitLinkRo_of_ok (hX : lay.structuralOkExt spec X = true) (hs : secs ⊆ lay.rawSectionsExt spec X) (h : commitOk secs = true) :
    letI : Host := mkX64HostExt spec lay X hX
    CommitLinkRo := by
  let : Host := mkX64HostExt spec lay X hX
  simp only [commitOk, commitTabOk, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have e : (jobRo : List (BitVec 64 × Nat)) = commitJobNames.map fun p ↦ (addrOf p.1, p.2) := by
    simp only [jobRo, commitJobNames, vtableRegions, List.map_append]
    rfl
  have e' : tableRegions commitTables = commitTabNames.map fun p ↦ (addrOf p.1, p.2) := by
    simp only [commitTabNames, tableRegions, List.map_map]
    rfl
  have cross : ∀ {ps qs : List (Label × Nat)}, (ps.all fun p ↦ qs.all (apartOk (labelTab secs) p)) = true →
      ∀ r ∈ ps.map (fun p ↦ (addrOf p.1, p.2)), ∀ r' ∈ qs.map (fun p ↦ (addrOf p.1, p.2)), Apart r.1 r.2 r'.1 r'.2 := fun h r hr r' hr' ↦ by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hr'
    exact apart_of hX hs (List.all_eq_true.mp (List.all_eq_true.mp h p hp) p' hp')
  refine ⟨e ▸ pair_of hX hs h1, fun t ht r hr ↦ cross h2 t (e' ▸ ht) r (e ▸ hr), fun r hr v hv ↦ cross h3 r ?_ v hv⟩
  rw [List.map_append, ← e, ← e', ← List.append_assoc]
  exact hr

end

#guard_axioms commitLinkRo_of_ok

end ProverAsm.Runtime.X64
