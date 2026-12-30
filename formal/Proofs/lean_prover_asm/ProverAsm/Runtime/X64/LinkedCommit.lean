module

public import ProverAsm.Runtime.X64.LinkedCover
public import ProverAsm.Runtime.X64.LinkedPremises
import ProverAsm.Heavy

/-!
# `CommitLink` for a layout whose read-only tables may share bytes

`commitLink_of_layout` asks that each table of the commitment has a section of all its bytes. A linker that merges equal
constants gives no such layout. `commitLink_of_cover` asks only that each byte of a table is in one of the sections `T`
(`Cover`, as `linkOk_of_cover` does). The other regions of `CommitLink` (the jobs' vtables, the round constants, a
thread's two vtables) keep a section of their own, which is not in `T`.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime
open ProverAsm.Statement (tableRegions vtableRegions dispatchVtables)
open ProverAsm.Statement.Commit.X64

public section

variable {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}
  {T : FlatSec Instr ConstExpr → Prop}

theorem commitRoNames_pos : ∀ p ∈ commitRoNames, 0 < p.2 := by decide +kernel

/-- **The body of `CommitLink` where read-only tables may share bytes.** The tables are in the sections `T` (`ht`); each
other region has a section of its own (`hr`), which is not in `T` (`hT`). -/
theorem commitLink_of_cover (hX : lay.structuralOkExt spec X = true)
    (ht : ∀ p ∈ commitTabNames, Cover spec lay X T (p.1, 0, p.2)) (hr : ∀ p ∈ commitRoNames, Span spec lay X p.1 p.2)
    (hT : ∀ s, T s → ∀ p ∈ commitRoNames, ∀ rest, s.prog ≠ .label p.1 :: rest) :
    letI : Host := mkX64HostExt spec lay X hX
    CommitApart := by
  letI : Host := mkX64HostExt spec lay X hX
  have h1 := regions_pairwise hX hr (by decide +kernel)
  have h2 : ∀ t ∈ commitTabNames.map (fun p ↦ (addrOf p.1, p.2)), ∀ r ∈ commitRoNames.map (fun p ↦ (addrOf p.1, p.2)),
      Apart t.1 t.2 r.1 r.2 := fun t h r h' ↦ by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp h'
    have hs : Span spec lay X p'.1 (0 + p'.2) := by simpa using hr p' hp'
    have := Rg.at_apart (r := (p.1, 0, p.2)) (r' := (p'.1, 0, p'.2)) (cover_fits hX (ht p hp)) (span_fits hX hs)
      (cover_off hX (ht p hp) hs (fun s h ↦ hT s h p' hp') (commitRoNames_pos p' hp'))
    rwa [Rg.at_zero, Rg.at_zero] at this
  exact commitApart_of_names h1 h2

end

#guard_axioms commitLink_of_cover

end ProverAsm.Runtime.X64
