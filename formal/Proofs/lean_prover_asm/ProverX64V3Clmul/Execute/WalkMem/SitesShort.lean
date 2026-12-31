module

public import ProverX64V3Clmul.Execute.SegWalk.Covered
public import ProverX64V3Clmul.Execute.WalkMem.BareAt
public import ProverX64V3Clmul.Execute.SegWalk.Sites
import ProverX64V3Clmul.Execute.SegWalk.Callees
import ProverX64V3Clmul.Execute.WalkMem.BareFoot
import ProverAsm.Runtime.Bytes
import ProverAsm.Heavy

/-!
# A program whose functions and lines have few bytes (x86-64)

`ExecError::new` prints the name of the function that has the faulting `pc`, and its source line. `SitesShort d p`: all these bytes of the program at `p` are fewer than `2 ^ 38`,
so no name is too long for a `String` (`SitesShort.noLong`).

`SitesLaw`: a condition on the program's sites that gives this. Which one belongs to the layout of the caller's program: `bareSites` (no functions and no lines) for the program that the
C entry makes, `shortSites` for a program with function ranges and source lines.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegWalk (NoLong Covered sitesFoot)

/-- **The functions and the lines of the program at `p` have few bytes.** -/
@[expose] public def SitesShort (d : DataMem) (p : BitVec 64) : Prop := Covered (sitesFoot d p) (2 ^ 38)

public section

variable {d d' : DataMem} {p : BitVec 64}

/-- **In a memory that agrees on the program's sites.** -/
theorem SitesShort.of_foot (h : SitesShort d p) (hag : ∀ q, sitesFoot d p q → d'.get? q = d.get? q) : SitesShort d' p :=
  h.mono (fun _ ↦ SegWalk.sitesFoot_of_agree hag) (Nat.le_refl _)

/-- **No long name is in them.** -/
theorem SitesShort.noLong (h : SitesShort d p) : NoLong (sitesFoot d p) := Covered.noLong h (by decide)

/-- **A program without functions and lines**: the sites are 40 bytes. -/
theorem BareAt.short (h : BareAt d p) : SitesShort d p :=
  (Covered.range (p + 32#64) 40).mono (fun q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := h.foot hq
    show (p + 32#64 + BitVec.ofNat 64 j - (p + 32#64)).toNat < 40
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hj) (by decide)

end

@[expose] public section

/-- **A condition on the program's sites** that says that they have few bytes, in each memory that agrees on them. -/
class SitesLaw where
  /-- The condition, for the program at an address. -/
  At : DataMem → BitVec 64 → Prop
  of_foot : ∀ {d d' : DataMem} {p : BitVec 64}, At d p → (∀ q, sitesFoot d p q → d'.get? q = d.get? q) → At d' p
  short : ∀ {d : DataMem} {p : BitVec 64}, At d p → SitesShort d p

/-- The program has no functions and no lines. -/
@[reducible] def bareSites : SitesLaw := ⟨BareAt, BareAt.of_foot, BareAt.short⟩

/-- The program's functions and lines have few bytes. -/
@[reducible] def shortSites : SitesLaw := ⟨SitesShort, SitesShort.of_foot, id⟩

end

end ProverX64V3Clmul.Execute.WalkMem

#guard_axioms ProverX64V3Clmul.Execute.WalkMem.SitesShort.of_foot
#guard_axioms ProverX64V3Clmul.Execute.WalkMem.SitesShort.noLong
#guard_axioms ProverX64V3Clmul.Execute.WalkMem.BareAt.short
