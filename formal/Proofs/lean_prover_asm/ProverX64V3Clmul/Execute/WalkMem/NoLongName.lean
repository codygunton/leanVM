module

public import ProverX64V3Clmul.Execute.WalkMem.BareFoot
public import ProverX64V3Clmul.Execute.SegWalk.Callees
import ProverAsm.Heavy

/-!
# A program without a long name (x86-64)

`ExecError::new` puts the name of a function of the program and a source line into the error's text. Only a long name makes the text too long.

- **`NoLongName d p`**: the program at `p` has no long name: no `2 ^ 59` consecutive bytes are all bytes that its sites occupy. A program without functions and lines is a case (`BareAt.noLongName`);
- `Framed B`: a fact `B` of the program at an address reads only the sites; `ProgramIs B d ma`: it holds for the program of the `Mem` at `ma`. `Bare` is `ProgramIs SitesShort`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegWalk (NoLong sitesFoot)

@[expose] public section

/-- **The program at `p` has no long name.** -/
def NoLongName (d : DataMem) (p : BitVec 64) : Prop := NoLong (sitesFoot d p)

/-- **A fact of the program at an address that reads only its sites.** -/
abbrev Framed (B : DataMem → BitVec 64 → Prop) : Prop := ∀ {d d' : DataMem} {p : BitVec 64}, B d p → (∀ q, sitesFoot d p q → d'.get? q = d.get? q) → B d' p

/-- **The fact `B` of the program of the `Mem` at `ma`**, whose pointer is at `728`. -/
def ProgramIs (B : DataMem → BitVec 64 → Prop) (d : DataMem) (ma : BitVec 64) : Prop := ∀ p : BitVec 64, WordAt d (ma + 728#64) 8 p.toNat → B d p

end

public section

/-- **A program without functions and lines has no long name.** -/
theorem BareAt.noLongName {d : DataMem} {p : BitVec 64} (h : BareAt d p) : NoLongName d p := bare_noLong h

theorem framed_bare : Framed BareAt := BareAt.of_foot

theorem framed_noLong : Framed NoLongName := fun h hag ↦ h.mono fun _ hq ↦ SegWalk.sitesFoot_of_agree hag hq

end

end ProverX64V3Clmul.Execute.WalkMem

#guard_axioms ProverX64V3Clmul.Execute.WalkMem.BareAt.noLongName
#guard_axioms ProverX64V3Clmul.Execute.WalkMem.framed_noLong
