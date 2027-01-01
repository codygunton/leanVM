module

public import ProverAsm.Runtime.LibcWitness.DrainStep

/-!
# An experiment: the ends of a dispatch site, by one check

`waitChecks`: the checker of a site's wait and the one fact that `site_ends` needs beside it. `ends_of`: the two checks of a site give `SiteEnds`, so its claims can run on the host whose run ends there.
-/

namespace ProverX64V3Clmul.Runtime.Witness.SiteEnds

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.DrainStep

public section

/-- **The wait of a site**: the call returns to the directive `c`, the wait's end is `o` directives after it, `pR` holds the pool, `offs` are the site's slots, and `kn` the registers of known value. -/
@[expose] def waitChecks (G : List Directive) (c o : Nat) (pR : Reg64) (offs : List Nat) (kn : List (Reg64 × Nat)) : Bool :=
  Quiet.check pR offs ((G.drop c).take (o + 1)) o (Quiet.start kn) && Quiet.isInstr ((G.drop c).take (o + 1))[o - 1]?

/-- **A site's ends from its two checks.** -/
theorem ends_of [Host] (hs : LabelsAlone stopEntries) {G : List Directive} {k c o : Nat} (hG : Placed G k) (h : endChecks stopEntries G c (o + 1) o = true) {pR : Reg64} {offs : List Nat}
    {kn : List (Reg64 × Nat)} (hw : waitChecks G c o pR offs kn = true) {p : BitVec 64} {m : MachineData} (hp : reg m .rdi = p) :
    SiteEnds stopEntries (Host.addrOf (k + (c + o))) (Quiet.Inv ⟨p, m, pR, offs⟩ (k + c) (Quiet.table pR offs ((G.drop c).take (o + 1)) o (Quiet.start kn))) AtStop m :=
  site_ends (C := ⟨p, m, pR, offs⟩) hs hG h hp (Bool.and_eq_true_iff.1 hw).1 (Bool.and_eq_true_iff.1 hw).2 fun _ h ↦ h

#guard_axioms ends_of

end

end ProverX64V3Clmul.Runtime.Witness.SiteEnds
