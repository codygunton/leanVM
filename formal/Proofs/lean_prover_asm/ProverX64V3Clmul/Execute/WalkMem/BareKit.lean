module

public import ProverX64V3Clmul.Execute.WalkMem.SitesShort
public import ProverX64V3Clmul.Execute.WalkMem.Contract
import ProverAsm.Heavy

/-!
# A program whose functions and lines have few bytes (x86-64)

`ExecError::new` prints the name of the function that has the faulting `pc`. `Bare d ma`: the program of the `Mem` at `ma` has few bytes of functions and lines (`SitesShort`), so an error's
text has no long name. `ShortKit K`: each plan that the kit `K` reads is of such a program. `BareKit K`: of one that
meets the condition that belongs to its layout (`SitesLaw`), which gives `ShortKit K`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- **The program of the `Mem` at `ma`**, whose pointer is at `728`, has few bytes of functions and lines. -/
def Bare (d : DataMem) (ma : BitVec 64) : Prop := ∀ p : BitVec 64, WordAt d (ma + 728#64) 8 p.toNat → SitesShort d p

/-- **Each plan that the kit reads** is of a program that meets the condition on its sites (`SitesLaw`). -/
def BareKit [WalkMem.SitesLaw] (K : MemWalkKit) : Prop := ∀ d pl plan prog ph, K.Shared d pl plan prog ph → SitesLaw.At d ph.program

/-- **Each plan that the kit reads** is of a program whose functions and lines have few bytes. -/
def ShortKit (K : MemWalkKit) : Prop := ∀ d pl plan prog ph, K.Shared d pl plan prog ph → SitesShort d ph.program

/-- **The kit `K` for the plans of such programs.** Only what it says of a plan differs. -/
def MemWalkKit.bared [WalkMem.SitesLaw] (K : MemWalkKit) : MemWalkKit :=
  { K with
    Shared := fun d pl plan prog ph ↦ K.Shared d pl plan prog ph ∧ SitesLaw.At d ph.program
    shared_frame := fun d d' pl plan prog ph h hag ↦
      ⟨K.shared_frame d d' pl plan prog ph h.1 hag, SitesLaw.of_foot h.2 fun q hq ↦ hag q (K.shared_sitesReads d pl plan prog ph h.1 q hq)⟩
    shared_plan := fun d pl plan prog ph h ↦ K.shared_plan d pl plan prog ph h.1
    shared_sites := fun d pl plan prog ph h ↦ K.shared_sites d pl plan prog ph h.1
    shared_sitesReads := fun d pl plan prog ph h ↦ K.shared_sitesReads d pl plan prog ph h.1
    shared_hints := fun d pl plan prog ph h ↦ K.shared_hints d pl plan prog ph h.1
    shared_sids := fun d pl plan prog ph h ↦ K.shared_sids d pl plan prog ph h.1
    shared_refs := fun d pl plan prog ph h ↦ K.shared_refs d pl plan prog ph h.1
    shared_ops := fun d pl plan prog ph h ↦ K.shared_ops d pl plan prog ph h.1
    shared_at := fun d pl plan prog ph h ↦ K.shared_at d pl plan prog ph h.1
    shared_lists := fun d pl plan prog ph h ↦ K.shared_lists d pl plan prog ph h.1
    shared_prog := fun d pl plan prog ph h ↦ K.shared_prog d pl plan prog ph h.1
    shared_size := fun d pl plan prog ph h ↦ K.shared_size d pl plan prog ph h.1
    shared_hdr := fun d pl plan prog ph h ↦ K.shared_hdr d pl plan prog ph h.1 }

theorem BareKit.short [WalkMem.SitesLaw] {K : MemWalkKit} (h : BareKit K) : ShortKit K := fun d pl plan prog ph hs ↦ SitesLaw.short (h d pl plan prog ph hs)

theorem MemWalkKit.bared_bare [WalkMem.SitesLaw] (K : MemWalkKit) : BareKit K.bared := fun _ _ _ _ _ h ↦ h.2

end

end ProverX64V3Clmul.Execute.WalkMem
