module

public import ProverX64V3Clmul.Execute.WalkMem.BareAt
public import ProverX64V3Clmul.Execute.WalkMem.Contract
import ProverAsm.Heavy

/-!
# A program without functions and lines (x86-64)

`ExecError::new` prints the name of the function that has the faulting `pc`. `Bare d ma`: the program of the `Mem` at `ma` has no function ranges and no source lines, so an error's
text has no name of the input. `BareKit K`: each plan that the kit `K` reads is of such a program.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- **The program of the `Mem` at `ma`**, whose pointer is at `728`, has none. -/
def Bare (d : DataMem) (ma : BitVec 64) : Prop := ∀ p : BitVec 64, WordAt d (ma + 728#64) 8 p.toNat → BareAt d p

/-- **Each plan that the kit reads** is of a program that has none. -/
def BareKit (K : MemWalkKit) : Prop := ∀ d pl plan prog ph, K.Shared d pl plan prog ph → BareAt d ph.program

/-- **The kit `K` for the plans of such programs.** Only what it says of a plan differs. -/
def MemWalkKit.bared (K : MemWalkKit) : MemWalkKit :=
  { K with
    Shared := fun d pl plan prog ph ↦ K.Shared d pl plan prog ph ∧ BareAt d ph.program
    shared_frame := fun d d' pl plan prog ph h hag ↦
      ⟨K.shared_frame d d' pl plan prog ph h.1 hag, h.2.of_foot fun q hq ↦ hag q (K.shared_sitesReads d pl plan prog ph h.1 q hq)⟩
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

theorem MemWalkKit.bared_bare (K : MemWalkKit) : BareKit K.bared := fun _ _ _ _ _ h ↦ h.2

end

end ProverX64V3Clmul.Execute.WalkMem
