module

public import ProverX64V3Clmul.Execute.ExecOnce.WholeImageOf
public import ProverAsm.Contract.Prove.ReturnsWarm
import ProverAsm.Runtime.BarFix
import ProverAsm.Heavy

/-!
# The executor's image at a later call, and the memory that an earlier call keeps (x86-64)

`ExecLoaded.later_of_prove` asks that the memory `M`, which the pool of an earlier call keeps, has no byte of the objects of `execOnly`. Here the objects are only those that
`proveImage` does not list (`execRest`), and the premise on `M` goes from call to call.

- `execImage_sameRest`: `execImage` has more read-only objects than `proveImage`, and nothing else;
- **`ExecLoaded.later_of_rest`**: `ExecLoaded` at a later call, with the premises about `execRest`;
- `ObjectsAt.first_off`: at the first call the memory of the ready state is the dispatcher's thread-locals, off the objects;
- `ObjectsAt.kept_off`: a call that returns with `LeftCore` keeps `M` off the objects.

**Open**: at each call `ObjectsAt proveImage execRest`, a fact of the linked program and of its loader; and `LeftCore` at each return, which the run has to establish.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Contract.Prove.EntryImage

@[expose] public section

/-- **What the executor reads and `proveImage` does not list.** -/
def execRest : Image := execImage.beyond proveImage

end

public section

/-- **`execImage` has more read-only objects than `proveImage`, and nothing else.** -/
theorem execImage_sameRest : execImage.SameRest proveImage where
  jumps := by decide +kernel
  got := by decide +kernel
  weak := by decide +kernel
  tls := by decide +kernel
  statics := by decide +kernel
  onces := by decide +kernel
  locals := by decide +kernel
  groups := by decide +kernel

section
variable [Kraken.Labels] {I I' J : Image} {M M' R : BitVec 64 → Prop} {rt : Runtime} {σ σ' : RtState} {tb cell buf : BitVec 64} {off n unit cap : Nat} {m mr : MachineData}

/-- **At the first call**, the memory of the ready state (`LoadedImage.ready`) has no byte of the objects of `J`. -/
theorem ObjectsAt.first_off (hx : ObjectsAt I J σ tb n unit R buf cap m) (hI : HasStatics I) (ho : ScratchDtpoff off) :
    ∀ q, OwnThread tb (tb + addrOf workerIdDtpoffLabel) off q → ¬ InRegions J.readOnly q := fun q hq ⟨r, hr, hin⟩ ↦ by
  obtain ⟨c, hc, hin'⟩ := ownThread_cell hI ho hq
  exact hx.off r hr c (List.mem_append_right _ hc) q hin hin'

/-- **A call that returns keeps the ready state's memory off the objects of `J`**: what it adds was the runtime's or no data memory. -/
theorem ObjectsAt.kept_off (hx : ObjectsAt I J σ tb n unit R buf cap m) (hl : LeftCore I' rt σ σ' tb cell off M M' m mr)
    (hMx : ∀ q, M q → ¬ InRegions J.readOnly q) : ∀ q, M' q → ¬ InRegions J.readOnly q := fun q hq ⟨r, hr, hin⟩ ↦ by
  obtain ⟨hm, ho⟩ := hx.held r hr
  rcases hl.mem q hq with h | h | h
  · exact (ho q hin).1 h
  · exact hMx q h ⟨r, hr, hin⟩
  · have hs := BarFix.mapped hm hin
    rw [Option.isNone_iff_eq_none.1 h] at hs
    cases hs

end

/-- **At a later call**, with the memory `M` that the pool of an earlier call keeps. `hMx`: `M` has no byte of the objects of `execRest`. -/
theorem ExecLoaded.later_of_rest [Host] {M R : BitVec 64 → Prop} {σ : RtState} {tb buf : BitVec 64} {off n unit cap : Nat} {m : MachineData}
    (h : CallImage proveImage σ tb off n unit R buf cap m) (hx : ObjectsAt proveImage execRest σ tb n unit R buf cap m) (hM : MemSafe proveImage σ M)
    (hMx : ∀ q, M q → ¬ InRegions execRest.readOnly q) (hh : HoleUnmapped m.dmem) (hl : ExecLink) (hp : ExtraPlaced) :
    ExecLoaded (EntryMine tb n unit R buf cap m M) σ m tb off :=
  .of_later (h.widen execImage_sameRest hx) (hM.widen execImage_sameRest hMx) hh hl hp

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.execImage_sameRest
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.ObjectsAt.first_off
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.ObjectsAt.kept_off
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.ExecLoaded.later_of_rest
