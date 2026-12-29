import ProverX64V3Clmul.Execute.Wave0.Execution
import ProverX64V3Clmul.Execute.ExecOnce.ImageFrom
import ProverAsm.Heavy

/-!
# `ImageBounds` from the loaded image (x86-64), held

`ImageBounds` is the PROPOSED premise of P.06 (`drafts/narrow/proposed`). `ExecLoaded.imageBounds`: `ExecLoaded` gives its two link
facts, for every loaded image. `extra` speaks only of the list `fns`, so no fact of an image can give it: it stays the one premise, and
`extraCode_sub` is its proof for the checker's inventory.
-/

namespace Wave0.Links

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute (extraCode)
open ProverX64V3Clmul.Execute.ExecOnce
open Wave0.Execution (ImageBounds)

variable [Host] {Z : BitVec 64 → Prop} {σ0 : RtState} {m0 : MachineData} {tb : BitVec 64} {off : Nat}

/-- The constant pools of `segments::run` are at multiples of 16. -/
theorem roAlign (h : ExecLoaded Z σ0 m0 tb off) : ∀ q ∈ runRoData, (addrOf q.1).toNat % 16 = 0 := fun q hq ↦
  h.align ((show ∀ q ∈ runRoData, aligned q.1 16 = true by decide +kernel) q hq)

/-- `TOPOLOGY`'s 24 bytes do not wrap around. -/
theorem topology_noWrap (h : ExecLoaded Z σ0 m0 tb off) : NoWrap (addrOf topologyLabel) 24 :=
  h.link.noWrap (Obj.region (tb := tb) (show Obj.In execImage (.static (topologyLabel, 24)) from
    show (topologyLabel, 24) ∈ execImage.statics by decide +kernel))

theorem topoWrap (h : ExecLoaded Z σ0 m0 tb off) : NoWrap (addrOf topologyLabel) 20 :=
  Nat.le_trans (Nat.add_le_add_left (by decide) _) (topology_noWrap h)

/-- **P.06's `ImageBounds` from `ExecLoaded`**, for each list of functions that has the bodies of `extraCode`. -/
theorem imageBounds {fns : List (Kraken.Label × List Directive)} (h : ExecLoaded Z σ0 m0 tb off)
    (hx : extraCode ⊆ fns.map Prod.snd) : ImageBounds fns := ⟨roAlign h, topoWrap h, hx⟩

end Wave0.Links

#guard_axioms Wave0.Links.roAlign
#guard_axioms Wave0.Links.topoWrap
#guard_axioms Wave0.Links.imageBounds
