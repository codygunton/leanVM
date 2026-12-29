module

public import ProverX64V3Clmul.Execute.ExecOnce.ImageOff
public import ProverX64V3Clmul.Execute.ExtraPlaced
public import ProverAsm.Contract.Prove.ReadyState
import ProverAsm.Heavy

/-!
# `ExecLoaded` from the image at `prove`'s entry (x86-64)

The entry's image relation is `LoadedImage` at the first call of the process and `CallImage` at a later one, where the pool of an earlier call keeps the memory `M`.

- `ExecLoaded.of_callImage`: `ExecLoaded` from the relation for `execImage`, for any memory `Z` that has no byte of the read-only image;
- `EntryMine`: what the run from the entry may write beside the runtime's memory and the heap: the call's objects and stack, the statics, the dispatcher's thread-locals, and `M`;
- **`ExecLoaded.of_first`**, **`ExecLoaded.of_later`**: both entries, for this memory. `ExecLoaded.at_cpu` goes on to `cpu::prove`'s entry.

`ExecLink` has the three facts on linked addresses that the image relation does not have.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Contract.Prove.EntryImage

@[expose] public section

/-- **What the image relation does not say of the linked addresses**: the path string of `hashmap_random_keys` and `TABLE` are not at `0`, and `TABLE` is aligned. -/
structure ExecLink [Kraken.Labels] : Prop where
  path : addrOf hrkPathError ≠ 0
  tableAt : (addrOf Hints.tableLabel).toNat % 8 = 0
  tablePos : 0 < (addrOf Hints.tableLabel).toNat

/-- **The memory of the program that the run from the entry `m` may write**: the call's objects and stack (`CallByte`), the image's statics and thread-locals, and the
memory `M` that the pool of an earlier call keeps. -/
def EntryMine [Kraken.Labels] (tb : BitVec 64) (n unit : Nat) (R : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat) (m : MachineData) (M : BitVec 64 → Prop)
    (q : BitVec 64) : Prop :=
  CallByte n unit R buf cap m q ∨ InRegions execImage.writable q ∨ InRegions (execImage.cells tb) q ∨ M q

end

public section

/-- The five bodies that `ExecLoaded` names. -/
theorem WorkerPlaced.of_extra [Host] (h : ExtraPlaced) : WorkerPlaced := by
  constructor <;> exact h _ (by simp only [extraCode, List.mem_cons, true_or, or_true])

variable [Host] {Z M R : BitVec 64 → Prop} {σ : RtState} {tb buf : BitVec 64} {off n unit cap : Nat} {m : MachineData}

/-- **`ExecLoaded` from the image at a call.** `hZ`: `Z` has no byte that the image fixes. -/
theorem ExecLoaded.of_callImage (h : CallImage execImage σ tb off n unit R buf cap m) (hZ : ∀ q, InRegions execImage.fixed q → ¬ Z q) (hh : HoleUnmapped m.dmem)
    (hl : ExecLink) (hx : ExtraPlaced) : ExecLoaded Z σ m tb off where
  link := h.imageLink hl.path
  file := h.file
  mapped r hr := (h.held.held r (List.mem_append_left _ hr)).1
  loader := h.loader
  off q hq hs := by
    obtain ⟨h1, h2, -⟩ := h.roApart q hq
    obtain ⟨r, hr, hin⟩ := id hq
    rcases hs with hs | hs | ⟨b, hb, hs⟩ | hs
    · exact h1 hs
    · have := BarFix.mapped (h.held.held r (List.mem_append_left _ hr)).1 hin
      rw [Option.isNone_iff_eq_none.1 hs] at this
      cases this
    · exact h2 b hb hs
    · exact hZ q hq hs
  hole := hh
  tableAt := hl.tableAt
  tablePos := hl.tablePos
  code := .of_extra hx

/-- **The image fixes no byte of `EntryMine`**, if it fixes none of `M`. -/
theorem entryMine_off (h : CallImage execImage σ tb off n unit R buf cap m) (hM : ∀ q, M q → ¬ InRegions execImage.fixed q) {q : BitVec 64}
    (hq : InRegions execImage.fixed q) : ¬ EntryMine tb n unit R buf cap m M q := by
  obtain ⟨r, hr, hin⟩ := id hq
  rintro (hs | ⟨w, hw, hs⟩ | ⟨w, hw, hs⟩ | hs)
  · exact ((h.held.held r (List.mem_append_left _ hr)).2 q hin).2.2 hs
  · exact h.link.off r hr w hw q hin hs
  · exact h.held.cellsOff r (List.mem_append_left _ hr) w hw q hin hs
  · exact hM q hs hq

/-- **At the first call of the process**: there is no pool. -/
theorem ExecLoaded.of_first (h : LoadedImage execImage σ tb off n unit R buf cap m) (hh : HoleUnmapped m.dmem) (hl : ExecLink) (hx : ExtraPlaced) :
    ExecLoaded (EntryMine tb n unit R buf cap m fun _ ↦ False) σ m tb off :=
  .of_callImage h.callImage (fun _ ↦ entryMine_off h.callImage fun _ h ↦ h.elim) hh hl hx

/-- **At a later call**, with the memory `M` that the pool keeps (`MemSafe`). -/
theorem ExecLoaded.of_later (h : CallImage execImage σ tb off n unit R buf cap m) (hM : MemSafe execImage σ M) (hh : HoleUnmapped m.dmem) (hl : ExecLink)
    (hx : ExtraPlaced) : ExecLoaded (EntryMine tb n unit R buf cap m M) σ m tb off :=
  .of_callImage h (fun _ ↦ entryMine_off h fun q hq ⟨r, hr, hin⟩ ↦ (hM q hq).2.2 ⟨r, List.mem_append_left _ hr, hin⟩) hh hl hx

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.ExecLoaded.of_callImage
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.ExecLoaded.of_first
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.ExecLoaded.of_later
