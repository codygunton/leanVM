module

public import ProverX64V3Clmul.Execute.GrowHoleAbort
public import ProverX64V3Clmul.Execute.GrowOneCore
public import ProverX64V3Clmul.Execute.Holed
import ProverAsm.Heavy

/-!
# `Mem::grow` leaves the hole alone (x86-64)

- `GrowPre.holed`, `GrowPost.unholed`: `Mem::grow`'s precondition at the runtime `rt.holed H` that also owns the unmapped
  bytes `H`, and its postcondition back at `rt`, `H` unmapped still;
- `growHole_of_holed`: `GrowHoleAbortSpec` from `GrowSpec` at every such runtime;
- `growHole_spec_alloc`: `GrowHoleAbortSpec` from the allocator's contracts.
-/

namespace ProverX64V3Clmul.Execute.Grow

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.MemGrow

public section

section
variable [Kraken.Labels] {rt : Runtime} {H : BitVec 64 → Prop} {S len : Nat} {σ : RtState} {h : VecHdr}
  {m m' : MachineData}

/-- **`Mem::grow`'s precondition at the runtime that also owns `H`**, unmapped at the entry. -/
theorem GrowPre.holed (P : GrowPre rt S σ h len m) (hH : ∀ p, H p → m.dmem.get? p = none) :
    GrowPre (rt.holed H) S (σ.holed H) h len m where
  rt := P.rt.holed hH
  df := P.df
  mem := P.mem
  memNoWrap := P.memNoWrap
  memStack := P.memStack
  memOwn := fun p hp ↦ RtState.holed_not_own hH (P.memOwn p hp) (by
    obtain ⟨r, hr, hin⟩ := hp
    obtain rfl := List.mem_singleton.mp hr
    exact P.mem.isSome_of_inRange hin)
  memGot := P.memGot
  memLive := P.memLive
  hdr := P.hdr
  lenW := P.lenW
  le := P.le
  cap := P.cap
  live := P.live
  blockStack := P.blockStack
  idx := P.idx

/-- **`Mem::grow`'s return at the runtime that also owns `H`**: one at `rt`, `H` unmapped still. -/
theorem GrowPost.unholed (hH : ∀ p, H p → m.dmem.get? p = none)
    (hq : GrowPost (rt.holed H) S (σ.holed H) h len m m') :
    GrowPost rt S σ h len m m' ∧ ∀ p, H p → m'.dmem.get? p = none := by
  obtain ⟨σ', h', ps, hrt, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hq
  obtain ⟨hH', σ1, rfl, hrt1⟩ := hrt.unholed hH
  exact ⟨⟨σ1, h', ps, hrt1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    fun b hb hn i hi ↦ RtState.unholed_src hH (h11 b hb hn i hi), fun p hp ho ↦ h12 p hp (Or.inl ho), h13, h14, h15,
    h16, fun q hq ↦ RtState.unholed_src hH (h17 q hq), h18⟩, hH'⟩

end

section
variable [Host] {rt : Runtime} {S : Nat}

/-- **`Mem::grow` leaves the hole alone**, if it meets its contract at each runtime that also owns bytes of the hole. -/
theorem growHole_of_holed (hg : ∀ H, (∀ p, H p → InHole p) → GrowSpec (rt.holed H) S) : GrowHoleAbortSpec rt S := by
  intro σ h len m hpre
  have hH : ∀ p, (InHole p ∧ m.dmem.get? p = none) → m.dmem.get? p = none := fun _ hp ↦ hp.2
  refine (hg _ (fun _ hp ↦ hp.1) (σ.holed _) h len m (hpre.holed hH)).mono fun st hs ↦
    hs.imp_left fun ⟨h1, h2, h3⟩ ↦ ?_
  obtain ⟨hq, hH'⟩ := h3.unholed hH
  exact ⟨h1, h2, hq, fun p hp hn ↦ Option.isNone_iff_eq_none.mpr (hH' p ⟨hp, Option.isNone_iff_eq_none.mp hn⟩)⟩

/-- **`Mem::grow` meets its contract and leaves the hole alone**, from the allocator's contracts. -/
theorem growHole_spec_alloc {k kg kf Sr : Nat} (hp : Placed ProverX64V3Clmul.Execute.MemGrow.code k)
    (hpg : Placed ProverX64V3Clmul.Execute.ExecuteCellGrowOne.code kg)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf) (hcalloc : CallocSpec rt S)
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 128 ≤ S) : GrowHoleAbortSpec rt S :=
  growHole_of_holed fun _ hI ↦
    GrowOne.grow_spec_alloc hp hpg hpf (hcalloc.holed hI) (hmal.holed hI) (hre.holed hI) hS

end

end

#guard_axioms growHole_of_holed
#guard_axioms growHole_spec_alloc

end ProverX64V3Clmul.Execute.Grow
