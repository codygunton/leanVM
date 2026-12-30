module

public import ProverX64V3Clmul.Execute.ExecOnce.CallReal
public import ProverX64V3Clmul.Execute.ExecOnce.CallPlaced
import ProverX64V3Clmul.Execute.ExecOnce.LoopMove
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Heavy

/-!
# The read-only data at 1229, from `execute_once`'s entry (x86-64)

`EntryRo`: what the entry gives of `segments::run`'s read-only regions: areas off the function's stack that the runtime
does not own, in no live block, off the caller's `Vec<Lanes>`. `roHere_call` carries it to the call (`RoHere`), at the
real runtime. `TABLE`'s memory is the shared runtime's, so an area holds none of it.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.WalkMem (WalkW)
open ProverX64V3Clmul.Hints (GPowHdr TableMem)

@[expose] public section

/-- **`segments::run`'s read-only regions at `execute_once`'s entry.** -/
structure EntryRo [Host] (c : Call) : Prop where
  area : ∀ r ∈ segRunImageRegions, c.fr.Area r.1 r.2
  live : ∀ p, InRegions segRunImageRegions p → ∀ b ∈ c.σ.live, ¬ InRange b.1 b.2 p
  vec : ∀ p, InRegions segRunImageRegions p → ¬ InRange c.vec 24 p
  got : ∀ r ∈ segRunRoRegions ++ SegWalk.segPoolRegions, GotApart r.1 r.2

end

public section

variable [Host] {c : Call} {d0 d : MachineData} {σ' r : RtState} {B F L : List Region}

/-- **The read-only regions at the call**, for a `TABLE` whose memory the walk's runtime owns. -/
theorem roHere_call (hR : RealRt σ' r) (he : Entry c) (hO : EntryRo c) (hrt : c.fr.RtNow σ' B d)
    (hd : SegIn c d0 d) (hb : CallBlks c B F L) {tb : Option GPowHdr} (hT : ∀ q, ¬ σ'.own q → ¬ TableMem tb q)
    {n : Nat} (hn : n = c.S) : RoHere r n (F ++ L) tb d := by
  subst hn
  have key : ∀ p, InRegions segRunImageRegions p → (d.dmem.get? p).isSome ∧ ¬ σ'.own p ∧ ¬ r.own p ∧
      ∀ b ∈ r.live, ¬ InRange b.1 b.2 p := by
    rintro p ⟨g, hg, hp⟩
    obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hp
    obtain ⟨h1, h2, -, h4⟩ := area_real hR he hrt hd (hO.area g hg) hi
    exact ⟨h1, Fr.not_own_clean hrt.own (he.ok.clean_of_area (hO.area g hg)) hi, h2, fun b hbl hin ↦
      hO.live _ ⟨g, hg, hp⟩ b (h4 b hbl hin) hin⟩
  exact {
    mapped := fun g hg ↦ (hO.area g hg).mapped hd.keeps
    noWrap := fun g hg ↦ (hO.area g hg).2.1
    stack := fun g hg ↦ stack_area he hd (hO.area g hg)
    own := fun p hp ↦ (key p hp).2.2.1
    written := fun p hp hw ↦ by
      rcases walkW_cases hd hw with h | h | ⟨b, hbm, hin⟩
      · obtain ⟨g, hg, hq⟩ := hp
        exact frame_area he (hO.area g hg) hq h
      · exact hO.vec p hp h
      · exact (key p hp).2.2.2 b (live_real hR hrt hb b hbm).1 hin
    table := fun p hp ↦ hT p (key p hp).2.1
    live := fun p hp ↦ (key p hp).2.2.2
    got := hO.got }

#guard_axioms roHere_call

end

end ProverX64V3Clmul.Execute.ExecOnce
