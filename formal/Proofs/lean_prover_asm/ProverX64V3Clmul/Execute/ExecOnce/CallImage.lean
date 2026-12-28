module

public import ProverX64V3Clmul.Execute.ExecOnce.Call1229
public import ProverX64V3Clmul.Execute.ExecOnce.ImageTail
public import ProverX64V3Clmul.Execute.ExecOnce.CallRo
import ProverX64V3Clmul.Execute.ExecOnce.LoopMove
import ProverAsm.Heavy

/-!
# The read-only data's bytes at 1229, from `execute_once`'s entry (x86-64)

The regions of `EntryRo` are areas of the entry, which nothing up to the call writes (`area_sameD` to 1216, `SegIn` from
there), so `SegRunImage` goes from the entry's memory to the call's.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)

public section

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState} {d : MachineData} {σ' : RtState} {bl : List Region}

/-- **An area's bytes at the call are the entry's**, if the walk's writes `D` spare the areas. -/
theorem area_same_call (he : Entry c) (hD : ∀ a n, c.fr.Area a n → ∀ i < n, ¬ D (a + BitVec.ofNat 64 i))
    (hA : AtD k c D c1216 P g st) (hrt : c.fr.RtNow σ' bl st.data) (hd : SegIn c st.data d) {a : BitVec 64} {n : Nat}
    (ha : c.fr.Area a n) {i : Nat} (hi : i < n) :
    d.dmem.get? (a + BitVec.ofNat 64 i) = c.m0.dmem.get? (a + BitVec.ofNat 64 i) :=
  ((hd.rt σ' bl hrt).2 _ (.inr ⟨a, n, ha, ProverAsm.Runtime.inRange_add hi⟩)).trans
    (area_sameD he (more := [(52, 32), (156, 16)]) rfl rfl hA ha hi (hD a n ha i hi))

theorem image_call (he : Entry c) (hD : ∀ a n, c.fr.Area a n → ∀ i < n, ¬ D (a + BitVec.ofNat 64 i))
    (hA : AtD k c D c1216 P g st) (hrt : c.fr.RtNow σ' bl st.data) (hd : SegIn c st.data d) (hO : EntryRo c)
    (hI : SegRunImage c.m0.dmem) : SegRunImage d.dmem :=
  hI.of_agree fun p ⟨r, hr, hp⟩ ↦ by
    obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hp
    exact area_same_call he hD hA hrt hd (hO.area r hr) hi

#guard_axioms image_call

end

end ProverX64V3Clmul.Execute.ExecOnce
