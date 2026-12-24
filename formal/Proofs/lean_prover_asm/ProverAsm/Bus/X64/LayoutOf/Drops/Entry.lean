module

public import ProverAsm.Bus.X64.LayoutOf.Drops.Edge

/-!
# A drop's entry

The entry cut of a drop with a frame of `F` bytes (`Cut2.entryGot F [] ["free"]`: the frame, `free`'s
GOT slot) from `DropIn` (`entry_at`), every block live.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Drops

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S F : Nat} {σ0 : RtState} {rs xs : List (BitVec 64 × Nat)}
  {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev g0 (F : Nat) (m0 : MachineData) : Nat → BitVec 64 := entryG m0 F (gotLabs ["free"])

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} :
    ((Cut2.entryGot F [] ["free"]).envAt k (g0 F m0) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 F, F + 8), (gotAddr "free", 8)] := by
  show [(g0 F m0 17, F + 8), (g0 F m0 18, 8)] = _
  have h17 : g0 F m0 17 = rspOf m0 - BitVec.ofNat 64 F := by rw [g0, entryG_low (by decide)]; rfl
  have h18 : g0 F m0 18 = gotAddr "free" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]; rfl
  rw [h17, h18]

/-- **The entry's environment is well formed.** -/
theorem entry_wf (h : DropIn rt S σ0 rs xs m0) (hS : F ≤ S) :
    ((Cut2.entryGot F [] ["free"]).envAt k (g0 F m0) m0).WFRo := by
  have hC := ctx h hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hrt := in_rt h
  have hm : ("free" : Label) ∈ runtimeSyms := by simp [runtimeSyms]
  have hgs := hrt.2.2.2.2.1.1 _ hm
  have hlo := rsp_sub (x := rspOf m0) (n := F) (by omega)
  have hfr : NoWrap (rspOf m0 - BitVec.ofNat 64 F) (F + 8) := by unfold NoWrap; rw [hlo]; omega
  have hmapF : Mapped m0.dmem (rspOf m0 - BitVec.ofNat 64 F) (F + 8) := fun i hi =>
    (frame_ok hC (frame_in hC hi).1 (frame_in hC hi).2).1
  have hFG : Apart (rspOf m0 - BitVec.ofNat 64 F) (F + 8) (gotAddr "free") 8 :=
    apart_of_pt (by omega) (by decide) fun i hi j hj he => frame_not_got hC hi hm hj he
  unfold Apart at hFG
  refine ⟨fun r b sz hb => ?_, fun r b sz hb => ?_, fun r r' b b' sz sz' hro hne hb hb' => ?_⟩
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact hfr
    | 1, hb => cases hb; exact hgs.2.1
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact hmapF
    | 1, hb => cases hb; exact hgs.1.1
  · have hro' : r ∉ [1] := hro
    rw [entry_regions] at hb hb'
    match r, r', hb, hb' with
    | 0, 1, hb, hb' => cases hb; cases hb'; exact hFG
    | 0, 0, _, _ => exact absurd rfl hne
    | 1, _, _, _ => simp at hro'

/-- **At the entry**, every block live. -/
theorem entry_at (h : DropIn rt S σ0 rs xs m0) (hS : F ≤ S) :
    At2 k m0 F (Out F xs σ0 S m0) (Hp σ0 m0) (Cut2.entryGot F [] ["free"])
      (fun _ d => Mem rt σ0 m0 xs xs d) (g0 F m0) ⟨m0, Host.addrOf k⟩ := by
  have hC := ctx h hS
  have hrt := in_rt h
  refine At2.entry2 (entry_wf h hS) (entryGot_words fun l hl i hi =>
    GotSlots.byte hrt.2.2.2.2.1 (by simp at hl; simp [hl, runtimeSyms]) hi)
    (fun r b sz hr i hi => ?_) (mem_entry h)
  have hr' : ((Cut2.entryGot F [] ["free"]).envAt k (g0 F m0) m0).regions[r]? = some (b, sz) := hr
  rw [entry_regions] at hr'
  match r, hr' with
  | 0, hr => cases hr; exact (frame_ok hC (frame_in hC hi).1 (frame_in hC hi).2).2.2
  | 1, hr => cases hr; exact (got_mine h hi).not_out hC

end

end

end ProverAsm.Bus.X64.LayoutOf.Drops
