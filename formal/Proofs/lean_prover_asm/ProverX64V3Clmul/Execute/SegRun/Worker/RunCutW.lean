module

public import ProverX64V3Clmul.Execute.SegRun.Worker.RunCut
public import ProverX64V3Clmul.Execute.SegRun.Worker.Win

/-!
# The segment worker under a run (x86-64): a cursor loop's regions are the run's

`On.cutW`: the windows of the steps, of the cursors and of the block that the loop fills.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (InRegions Region)
open ProverAsm.Model.Execute (GPowTable Cell)
open ProverAsm.Model.Segments (SharedGPowTable)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegWalk (Reads Owns Has FrozenIsTable has_live thaw_of)

public section

namespace On

variable {T : Type} [Host] {ρ : RunCfg} {c : Call T}

variable {k : Nat} {B : Cut2} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
  [GPowTable T] [SharedGPowTable T]

/-- **A cursor loop's cut**: the windows of the steps, of the cursors and of the block. -/
theorem cutW (hρ : On ρ c) (he : c.Entry) (hA : At2 k c.m0 frameSize c.Out H B P g st) {w sz : Nat} (hrs : B.rs = entryRs ++ envRs ++ winRs w sz) (hlab : B.labels = gotLs)
    (hro : ∀ r < 17, r ≠ 0 → r ∈ B.ro) {cc : Nat} (hg : Ghosts c g cc) (hcc : cc < c.hi) {σ' : RtState} {bl : Nat → List Region} {xb : List Region}
    {F : Option (Nat → Cell)} (hmid : Mid c cc σ' bl xb F st.data) {blk : BitVec 64} {o : Nat} (hw : WinOk c g w sz blk o) (hq : (blk, c.blk) ∈ xb) :
    B.In (ρ.Rd st.data.dmem) (ρ.Wr st.data.dmem) g :=
  hρ.cut he hA (win_take hrs) hlab (fun r hr ↦ hro r (by omega)) hg hcc fun r hr b n hbn i hi ↦ by
    have hr18 := win_lt hrs hbn
    have hle := hw.le
    rcases (show r = 15 ∨ r = 16 ∨ r = 17 by omega) with rfl | rfl | rfl
    · rw [show 15 = 15 + 0 from rfl, win_get hrs g (by decide), Nat.add_zero, hw.win.steps] at hbn
      cases hbn
      exact ⟨hρ.rd Call.hd_mem (Nat.le_trans hle (blk_le_dcur c)) _ i hi, fun h ↦ absurd (hro 15 (by decide) (by decide)) h⟩
    · rw [show 16 = 15 + 1 from rfl, win_get hrs g (by decide), hw.win.curs] at hbn
      cases hbn
      exact ⟨hρ.rd Call.hc_mem (Nat.le_trans hle (blk_le_curs c)) _ i hi, fun h ↦ absurd (hro 16 (by decide) (by decide)) h⟩
    · rw [show 17 = 15 + 2 from rfl, win_get hrs g (by decide), hw.win.blk] at hbn
      cases hbn
      exact (hρ.block he hcc.le hmid hq (by rw [addr_add]; exact inRange_of_lt _ (by simp only; omega))).imp_right fun h _ ↦ h

end On

end

end ProverX64V3Clmul.Execute.SegRun.Worker
