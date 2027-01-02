import ProverX64V3Clmul.Execute.ExecOnce.SegCall1229
import ProverX64V3Clmul.Execute.ExecOnce.WalkFromSeg
import ProverX64V3Clmul.Execute.ExecOnce.Glue2
import ProverX64V3Clmul.Execute.ExecOnce.LoopMove
import ProverX64V3Clmul.Execute.ExecOnce.PlanFold
import ProverX64V3Clmul.Execute.ExecOnce.TightCall
import ProverAsm.Heavy

/-!
# From `execute_once`'s 1216 to the call of `segments::run`, and what memory is there

**`to_segRun_out`**: `to_segRun` with one more clause, that each byte off the frame's first eight is as at 1216. An example needs it for bytes that no contract names, as the counter of the thread ids.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr VecHdrAt InRegions)
open ProverAsm.Model.Execute
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (PartHdr)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Hints (GPowHdr)
open LeanVM.Semantics (LeanIsaProgram)
open LeanVM.Parameters (E)

variable [Host] {k : Nat} {c : Call} {g0 g1 : Nat → BitVec 64} {cp : Compiled} {wit : List (String × List (List E))} {Es : List Region} {F : DataMem → Prop} {ph : Nat → PartHdr}
  {pn : Nat → Nat → BitVec 64} {hp : BitVec 64} {lp : BitVec 64} {lq : Nat → BitVec 64} {wb : List Region} {G : DataMem → Prop} {mf : Nat} {v0 v1 : E} {st : MachineState} {hk : VecHdr} {ops : BitVec 64}
  {pr : LeanIsaProgram}

/-- **`to_segRun`, and the memory at the call**: the code from 1216 to the call writes the return address only, at the frame's base. -/
theorem to_segRun_out [WalkMem.SitesLaw] (hpl : Placed code k) (hS : EntrySeg c cp wit wb hk lq ops)
    (hDs : DispSeg cp mf lp [(g0 32, 4 * cp.prog.size)] G g0)
    (hnp : ∀ e ∈ cp.hints, ∀ x ∈ e.2, x.isPrint = false) (hwf : PlanWF (planNew cp wit).1)
    (hins : InsMatch (planNew cp wit).1 pr) (hK : 4 * (hmFold cp.prog.size cp.hints cp.hints.length).2.2 < 2 ^ 64)
    (hmf : mf < 2 ^ 32) (h0 : 0 < cp.prog.size) (h32 : cp.prog.size < 2 ^ 32)
    (hu : max (cp.prog.size + 2) mf < ProverAsm.Model.Hints.maxIndex)
    (hL : cp.hints.length < 2 ^ 64)
    (h : At1216 k c (fun _ ↦ False) g0 (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) lp cp.hints.length lq
      (listLen cp.hints) (listFirst cp.prog.size cp.hints) [(g0 32, 4 * cp.prog.size)] G mf cp.prog.size v0 v1 true st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (st'.pc = Kraken.label! segRunLabel ∧ retOf st'.data = Host.addrOf (k + 1230)) ∧ SegIn c st.data st'.data ∧
      (∃ (σ' : RtState) (bl : List Region), RtPre c.rt c.S σ' st'.data ∧
        CallKeep c wb (planBufs (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) lp cp.hints.length [(g0 32, 4 * cp.prog.size)])
          σ' st'.data ∧
        (∀ a, WalkW st'.data bl a → ¬ σ'.own a) ∧
        (∀ b ∈ planBufs (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) lp cp.hints.length [(g0 32, 4 * cp.prog.size)],
          b ∈ σ'.live ∧ b ∉ bl) ∧
        CallBack k c hk true σ' bl st'.data ∧
        (EntryTight c cp wit → TightAt (eoReadsOf c wb (planBufs (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) lp cp.hints.length [(g0 32, 4 * cp.prog.size)])) (planNew cp wit).1 pr
        (planNew cp wit).1.streams st'.data) ∧
        ∀ {rt : Runtime} {S threads : Nat} {r : RtState} {tb : Option GPowHdr} {Ev : DispatchEnv},
          S + segRunFrame = c.S → RtOpen rt (S + segRunFrame) σ' r tb st'.data →
          PoolIn Ev r (S + segRunFrame) threads bl st'.data →
          SegRunPre (fixedKit (eoReadsOf c wb (planBufs (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) lp
            cp.hints.length [(g0 32, 4 * cp.prog.size)])) rowsHeld) Ev rt S r (planNew cp wit).1 pr threads
            (callState (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) mf cp.prog.size v0 v1) [] bl tb
            st'.data) ∧
        ∀ q, ¬ InRange c.fr.base 8 q → st'.data.dmem.get? q = st.data.dmem.get? q) st := by
  obtain ⟨H, ss, ps, tm, hsv, g, hh, pt, pg, -, -, -, -, a5, -, a7, -, hA⟩ := id h
  have hP := hA.p
  have g31 := (hP.ghosts 31 (by decide)).trans hDs.g31
  have g32 := hP.ghosts 32 (by decide)
  have g34 := (hP.ghosts 34 (by decide)).trans hDs.g34
  have g35 := (hP.ghosts 35 (by decide)).trans hDs.g35
  have g67 : g 67 = 0#64 := by
    have hm : modelAt (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp).T = planFold cp wit := modelAt_plan rfl rfl
    rw [a5.g67]
    unfold prV
    rw [hm, planFold_print hnp]
    rfl
  refine (to_call_leaf hpl hS.entry (BitVec.eq_of_toNat_eq a7) g67 hA).mono fun st' ⟨h1, hd, hm, h2⟩ ↦ ?_
  have hpc := And.intro h1 h2
  obtain ⟨σ', bl, h1, hk', h2, -, h5, h6, ⟨B0, Fo, b1, b2, b3, b4, b5⟩, h3⟩ := segRunPre_at hS hDs (fun _ _ _ _ _ ↦ id) hwf hins hK hmf h0 h32 hu h hd
  refine ⟨hpc, hd, ⟨σ', bl, h1, hk', h2, h5, ⟨g, _, st, B0, Fo, _, _, _, _, hA, hm, hd, b1, b2, b3, b4, b5,
    g32 ▸ planBlk_of g31 h0 (by omega) g34 g35 hL a5.g69 (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)) hK) a5.g70⟩, h6, h3⟩, fun q hq ↦ ?_⟩
  refine hm.sameOutside_within hA.wf ok_call.1 _ fun ⟨x, hx, b, sz, hb, h3, h4⟩ ↦ hq ?_
  obtain rfl := List.mem_singleton.mp hx
  have hrs : c1216.rs = baseRs ++ [(52, 32), (156, 16)] := rfl
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((region0 hrs hA).symm.trans hb))
  have hb := hS.entry.ok.frame_clean.1
  dsimp only at h3 h4
  unfold InRange
  bv_omega

#guard_axioms to_segRun_out

end ProverX64V3Clmul.Execute.ExecOnce
