module

public import ProverX64V3Clmul.Execute.ExecOnce.LoopEmpty
public import ProverX64V3Clmul.Execute.ExecOnce.Placed
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): a part's names done (789), and the static empty group

- `emptyGroup_area`: the static group is an area of the entry, off the result and the `Vec`, its bytes `EMPTY`: what
  `TabE` asks, from `ExecOnceStatics`;
- `PartG.base`, `NxtG.part`: the part's ghosts after a name, and after an insert moved the streams' buffers;
- `c789_step`: the names' buffer freed if the part has one, to its ids (800).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverAsm.Statement.TranscriptTier (Region VecHdr)

public section

theorem PartG.base {g1 g1' g : Nat → BitVec 64} {h : PartHdr} {part : List (String × Nat) × List Nat × Bool}
    (hG : PartG g1 h part g) (hk : ∀ j < 72, j ≠ 67 → g j = g1' j) (h67 : g1' 67 = g1 67) : PartG g1' h part g :=
  { hG with
    keep := hk
    prnt := by
      rw [h67]
      exact hG.prnt }

theorem NxtG.part {g1 g2 g : Nat → BitVec 64} {h : PartHdr} {part : List (String × Nat) × List Nat × Bool} {j : Nat}
    (hN : NxtG g2 j g) (hG : PartG g1 h part g2) : PartG g1 h part g :=
  hG.of_keep (fun j hj ↦ hN.keep j (by omega) (by omega) (by omega)) (hN.keep 85 (by decide) (by decide) (by decide))
    (hN.keep 86 (by decide) (by decide) (by decide)) (hN.keep 87 (by decide) (by decide) (by decide))
    (hN.keep 88 (by decide) (by decide) (by decide)) (hN.keep 89 (by decide) (by decide) (by decide))

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {bl : List Region} {M M' : DataMem → Prop}
  {g0 g g1 : Nat → BitVec 64} {st : MachineState}

/-- **The static empty group at the entry.** -/
theorem emptyGroup_area {objs : List Region}
    (h : ExecOnceStatics c.σ c.m0.dmem
      (ProverAsm.Statement.TranscriptTier.stackRegion c.m0 (c.S + frameSize)) objs)
    (hr : (c.res, 296) ∈ objs) (hv : (c.vec, 24) ∈ objs) :
    c.fr.Area (addrOf anon14) 16 ∧ Apart (addrOf anon14) 16 c.res 296 ∧ Apart (addrOf anon14) 16 c.vec 24 ∧
      BytesAt c.m0.dmem (addrOf anon14) (List.replicate 16 HashTable.ctrlEmpty) := by
  have hm : (addrOf anon14, 16) ∈ segRunImageRegions := by
    unfold segRunImageRegions segRunRoRegions
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_map.mpr
        ⟨(SegRun.Args.emptyGroupLabel, List.replicate 16 HashTable.ctrlEmpty), List.mem_cons_self, rfl⟩))))
  exact ⟨⟨h.mapped _ hm, h.noWrap _ hm, Apart.symm' (h.offStack _ hm),
      fun i hi ↦ h.notOwned _ ⟨_, hm, inRange_of_lt (h.noWrap _ hm) hi⟩⟩,
    h.offObjs _ hm _ hr, h.offObjs _ hm _ hv, (h.image.segRo.2.2.1 _ List.mem_cons_self).1⟩

/-- **789's step**: the names' buffer freed if there is one, to the ids (800). -/
theorem c789_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hfree : FreeSpec c.rt c.S) {h : PartHdr}
    {part : List (String × Nat) × List Nat × Bool} (hG : PartG g1 h part g) (h71 : g1 71 = h.names.cap)
    (h74 : g 74 = BitVec.ofNat 64 part.1.length) (hne : part.1.length ≠ 0)
    (hnd : ∀ b ∈ h.names.block 24, b ∉ hsBlk part.1.length (g 72) ++ bl)
    (hM : HeldM c (h.names.block 24 ++ (hsBlk part.1.length (g 72) ++ bl)) M)
    (hM' : HeldM c (hsBlk part.1.length (g 72) ++ bl) M') (hMM : ∀ d, M d → M' d)
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtD k c D c789 P g st)
    (hP : PAft c g0 (h.names.block 24 ++ (hsBlk part.1.length (g 72) ++ bl)) M g st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtD k c D c800 (PIds c g0 g1 bl M' h part) g' st') st := by
  have hg71 : g 71 = h.names.cap := (hG.keep 71 (by decide) (by decide)).trans h71
  have hf := opt_free he hl hfree (A := c789) (B := c800) rfl rfl rfl rfl rfl rfl rfl rfl
    (fun q hq ↦ absurd hq List.not_mem_nil) rfl ok_c789 w789 ⟨call_c789_1.1, call_c789_1.2.1⟩ hnd hM hM' hMM hA hP
  -- the facts at 800
  have fin : ∀ st' : MachineState, (∃ g', (∀ j, g' j = gOf [] (c789.envAt k g st.data) j) ∧
      AtD k c D c800 (PAft c g0 (hsBlk part.1.length (g 72) ++ bl) M') g' st') →
      ∃ g', AtD k c D c800 (PIds c g0 g1 bl M' h part) g' st' := fun st' ⟨g', hg, hB⟩ ↦ by
    have hk : ∀ j, g' j = g j := fun j ↦ (hg j).trans rfl
    exact ⟨g', { hB with p :=
      { toPAft := by
          rw [hk 72]
          exact hB.p
        hdr := hG.of_keep (fun j _ ↦ hk j) (hk 85) (hk 86) (hk 87) (hk 88) (hk 89)
        buf := fun h0 ↦ absurd h0 hne
        len := (hk 74).trans h74 } }⟩
  refine At2.walk hp hA wk789 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (fin st' (hf.1 st' hm ?_ hpc)), fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have h0 : g 71 = 0 := of_decide_eq_true (zE.symm.trans hc.1)
    unfold VecHdr.block
    rw [ite_eq_left (hg71.symm.trans h0)]
  · have h0 : g 71 ≠ 0 := of_decide_eq_false (zE.symm.trans hc.1)
    exact (hf.2 st1 (h.names.ptr, 24 * h.names.cap.toNat) hm (by
      unfold VecHdr.block
      rw [ite_eq_right fun h' ↦ h0 (hg71.trans h')]) hG.nPtr hpc).mono fin

#guard_axioms emptyGroup_area
#guard_axioms c789_step

end

end ProverX64V3Clmul.Execute.ExecOnce
