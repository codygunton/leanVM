import ProverX64V3Clmul.Runtime.Witness.Joint.MlePar
import ProverX64V3Clmul.Runtime.HoleCalls
import ProverAsm.Witness.ColdFill
import ProverX64V3Clmul.Runtime.HoleLib
import ProverX64V3Clmul.Runtime.HoleDrain
import ProverX64V3Clmul.KeccakGkr.Prove.Mid.FoldsStretch
import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsStretch
import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueStretch
import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueImage

/-!
# What the dispatches of `Witness::prove` need, with a pool of two threads, on the joint host

`stretches_two`: one call of `Witness::prove` on `hostS`, two threads, meets `FoldsNeed`, `SumsH` and `ValueH`, the hypotheses of the three stretches with a
dispatch (`folds_702_883`, `sums_883_1239`, `value_1239_1590`), and its memory the dispatch's facts (`DispAt`, `Disp.There`).

It does not show `Entry` of this call, so **the conditions of a stretch are not shown together**: the call has no witness and no transcript in memory.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Stand
open ProverAsm.Witness.TwoState (sT mFill)
open ProverX64V3Clmul.KeccakGkr

set_option maxRecDepth 100000

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

section
variable [Two.End]

/-- The memory of the call. -/
abbrev mSt : MachineData := mFill slotOf (startOf cellsAt)

/-- **The call**: the pool of two threads, `60000` bytes of stack for the callees; the runtime also owns the hole. -/
def cSt : Prove.Call where
  rt := holeRt (wrt 64) mSt.dmem
  S := 60000
  σ := sT
  X := dispJ
  Sc := 0
  lines := scJ.lines
  Rd := fun _ ↦ False
  w := ⟨⟨9, 24⟩, [], 0, none⟩
  committed := #[]
  output := ⟨[], [], 0, #[]⟩
  sp := ProverAsm.Witness.TwoState.spongeZ
  pf := []
  os := []
  h := ⟨⟨0, 0⟩, ⟨0, 0⟩, []⟩
  m0 := mSt

theorem preSt : ProverX64V3Clmul.Mle.FillTab.FillTabPre (wrt 64) 65536 (ProverX64V3Clmul.Mle.EvalPar.calleeStack 64) sT dispJ scJ.lines [0] mSt :=
  TwoState.fillTab_pre_two factsS threadsS (Nat.le_refl _) (by decide) (by decide)

/-- The call's memory maps no byte of the hole. -/
theorem holeSt : ∀ σ d, RtAt cSt.rt σ d → HoleUnmapped d := fun σ d h q hq ↦ by
  have h0 : (mSt.dmem.get? q).isNone := by
    rw [show mSt.dmem.get? q = none from TwoState.dT_none TwoState.data_mle (by unfold InHole at hq; omega)]
    rfl
  obtain ⟨_, -, -, hn⟩ := rtAt_hole h
  exact hn q ⟨hq, h0⟩

theorem workerSt : Prove.WorkerIdx cSt := by
  have hidx : workerIdTlsIndexLabel ∈ proveImageAll.tls := by decide +kernel
  have hfix : (addrOf workerIdTlsIndexLabel, 16) ∈ proveImageAll.fixed := List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hidx, rfl⟩))
  have hro : ∀ {q}, InRange (addrOf workerIdTlsIndexLabel) 16 q → ThreadRo q := fun hq ↦ .inr ⟨_, by simp [threadTlsIndexes], hq⟩
  have hth := preSt.there (Nat.le_refl 2)
  refine Prove.WorkerIdx.of_image (tb := EntryProve.tbP) (ColdFill.linkC factsS) preSt.disp preSt.there WarmProve.tb_eq.symm (Eq.symm (cellsS (show (scratchDtpoffLabel, startOf cellsAt scratchDtpoffLabel) ∈ cellsAt by decide +kernel)))
    (by rw [WarmProve.tb_eq]; exact ProverX64V3Clmul.Mle.FillTab.mleDisp_it ..) (fun q hq ↦ ?_) (TwoState.index_at factsS TwoState.data_mle hidx).2.2
  have hlt := (WarmProve.fixed_off factsS hfix hq).1
  have hnr : ∀ {A n : Nat}, 0x5000000 ≤ A → A + n < 2 ^ 64 → ¬ InRange (BitVec.ofNat 64 A) n q := fun h1 h2 h ↦ by
    have := rgN h h2
    omega
  have hsp : rspOf mSt = BitVec.ofNat 64 0x20100008 := rfl
  have hstk : ¬ scratchRet mSt 62000 q := fun h ↦ by
    unfold scratchRet at h
    rw [hsp, show BitVec.ofNat 64 0x20100008 - BitVec.ofNat 64 62000 = BitVec.ofNat 64 0x200F0DD8 by decide] at h
    exact hnr (by decide) (by decide) h
  refine ⟨TwoState.dT_some TwoState.data_mle (by omega), fun ho ↦ ?_, hstk,
    hnr (A := 0x20003100) (by decide) (by decide), hnr (A := 0x20003000) (by decide) (by decide), ?_, ?_⟩
  · have := TwoState.own_at ho
    omega
  · rintro ⟨b, hb, -⟩
    simp [cSt, ProverAsm.Statement.TranscriptTier.PsHeap.blocks, ProverAsm.Statement.TranscriptTier.VecHdr.block] at hb
  · rintro (⟨hT, h | h⟩ | h | ⟨i, -, h⟩)
    · exact ((hth.ready.2.2.2.1 hT).2.2 q (hro hq)).1 h
    · exact ((hth.ready.2.2.2.1 hT).2.2 q (hro hq)).2 h
    · obtain rfl := WarmProve.byte_one h
      exact hth.itRo (hro hq)
    · exact Two.no_line (i := i) h

end

private theorem placed1 {f : ProverAsm.Witness.SeqHost.Fn} {i : Nat} (h : Place.KeccakGkr1.fns[i]? = some f) (hn : f.sym ∉ standLabels) : ∃ k, Placed f.code k :=
  placedS (Place.Lists.in_KeccakGkr1 (List.mem_of_getElem? h)) hn
private theorem placed2 {f : ProverAsm.Witness.SeqHost.Fn} {i : Nat} (h : Place.KeccakGkr2.fns[i]? = some f) (hn : f.sym ∉ standLabels) : ∃ k, Placed f.code k :=
  placedS (Place.Lists.in_KeccakGkr2 (List.mem_of_getElem? h)) hn

/-- **The hypotheses of the three stretches hold together for a call with two threads.** -/
theorem stretches_two : ∃ c : Prove.Call, c.X.T = 2 ∧ ProverX64V3Clmul.Mle.FillTab.DispAt c.X c.σ c.lines c.m0.dmem ∧ c.X.There c.σ c.lines c.m0.dmem ∧
    Prove.FoldsNeed c ∧ Prove.SumsH c ∧ Prove.ValueH c := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨kF, hF⟩ := placed2 (f := Place.KeccakGkr2.fOpenStepSumsClosure02) (i := 0) rfl (by decide +kernel)
  obtain ⟨kN, hN⟩ := placedS (f := Place.Field1.fBitFoldNew) (Place.Lists.in_Field1 (List.mem_of_getElem? (show Place.Field1.fns[2]? = some Place.Field1.fBitFoldNew from rfl)))
    (by decide +kernel)
  obtain ⟨⟨-, -, hcpy, -, hset, -, hmal, -, -, hpma, hfree, -, htls, hplt, -⟩, -⟩ := stand_contracts (B := 64) (S := 60000) (by decide) 0
  obtain ⟨⟨-, -, -, -, hset0, -⟩, hdr, -⟩ := stand_contracts (B := 64) (S := 64) (Nat.le_refl _) 40000
  have hd : DrainSpecMachine cSt.rt 40000 cSt.X.cell cSt.X.off := drainSpec_hole (hdr 40000 (by decide) (Nat.le_refl _))
  have hlone : LoneLib cSt.rt EntryProve.tbP := loneLib_hole (loneLib_of_contracts (stand_bcmp 64) (stand_contracts (Nat.le_refl 64) 0).1)
  have hplaced : StepSums.FoldsPlaced := fun N hN ↦ by
    have e : N = 8 ∨ N = 16 ∨ N = 32 ∨ N = 64 := by simpa [FoldGroup.chunkCounts] using hN
    rcases e with rfl | rfl | rfl | rfl
    · exact placed1 (f := Place.KeccakGkr1.fFoldGroup8) (i := 7) rfl (by decide +kernel)
    · exact placed1 (f := Place.KeccakGkr1.fFoldGroup16) (i := 4) rfl (by decide +kernel)
    · exact placed1 (f := Place.KeccakGkr1.fFoldGroup32) (i := 5) rfl (by decide +kernel)
    · exact placed1 (f := Place.KeccakGkr1.fFoldGroup64) (i := 6) rfl (by decide +kernel)
  have n1 : 216 + BitFold.newStack 64 ≤ 40000 := by decide
  have n2 : 40000 + drainFrame + 8 ≤ 60000 := by decide
  have n3 : StepSums.stackRoom StepSums.L2 64 40000 := by unfold StepSums.stackRoom; decide
  have n4 : 64 + 80 ≤ 40000 := by decide
  refine ⟨cSt, rfl, preSt.disp, preSt.there (Nat.le_refl 2), ⟨⟨kF, kN, hF, hN, holeSt, ⟨40000, hd, n1, n2⟩, _, hlone⟩, malloc_hole hmal, ?_, hplt⟩,
    ⟨placed2 (f := Place.KeccakGkr2.fOpenStepSumsClosure04) (i := 2) rfl (by decide +kernel), hplaced, ⟨40000, hd.claims, n3, n2⟩,
      ⟨64, 40000, memset_hole hset0, n3, show 40000 + 8 ≤ 60000 by decide⟩, malloc_hole hmal, memset_hole hset, free_hole hfree, memcpy_hole hcpy⟩,
    placed1 (f := Place.KeccakGkr1.fOpenAtInstanceClosure1) (i := 9) rfl (by decide +kernel), workerSt, ⟨40000, hd, n4, n2⟩, posix_memalign_hole hpma, show (2 : Nat) < 2 ^ 56 by decide⟩
  have h := tls_get_addr_hole (d0 := mSt.dmem) htls
  rw [WarmProve.tb_eq] at h
  exact h

#guard_axioms stretches_two

end ProverX64V3Clmul.Runtime.Witness.Joint
