import ProverX64V3Clmul.Runtime.Witness.Joint.FinishTwo
import ProverX64V3Clmul.Pool.FinishCall.CountPassTarget
import ProverAsm.Heavy

/-!
# C6.04: the count pass, from the state of the fixups' pass

`c604_state` starts at the state of `c603_joint` (`C6Fixups.lean`): `finish`'s first block with two threads, two outputs and two fixups in each. The fixups' pass (C6.03, `FinishMemoryFixup`) is applied there. At each state where it ends
(directive 3847) or the run stops at a failed allocation, the premises of C6.04 (`FinishPcCounts`) hold on the pass's own memory: the pass's context (`FixOut.ctx`), the count pass's inputs (`CntPre.at`), the placed code, the contracts, and the
bound on the sums of the counts of the one pc (the run's `0` and the two outputs' `2`, which the fixups do not touch). The row's theorem gives its end there.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint.Fixups

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness ProverAsm.Statement.RawVec
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.EntryProve ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Stand
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Pool.FinishCall
open Deployment.C6.Target

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- A count word of the pass's first memory is as at the start after the fixups' pass. -/
theorem cnt_word_keep [End] {rt : Runtime} {σ1 : RtState} {l1 : Nat → BitVec 64 × Nat} {m1 : DataMem} (hF : (fF).FixOut rt σ1 l1 m1) {x : Nat} (hx : x < 3) {v : Nat}
    (h : WordAt dF (countAddr 0x20002180#64 (fun j ↦ BitVec.ofNat 64 (itA j)) 0 x) 4 v) :
    WordAt m1 (countAddr 0x20002180#64 (fun j ↦ BitVec.ofNat 64 (itA j)) 0 x) 4 v :=
  h.of_agree fun i hi ↦ by
    have hq : InRange (countAddr 0x20002180#64 (fun j ↦ BitVec.ofNat 64 (itA j)) 0 x) 4 (countAddr 0x20002180#64 (fun j ↦ BitVec.ofNat 64 (itA j)) 0 x + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_add hi
    refine hF.still (still (cnt_cal ⟨0, Nat.zero_lt_one, x, Nat.zero_le _, hx, by first | omega | (simp only [fF]; omega), hq⟩)) fun ⟨k, hk, hw⟩ ↦ ?_
    have h1 := seg_at hk hw
    rcases cnt_at (q := countAddr 0x20002180#64 (fun j ↦ BitVec.ofNat 64 (itA j)) 0 x + BitVec.ofNat 64 i) ⟨0, Nat.zero_lt_one, x, Nat.zero_le _, hx, by first | omega | (simp only [fF]; omega), hq⟩ with h2 | h2 | h2
    all_goals
      rcases two hk with rfl | rfl
      · rw [show itA 0 = 0x10000B20 from rfl] at h1; omega
      · rw [show itA 1 = 0x10000F20 from rfl] at h1; omega


/-- The three count words of the one pc keep their values (`0`, `2`, `2`) through the fixups' pass. -/
theorem c604_words [End] {rt : Runtime} {σ1 : RtState} {l1 : Nat → BitVec 64 × Nat} {m1 : DataMem} (hF : (fF).FixOut rt σ1 l1 m1) :
    wordOf m1 0x20002180#64 4 = 0 ∧ wordOf m1 (BitVec.ofNat 64 (itA 0)) 4 = 2 ∧ wordOf m1 (BitVec.ofNat 64 (itA 1)) 4 = 2 := by
  have ca0 : countAddr 0x20002180#64 (fun j ↦ BitVec.ofNat 64 (itA j)) 0 0 = 0x20002180#64 := BitVec.eq_of_toNat_eq (by rw [count_at (by decide)]; rfl)
  have ca1 : countAddr 0x20002180#64 (fun j ↦ BitVec.ofNat 64 (itA j)) 0 1 = BitVec.ofNat 64 (itA 0) := BitVec.eq_of_toNat_eq (by rw [count_at (by decide)]; rfl)
  have ca2 : countAddr 0x20002180#64 (fun j ↦ BitVec.ofNat 64 (itA j)) 0 2 = BitVec.ofNat 64 (itA 1) := BitVec.eq_of_toNat_eq (by rw [count_at (by decide)]; rfl)
  have hw0 := (cnt_word_keep hF (x := 0) (by decide) (v := 0) (by rw [ca0]; q_at)).2
  have hw1 := (cnt_word_keep hF (x := 1) (by decide) (v := 2) (by rw [ca1]; b_at)).2
  have hw2 := (cnt_word_keep hF (x := 2) (by decide) (v := 2) (by rw [ca2]; b_at)).2
  rw [ca0] at hw0
  rw [ca1] at hw1
  rw [ca2] at hw2
  exact ⟨hw0, hw1, hw2⟩

/-- **C6.04 (`FinishPcCounts`): the premises hold at the end of the fixups' pass**, from the state of `c603_joint` with two threads, and the row's theorem is applied there. -/
theorem c604_state : ∃ (_ : Host) (F : FinG) (rt : Runtime) (k kc : Nat) (rs : BitVec 64) (st : MachineState), F.T = 2 ∧ F.L = 2 ∧ F.P = 1 ∧ st.pc = Host.addrOf (k + 3625) ∧
    Eventually (step1 Host.exe) (fun st1 ↦ AllocAbort st1 ∨ ∃ (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat),
      let F' := F.move σ1 l1 st1.data.dmem
      (Placed SegmentsRun.code k ∧ Placed FinishClosure2Closure0.code kc ∧ RustAllocSpec rt F'.Sa ∧ ClaimDrains rt F'.Sd F'.cell F'.off ∧
        56 ≤ F'.Sd ∧ rt.budget ≤ F'.Sd ∧ F'.PassCtx rt ∧ F'.CntIn rs ∧ st1.pc = Host.addrOf (k + 3847) ∧ reg st1.data .rsp = F'.R ∧ st1.data.df = false ∧ st1.data.dmem = F'.d ∧
        ∀ pc < F'.P, wordOf F'.d (F'.tot + BitVec.ofNat 64 (4 * pc)) 4 +
          ((List.range F'.L).map fun i ↦ wordOf F'.d (F'.seg i + BitVec.ofNat 64 (4 * pc)) 4).sum < 2 ^ 32) ∧
      Eventually (step1 Host.exe) (fun out ↦ AllocAbort out ∨
        (out.pc = Host.addrOf (k + 4567) ∧ reg out.data .rsp = F'.R ∧ reg out.data .rax = F'.it ∧
          out.data.df = false ∧ (∃ σ l b, F'.CntOut rt F'.σ F'.lines F'.d σ l out.data.dmem b) ∧
          ∀ pc < F'.P, WordAt out.data.dmem (F'.tot + BitVec.ofNat 64 (4 * pc)) 4
              (wordOf F'.d (F'.tot + BitVec.ofNat 64 (4 * pc)) 4 +
                ((List.range F'.L).map fun i ↦ wordOf F'.d (F'.seg i + BitVec.ofNat 64 (4 * pc)) 4).sum) ∧
            ∀ i < F'.L, WordAt out.data.dmem (F'.seg i + BitVec.ofNat 64 (4 * pc)) 4
              (wordOf F'.d (F'.tot + BitVec.ofNat 64 (4 * pc)) 4 +
                ((List.range i).map fun i' ↦ wordOf F'.d (F'.seg i' + BitVec.ofNat 64 (4 * pc)) 4).sum))) st1) st := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, hk⟩ := placed_segments
  obtain ⟨kt, hkt⟩ := placed_closure02
  obtain ⟨kc, hkc⟩ := placedS (f := Place.Execute3.fFinishClosure2Closure0) (Place.Lists.in_Execute3 (by simp [Place.Execute3.fns])) (by decide +kernel)
  obtain ⟨_, ha⟩ := placedS (f := Place.Isa1.fRustcRustAlloc) (Place.Lists.in_Isa1 (by simp [Place.Isa1.fns])) (by decide +kernel)
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, -, -⟩ := stand_placed
  have C := fun S ↦ cContracts (B := 64) (S := S) h1 flagsS h2 h3
  obtain ⟨-, hD, -⟩ := stand_contracts (B := 64) (S := 64) (Nat.le_refl _) 208
  have hd : ClaimDrains (wrt 64) (fF).Sd (fF).cell (fF).off := (hD 208 (by decide) (Nat.le_refl _)).claims
  have halloc : RustAllocSpec (wrt 64) (fF).Sa := ProverAsm.Runtime.X64.RustAlloc.rust_alloc_spec ha (C 568).malloc (C 552).memalign (Nat.le_refl 568)
  refine ⟨_, fF, wrt 64, k, kc, 0x20002100#64, ⟨m567, Host.addrOf (k + 3625)⟩, rfl, rfl, rfl, rfl, ?_⟩
  refine (FinishMemoryFixup_holds fF (wrt 64) k kt sbF ⟨m567, Host.addrOf (k + 3625)⟩ hk hkt hd (Nat.le_refl _) (by show 64 ≤ 208; decide) finPre fixPre rfl rfl rfl rfl
    (fun _ h ↦ fx_apart h) (fun _ h ↦ fx_sum h)).mono fun out h ↦ h.imp_right fun ⟨hpc, hpe, _⟩ ↦ ?_
  obtain ⟨hrsp, hdf, σ1, l1, hF, -⟩ := hpe
  obtain ⟨hw0, hw1, hw2⟩ := c604_words hF
  have hsum : ∀ pc < (fF.move σ1 l1 out.data.dmem).P, wordOf (fF.move σ1 l1 out.data.dmem).d ((fF.move σ1 l1 out.data.dmem).tot + BitVec.ofNat 64 (4 * pc)) 4 +
      ((List.range (fF.move σ1 l1 out.data.dmem).L).map fun i ↦ wordOf (fF.move σ1 l1 out.data.dmem).d ((fF.move σ1 l1 out.data.dmem).seg i + BitVec.ofNat 64 (4 * pc)) 4).sum < 2 ^ 32 := by
    intro pc hpc
    obtain rfl : pc = 0 := Nat.lt_one_iff.1 hpc
    have e : ∀ a : BitVec 64, a + BitVec.ofNat 64 (4 * 0) = a := fun a ↦ by simp
    show wordOf out.data.dmem (0x20002180#64 + BitVec.ofNat 64 (4 * 0)) 4 + (([0, 1] : List Nat).map fun i ↦ wordOf out.data.dmem (BitVec.ofNat 64 (itA i) + BitVec.ofNat 64 (4 * 0)) 4).sum < 2 ^ 32
    simp only [e, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [hw0, hw1, hw2]
    omega
  exact ⟨σ1, l1, ⟨hk, hkc, halloc, hd, by show 56 ≤ 208; decide, by show 64 ≤ 208; decide, hF.ctx finPre, cntPre.at finPre hF fixPre.wIt, hpc, hrsp, hdf, rfl, hsum⟩,
    FinishPcCounts_holds hk hkc halloc hd (by show 56 ≤ 208; decide) (by show 64 ≤ 208; decide) (hF.ctx finPre) (cntPre.at finPre hF fixPre.wIt) hpc hrsp hdf rfl hsum⟩

#guard_axioms c604_state

end ProverX64V3Clmul.Runtime.Witness.Joint.Fixups
