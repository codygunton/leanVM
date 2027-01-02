module

public import ProverAsm.Bus.X64.Table.Jobs.FoldTask
public import ProverX64V3Clmul.KeccakGkr.StepSums.Claim
import ProverAsm.Heavy

/-!
# The job of `table_sumcheck::fold_and_message`: its contract, proved

`fold_claims`: the trampoline meets `FoldClaims`, by `SlotTasks.run_of_turns` with four runs of its code: `entry_call`, `front_slot` with `load_slot`, `task_turn` and
`leave_step`.
-/

namespace ProverAsm.Bus.X64.Table

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.FieldE ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Model.Table ProverAsm.Bus.X64.Table.Fold
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.StepSums (liftIn memsetIn)
open ProverX64V3Clmul.Bus.FoldAndMessageClosure0Closure1 (code)

@[expose] public section

/-- What the code knows at the call of `__tls_get_addr`. -/
structure FoldAt [Host] (k : Nat) (y : FoldJob) (S : Nat) (tb : BitVec 64) (c : Claim) (m : MachineData) (st : MachineState) : Prop where
  ret : retOf st.data = Host.addrOf (k + 14)
  rbx : reg st.data .rbx = y.view
  r14 : reg st.data .r14 = reg m .rsi
  r15 : reg st.data .r15 = y.data
  saves : Saves (y.cx S tb c m) st.data
  stop : FW (y.cx S tb c m) st.data 16 (reg m .rdx)

end

public section

variable [Host] {k : Nat} {y : FoldJob} {J : BitVec 64 → Prop} {e : DataMem} {S : Nat} {tb : BitVec 64} {c : Claim} {m : MachineData}

/-- A word of the frame, back from the call. -/
theorem back_frame {d : DataMem} {st1 st : MachineState} (ha : AtCall S 2080 m st1) (hb : Back 2080 tb st1 d st) {o : Nat} (ho : o + 8 ≤ 2088) :
    rdF (y.cx S tb c { m with dmem := d }) st.data (.mem 0 o) = rdF (y.cx S tb c m) st1.data (.mem 0 o) := by
  show word st.data.dmem (rspOf m - 2080#64 + BitVec.ofNat 64 o) = word st1.data.dmem (rspOf m - 2080#64 + BitVec.ofNat 64 o)
  rw [hb.mem]
  unfold word
  rw [loadInt_congr fun i hi ↦ ?_]
  have := hb.frame (o + i) (by omega)
  rw [ha.rsp, BitVec.ofNat_add, ← BitVec.add_assoc] at this
  exact this

omit [Host] in
theorem of_toNat {r : BitVec 64} {n : Nat} (h : r.toNat = n) : r = BitVec.ofNat 64 n := by
  rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **`fold_and_message`'s job meets its contract.** -/
theorem fold_claims : FoldClaims k := by
  intro hpl y rt S S' tbs job cell J e stp hE hi hp
  rw [hE.count] at hp
  by_cases hT : 0 < y.T
  swap
  · intro c hc
    exact absurd hc.2.2 (by omega)
  have ok := fold_ok hi hp hT
  have okj : y.slotTasks.Ok y.T job.tasks J e := by rw [hE.count]; exact ok
  have hroom : 2080 + S' ≤ S := hE.room
  have hbud := hE.budget
  have hcount := hE.countLt
  have q1 : y.blocks ≤ y.quarter := Nat.le_mul_of_pos_right _ (by unfold Summand.width; omega)
  have hsmall := hi.stateEnd
  unfold NoWrap at hsmall
  obtain ⟨sF, rF, eF, H⟩ := hi.els
  refine SlotTasks.run_of_turns (J := y.slotTasks) (f := 2080) okj (by decide) (by omega) (fun c m st ↦ FoldAt k y S (tbs c.worker) c m st) (fun c m E ↦ ?_) fun c m d st1 st E hat hC E2 hB ↦ ?_
  · rw [hE.count, hE.data] at E
    have hl : ∀ s P, step1Acc (y.cx S (tbs c.worker) c m).Rd (y.cx S (tbs c.worker) c m).Wr Host.exe s P →
        RunStepIn Host.exe rt.loose (Rd y.slotTasks S (tbs c.worker) c m) (Wr y.slotTasks S c m) s P := by
      rw [show (y.cx S (tbs c.worker) c m).Rd = Rd y.slotTasks S (tbs c.worker) c m from funext fun q ↦ propext (ofClaim_rd q)]
      exact fun s P h ↦ .inl (step1Acc_iff.mp h)
    have F := fd_ft hi hp E
    refine entry_call (x := y.cx S (tbs c.worker) c m) hl hpl (E.good ok (by omega)) rfl rfl hE.entry E.rdi F.oD F.d0 fun s hpc hret hrsp hrdi hsame hk hdf hbx h14 h15 _ hsv hst ↦ ?_
    exact .done _ ⟨⟨hpc, hrsp, hrdi, ⟨hsame.mono fun _ h ↦ .inr h, hk⟩, hdf⟩, ⟨hret, hbx, h14, h15, hsv, hst⟩⟩
  rw [hE.count, hE.data] at E E2
  have hl : ∀ s P, step1Acc (y.cx S (tbs c.worker) c { m with dmem := d }).Rd (y.cx S (tbs c.worker) c { m with dmem := d }).Wr Host.exe s P →
      RunStepIn Host.exe rt.loose (Rd y.slotTasks S (tbs c.worker) c m) (Wr y.slotTasks S c m) s P := by
    rw [show (y.cx S (tbs c.worker) c { m with dmem := d }).Rd = Rd y.slotTasks S (tbs c.worker) c m from funext fun q ↦ propext (ofClaim_rd q)]
    exact fun s P h ↦ .inl (step1Acc_iff.mp h)
  have hms : ProverX64V3Clmul.KeccakGkr.FoldGroup.MemsetR (RunStepIn Host.exe rt.loose (Rd y.slotTasks S (tbs c.worker) c m) (Wr y.slotTasks S c m))
      (y.cx S (tbs c.worker) c { m with dmem := d }).Rd (y.cx S (tbs c.worker) c { m with dmem := d }).Wr rt.budget := by
    rw [show (y.cx S (tbs c.worker) c { m with dmem := d }).Rd = Rd y.slotTasks S (tbs c.worker) c m from funext fun q ↦ propext (ofClaim_rd q)]
    exact memsetIn rt _ _ (Nat.le_refl _)
  have hg := E2.good ok (fsz := 2080) (by omega)
  have F := fd_ft hi hp E2
  have D := fd_hd hi hp E2
  have hc1 := E.claim.1
  have hc2 := E.claim.2.1
  have h64 : c.stop < 2 ^ 64 := by omega
  obtain ⟨uA, uB, hsl, hv⟩ := slot_start E2.slot
  refine ⟨⟨fun t st ↦ ∃ uA uB W, TaskSt (y.cx S (tbs c.worker) c { m with dmem := d }) k (y.hd c.worker) t c.stop uA uB W st ∧
      ∀ ks, y.K.I c.worker ks d → ∀ l < 8, (uA l).reduce.toE = (y.accT ks c.start t).1 l ∧ (uB l).reduce.toE = (y.accT ks c.start t).2 l, ?_, ?_⟩, ?_⟩
  · rintro t st h1 h2 ⟨uA, uB, W, T, hv⟩ hH
    have mt : t ∈ SlotTasks.tasks c := SlotTasks.mem_tasks.2 ⟨h1, h2⟩
    have ht : 32 * t < y.blocks := by
      have : c.stop ≤ (y.blocks + 32 - 1) / 32 := hc2
      omega
    have M := fd_tk hi hp E2 H mt ht
    have hlow : ∀ q, y.slotTasks.P t q → st.data.dmem.get? q = e.get? q := fun q hq ↦ (hH.2 q (.inr (.inr (.inr ⟨t, mt, Nat.le_refl _, hq⟩)))).trans (E2.reads q (.inr ⟨t, mt, hq⟩))
    have pe : ∀ j, off ((y.hd c.worker).b j) (192 * (32 * t * y.s.width)) = y.vec (j * y.quarter + 32 * t * y.s.width) := fun j ↦ part_eq _ _
    have va := low_vs (c := c) hi H ht (j := 0) (by decide) hlow
    have vb := low_vs (c := c) hi H ht (j := 1) (by decide) hlow
    rw [← pe] at va vb
    refine task_turn hl hpl D ht (show y.blocks < 2 ^ 63 by omega) h2 h64 T M rfl va vb (show 0 < min 32 (y.blocks - 32 * t) by omega) fun s T' hk hs va' vb' ↦ .done _ ⟨⟨_, _, _, T', fun ks hI l hl ↦ ?_⟩, ⟨?_, hk⟩, ?_⟩
    · rw [y.accT_succ ks h1]
      exact task_acc hi H ht (hv ks hI) hl
    · refine hs.mono fun q hq ↦ ?_
      rcases hq with (hq | hq | hq) | hq
      · have hq : InRange (off ((y.hd c.worker).b 0) (192 * (32 * t * y.s.width))) (192 * ((y.hd c.worker).nb t * y.s.width)) q := hq
        rw [pe] at hq
        exact .inl (.inr (own_in (c := c) (by decide) hq))
      · have hq : InRange (off ((y.hd c.worker).b 1) (192 * (32 * t * y.s.width))) (192 * ((y.hd c.worker).nb t * y.s.width)) q := hq
        rw [pe] at hq
        exact .inl (.inr (own_in (c := c) (by decide) hq))
      · exact .inl (.inl (in_sub (o := 32) F.oS.1 (by decide) (by decide) hq))
      · exact .inr hq
    · refine new_vecs (c := c) hi H ht fun j hj ↦ ?_
      have va' : Vs s.data.dmem (off ((y.hd c.worker).b 0) (192 * (32 * t * y.s.width))) _ _ := va'
      have vb' : Vs s.data.dmem (off ((y.hd c.worker).b 1) (192 * (32 * t * y.s.width))) _ _ := vb'
      rw [pe] at va' vb'
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      exacts [va', vb']
  · rintro st ⟨uA, uB, W, T, hv⟩ -
    refine leave_step hl hpl T fun s hpc hrsp hrg hdf hmem ↦ .done _ ⟨hpc, hrsp, hrg, hdf, ⟨fun q _ ↦ hmem q, fun q hq ↦ by rw [hmem]; exact hq⟩, fun ks hI ↦ ?_⟩
    exact slot_end ((hmem _).trans T.tag) (ProdW.agree T.pA fun i _ ↦ hmem _) (ProdW.agree T.pB fun i _ ↦ hmem _) (hv ks hI)
  · have hsp : rspOf st.data = rspOf m - 2072#64 := by rw [hB.rsp, hat.rsp]; bv_omega
    have A : AtF (y.cx S (tbs c.worker) c { m with dmem := d }) k 14 st := ⟨hg, rfl, by rw [hB.mem]; exact Kept.refl _, hB.pc.trans hC.ret, hsp⟩
    have hs : Saves (y.cx S (tbs c.worker) c { m with dmem := d }) st.data := by
      refine ⟨fun q hq ↦ (back_frame hat hB ((show ∀ q ∈ savedO, q.2 + 8 ≤ 2088 by decide) q hq)).trans (hC.saves.regs q hq), ?_⟩
      show word st.data.dmem (rspOf m - 2080#64 + 2080#64) = word d (rspOf m)
      rw [BitVec.sub_add_cancel, hB.mem]
    refine front_slot hl hpl hms (show rt.budget + 2080 ≤ S by omega) F A hB.df (by rw [hB.rax]; rfl) ((hB.regs .rbx rfl).trans hC.rbx) ((hB.regs .r15 rfl).trans hC.r15) (start := c.start) (stop := c.stop)
      ((hB.regs .r14 rfl).trans (hC.r14.trans (of_toNat E.rsi))) hs ((back_frame hat hB (by decide)).trans (hC.stop.trans (of_toNat E.rdx))) (by rw [hB.mem]; exact SameOutside.refl _ _) hsl fun s1 A1 _ ↦ ?_
    refine load_slot hl hpl F.oS F.aS hc1 h64 A1 fun s2 T _ _ ↦ .done _ ⟨⟨_, _, _, T, fun ks hI l hl ↦ ?_⟩, ⟨?_, T.at'.kept⟩⟩
    · rw [y.accT_start]
      exact hv ks hI l hl
    · refine T.same.mono fun q hq ↦ ?_
      rcases hq with (hq | hq) | hq
      exacts [.inl hq, .inr hq, hq.elim]

#guard_axioms fold_claims

end

end ProverAsm.Bus.X64.Table
