module

public import ProverAsm.Bus.X64.Products.Slots.Tramp.Confined
public import ProverAsm.Bus.X64.Products.Slots.Tramp.FamsJob
public import ProverAsm.Bus.X64.Products.Slots.Tramp.VMsgJob
public import ProverAsm.Bus.X64.Products.Slots.Tramp.VFoldJob
import ProverAsm.Heavy

/-!
# The four slot jobs, confined

`rms_runIn`, `fams_runIn`, `vmsg_runIn`, `vfold_runIn`: each trampoline with its closure placed meets its confined contract (`slot_runIn`), for the stacks of the
sequential jobs. A call of `memcpy` or `memset` is one step of a claim (`memcpyW_claim`), so no contract of the C library is asked, and no claim stops.
`fams_split`, `vfold_split`: different tasks write different bytes, as `SlotRunIn.dispatch` asks.
-/

namespace ProverAsm.Bus.X64.Products.Tramp

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Runtime.X64 ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Gkr LeanVM.Parameters

public section

/-! ## The tasks' outputs -/

/-- **Different tasks' rows are apart.** -/
theorem fams_split {r : E} {eq : SplitEq} {values : Array E} {rows pairs : Nat} {identity identityPairs : List (Nat × Nat)} {dst : BitVec 64}
    (hp : pairs = (rows + 1) / 2) (hnw : NoWrap dst (24 * (4 * rows))) :
    OutsSplit ((pairs + 15) / 16) fun i ↦ [famsOut dst r eq values rows pairs identity identityPairs i] := by
  rintro i hi j hj hne q ⟨x, hx, hqx⟩ ⟨z, hz, hqz⟩
  rw [List.mem_singleton] at hx hz
  subst hx hz
  have h1 := mul_le_of_lt_ceil (R := 16) (by decide) hi
  have h2 := mul_le_of_lt_ceil (R := 16) (by decide) hj
  unfold NoWrap at hnw
  simp only [famsOut, size_famsTask] at hqx hqz
  exact apart_off hnw (by omega) (by omega) (by omega) hqx hqz

/-- No task is twice in the list. -/
private theorem vfoldTasks_nodup (nOut : Nat → Nat) : (vfoldTasks nOut).Nodup := by
  unfold vfoldTasks
  rw [List.nodup_flatMap]
  refine ⟨fun t _ ↦ List.nodup_range.map fun a b h ↦ ?_, List.nodup_range.imp fun {t t'} h ↦ ?_⟩
  · simp only [Prod.mk.injEq, true_and] at h
    omega
  · intro x hx hx'
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, e⟩ := List.mem_map.mp hx'
    exact h (Prod.mk.inj e).1.symm

/-- A group's task is the one whose 32 groups it is in. -/
private theorem vfoldGroups_task {inputs : Fin 3 → Vertical.Input} {i : Nat} (hi : i < (vfoldTasks (vNOut inputs)).length) {j : Fin 3 × Nat}
    (h : j ∈ vfoldGroups inputs i) : (vfoldTasks (vNOut inputs))[i] = (j.1.val, 32 * (j.2 / 32)) := by
  have hm := List.getElem_mem hi
  unfold vfoldTasks at hm
  obtain ⟨t, -, ht⟩ := List.mem_flatMap.mp hm
  obtain ⟨k, -, hk⟩ := List.mem_map.mp ht
  unfold vfoldGroups at h
  have e : (vfoldTasks (vNOut inputs)).getD i (0, 0) = (t, 32 * k) := by
    rw [List.getD, List.getElem?_eq_getElem hi]; exact hk.symm
  rw [show (vfoldTasks (vNOut inputs))[i] = (t, 32 * k) from hk.symm]
  simp only [e] at h
  split at h
  · simp only [List.mem_map, List.mem_filter, List.mem_range'_1, Vertical.TASK] at h
    obtain ⟨g, ⟨⟨h1, h2⟩, _⟩, rfl⟩ := h
    simp only [Prod.mk.injEq, true_and]
    omega
  · exact absurd h List.not_mem_nil

/-- **Different tasks' groups are apart**, where the trees' outputs are. -/
theorem vfold_split {inputs : Fin 3 → Vertical.Input} {dst : Fin 3 → BitVec 64} (hnw : ∀ t : Fin 3, NoWrap (dst t) (1536 * Vertical.nOutOf inputs t))
    (hap : ∀ t t', t ≠ t' → ∀ q, InRange (dst t) (1536 * Vertical.nOutOf inputs t) q → ¬ InRange (dst t') (1536 * Vertical.nOutOf inputs t') q) :
    OutsSplit (vfoldTasks (vNOut inputs)).length fun i ↦ (vfoldGroups inputs i).map (vfoldOut dst) := by
  rintro i hi j hj hne q ⟨x, hx, hqx⟩ ⟨z, hz, hqz⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
  have ga := vfoldGroups_lt ha
  have gb := vfoldGroups_lt hb
  have le : ∀ {c : Fin 3 × Nat}, c.2 < Vertical.nOutOf inputs c.1 → 1536 * c.2 + 1536 ≤ 1536 * Vertical.nOutOf inputs c.1 := fun h ↦ by omega
  have ta := vfoldGroups_task hi ha
  have tb := vfoldGroups_task hj hb
  simp only [vfoldOut] at hqx hqz
  by_cases ht : a.1 = b.1
  · have h2 : a.2 ≠ b.2 := fun h ↦ hne ((vfoldTasks_nodup _).getElem_inj_iff.mp (ta.trans ((show _ = (b.1.val, 32 * (b.2 / 32)) by rw [ht, h]).trans tb.symm)))
    have l1 := le ga
    rw [ht] at hqx l1
    exact apart_off (hnw b.1) l1 (le gb) (by omega) hqx hqz
  · exact hap _ _ ht q (inRange_of_off (hnw a.1) (le ga) hqx) (inRange_of_off (hnw b.1) (le gb) hqz)

/-! ## The jobs -/

variable [Host] {k S S' : Nat} {rt : Runtime} {cell : BitVec 64}

/-- **`round_message_scalar`'s job, confined**, with the stacks of `rms_jobSpec`. -/
theorem rms_runIn {kr : Nat} (hp : Placed RmsCode.rmsCode.code k) (hb : rt.budget ≤ S') (hS : S' + fr 3 ≤ S)
    (hpr : Placed ProverX64V3Clmul.Bus.RoundMessageScalarClosure1.code kr) (hSr : 728 ≤ S') : RmsRunIn rt S cell := by
  intro y vt R fullPairs identity eq values inputs hst hk hsort hlo h8 hR0 hR hsz hcov
  refine slot_runIn (tc := RmsCode.rmsCode) (Q := fun _ _ ↦ True) hp RmsCode.rmsCode_entry hb (by rw [RmsCode.rmsCode_m3]; exact hS)
    (by rw [hst, RmsCode.rmsCode_stride]) (by rw [hk, RmsCode.rmsCode_m3]) (fun Wr ↦ ?_) (outsOk_none _ _ _ _ fun _ ↦ by rw [hk]; exact List.length_ofFn)
  rw [RmsCode.rmsCode_cl]
  exact rms_taskSpec (Rms.rms_specW hpr hSr) hk hR0 hR hsz hsort hlo h8 hcov

/-- **`fold_and_message_scalar`'s job, confined**, with the stacks of `fams_jobSpec`. -/
theorem fams_runIn {kf : Nat} (hp : Placed FamsCode.famsCode.code k) (hb : rt.budget + 3840 ≤ S') (hS : S' + fr 3 ≤ S)
    (hpf : Placed ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0.code kf) : FamsRunIn rt S cell := by
  intro y vt pairs rows identity values r identityPairs eq dst inputs hst hk hsort hsortP hdst hlo hpr hr hsz hnw hcov
  refine slot_runIn (tc := FamsCode.famsCode) hp FamsCode.famsCode_entry (S' := S') (by omega) (by rw [FamsCode.famsCode_m3]; exact hS)
    (by rw [hst, FamsCode.famsCode_stride]) (by rw [hk, FamsCode.famsCode_m3]) (fun Wr ↦ ?_) (fams_outsOk hk hpr hnw)
  rw [FamsCode.famsCode_cl]
  exact fams_taskSpec (Fams.fams_specW hpf (memcpyW_claim (Nat.le_refl _)) hb) hk hsz hsort hsortP hdst hlo hpr hr hcov

/-- **`vertical::message`'s job, confined**, with the stacks of `vmsg_jobSpec`. -/
theorem vmsg_runIn {kv kl : Nat} (hp : Placed VMsgCode.vmsgCode.code k) (hb : rt.budget + 5816 ≤ S') (hS : S' + fr 3 ≤ S)
    (hpv : Placed ProverX64V3Clmul.Bus.MessageClosure0.code kv) (hpl : Placed ProverX64V3Clmul.Bus.MessageFlush.code kl) : VMessageRunIn rt S cell := by
  intro y vt values ones eq inputs hst hk hsz hfit hsort hlo
  refine slot_runIn (tc := VMsgCode.vmsgCode) (Q := fun _ _ ↦ True) hp VMsgCode.vmsgCode_entry (S' := S') (by omega) (by rw [VMsgCode.vmsgCode_m3]; exact hS)
    (by rw [hst, VMsgCode.vmsgCode_stride]) (by rw [hk, VMsgCode.vmsgCode_m3]) (fun Wr ↦ ?_)
    (outsOk_none _ _ _ _ fun _ ↦ by rw [hk]; exact List.length_ofFn)
  rw [VMsgCode.vmsgCode_cl]
  exact vmsg_taskSpec (VMessage.vmessage_specW hpv (memcpyW_claim (Nat.le_refl _)) hb (Flush.flush_specW hpl 0) (by omega)) hk hsz hfit hsort hlo

/-- **`vertical::fold`'s job, confined**, with the stacks of `vfold_jobSpec`. -/
theorem vfold_runIn {kv kl : Nat} (hp : Placed VFoldCode.vfoldCode.code k) (hb : rt.budget + 8888 ≤ S') (hS : S' + fr 9 ≤ S)
    (hpv : Placed ProverX64V3Clmul.Bus.FoldClosure4.code kv) (hpl : Placed ProverX64V3Clmul.Bus.MessageFlush.code kl) :
    VFoldRunIn VFold.groupEnc rt S cell := by
  intro y vt inputs r eq dst inp hst hk hnw hdst hfit hok hlo
  refine slot_runIn (tc := VFoldCode.vfoldCode) hp VFoldCode.vfoldCode_entry (S' := S') (by omega) (by rw [VFoldCode.vfoldCode_m3]; exact hS)
    (by rw [hst, VFoldCode.vfoldCode_stride]) (by rw [hk, VFoldCode.vfoldCode_m3]) (fun Wr ↦ ?_) (vfold_outsOk VFold.groupEnc hk hnw)
  rw [VFoldCode.vfoldCode_cl]
  exact vfold_taskSpec (VFold.vfold_specW hpv (memcpyW_claim (Nat.le_refl _)) hb (memsetW_claim (Nat.le_refl _)) hb (Flush.flush_specW hpl 0) (by omega))
    hk hdst hfit hok hlo

end

#guard_axioms fams_split
#guard_axioms vfold_split
#guard_axioms rms_runIn
#guard_axioms fams_runIn
#guard_axioms vmsg_runIn
#guard_axioms vfold_runIn

end ProverAsm.Bus.X64.Products.Tramp
