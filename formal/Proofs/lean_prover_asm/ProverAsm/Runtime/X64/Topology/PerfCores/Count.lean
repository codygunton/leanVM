module

public import ProverAsm.Runtime.X64.Topology.PerfCores.Affinity
public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public meta import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public import Bridge.ProverAsm.Statement.Runtime.Setup
public meta import Bridge.ProverAsm.Statement.Runtime.Setup
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.X64.Topology.PerfCores.WalkState
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.WalkState
public import ProverAsm.Runtime.X64.Topology.PerfCores.IoErr
public import ProverAsm.Runtime.X64.Topology.PerfCores.State
import all Kraken.X64.Semantics

/-!
# `perf_cores`: the affinity count

From directive `526`, with the cgroup file's buffer live and the quota in R13, to `637` with no live block and a count
of at least `1` in R14 (`count_run`): the quota is raised to `1` first, the affinity's count is not `0` where
it is used, and `sysconf`'s `0` or error counts as `1`.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (scratch_iff)
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

@[expose] public section

/-- **The count's end**: no live block, the count in R14. -/
def Counted [Host] (rt : Runtime) (S k : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
    (st : MachineState) : Prop :=
  Back rt S k σ0 tb R m0 [] 637 [] st ∧ 1 ≤ (reg st.data .r14).toNat ∧ (reg st.data .r14).toNat < 2 ^ 64

end

set_option Elab.async false

sym_walk w524 := run code jumpTargets [526] 524 frameS
sym_walk w526 := run code jumpTargets [531] 526 (slotS "free")
sym_walk w531 := run code jumpTargets [557] 531 (slotS "sched_getaffinity")
sym_walk w544 := run code jumpTargets [546, 557] 544 frameS
sym_walk w546 := run code jumpTargets [557] 546 (slotS "sysconf")
sym_walk w550 := run code jumpTargets [612, 616, 626] 550 frameS
sym_walk w612 := run code jumpTargets [637] 612 frameS
sym_walk w616 := run code jumpTargets [626] 616 (slotS "__errno_location")
sym_walk w618 := run code jumpTargets [626] 618
  (wst [840, 8, 4] [2] [(.rsp, .ptr 0 8)] [(hrkOsFunctions, 1)] [] [((.reg .rax), 2, 0)])
sym_walk w626 := run code jumpTargets [635, 637] 626 frameS


public section

/-- What the count's run reaches: a count, or an end. -/
@[expose] def CountEnd [Host] (rt : Runtime) (S k : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
    (st : MachineState) : Prop := Counted rt S k σ0 tb R m0 st ∨ TopoOut rt st

section
variable [Host] {rt : Runtime} {S S' k : Nat} {σ0 σ : RtState} {tb : BitVec 64} {R L : List Blk} {m0 : MachineData}
  {ex : List (Nat × BitVec 64)} {st : MachineState}

/-- The error arm's end: the error is dropped, the count is `1`. -/
theorem e626_run (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S)
    (hC : Cr rt S σ0 tb R m0 8 σ [] [] st.data)
    (ht : (reg st.data .rax).toNat % 4 ≠ 1) (hpc : st.pc = Host.addrOf (k + 626)) :
    Eventually (step1 Host.exe) (Counted rt S k σ0 tb R m0) st := by
  have h1 : ∀ st' : MachineState, reg st'.data .r14 = 1#64 → 1 ≤ (reg st'.data .r14).toNat ∧
      (reg st'.data .r14).toNat < 2 ^ 64 := fun st' h ↦ by rw [h]; decide
  exact Cr.step0 (j := 0) (ex' := []) hp w626 he hS hC hpc (by decide +kernel) ⟨hC.fr.rsp, trivial⟩ trivial []
    (by decide +kernel) rfl (fun _ h ↦ h) (by decide +kernel)
    ⟨fun st' h ↦ .done _ ⟨⟨h.pc, σ, h.cr 8 rfl⟩, h1 st' (h.hm.regs .r14 _ rfl)⟩,
      fun st' h ↦ .done _ ⟨⟨h.pc, σ, h.cr 8 rfl⟩, h1 st' (h.hm.regs .r14 _ rfl)⟩,
      fun st' h ↦ absurd (boxed h.hc.2.1 h.hc.1) ht, trivial⟩

/-- The error arm: `errno` and `OS_FUNCTIONS`. -/
theorem e616_run (hp : NativeRustcX64.Placed code k) {e : BitVec 64} (hes : ErrnoLocationSpec rt S' e) (he : Ent rt S σ0 tb m0)
    (hS : fsz + S' ≤ S) (hC : Cr rt S σ0 tb R m0 8 σ [] [] st.data) (hpc : st.pc = Host.addrOf (k + 616)) :
    Eventually (step1 Host.exe) (Counted rt S k σ0 tb R m0) st := by
  have hS1 : fsz ≤ S := by omega
  obtain ⟨hs1, hs2⟩ := he.errno_slot hC.body
  refine Cr.step (j := 618) (ex' := []) hp w616 he hS1 hC [] [(gotAddr "__errno_location", 8)] hpc (by decide +kernel)
    rfl
    ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by rw [List.nil_append, List.mem_singleton] at hr; subst hr; exact hs1) .nil
    (fun _ h ↦ nomatch h) ⟨hC.fr.rsp, trivial⟩ ⟨rfl, trivial⟩ (fun w hw ↦ ?_) trivial trivial [(0, 0, 8)]
    (by decide +kernel) rfl (fun _ h ↦ h) (by decide +kernel) (fun _ h ↦ nomatch h) ⟨fun st1 h ↦ ?_, trivial⟩
  · rw [List.mem_singleton] at hw
    subst hw
    refine WordAt.bytes ?_
    show WordAt _ (gotAddr "__errno_location" + 0#64) 8 _
    rw [BitVec.add_zero]
    exact hs2
  have hC1 := h.cr 0 rfl
  have hcp := hC1.callPre he hS
  refine Eventually.bind (Spec.apply (hes σ) h.pc.1 hcp) fun st2 ⟨g1, g2, g3, g4, ⟨g5, g6, g7⟩, g8⟩ ↦ ?_
  have hC2 := hC1.call he hS (eff_scratch hcp g3 g8) g2 (L' := []) (.refl _) (fun _ h ↦ h.elim) (ex' := [])
    (fun _ h ↦ h) (by decide +kernel) fun _ _ _ _ h ↦ h
  have hst : ∀ i < 4, ¬ scratchRet m0 S (reg st2.data .rax + BitVec.ofNat 64 i) := fun i hi hq ↦ by
    rw [g4] at hq
    exact zone_off_stack he.pre no_blk hq (hC2.body.own _ (g7 i hi))
  have hwE : Win S m0 st2.data (reg st2.data .rax, 4) :=
    ⟨Nat.succ_pos 3, by rw [g4]; exact g5, by rw [g4]; exact g6, hst⟩
  have hwO := he.osf_win hC2.body.kept
  refine Cr.step (j := 0) (ex' := []) hp w618 he hS1 hC2 [((Kraken.label! hrkOsFunctions).toBitVec, 8)]
    [(reg st2.data .rax, 4)] (g1.trans h.pc.2) (by decide +kernel) rfl ⟨rfl, rfl, rfl, trivial⟩ (fun r hr ↦ ?_)
    (List.pairwise_singleton _ _) (fun w hw r hr ↦ ?_) ⟨hC2.fr.rsp, trivial⟩ ⟨rfl, trivial⟩ (fun _ h ↦ nomatch h)
    ⟨(BitVec.add_zero _).symm, trivial⟩ trivial [(1, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h)
    (by decide +kernel) (fun w hw p hp ↦ ?_) ⟨fun st3 h3 ↦ ?_, fun st3 h3 ↦ ?_, trivial⟩
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hwO
    · exact hwE
  · rw [List.mem_singleton] at hw hr
    subst hw hr
    refine apart_of_off (Nat.succ_pos 7) (Nat.succ_pos 3) hwO.2.2.1 hwE.2.2.1 fun i hi hq ↦ ?_
    obtain ⟨j, hj, hq⟩ := inRange_off hq
    have ho := (he.wr.1 _ (.inr (.inl (inRange_at hwO.2.2.1 hi)))).2
    refine ho (hC2.body.own _ ?_)
    rw [hq, g4]
    exact g7 j hj
  · rw [List.mem_singleton] at hw
    subst hw
    exact .inl (he.osf_ok hp)
  all_goals
    refine e626_run hp he hS1 (h3.cr 8 rfl) ?_ h3.pc
    rw [show reg st3.data .rax = _ from h3.hm.regs .rax _ rfl, tag_code]
    decide

/-- The minimum with the quota. -/
theorem e612_run (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S)
    (hC : Cr rt S σ0 tb R m0 8 σ [] [] st.data)
    (h13 : 1 ≤ (reg st.data .r13).toNat) (h14 : 1 ≤ (reg st.data .r14).toNat)
    (hlt : (reg st.data .r14).toNat < 2 ^ 64) (hpc : st.pc = Host.addrOf (k + 612)) :
    Eventually (step1 Host.exe) (Counted rt S k σ0 tb R m0) st := by
  refine Cr.step0 (j := 0) (ex' := []) hp w612 he hS hC hpc (by decide +kernel) ⟨hC.fr.rsp, trivial⟩ trivial []
    (by decide +kernel) rfl (fun _ h ↦ h) (by decide +kernel)
    ⟨fun st' h ↦ .done _ ⟨⟨h.pc, σ, h.cr 8 rfl⟩, ?_⟩, trivial⟩
  rw [show reg st'.data .r14 = _ from h.hm.regs .r14 _ rfl, Sym.eval]
  cases hc : (SBool.cmp .ult .W64 (.reg .r13) (.reg .r14)).eval (cenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec)
  · exact ⟨h14, hlt⟩
  · exact ⟨h13, Nat.lt_trans (lt64 hc) hlt⟩

/-- `sysconf`. -/
theorem e546_run (hp : NativeRustcX64.Placed code k) {e : BitVec 64} (hes : ErrnoLocationSpec rt S' e) (hsy : SysconfSpec rt S')
    (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) (hC : Cr rt S σ0 tb R m0 8 σ [] [] st.data)
    (h13 : 1 ≤ (reg st.data .r13).toNat) (hpc : st.pc = Host.addrOf (k + 546)) :
    Eventually (step1 Host.exe) (CountEnd rt S k σ0 tb R m0) st := by
  have hS1 : fsz ≤ S := by omega
  have hl : "sysconf" ∈ topoLibcSyms := by simp [topoLibcSyms]
  refine Cr.step (j := 550) (ex' := []) hp w546 he hS1 hC [] [(gotAddr "sysconf", 8)] hpc (by decide +kernel) rfl
    ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by
      rw [List.nil_append, List.mem_singleton] at hr; subst hr
      exact he.img_win hC.body.kept (slot_img hl) (Nat.succ_pos 7)) .nil
    (fun _ h ↦ nomatch h) ⟨hC.fr.rsp, trivial⟩ ⟨rfl, trivial⟩ (fun w hw ↦ ?_) trivial trivial [(0, 0, 8)]
    (by decide +kernel) rfl (fun _ h ↦ h) (by decide +kernel) (fun _ h ↦ nomatch h) ⟨fun st1 h ↦ ?_, trivial⟩
  · rw [List.mem_singleton] at hw
    subst hw
    exact he.libc_known hC.body hl
  have hC1 := h.cr 0 rfl
  refine CallSpec.go (hsy σ) h.pc.1 ⟨hC1.callPre he hS, congrArg BitVec.toNat (h.hm.regs .rdi _ rfl)⟩ (fun _ ↦ .inr)
    fun st2 ⟨g1, g2, g3⟩ ↦ ?_
  obtain ⟨σ', ef⟩ := g3.eff
  have hC2 := hC1.call he hS ef g2 (L' := []) (.refl _) (fun _ h ↦ h.elim) (ex' := [])
    (fun _ h ↦ h) (by decide +kernel) fun _ _ _ _ h ↦ h
  have h13' : 1 ≤ (reg st2.data .r13).toNat := by
    rw [show reg st2.data .r13 = reg st1.data .r13 from ef.post.1.1 .r13 rfl,
      show reg st1.data .r13 = reg st.data .r13 from h.hm.regs .r13 _ rfl]
    exact h13
  refine Cr.step0 (j := 0) (ex' := []) hp w550 he hS1 hC2 (g1.trans h.pc.2) (by decide +kernel) ⟨hC2.fr.rsp, trivial⟩
    trivial [] (by decide +kernel) rfl (fun _ h ↦ h) (by decide +kernel)
    ⟨fun st3 h3 ↦ (e616_run hp hes he hS (h3.cr 8 rfl) h3.pc).mono fun _ h ↦ .inl h, fun st3 h3 ↦ ?_, fun st3 h3 ↦ ?_, trivial⟩
  · refine Eventually.mono (p := Counted rt S k σ0 tb R m0) ?_ fun _ h ↦ .inl h
    have h0 := ne64 (not_true h3.hc.1)
    have e14 : reg st3.data .r14 = reg st2.data .rax := h3.hm.regs .r14 _ rfl
    refine e612_run hp he hS1 (h3.cr 8 rfl) ?_ ?_ ?_ h3.pc
    · rw [show reg st3.data .r13 = reg st2.data .r13 from h3.hm.regs .r13 _ rfl]
      exact h13'
    · rw [e14]
      exact Nat.pos_of_ne_zero fun h ↦ h0 (BitVec.eq_of_toNat_eq h)
    · exact (reg st3.data .r14).isLt
  · refine Eventually.mono (p := Counted rt S k σ0 tb R m0) (e626_run hp he hS1 (h3.cr 8 rfl) ?_ h3.pc) fun _ h ↦ .inl h
    rw [show reg st3.data .rax = (Kraken.label! ".Lanon.d74135bdccc798679365a46b1d65ca28.446").toBitVec from
      h3.hm.regs .rax _ rfl, he.img.2.2.2.2.2.2.1 _ (by simp [topoMessages])]
    decide

/-- From the freed buffer: the affinity's mask, its count, or `sysconf`. -/
theorem e531_run (hp : NativeRustcX64.Placed code k) {e : BitVec 64} (hes : ErrnoLocationSpec rt S' e) (hsy : SysconfSpec rt S')
    (haf : SchedGetaffinitySpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hC : Cr rt S σ0 tb R m0 8 σ [] [] st.data) (hpc : st.pc = Host.addrOf (k + 531)) :
    Eventually (step1 Host.exe) (CountEnd rt S k σ0 tb R m0) st := by
  have hS1 : fsz ≤ S := by omega
  have hfz : fsz = 832 := rfl
  have hl : "sched_getaffinity" ∈ topoLibcSyms := by simp [topoLibcSyms]
  refine Cr.step (j := 544) (ex' := []) hp w531 he hS1 hC [] [(gotAddr "sched_getaffinity", 8)] hpc (by decide +kernel)
    rfl ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by
      rw [List.nil_append, List.mem_singleton] at hr; subst hr
      exact he.img_win hC.body.kept (slot_img hl) (Nat.succ_pos 7)) .nil
    (fun _ h ↦ nomatch h) ⟨hC.fr.rsp, trivial⟩ ⟨rfl, trivial⟩ (fun w hw ↦ ?_) trivial trivial [(0, 0, 8), (0, 328, 456)]
    (by decide +kernel) rfl (fun _ h ↦ h) (by decide +kernel) (fun _ h ↦ nomatch h) ⟨fun st1 h ↦ ?_, trivial⟩
  · rw [List.mem_singleton] at hw
    subst hw
    exact he.libc_known hC.body hl
  have hC1 := h.cr 0 rfl
  have hdx : reg st1.data .rdx = fr fsz m0 + BitVec.ofNat 64 328 := h.hm.regs .rdx _ rfl
  have hsi : (reg st1.data .rsi).toNat = 128 := congrArg BitVec.toNat (h.hm.regs .rsi _ rfl)
  have h13 : 1 ≤ (reg st1.data .r13).toNat := by
    have e1 := h.hm.regs .r13 _ rfl
    rw [show reg st1.data .r13 = _ from e1]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    cases hc : (SBool.cmp .ult .W64 (.reg .r13) (.lit 1)).eval
      (cenv m0 [] [(gotAddr "sched_getaffinity", 8)] st.data (Host.addrOf (k + 544)).toBitVec)
    · have h2 : 1 ≤ (reg st.data .r13).toNat := le64 hc
      rw [show (if false = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = 0#64 from rfl, BitVec.add_zero]
      exact h2
    · have h2 : (reg st.data .r13).toNat < 1 := lt64 hc
      have h3 : reg st.data .r13 = 0#64 := BitVec.eq_of_toNat_eq (Nat.lt_one_iff.mp h2)
      show 1 ≤ (reg st.data .r13 + BitVec.ofNat 64 1).toNat
      rw [h3]
      decide
  have hout := hC1.outOk he hS (o := 328) (n := 128) (by decide) (by decide)
  refine CallSpec.go (haf σ) h.pc.1 ⟨hC1.callPre he hS, by rw [hdx, hsi]; exact hout.1,
    by rw [hdx, hsi]; exact hout.2⟩ (fun _ ↦ .inr) fun st2 ⟨g1, g2, g3⟩ ↦ ?_
  obtain ⟨σ', ef⟩ := g3.eff
  rw [hdx, hsi] at ef
  have hfb : ∀ i < fsz + 8, (fr fsz m0 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - fsz + i :=
    fun i hi ↦ fr_off he.stk hS1 hi
  have hb1 := he.stk.1
  have hb2 := he.stk.2.1
  have hC2 := hC1.call he hS ef g2 (L' := []) (.refl _) (fun p hp' ↦ by
      obtain ⟨i, hi, rfl⟩ := inRange_off hp'
      refine .inl (he.scr_ok ((scratch_iff hb1).mpr ?_))
      rw [addr_add, hfb _ (by omega)]
      omega) (ex' := []) (fun _ h ↦ h) (by decide +kernel) fun o ho i hi hq ↦ by
      have h1 : o = 784 ∨ o = 792 ∨ o = 800 ∨ o = 808 ∨ o = 816 ∨ o = 824 ∨ o = 832 := by simpa [kept] using ho
      have h2 := (Sym.inRange_iff hout.1.2.1).mp hq
      rw [hfb _ (by omega), hfb _ (by omega)] at h2
      omega
  have h13' : 1 ≤ (reg st2.data .r13).toNat := by
    rw [show reg st2.data .r13 = reg st1.data .r13 from ef.post.1.1 .r13 rfl]
    exact h13
  refine Cr.step0 (j := 0) (ex' := []) hp w544 he hS1 hC2 (g1.trans h.pc.2) (by decide +kernel) ⟨hC2.fr.rsp, trivial⟩
    trivial [] (by decide +kernel) rfl (fun _ h ↦ h) (by decide +kernel)
    ⟨fun st3 h3 ↦ ?_, fun st3 h3 ↦ e546_run hp hes hsy he hS (h3.cr 8 rfl)
      (by rw [show reg st3.data .r13 = reg st2.data .r13 from h3.hm.regs .r13 _ rfl]; exact h13') h3.pc, trivial⟩
  have hC3 := h3.cr 8 rfl
  have hrsp : reg st3.data .rsp + BitVec.ofNat 64 320 = fr fsz m0 + BitVec.ofNat 64 328 := by
    rw [show reg st3.data .rsp = fr fsz m0 + BitVec.ofNat 64 8 from hC3.fr.rsp, addr_add]
  have h13'' : 1 ≤ (reg st3.data .r13).toNat := by
    rw [show reg st3.data .r13 = reg st2.data .r13 from h3.hm.regs .r13 _ rfl]
    exact h13'
  refine Eventually.bind (affinity_run hp (by
      rw [hrsp]
      exact hC3.frameRd he hS1 (by decide))
    (he.own_rd hC3.body.kept (by simp [topoImageOwn])) (he.own_rd hC3.body.kept (by simp [topoImageOwn]))
      he.img.2.2.2.2.2.1 h3.pc) fun st4 ⟨hk, h4⟩ ↦ ?_
  have hC4 := hC3.kp hk rfl
  have h13''' : 1 ≤ (reg st4.data .r13).toNat := by rw [hk.regs .r13 rfl]; exact h13''
  rcases h4 with h4 | ⟨h4, h5, h6⟩
  · exact e546_run hp hes hsy he hS hC4 h13''' h4
  · exact (e612_run hp he hS1 hC4 h13''' h5 h6 h4).mono fun _ h ↦ .inl h

/-- **The affinity count**, from directive `526`: the cgroup file's buffer is live. -/
theorem count_run (hp : NativeRustcX64.Placed code k) {e : BitVec 64} (hes : ErrnoLocationSpec rt S' e) (hsy : SysconfSpec rt S')
    (haf : SchedGetaffinitySpec rt S') (hfr : FreeSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    {cap p : BitVec 64} (hC : Cr rt S σ0 tb R m0 8 σ (bufBlk p cap.toNat) [(112, cap), (120, p)] st.data)
    (hpc : st.pc = Host.addrOf (k + 526)) : Eventually (step1 Host.exe) (CountEnd rt S k σ0 tb R m0) st := by
  have hS1 : fsz ≤ S := by omega
  have hl : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  have hcap : (Sym.load 0 112 8).eval (cenv m0 [] [(gotAddr "free", 8)] st.data (Host.addrOf (k + 531)).toBitVec) =
    cap :=
    hC.fr.load (List.mem_append_left _ (by simp))
  have hptr : (Sym.load 0 120 8).eval (cenv m0 [] [(gotAddr "free", 8)] st.data (Host.addrOf (k + 531)).toBitVec) = p :=
    hC.fr.load (List.mem_append_left _ (by simp))
  refine Cr.step (j := 531) (ex' := []) hp w526 he hS1 hC [] [(gotAddr "free", 8)] hpc (by decide +kernel) rfl
    ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by
      rw [List.nil_append, List.mem_singleton] at hr; subst hr
      exact slot_win he.pre hC.body.at_ hl) .nil
    (fun _ h ↦ nomatch h) ⟨hC.fr.rsp, trivial⟩ ⟨rfl, trivial⟩ (fun w hw ↦ ?_) trivial trivial [(0, 0, 8)]
    (by decide +kernel) rfl (fun _ h ↦ nomatch h) (by decide +kernel) (fun _ h ↦ nomatch h)
    ⟨fun st1 h ↦ ?_, fun st1 h ↦ ?_, trivial⟩
  · rw [List.mem_singleton] at hw
    subst hw
    exact slot_known hC.body.at_ hl
  · have h0 : cap = 0 := hcap.symm.trans (of_decide_eq_true (eq64.symm.trans h.hc.1))
    have hC1 := h.cr 8 rfl
    rw [show bufBlk p cap.toNat = [] from ite_eq_left (by rw [h0]; rfl)] at hC1
    exact e531_run hp hes hsy haf he hS hC1 h.pc
  · have h0 : cap ≠ 0 := fun h0 ↦ of_decide_eq_false (eq64.symm.trans h.hc.1) (hcap.trans h0)
    have hL : bufBlk p cap.toNat = [(p, cap.toNat)] := ite_eq_right fun h1 ↦ h0 (BitVec.eq_of_toNat_eq h1)
    refine Eventually.bind ((h.cr 0 rfl).free hfr he hS h.pc ((h.hm.regs .rdi _ rfl).trans hptr) (n := cap.toNat)
      (L' := []) (by rw [hL]; exact .refl _) (by decide +kernel)) fun st2 ⟨⟨g1, σ', hC2⟩, _⟩ ↦ ?_
    exact e531_run hp hes hsy haf he hS hC2 g1

end

end

end ProverAsm.Runtime.Topo.PerfCores
