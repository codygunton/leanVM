module

public import ProverAsm.Runtime.LibcWitness.Cut.Basic
import ProverAsm.Heavy

/-!
# One body for `memmove` and `memcpy`, in a library in pieces

HELD, a pilot. Written by `w1l-standin/cut.py` from main's proofs: only the places of the blocks are other ones (`LibAt`).
-/

namespace ProverAsm.Runtime.LibcWitness.Cut

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

public section

variable [Host] {κ : Nat → Nat} {B S : Nat} {N : Names}

/-- From `libcw_mm_done` with the whole range copied: `retq`. -/
theorem mm_finish (hp : LibAt N κ) {m : MachineData} (hpre : MemmovePre S m)
    {st : MachineState} (hpc : st.pc = Host.addrOf (κ 8)) (hr : Regs m st.data)
    (hc : Copied m st.data.dmem 0 (reg m .rdx).toNat) :
    Eventually (step1 Host.exe) (MPost m) st := by
  obtain ⟨hstk, -, -, hnd, -, hsp⟩ := hpre
  unfold NoWrap at hnd
  unfold Apart at hsp
  have hslot : ∀ i < 8, st.data.dmem.get? (rspOf m + BitVec.ofNat 64 i) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 i) := fun i hi =>
    hc.same _ (by rw [toNat_add_ofNat _ _ (by have := hstk.2.1; omega)]; omega)
  refine Eventually.mono (ret_then (blk hp rfl (by simp [mm8])) e_mm8 rfl rfl rfl (by decide) hpc
    (stackOk_zero hstk) hr.rsp hslot) fun st' ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h4.trans hr.rax, ?_⟩
  obtain ⟨hb, hs⟩ := hc.post hnd
  exact ⟨by rw [h3]; exact hb, fun p hp' => by rw [h3]; exact hs p hp', hr.saved.trans h5⟩

/-- The backward loop's head with `j` bytes left. -/
structure Bwd (m : MachineData) (κ : Nat → Nat) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (κ 3)
  regs : Regs m st.data
  rcx : (reg st.data .rcx).toNat = j
  le : j ≤ (reg m .rdx).toNat
  copied : Copied m st.data.dmem j (reg m .rdx).toNat

/-- The forward loop's head after `j` bytes. -/
structure Fwd (m : MachineData) (κ : Nat → Nat) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (κ 6)
  regs : Regs m st.data
  rcx : (reg st.data .rcx).toNat = j
  le : j ≤ (reg m .rdx).toNat
  copied : Copied m st.data.dmem 0 j

/-- **One byte backward**. -/
theorem bwd_step (hp : LibAt N κ) {m : MachineData} (hpre : MemmovePre S m)
    (hlt : (reg m .rsi).toNat < (reg m .rdi).toNat) {j : Nat} {st : MachineState}
    (hI : Bwd m κ j st) :
    Eventually (step1 Host.exe) (fun st' => MPost m st' ∨ ∃ j' < j, Bwd m κ j' st') st := by
  have hpre' := hpre
  obtain ⟨-, hmd, -, hnd, hns, -⟩ := hpre'
  unfold NoWrap at hnd hns
  refine run0 hp rfl (by simp [mm3]) e_mm3 (fun _ h => nomatch h) hI.pc fun st1 hm1 hpc1 => ?_
  obtain ⟨hr1, hd1⟩ := hI.regs.run0 hm1 rfl rfl rfl rfl rfl (by decide)
  have hpc1 := pc_cond (P := j = 0) hpc1 (by
    rw [eval_test_self, toNat_eq_iff]
    simp [Sym.eval, hI.rcx])
  by_cases hj : j = 0
  · subst hj
    rw [ite_eq_left rfl, lbl hp (i := 8) rfl] at hpc1
    exact Eventually.mono (mm_finish hp hpre hpc1 hr1 (hd1 ▸ hI.copied)) fun _ h => .inl h
  · rw [ite_eq_right hj] at hpc1
    have hn := hI.le
    have hrcx1 : (st1.data.regs.get64 .rcx).toNat = j :=
      (congrArg BitVec.toNat (Match.reg_eq (r := .rcx) (match_nil _) hm1 rfl rfl)).trans hI.rcx
    let env := Env.ofMachine st1.data
      [(reg m .rdi + BitVec.ofNat 64 (j - 1), 1), (reg m .rsi + BitVec.ofNat 64 (j - 1), 1)]
    have hdi : (reg m .rdi + BitVec.ofNat 64 (j - 1)).toNat = (reg m .rdi).toNat + (j - 1) :=
      toNat_add_ofNat _ _ (by omega)
    have hsi : (reg m .rsi + BitVec.ofNat 64 (j - 1)).toNat = (reg m .rsi).toNat + (j - 1) :=
      toNat_add_ofNat _ _ (by omega)
    have hwf : env.WF := by
      refine Env.wf_of ⟨⟨fun i hi => ?_, ?_⟩, ⟨fun i hi => ?_, ?_⟩, trivial⟩
        (List.pairwise_pair.mpr ?_)
      · rw [Env.ofMachine_mem0, addr_add]
        exact hr1.saved.2 _ (hmd _ (by simp only at hi; omega))
      · show _ + 1 ≤ _
        omega
      · rw [Env.ofMachine_mem0, addr_add]
        exact hr1.saved.2 _ (hpre.2.2.1 _ (by simp only at hi; omega))
      · show _ + 1 ≤ _
        omega
      · show (reg m .rdi + BitVec.ofNat 64 (j - 1)).toNat + 1 ≤ (reg m .rsi + BitVec.ofNat 64 (j - 1)).toNat ∨
          (reg m .rsi + BitVec.ofNat 64 (j - 1)).toNat + 1 ≤ (reg m .rdi + BitVec.ofNat 64 (j - 1)).toNat
        rw [hdi, hsi]
        omega
    have hm : Match env sBwd st1.data := match_ofMachine ⟨rfl, rfl, trivial⟩ trivial trivial trivial
      ⟨by
        simp only [eval_ix, Env.ofMachine_regs, Env.base_ofMachine_eq, hr1.rax]
        have := ofNat_toNat_eq hrcx1
        simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some]
        rw [this]
        bv_omega,
       by
        simp only [eval_ix, Env.ofMachine_regs, Env.base_ofMachine_eq, hr1.rsi]
        have := ofNat_toNat_eq hrcx1
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
          Option.getD_some]
        rw [this]
        bv_omega, trivial⟩
    refine exec_at (blk hp rfl (by simp [mm4])) e_mm4 hwf (fun _ h => nomatch h) hpc1 hm
      fun st2 hm2 hpc2 => .done _ (.inr ⟨j - 1, by omega, ?_⟩)
    simp only [PcOk] at hpc2
    have hrcx2 : (reg st2.data .rcx).toNat = j - 1 := by
      show (st2.data.regs.get64 .rcx).toNat = _
      have h := hm2.regs .rcx _ rfl
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, env] at h
      rw [h]
      exact toNat_sub_one hrcx1 (by omega)
    have hw : st2.data.dmem.get? (reg m .rdi + BitVec.ofNat 64 (j - 1)) =
        some (srcByte m (j - 1)) := by
      have h := hm2.bytesAt_write (r := 0) (o := 0) (n := 1)
        (b := reg m .rdi + BitVec.ofNat 64 (j - 1)) (sz := 1) rfl (by omega)
        (fun i hi => findWrite_head hi) 0 (by simp)
      simp only [List.getElem_map, List.getElem_range, BitVec.add_zero] at h
      rw [h]
      congr 1
      show byteOf (UnOp.apply .trunc .W8 (UnOp.apply (.zext .W8) .W32 (env.load 1 0 1))) 0 = _
      rw [Memcpy.byteOf_movzb, byteOf_load (by decide) (by decide), Env.base_ofMachine _ _ _ _ rfl,
        Env.ofMachine_mem0, Nat.zero_add, BitVec.add_zero, hd1,
        hI.copied.src (by omega) (by omega)]
    have hout : ∀ p : BitVec 64, p.toNat ≠ (reg m .rdi).toNat + (j - 1) →
        st2.data.dmem.get? p = st.data.dmem.get? p := by
      intro p hp'
      rw [hm2.get?_mem0 hwf, Env.ofMachine_mem0, hd1]
      rintro ⟨w, hw, b, sz, hb, h1, h2⟩
      cases hw with
      | head =>
        cases hb
        dsimp only at h1 h2
        rw [hdi] at h1 h2
        omega
      | tail _ hw => cases hw
    exact ⟨hpc2.trans (lbl hp (i := 3) rfl),
      ⟨(Match.reg_eq hm hm2 rfl rfl).trans hr1.rax, (Match.reg_eq hm hm2 rfl rfl).trans hr1.rsi,
        (Match.reg_eq hm hm2 rfl rfl).trans hr1.rdx, (Match.reg_eq hm hm2 rfl rfl).trans hr1.rsp,
        hr1.saved.trans (Match.saved hm hm2 hwf rfl (by decide))⟩,
      hrcx2, by omega,
      hI.copied.extend hnd (Nat.le_refl _) hw hout (fun t h1 h2 => by omega) (by omega)⟩

/-- **One byte forward**. -/
theorem fwd_step (hp : LibAt N κ) {m : MachineData} (hpre : MemmovePre S m)
    (hlt : (reg m .rdi).toNat < (reg m .rsi).toNat) {j : Nat} {st : MachineState}
    (hI : Fwd m κ j st) :
    Eventually (step1 Host.exe)
      (fun st' => MPost m st' ∨ ∃ j' < (reg m .rdx).toNat - j, ∃ i, j' = (reg m .rdx).toNat - i ∧
        Fwd m κ i st') st := by
  have hpre' := hpre
  obtain ⟨-, hmd, -, hnd, hns, -⟩ := hpre'
  unfold NoWrap at hnd hns
  refine run0 hp rfl (by simp [mm6]) e_mm6 (fun _ h => nomatch h) hI.pc fun st1 hm1 hpc1 => ?_
  obtain ⟨hr1, hd1⟩ := hI.regs.run0 hm1 rfl rfl rfl rfl rfl (by decide)
  have hpc1 := pc_cond (P := j = (reg m .rdx).toNat) hpc1 (by
    rw [eval_cmp_eq, toNat_eq_iff]
    simp [hI.rcx, hI.regs.rdx])
  by_cases hj : j = (reg m .rdx).toNat
  · rw [ite_eq_left hj, lbl hp (i := 8) rfl] at hpc1
    have hc := hI.copied
    rw [hj] at hc
    exact Eventually.mono (mm_finish hp hpre hpc1 hr1 (hd1 ▸ hc)) fun _ h => .inl h
  · rw [ite_eq_right hj] at hpc1
    have hn : j < (reg m .rdx).toNat := by have := hI.le; omega
    have hrcx1 : (st1.data.regs.get64 .rcx).toNat = j :=
      (congrArg BitVec.toNat (Match.reg_eq (r := .rcx) (match_nil _) hm1 rfl rfl)).trans hI.rcx
    let env := Env.ofMachine st1.data
      [(reg m .rdi + BitVec.ofNat 64 j, 1), (reg m .rsi + BitVec.ofNat 64 j, 1)]
    have hdi : (reg m .rdi + BitVec.ofNat 64 j).toNat = (reg m .rdi).toNat + j :=
      toNat_add_ofNat _ _ (by omega)
    have hsi : (reg m .rsi + BitVec.ofNat 64 j).toNat = (reg m .rsi).toNat + j :=
      toNat_add_ofNat _ _ (by omega)
    have hwf : env.WF := by
      refine Env.wf_of ⟨⟨fun i hi => ?_, ?_⟩, ⟨fun i hi => ?_, ?_⟩, trivial⟩
        (List.pairwise_pair.mpr ?_)
      · rw [Env.ofMachine_mem0, addr_add]
        exact hr1.saved.2 _ (hmd _ (by simp only at hi; omega))
      · show _ + 1 ≤ _
        omega
      · rw [Env.ofMachine_mem0, addr_add]
        exact hr1.saved.2 _ (hpre.2.2.1 _ (by simp only at hi; omega))
      · show _ + 1 ≤ _
        omega
      · show (reg m .rdi + BitVec.ofNat 64 j).toNat + 1 ≤ (reg m .rsi + BitVec.ofNat 64 j).toNat ∨
          (reg m .rsi + BitVec.ofNat 64 j).toNat + 1 ≤ (reg m .rdi + BitVec.ofNat 64 j).toNat
        rw [hdi, hsi]
        omega
    have hm : Match env sFwd st1.data := match_ofMachine ⟨rfl, rfl, trivial⟩ trivial trivial trivial
      ⟨by
        simp only [eval_ix, Env.ofMachine_regs, Env.base_ofMachine_eq, hr1.rax]
        have := ofNat_toNat_eq hrcx1
        simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some]
        rw [this]
        bv_omega,
       by
        simp only [eval_ix, Env.ofMachine_regs, Env.base_ofMachine_eq, hr1.rsi]
        have := ofNat_toNat_eq hrcx1
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
          Option.getD_some]
        rw [this]
        bv_omega, trivial⟩
    refine exec_at (blk hp rfl (by simp [mm7])) e_mm7 hwf (fun _ h => nomatch h) hpc1 hm
      fun st2 hm2 hpc2 => .done _ (.inr ⟨_, by omega, j + 1, rfl, ?_⟩)
    simp only [PcOk] at hpc2
    have hrcx2 : (reg st2.data .rcx).toNat = j + 1 := by
      show (st2.data.regs.get64 .rcx).toNat = _
      have h := hm2.regs .rcx _ rfl
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, env] at h
      rw [h]
      exact Memcpy.toNat_add_lit hrcx1 (by omega)
    have hw : st2.data.dmem.get? (reg m .rdi + BitVec.ofNat 64 j) = some (srcByte m j) := by
      have h := hm2.bytesAt_write (r := 0) (o := 0) (n := 1)
        (b := reg m .rdi + BitVec.ofNat 64 j) (sz := 1) rfl (by omega)
        (fun i hi => findWrite_head hi) 0 (by simp)
      simp only [List.getElem_map, List.getElem_range, BitVec.add_zero] at h
      rw [h]
      congr 1
      show byteOf (UnOp.apply .trunc .W8 (UnOp.apply (.zext .W8) .W32 (env.load 1 0 1))) 0 = _
      rw [Memcpy.byteOf_movzb, byteOf_load (by decide) (by decide), Env.base_ofMachine _ _ _ _ rfl,
        Env.ofMachine_mem0, Nat.zero_add, BitVec.add_zero, hd1,
        hI.copied.src (by omega) (by omega)]
    have hout : ∀ p : BitVec 64, p.toNat ≠ (reg m .rdi).toNat + j →
        st2.data.dmem.get? p = st.data.dmem.get? p := by
      intro p hp'
      rw [hm2.get?_mem0 hwf, Env.ofMachine_mem0, hd1]
      rintro ⟨w, hw, b, sz, hb, h1, h2⟩
      cases hw with
      | head =>
        cases hb
        dsimp only at h1 h2
        rw [hdi] at h1 h2
        omega
      | tail _ hw => cases hw
    exact ⟨hpc2.trans (lbl hp (i := 6) rfl),
      ⟨(Match.reg_eq hm hm2 rfl rfl).trans hr1.rax, (Match.reg_eq hm hm2 rfl rfl).trans hr1.rsi,
        (Match.reg_eq hm hm2 rfl rfl).trans hr1.rdx, (Match.reg_eq hm hm2 rfl rfl).trans hr1.rsp,
        hr1.saved.trans (Match.saved hm hm2 hwf rfl (by decide))⟩,
      hrcx2, by omega,
      hI.copied.extend hnd (by omega) hw hout (fun t h1 h2 => by omega) (by omega)⟩

/-- **`memmove` meets its contract** wherever placed, in a host whose steps keep the direction
flag. -/
theorem memmove_spec (hp : LibAt N κ) (hdf : DfKept) : MemmoveSpec S := by
  refine spec_df hdf fun m hpre _ => ?_
  have hpre' := hpre
  obtain ⟨hstk, hmd, -, hnd, hns, -⟩ := hpre'
  unfold NoWrap at hnd hns
  suffices Eventually (step1 Host.exe) (MPost m) ⟨m, Host.addrOf (κ 0)⟩ by
    rw [lbl hp (i := 0) rfl]
    exact Eventually.mono this fun st ⟨h1, h2, h3⟩ => ⟨h1, h2, upToScratch_of h3 h3.2.2.2.2⟩
  refine run0 hp rfl (by simp [mm0]) e_mm0 (fun _ h => nomatch h) rfl fun st1 hm1 hpc1 => ?_
  have hr1 : Regs m st1.data :=
    ⟨hm1.regs .rax _ rfl, Match.reg_eq (match_nil _) hm1 rfl rfl,
      Match.reg_eq (match_nil _) hm1 rfl rfl, Match.reg_eq (match_nil _) hm1 rfl rfl,
      Match.saved (match_nil _) hm1 (Env.wf_nil _) rfl (by decide)⟩
  have hd1 : st1.data.dmem = m.dmem := hm1.dmem_eq (Env.wf_nil _) rfl
  have hrdi1 : reg st1.data .rdi = reg m .rdi := Match.reg_eq (match_nil _) hm1 rfl rfl
  have hpc1 := pc_cond (P := (reg m .rdi).toNat = (reg m .rsi).toNat) hpc1 (by
    rw [eval_cmp_eq, toNat_eq_iff]
    rfl)
  by_cases heq : (reg m .rdi).toNat = (reg m .rsi).toNat
  · rw [ite_eq_left heq, lbl hp (i := 8) rfl] at hpc1
    refine mm_finish hp hpre hpc1 hr1 ⟨fun t _ ht => ?_, fun p _ => by rw [hd1]⟩
    have hds : reg m .rdi = reg m .rsi := BitVec.eq_of_toNat_eq heq
    rw [hd1, hds]
    have := hmd t ht
    rw [hds] at this
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp this
    simp only [srcByte, hv, Option.getD_some]
  · rw [ite_eq_right heq] at hpc1
    refine run0 hp rfl (by simp [mm1]) e_mm1 (fun _ h => nomatch h) hpc1 fun st2 hm2 hpc2 => ?_
    obtain ⟨hr2, hd2⟩ := hr1.run0 hm2 rfl rfl rfl rfl rfl (by decide)
    have hrdi2 : reg st2.data .rdi = reg m .rdi := (Match.reg_eq (match_nil _) hm2 rfl rfl).trans hrdi1
    have hpc2 := pc_cond (P := (reg m .rdi).toNat < (reg m .rsi).toNat) hpc2 (by
      rw [eval_cmp_ult]
      show decide ((reg st1.data .rdi).toNat < (reg st1.data .rsi).toNat) = _
      rw [hrdi1, hr1.rsi])
    by_cases hlt : (reg m .rdi).toNat < (reg m .rsi).toNat
    · rw [ite_eq_left hlt, lbl hp (i := 5) rfl] at hpc2
      refine run0 hp rfl (by simp [mm5]) e_mm5 (fun _ h => nomatch h) hpc2 fun st3 hm3 hpc3 => ?_
      obtain ⟨hr3, hd3⟩ := hr2.run0 hm3 rfl rfl rfl rfl rfl (by decide)
      have hrcx3 : (reg st3.data .rcx).toNat = 0 := by
        show (st3.data.regs.get64 .rcx).toNat = 0
        rw [hm3.regs .rcx _ rfl]
        rfl
      simp only [PcOk] at hpc3
      have hI : Fwd m κ 0 st3 := ⟨hpc3, hr3, hrcx3, Nat.zero_le _,
        by rw [hd3, hd2, hd1]; exact Copied.empty m 0⟩
      exact Sym.loop (fun μ st => ∃ i, μ = (reg m .rdx).toNat - i ∧ Fwd m κ i st)
        (fun _ _ ⟨i, hμ, hI⟩ => Eventually.mono (fwd_step hp hpre hlt hI) fun st' h =>
          h.imp_right fun ⟨j', hj', i', h1, h2⟩ => ⟨j', hμ ▸ hj', i', h1, h2⟩) ⟨0, rfl, hI⟩
    · rw [ite_eq_right hlt] at hpc2
      have hgt : (reg m .rsi).toNat < (reg m .rdi).toNat := by omega
      refine run0 hp rfl (by simp [mm2]) e_mm2 (fun _ h => nomatch h) hpc2 fun st3 hm3 hpc3 => ?_
      obtain ⟨hr3, hd3⟩ := hr2.run0 hm3 rfl rfl rfl rfl rfl (by decide)
      have hrcx3 : (reg st3.data .rcx).toNat = (reg m .rdx).toNat := by
        show (st3.data.regs.get64 .rcx).toNat = _
        rw [hm3.regs .rcx _ rfl]
        show (reg st2.data .rdx).toNat = _
        rw [hr2.rdx]
      simp only [PcOk] at hpc3
      have hI : Bwd m κ (reg m .rdx).toNat st3 := ⟨hpc3, hr3, hrcx3, Nat.le_refl _,
        by rw [hd3, hd2, hd1]; exact Copied.empty m _⟩
      exact Sym.loop (fun μ st => Bwd m κ μ st)
        (fun _ _ hI => bwd_step hp hpre hgt hI) hI

/-- **The body of `memmove` meets the contract of `memcpy` too**, where the two names have one address. It says nothing of the body: `memmove` asks less. -/
theorem memcpy_of_memmove (h : MemmoveSpec S) (e : Kraken.label! "memcpy" = Kraken.label! "memmove") : MemcpySpec S := by
  unfold MemcpySpec
  rw [e]
  exact fun m ⟨⟨_, h1, h2, h3, h4, _, h6⟩, hs, hd⟩ ↦ h m ⟨⟨hs, h1, h2, h3, h4, h6⟩, hd⟩

#guard_axioms memmove_spec
#guard_axioms memcpy_of_memmove

end

end ProverAsm.Runtime.LibcWitness.Cut
