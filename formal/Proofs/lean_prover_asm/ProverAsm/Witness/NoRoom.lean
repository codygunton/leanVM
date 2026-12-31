module

public import ProverAsm.Runtime.LibcWitness.AnyHost
public import ProverAsm.Runtime.X64.AllocLibrary
public import ProverAsm.Witness.FullHeap
import ProverAsm.Runtime.LibcWitness.AllocBlocks
import ProverAsm.Runtime.LibcWitness.Memalign
import ProverAsm.Heavy

/-!
# The model library in a process whose heap is full (x86-64)

`noRoom B`: the model runtime with a full heap, no live block and no thread started. It is a runtime of its own: each allocation fails and leaves the memory as it was, so the runtime's state does not change. **`noRoom_library`**: the model library meets
the contracts of the functions on memory for it. So a theorem that takes a runtime by its contracts says of a run with this one that no allocation in it succeeds.
-/

namespace ProverAsm.Witness.StopRun

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime ProverAsm.Runtime.LibcWitness

/-- **The model runtime with a full heap, no live block and no thread started.** -/
@[expose] public def noRoom (B : Nat) : Runtime where
  budget := B
  Inv σ d := (HeapInv σ d 536870912 ∧ WordAt d thrW 8 0) ∧ σ.live = []
  inv_frame _ _ _ := fun ⟨⟨h1, h2⟩, h3⟩ he ↦ ⟨⟨h1.frame he, h2.of_agree fun i hi ↦ he _ (by
    have := h1.ownBump (i + 8) (by omega)
    rwa [show thrW + BitVec.ofNat 64 i = bumpW + BitVec.ofNat 64 (i + 8) by
      rw [show thrW = bumpW + BitVec.ofNat 64 8 from by decide, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]])⟩, h3⟩
  current := (wrt B).current
  pre _ := True
  inv_rec σ d := fun ⟨⟨h, _⟩, _⟩ ↦ (wrt B).inv_rec σ d ⟨_, h⟩
  inv_tls σ σ' d := fun ⟨⟨h, _⟩, _⟩ ⟨⟨h', _⟩, _⟩ ↦ (wrt B).inv_tls σ σ' d ⟨_, h⟩ ⟨_, h'⟩

public section

variable [Host] {k B S : Nat} {N : Names} {σ : RtState} {m : MachineData}

theorem noRoom_weak (h : RtPre (noRoom B) S σ m) : RtPre (wrt B) S σ m := ⟨h.1, ⟨_, h.2.1.1.1⟩, h.2.2⟩

/-- The allocator's core fails and writes nothing. -/
theorem core_none (hp : NativeRustcX64.Placed (libcOf N) k) (hpre : RtPre (noRoom B) S σ m) {st : MachineState} (hpc : st.pc = Host.addrOf (k + off 23)) (hd : st.data.dmem = m.dmem)
    (hn0 : 0 < (reg st.data .rdi).toNat) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + off 26) ∧ KeepR st.data st'.data ∧ reg st'.data .rax = 0 ∧ st'.data.dmem = m.dmem) st :=
  (core_room hp (noRoom_weak hpre) hpc hd hn0).mono fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3.elim (fun h ↦ ⟨h.1, h.2.1⟩) fun ⟨_, h, hi, hI⟩ ↦ by
    have e := WordAt.inj hi.bump hpre.2.1.1.1.bump
    have hE : heapEnd = 0x20000000 := rfl
    have := hI.hi
    unfold bumpNext at this
    omega⟩

/-- **`malloc` fails and writes nothing.** -/
theorem malloc_none (hp : NativeRustcX64.Placed (libcOf N) k) (hdf : DfKept) : MallocSpec (noRoom B) S := fun σ ↦ by
  refine spec_df' hdf (fun _ h ↦ h.2.2) fun m ⟨hpre, hpos, _⟩ ↦ ?_
  have hv := hpre.2.1.1.2
  rw [lbl hp (i := 73) rfl]
  let env0 := Env.ofMachine m [(thrW, 8)]
  have hwf0 : env0.WF := Env.wf_of ⟨⟨by rw [Env.ofMachine_mem0]; exact hv.1, by unfold NoWrap; decide⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env0 sThr m := match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial ⟨by simp [Sym.eval, Env.base_ofMachine_eq], trivial⟩
  refine exec_at (blk hp rfl (by simp [mb0])) e_mb0 hwf0 (fun _ h ↦ nomatch h) (st := ⟨m, _⟩) rfl hm0 fun st1 hm1 hpc1 ↦ ?_
  have hl0 : env0.load 0 0 8 = 0#64 := load_of_wordAt (v := 0) (by
    rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0, BitVec.add_zero]; exact hv)
  have hpc1 := pc_cond (P := True) hpc1 (by simp [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, hl0])
  rw [ite_eq_left trivial, lbl hp (i := 22) rfl] at hpc1
  refine run0 hp rfl (by simp [ma0]) e_ma0 (fun _ h ↦ nomatch h) hpc1 fun st2 hm2 hpc2 ↦ ?_
  simp only [PcOk] at hpc2
  have hd2 : st2.data.dmem = m.dmem := (hm2.dmem_eq (Env.wf_nil _) rfl).trans (hm1.dmem_eq hwf0 rfl)
  have hs2 : Saved m st2.data := (Match.saved hm0 hm1 hwf0 rfl (by decide)).trans (Match.saved (match_nil _) hm2 (Env.wf_nil _) rfl (by decide))
  have hsp2 : reg st2.data .rsp = rspOf m := (Match.reg_eq (match_nil _) hm2 rfl rfl).trans (Match.reg_eq hm0 hm1 rfl rfl)
  have hdi2 : reg st2.data .rdi = reg m .rdi := (Match.reg_eq (match_nil _) hm2 rfl rfl).trans (Match.reg_eq hm0 hm1 rfl rfl)
  have h8 : (reg st2.data .r8).toNat = 0 := by
    show (st2.data.regs.get64 .r8).toNat = 0
    rw [hm2.regs .r8 _ rfl]
    rfl
  refine (core_none hp hpre hpc2 hd2 (by rw [hdi2]; exact hpos)).bind fun st3 ⟨hpc3, hk3, h0, hd3⟩ ↦ ?_
  refine disp hp hpc3 (by rw [hk3.r8, h8]) fun st4 hpc4 hk4 ha4 hd4 ↦ ?_
  refine (ret0 hp (i := 29) rfl (by simp [di3]) e_di3 rfl rfl rfl (by decide) hpc4 (stackOk_zero hpre.1) (hk4.rsp.trans (hk3.rsp.trans hsp2)) (hd4.trans hd3)).mono
    fun st5 ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, σ, rtPost_same hpre (hs2.trans (hk3.saved.trans (hk4.saved.trans h5))) h3 _, .inl ⟨h4.trans (ha4.trans h0), rfl⟩, holeKept_of_eq h3⟩

/-- **`calloc` fails and writes nothing.** -/
theorem calloc_none (hp : NativeRustcX64.Placed (libcOf N) k) (hdf : DfKept) : CallocSpec (noRoom B) S := fun σ ↦ by
  refine spec_df' hdf (fun _ h ↦ h.2.2) fun m ⟨hpre, hpos, _⟩ ↦ ?_
  have done : ∀ st : MachineState, st.pc = retOf m → rspOf st.data = rspOf m + 8#64 → st.data.dmem = m.dmem → reg st.data .rax = 0 → Saved m st.data →
      st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ CallocPost (noRoom B) S σ m st.data := fun st h1 h2 h3 h4 h5 ↦
    ⟨h1, h2, σ, ⟨rtPost_same hpre h5 h3 _, .inl ⟨h4, rfl⟩, holeKept_of_eq h3⟩, fun h ↦ absurd h4 h⟩
  rw [lbl hp (i := 31) rfl]
  refine run0 hp rfl (by simp [ca0]) e_ca0 (fun _ h ↦ nomatch h) rfl fun st1 hm1 hpc1 ↦ ?_
  have hd1 : st1.data.dmem = m.dmem := hm1.dmem_eq (Env.wf_nil _) rfl
  have hs1 : Saved m st1.data := Match.saved (match_nil _) hm1 (Env.wf_nil _) rfl (by decide)
  have hsp1 : reg st1.data .rsp = rspOf m := Match.reg_eq (match_nil _) hm1 rfl rfl
  have hrax1 : reg st1.data .rax = reg m .rdi * reg m .rsi := by
    show st1.data.regs.get64 .rax = _
    rw [hm1.regs .rax _ rfl]
    simp [Sym.eval, BinOp.apply]
  have hpc1 := pc_cond (P := 2 ^ 64 ≤ (reg m .rdi).toNat * (reg m .rsi).toNat) hpc1 (by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Env.ofMachine_regs]
    exact mulC_eq _ _)
  by_cases hov : 2 ^ 64 ≤ (reg m .rdi).toNat * (reg m .rsi).toNat
  · rw [ite_eq_left hov, lbl hp (i := 35) rfl] at hpc1
    refine run0 hp rfl (by simp [ca4]) e_ca4 (fun _ h ↦ nomatch h) hpc1 fun st2 hm2 hpc2 ↦ ?_
    simp only [PcOk] at hpc2
    exact (ret0 hp (i := 36) rfl (by simp [ca5]) e_ca5 rfl rfl rfl (by decide) hpc2 (stackOk_zero hpre.1) ((Match.reg_eq (match_nil _) hm2 rfl rfl).trans hsp1)
      ((hm2.dmem_eq (Env.wf_nil _) rfl).trans hd1)).mono fun st3 ⟨h1, h2, h3, h4, h5⟩ ↦ done st3 h1 h2 h3 (h4.trans (hm2.regs .rax _ rfl))
        ((hs1.trans (Match.saved (match_nil _) hm2 (Env.wf_nil _) rfl (by decide))).trans h5)
  rw [ite_eq_right hov] at hpc1
  refine run0 hp rfl (by simp [ca1]) e_ca1 (fun _ h ↦ nomatch h) hpc1 fun st2 hm2 hpc2 ↦ ?_
  simp only [PcOk] at hpc2
  rw [lbl hp (i := 23) rfl] at hpc2
  have hrdi2 : (reg st2.data .rdi).toNat = (reg m .rdi).toNat * (reg m .rsi).toNat := by
    show (st2.data.regs.get64 .rdi).toNat = _
    rw [hm2.regs .rdi _ rfl]
    show (reg st1.data .rax).toNat = _
    rw [hrax1, BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  have h8 : (reg st2.data .r8).toNat = 1 := by
    show (st2.data.regs.get64 .r8).toNat = _
    rw [hm2.regs .r8 _ rfl]
    rfl
  refine (core_none hp hpre hpc2 ((hm2.dmem_eq (Env.wf_nil _) rfl).trans hd1) (by rw [hrdi2]; exact hpos)).bind fun st3 ⟨hpc3, hk3, h0, hd3⟩ ↦ ?_
  refine disp hp hpc3 (by rw [hk3.r8, h8]) fun st4 hpc4 hk4 ha4 hd4 ↦ ?_
  refine run0 hp (i := 33) rfl (by simp [ca2]) e_ca2 (fun _ h ↦ nomatch h) hpc4 fun st5 hm5 hpc5 ↦ ?_
  have hpc5 := pc_cond (P := True) hpc5 (by
    rw [eval_test_self]
    simp only [Sym.eval, Env.ofMachine_regs]
    rw [show st4.data.regs.get64 .rax = 0 from ha4.trans h0]
    rfl)
  rw [ite_eq_left trivial, lbl hp (i := 36) rfl] at hpc5
  have hs4 : Saved m st4.data := (hs1.trans (Match.saved (match_nil _) hm2 (Env.wf_nil _) rfl (by decide))).trans (hk3.saved.trans hk4.saved)
  have hsp4 : reg st4.data .rsp = rspOf m := hk4.rsp.trans (hk3.rsp.trans ((Match.reg_eq (match_nil _) hm2 rfl rfl).trans hsp1))
  exact (ret0 hp (i := 36) rfl (by simp [ca5]) e_ca5 rfl rfl rfl (by decide) hpc5 (stackOk_zero hpre.1) ((Match.reg_eq (match_nil _) hm5 rfl rfl).trans hsp4)
    ((hm5.dmem_eq (Env.wf_nil _) rfl).trans (hd4.trans hd3))).mono fun st6 ⟨h1, h2, h3, h4, h5⟩ ↦
      done st6 h1 h2 h3 (h4.trans ((Match.reg_eq (match_nil _) hm5 rfl rfl).trans (ha4.trans h0))) ((hs4.trans (Match.saved (match_nil _) hm5 (Env.wf_nil _) rfl (by decide))).trans h5)

/-- The failing end of `posix_memalign`. -/
theorem memalign_end (hp : NativeRustcX64.Placed (libcOf N) k) (hpre : RtPre (noRoom B) S σ m) {st : MachineState} (hpc : st.pc = Host.addrOf (k + off 45)) (hd : st.data.dmem = m.dmem) (hs : Saved m st.data)
    (hsp : reg st.data .rsp = rspOf m) : Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ PosixMemalignPost (noRoom B) S σ m st'.data) st := by
  refine run0 hp (i := 45) rfl (by simp [pm4]) e_pm4 (fun _ h ↦ nomatch h) hpc fun st1 hm1 hpc1 ↦ ?_
  simp only [PcOk] at hpc1
  exact (ret0 hp (i := 46) rfl (by simp [pm5]) e_pm5 rfl rfl rfl (by decide) hpc1 (stackOk_zero hpre.1) ((Match.reg_eq (match_nil _) hm1 rfl rfl).trans hsp)
    ((hm1.dmem_eq (Env.wf_nil _) rfl).trans hd)).mono fun st2 ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, σ,
      .inr ⟨by rw [h4, show reg st1.data .rax = 12#64 from hm1.regs .rax _ rfl]; exact h12,
        rtPost_same hpre ((hs.trans (Match.saved (match_nil _) hm1 (Env.wf_nil _) rfl (by decide))).trans h5) h3 _, rfl⟩, holeKept_of_eq h3⟩

/-- **`posix_memalign` fails and writes nothing.** -/
theorem memalign_none (hp : NativeRustcX64.Placed (libcOf N) k) (hdf : DfKept) : PosixMemalignSpec (noRoom B) S := fun σ ↦ by
  refine spec_df' hdf (fun _ h ↦ h.2) fun m ⟨hm, _⟩ ↦ ?_
  obtain ⟨hpre, -, -, -, -, -, hpos⟩ := id hm
  rw [lbl hp (i := 41) rfl]
  refine run0 hp rfl (by simp [pm0]) e_pm0 (fun _ h ↦ nomatch h) rfl fun st1 hm1 hpc1 ↦ ?_
  have hd1 : st1.data.dmem = m.dmem := hm1.dmem_eq (Env.wf_nil _) rfl
  have hs1 : Saved m st1.data := Match.saved (match_nil _) hm1 (Env.wf_nil _) rfl (by decide)
  have hsp1 : reg st1.data .rsp = rspOf m := Match.reg_eq (match_nil _) hm1 rfl rfl
  have hpc1 := pc_cond (P := 16 < (reg m .rsi).toNat) hpc1 (by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult, Env.ofMachine_regs]
    rw [toNat_eq_iff]
    simp only [BitVec.toNat_ofNat]
    by_cases h : 16 < (m.regs.get64 .rsi).toNat
    · simp [h, show ¬ (m.regs.get64 .rsi).toNat < 16 by omega, show (m.regs.get64 .rsi).toNat ≠ 16 by omega]
    · simp only [h, decide_false]
      simp
      omega)
  by_cases hbig : 16 < (reg m .rsi).toNat
  · -- the bump word is above the bound of `pn0`
    rw [ite_eq_left hbig, lbl hp (i := 79) rfl] at hpc1
    have hb := hpre.2.1.1.1.bump
    let env0 := Env.ofMachine st1.data [(bumpW, 8)]
    have hwf0 : env0.WF := Env.wf_of ⟨⟨by rw [Env.ofMachine_mem0, hd1]; exact hb.1, by unfold NoWrap; decide⟩, trivial⟩ (List.pairwise_singleton _ _)
    have hm0 : Match env0 sBump st1.data := match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial ⟨by simp [Sym.eval, Env.base_ofMachine_eq], trivial⟩
    refine exec_at (blk hp rfl (by simp [pn0])) e_pn0 hwf0 (fun _ h ↦ nomatch h) hpc1 hm0 fun st2 hm2 hpc2 ↦ ?_
    have hload : env0.load 0 0 8 = BitVec.ofNat 64 536870912 := load_of_wordAt (by
      rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0, hd1, BitVec.add_zero]
      exact hb)
    have hpc2 := pc_cond (P := True) hpc2 (by
      simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hload]
      decide)
    rw [ite_eq_left trivial, lbl hp (i := 45) rfl] at hpc2
    exact memalign_end hp hpre hpc2 ((hm2.dmem_eq hwf0 rfl).trans hd1) (hs1.trans (Match.saved hm0 hm2 hwf0 rfl (by decide))) ((Match.reg_eq hm0 hm2 rfl rfl).trans hsp1)
  rw [ite_eq_right hbig] at hpc1
  refine run0 hp rfl (by simp [pm1]) e_pm1 (fun _ h ↦ nomatch h) hpc1 fun st2 hm2 hpc2 ↦ ?_
  simp only [PcOk] at hpc2
  rw [lbl hp (i := 23) rfl] at hpc2
  have hrdi2 : reg st2.data .rdi = reg m .rdx := by
    show st2.data.regs.get64 .rdi = _
    rw [hm2.regs .rdi _ rfl]
    exact Match.reg_eq (r := .rdx) (match_nil _) hm1 rfl rfl
  have h8 : (reg st2.data .r8).toNat = 3 := by
    show (st2.data.regs.get64 .r8).toNat = _
    rw [hm2.regs .r8 _ rfl]
    rfl
  refine (core_none hp hpre hpc2 ((hm2.dmem_eq (Env.wf_nil _) rfl).trans hd1) (by rw [hrdi2]; exact hpos)).bind fun st3 ⟨hpc3, hk3, h0, hd3⟩ ↦ ?_
  refine disp hp hpc3 (by rw [hk3.r8, h8]) fun st4 hpc4 hk4 ha4 hd4 ↦ ?_
  refine run0 hp (i := 43) rfl (by simp [pm2]) e_pm2 (fun _ h ↦ nomatch h) hpc4 fun st5 hm5 hpc5 ↦ ?_
  have hpc5 := pc_cond (P := True) hpc5 (by
    rw [eval_test_self]
    simp only [Sym.eval, Env.ofMachine_regs]
    rw [show st4.data.regs.get64 .rax = 0 from ha4.trans h0]
    rfl)
  rw [ite_eq_left trivial, lbl hp (i := 45) rfl] at hpc5
  have hs4 : Saved m st4.data := (hs1.trans (Match.saved (match_nil _) hm2 (Env.wf_nil _) rfl (by decide))).trans (hk3.saved.trans hk4.saved)
  have hsp4 : reg st4.data .rsp = rspOf m := hk4.rsp.trans (hk3.rsp.trans ((Match.reg_eq (match_nil _) hm2 rfl rfl).trans hsp1))
  exact memalign_end hp hpre hpc5 ((hm5.dmem_eq (Env.wf_nil _) rfl).trans (hd4.trans hd3)) (hs4.trans (Match.saved (match_nil _) hm5 (Env.wf_nil _) rfl (by decide)))
    ((Match.reg_eq (match_nil _) hm5 rfl rfl).trans hsp4)

/-- **No block is live, so `realloc` has no call.** -/
theorem realloc_none : ReallocSpec (noRoom B) S := fun _ _ _ ⟨h, hl, _⟩ ↦ absurd hl (by rw [h.2.1.2]; exact List.not_mem_nil)

/-- **`free` of a null pointer** changes nothing. No other call of it is one of this runtime. -/
theorem free_none (hp : NativeRustcX64.Placed (libcOf N) k) (hdf : DfKept) : FreeSpec (noRoom B) S := fun σ n ↦ by
  refine spec_df hdf fun m hpre _ ↦ ?_
  have h0 : reg m .rdi = 0 := hpre.2.elim id fun h ↦ absurd h.1 (by rw [hpre.1.2.1.2]; exact List.not_mem_nil)
  rw [lbl hp (i := 47) rfl]
  exact (ret0 hp rfl (by simp [fr]) e_fr rfl rfl rfl (by decide) (st := ⟨m, _⟩) rfl (stackOk_zero hpre.1.1) rfl rfl).mono
    fun st ⟨h1, h2, h3, _, h5⟩ ↦ ⟨h1, h2, σ, .inl ⟨h0, rtPost_same hpre.1 h5 h3 _, rfl⟩, holeKept_of_eq h3⟩

/-- **The model library meets the contracts of the functions on memory for `noRoom`**, on each host that has its code. -/
theorem noRoom_library {kc ks ko : Nat} (hdf : DfKept) (hp : NativeRustcX64.Placed (libcOf N) k) (hno : (libcOf N).all noZmmsDf = true) (hc : NativeRustcX64.Placed Common.Memcpy.code kc)
    (hs : NativeRustcX64.Placed Common.Memset.code ks) (ho : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code ko) : AllocLibrary (noRoom B) S :=
  let C := cContracts (B := B) (S := S) hp hno hc hs
  ⟨C.memcpy, C.memmove, C.memset, malloc_none hp hdf, calloc_none hp hdf, realloc_none, memalign_none hp hdf, free_none hp hdf, fun _ ↦ OnceWalk.onceCall_spec ho⟩

end

#guard_axioms noRoom_library

end ProverAsm.Witness.StopRun
