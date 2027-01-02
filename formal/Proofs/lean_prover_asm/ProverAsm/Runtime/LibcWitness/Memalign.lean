module

public import ProverAsm.Runtime.LibcWitness.Aligned
import ProverAsm.Heavy

/-!
# `posix_memalign` meets its contract

`memalign_room`: a call of `posix_memalign` for the witness's runtime. With an alignment of at most 4096 and room in the
heap it does not fail, and it gives the room that is left. An alignment of at most 16 is served by the core, a larger
one by a filler block and the block after it (`aligned_ok`). `posixMemalign_spec`: the contract.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

public section

/-- **What a call leaves**, with the runtime at `σ'`: a block at `q`, or the failure `ENOMEM`. -/
@[expose] def MemalignEnd [Kraken.Labels] (B S : Nat) (σ σ' : RtState) (m m' : MachineData) : Prop :=
  let out := reg m .rdi; let a := (reg m .rsi).toNat; let n := (reg m .rdx).toNat
  (((reg m' .rax).setWidth 32 = 0 ∧ ∃ q : BitVec 64, q ≠ 0 ∧ RtPost (wrt B) S σ σ' (InRange out 8) m m' ∧
      NoGift σ σ' m ∧ WordAt m'.dmem out 8 q.toNat ∧ Handed S σ σ' (fun _ ↦ False) m m' q n ∧ q.toNat % a = 0 ∧
      σ'.live = (q, n) :: σ.live) ∨
    ((reg m' .rax).setWidth 32 ≠ 0 ∧ RtPost (wrt B) S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live)) ∧ HoleKept m m'

/-- **With room the call does not fail**: from the bump value `h`, the bump value after it is at most `h + n + 4224`. -/
@[expose] def MemalignRoom [Kraken.Labels] (σ σ' : RtState) (m m' : MachineData) : Prop :=
  ∀ h, HeapInv σ m.dmem h → (reg m .rsi).toNat ≤ 4096 → h + ((reg m .rdx).toNat + 4224) ≤ 0x1fffffe0 →
    (reg m' .rax).setWidth 32 = 0 ∧ ∃ h', HeapInv σ' m'.dmem h' ∧ h' ≤ h + ((reg m .rdx).toNat + 4224)

/-- The first multiple of `2 ^ k` from `h + 48` on, as the code computes it. -/
theorem align_toNat {h a : Nat} {b : BitVec 64} {k : Nat} (hb : b.toNat = a) (ha : a = 2 ^ k)
    (hs : h + 47 + a < 2 ^ 64) :
    (BitVec.ofNat 64 h + b + 47#64 - (b + 18446744073709551615#64 &&& BitVec.ofNat 64 h + b + 47#64)).toNat =
      (h + 47 + a) / 2 ^ k * 2 ^ k := by
  have h0 : 0 < 2 ^ k := Nat.two_pow_pos k
  have hx : (BitVec.ofNat 64 h + b + 47#64).toNat = h + 47 + a := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hb]
    simp only [BitVec.toNat_ofNat]
    omega
  have h1 : (b + 18446744073709551615#64).toNat = 2 ^ k - 1 := by
    rw [BitVec.toNat_add, hb]
    simp only [BitVec.toNat_ofNat]
    omega
  have h2 : (b + 18446744073709551615#64 &&& BitVec.ofNat 64 h + b + 47#64).toNat = (h + 47 + a) % 2 ^ k := by
    rw [BitVec.toNat_and, h1, hx, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]
  have h3 := Nat.mod_le (h + 47 + a) (2 ^ k)
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h2, hx]; exact h3), h2, hx]
  have := Nat.div_add_mod (h + 47 + a) (2 ^ k)
  rw [Nat.mul_comm] at this
  omega

/-- The filler's size, as the code computes it. -/
theorem pad_toNat {h q : Nat} (h1 : h + 32 ≤ q) (h2 : q < 2 ^ 64) :
    (BitVec.ofNat 64 q + 18446744073709551584#64 - BitVec.ofNat 64 h).toNat = q - h - 32 := by
  have e : (BitVec.ofNat 64 q + 18446744073709551584#64).toNat = q - 32 := by
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  have e' : (BitVec.ofNat 64 h).toNat = h := by rw [BitVec.toNat_ofNat]; omega
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, e, e']; omega), e, e']
  omega

/-- The new bump word, as the code computes it. -/
theorem bump_toNat {q n : Nat} {b : BitVec 64} (hb : b.toNat = n) (h1 : 16 ≤ q) (h2 : q + n + 15 < 2 ^ 64) :
    (BitVec.ushiftRight (BitVec.ofNat 64 q + b + 15#64) 4 <<< 4).toNat = bumpNext (q - 16) n := by
  have hx : (BitVec.ofNat 64 q + b).toNat = q + n := by
    rw [BitVec.toNat_add, hb, BitVec.toNat_ofNat]
    omega
  rw [round_toNat _ (by rw [hx]; exact h2), hx]
  unfold bumpNext
  omega

theorem h12 : (12#64 : BitVec 64).setWidth 32 ≠ 0 := fun h => by
  have := congrArg BitVec.toNat h
  simp at this

section
variable [Host] {k B S : Nat} {N : Names}

/-- **The failure**, from `libcw_pfail`. -/
theorem memalign_fail (hp : Placed (libcOf N) k) {σ : RtState} {m : MachineData} (hpre : RtPre (wrt B) S σ m)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + off 45)) (hd : st.data.dmem = m.dmem) (hs : Saved m st.data)
    (hsp : reg st.data .rsp = rspOf m) (hno : ∀ h, HeapInv σ m.dmem h → (reg m .rsi).toNat ≤ 4096 →
      0x1fffffe0 < h + ((reg m .rdx).toNat + 4224)) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      ∃ σ', MemalignEnd B S σ σ' m st'.data ∧ MemalignRoom σ σ' m st'.data) st := by
  refine run0 hp (i := 45) rfl (by simp [pm4]) e_pm4 (fun _ h => nomatch h) hpc fun st1 hm1 hpc1 => ?_
  simp only [PcOk] at hpc1
  have hrax : reg st1.data .rax = 12#64 := hm1.regs .rax _ rfl
  refine Eventually.mono (ret0 hp (i := 46) rfl (by simp [pm5]) e_pm5 rfl rfl rfl (by decide)
    hpc1 (stackOk_zero hpre.1) ((Match.reg_eq (match_nil _) hm1 rfl rfl).trans hsp)
    ((hm1.dmem_eq (Env.wf_nil _) rfl).trans hd)) fun st2 ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, σ,
      ⟨.inr ⟨by rw [h4, hrax]; exact h12, rtPost_same hpre ((hs.trans (Match.saved (match_nil _) hm1 (Env.wf_nil _) rfl
        (by decide))).trans h5) h3 _, rfl⟩, holeKept_of_eq h3⟩, fun h hi ha hr => absurd (hno h hi ha) (by omega)⟩

/-- **The tail**: from `libcw_ptail` with the block `q` in RAX and `out` in R9. -/
theorem memalign_tail (hp : Placed (libcOf N) k) {σ σ' : RtState} {m : MachineData}
    (hm : PosixMemalignPre (wrt B) S σ m) {q : BitVec 64} {st : MachineState} (hpc : st.pc = Host.addrOf (k + off 43))
    (hA : Taken σ σ' m st.data.dmem q (reg m .rdx).toNat) (hs : Saved m st.data)
    (hsp : reg st.data .rsp = rspOf m) (hax : reg st.data .rax = q) (hr9 : reg st.data .r9 = reg m .rdi)
    (hal : q.toNat % (reg m .rsi).toNat = 0) (hroom : ∀ h, HeapInv σ m.dmem h → ∃ h', HeapInv σ' st.data.dmem h' ∧
      h' ≤ h + ((reg m .rdx).toNat + 4224)) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      ∃ σ', MemalignEnd B S σ σ' m st'.data ∧ MemalignRoom σ σ' m st'.data) st := by
  obtain ⟨hpre, -, hmo, hno, hout, hga, -⟩ := hm
  have hstk0 := stackOk_zero hpre.1
  refine run0 hp (i := 43) rfl (by simp [pm2]) e_pm2 (fun _ h => nomatch h) hpc
    fun st5 hm5 hpc5 => ?_
  have hd5 : st5.data.dmem = st.data.dmem := hm5.dmem_eq (Env.wf_nil _) rfl
  have hs5 := hs.trans (Match.saved (match_nil _) hm5 (Env.wf_nil _) rfl (by decide))
  have hsp5 : reg st5.data .rsp = rspOf m := (Match.reg_eq (match_nil _) hm5 rfl rfl).trans hsp
  have ha5 : reg st5.data .rax = q := (Match.reg_eq (match_nil _) hm5 rfl rfl).trans hax
  have hpc5 := pc_cond (P := q = 0) hpc5 (by
    rw [eval_test_self]
    simp only [Sym.eval, Env.ofMachine_regs]
    rw [show st.data.regs.get64 .rax = q from hax, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    rfl)
  rw [ite_eq_right hA.ne] at hpc5
  let out := reg m .rdi
  have hr95 : reg st5.data .r9 = out := (Match.reg_eq (r := .r9) (match_nil _) hm5 rfl rfl).trans hr9
  let env := Env.ofMachine st5.data [(out, 8)]
  have hwf : env.WF := Env.wf_of ⟨⟨fun i hi => by
      rw [Env.ofMachine_mem0, hd5]
      exact hA.kept _ (hmo i hi), hno⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match env sOut st5.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨by simp [Sym.eval, Env.base_ofMachine_eq]; exact hr95, trivial⟩ trivial trivial trivial
  refine exec_at (blk hp rfl (by simp [pm3])) e_pm3 hwf (fun _ h => nomatch h) hpc5 hm
    fun st6 hm6 hpc6 => ?_
  simp only [PcOk] at hpc6
  rw [lbl hp (i := 46) rfl] at hpc6
  have hs6 := hs5.trans (Match.saved hm hm6 hwf rfl (by decide))
  have hsp6 : reg st6.data .rsp = rspOf m := (Match.reg_eq hm hm6 rfl rfl).trans hsp5
  have hrax6 : reg st6.data .rax = 0 := hm6.regs .rax _ rfl
  have hw : WordAt st6.data.dmem out 8 q.toNat := by
    have hb := hm6.bytesAt_write (r := 0) (o := 0) (n := 8) (b := out) (sz := 8) rfl (by omega)
      (fun i hi' => findWrite_head hi')
    simp only [BitVec.add_zero] at hb
    refine (congrArg (WordAt _ _ 8) ?_).mp (wordAt_of_byteOf hb)
    show (st5.data.regs.get64 .rax).toNat = _
    rw [show st5.data.regs.get64 .rax = q from ha5]
  have hno' := hno
  unfold NoWrap at hno'
  have hst6 : ∀ p, ¬ InRange out 8 p → st6.data.dmem.get? p = st.data.dmem.get? p := by
    intro p hp'
    rw [hm6.get?_mem0 hwf, Env.ofMachine_mem0, hd5]
    rintro ⟨w, hw', b, sz, hb, hb1, hb2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    subst hw'
    cases hb
    exact hp' ((inRange_iff hno').mpr ⟨by simpa using hb1, by simpa using hb2⟩)
  have houtOwn : ∀ p, InRange out 8 p → ¬ σ.own p ∧ ¬ scratchRet m S p := by
    intro p hp'
    have e : p = out + BitVec.ofNat 64 (p - out).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      bv_omega
    rw [e]
    exact hout _ (by unfold InRange at hp'; omega)
  have hslot : ∀ i < 8, st6.data.dmem.get? (rspOf m + BitVec.ofNat 64 i) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 i) := fun i hi => by
    rw [hst6 _ (fun hr => (houtOwn _ hr).2 (slot_scratchRet hpre.1 hi))]
    exact slot_same hpre hA.same i hi
  refine Eventually.mono (ret1 hp (i := 46) rfl (by simp [pm5]) e_pm5 rfl rfl rfl (by decide) hpc6
    hstk0 hsp6 hslot) fun st7 ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, ?_⟩
  have hs7 := hs6.trans h5
  have hk37 : Kept st.data.dmem st7.data.dmem := fun p hp' => by
    rw [h3]
    exact hm6.kept hwf p (by rw [Env.ofMachine_mem0, hd5]; exact hp')
  have h0 : (reg st7.data .rax).setWidth 32 = 0 := by rw [h4, hrax6]; rfl
  have hfr : ∀ p, σ'.own p → st7.data.dmem.get? p = st.data.dmem.get? p := fun p hp' => by
    rw [h3, hst6 p fun hr => (houtOwn p hr).1 (hA.sub p hp')]
  refine ⟨σ', ⟨.inl ⟨h0, q, hA.ne, ⟨savedOff_of_saved hs7, (wrt B).inv_frame _ _ _ hA.inv hfr,
      LiveApart.kept hA.apart hk37, fun p hp' => ?_, fun _ h => .inl (hA.sub _ h),
      GotSlots.frame hA.got fun l hl i hi => by rw [h3, hst6 _ (hga l hl i hi)], hA.threads⟩,
    fun _ h => .inl (hA.sub _ h), by rw [h3]; exact hw, hA.handed hpre _ hk37, hal, hA.live⟩, fun p _ hu => ?_⟩,
    fun h hi _ _ => ⟨h0, (hroom h hi).imp fun h' ⟨i1, i2⟩ => ⟨i1.frame hfr, i2⟩⟩⟩
  · have hni : ¬ InRange out 8 p := fun h => hp' (.inr (.inr (.inl h)))
    rw [h3, hst6 p hni]
    exact hA.same p fun h => hp' (.inl h)
  · rw [h3, hst6 p (not_inRange_of_unm hmo hu), hA.unm p hu]
    exact hu

/-- **The aligned block**, from `libcw_pal`, for an alignment above 16. -/
theorem memalign_pal (hp : Placed (libcOf N) k) {σ : RtState} {m : MachineData}
    (hm : PosixMemalignPre (wrt B) S σ m) (hbig : 16 < (reg m .rsi).toNat) {st0 : MachineState}
    (hpc0 : st0.pc = Host.addrOf (k + off 79)) (hd0 : st0.data.dmem = m.dmem) (hs0 : Saved m st0.data)
    (hr0 : ∀ r ∈ [Reg64.rsp, .rdi, .rsi, .rdx], reg st0.data r = reg m r) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      ∃ σ', MemalignEnd B S σ σ' m st'.data ∧ MemalignRoom σ σ' m st'.data) st0 := by
  obtain ⟨hpre, ⟨ka, -, ha⟩, -, -, -, -, hpos⟩ := id hm
  obtain ⟨h, hi⟩ := hpre.2.1
  have hlo : 0x10000010 ≤ h := hi.lo
  have hhi : h ≤ 0x20000000 := hi.hi
  have huq : ∀ h', HeapInv σ m.dmem h' → h' = h := fun h' hi' => hi'.bump.2.symm.trans hi.bump.2
  generalize ea : (reg m .rsi).toNat = a at hbig ha
  generalize en : (reg m .rdx).toNat = n at hpos
  let env0 := Env.ofMachine st0.data [(bumpW, 8)]
  have hwf0 : env0.WF := Env.wf_of ⟨⟨by rw [Env.ofMachine_mem0, hd0]; exact hi.bump.1,
    by unfold NoWrap; decide⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env0 sBump st0.data := match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial
    ⟨by simp [Sym.eval, Env.base_ofMachine_eq], trivial⟩
  refine exec_at (blk hp rfl (by simp [pn0])) e_pn0 hwf0 (fun _ h => nomatch h) hpc0 hm0 fun st1 hm1 hpc1 => ?_
  have hload : env0.load 0 0 8 = BitVec.ofNat 64 h := load_of_wordAt (by
    rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0, hd0, BitVec.add_zero]
    exact hi.bump)
  have hd1 : st1.data.dmem = m.dmem := (hm1.dmem_eq hwf0 rfl).trans hd0
  have hs1 : Saved m st1.data := hs0.trans (Match.saved hm0 hm1 hwf0 rfl (by decide))
  have hrsp1 : reg st1.data .rsp = rspOf m := (Match.reg_eq hm0 hm1 rfl rfl).trans (hr0 .rsp (by simp))
  have hrsi1 : reg st1.data .rsi = reg m .rsi := (Match.reg_eq hm0 hm1 rfl rfl).trans (hr0 .rsi (by simp))
  have hrdx1 : reg st1.data .rdx = reg m .rdx := (Match.reg_eq hm0 hm1 rfl rfl).trans (hr0 .rdx (by simp))
  have hr91 : reg st1.data .r9 = reg m .rdi := by
    show st1.data.regs.get64 .r9 = _
    rw [hm1.regs .r9 _ rfl]
    exact hr0 .rdi (by simp)
  have hrcx1 : reg st1.data .rcx = bumpW := by
    show st1.data.regs.get64 .rcx = _
    rw [hm1.regs .rcx _ rfl]
    rfl
  have hrax1 : reg st1.data .rax = BitVec.ofNat 64 h := by
    show st1.data.regs.get64 .rax = _
    rw [hm1.regs .rax _ rfl]
    exact hload
  have hpc1 := pc_cond (P := 0x1fffefc0 < h) hpc1 (by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult, hload]
    simp only [BitVec.toNat_ofNat, decide_eq_decide, Width.bits]
    rw [Nat.mod_eq_of_lt (show h < 2 ^ 64 by omega)])
  rw [nxt (i := 79) rfl] at hpc1
  by_cases hf0 : 0x1fffefc0 < h
  · rw [ite_eq_left hf0, lbl hp (i := 45) rfl] at hpc1
    exact memalign_fail hp hpre hpc1 hd1 hs1 hrsp1 fun h' hi' _ => by rw [huq h' hi']; omega
  rw [ite_eq_right hf0] at hpc1
  have hr81 : (reg st1.data .r8).toNat = 0x1fffefc0 - h := by
    show (st1.data.regs.get64 .r8).toNat = _
    rw [hm1.regs .r8 _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hload]
    rw [BitVec.toNat_sub_of_le (by simp; omega)]
    simp
    omega
  -- the alignment
  refine run0 hp rfl (by simp [pn1]) e_pn1 (fun _ h => nomatch h) hpc1 fun st2 hm2 hpc2 => ?_
  have hd2 : st2.data.dmem = m.dmem := (hm2.dmem_eq (Env.wf_nil _) rfl).trans hd1
  have r2 : ∀ r ∈ [Reg64.rsp, .rcx, .rax, .rsi, .rdx, .r8, .r9], reg st2.data r = reg st1.data r := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨Match.reg_eq (match_nil _) hm2 rfl rfl, Match.reg_eq (match_nil _) hm2 rfl rfl,
      Match.reg_eq (match_nil _) hm2 rfl rfl, Match.reg_eq (match_nil _) hm2 rfl rfl,
      Match.reg_eq (match_nil _) hm2 rfl rfl, Match.reg_eq (match_nil _) hm2 rfl rfl,
      Match.reg_eq (match_nil _) hm2 rfl rfl⟩
  have hs2 := hs1.trans (Match.saved (match_nil _) hm2 (Env.wf_nil _) rfl (by decide))
  have hpc2 := pc_cond (P := 4096 < a) hpc2 (by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult, Env.ofMachine_regs]
    rw [toNat_eq_iff, show st1.data.regs.get64 .rsi = reg m .rsi from hrsi1, ea]
    simp only [BitVec.toNat_ofNat]
    by_cases h : 4096 < a
    · simp [h, show ¬ a < 4096 by omega, show a ≠ 4096 by omega]
    · simp only [h, decide_false]
      simp
      omega)
  by_cases hf1 : 4096 < a
  · rw [ite_eq_left hf1, lbl hp (i := 45) rfl] at hpc2
    exact memalign_fail hp hpre hpc2 hd2 hs2 ((Match.reg_eq (match_nil _) hm2 rfl rfl).trans hrsp1)
      fun h' _ h'' => absurd h'' (by rw [ea]; omega)
  rw [ite_eq_right hf1] at hpc2
  -- the room
  refine run0 hp rfl (by simp [pn2]) e_pn2 (fun _ h => nomatch h) hpc2 fun st3 hm3 hpc3 => ?_
  have hd3 : st3.data.dmem = m.dmem := (hm3.dmem_eq (Env.wf_nil _) rfl).trans hd2
  have r3 : ∀ r ∈ [Reg64.rsp, .rcx, .rax, .rsi, .rdx, .r8, .r9], reg st3.data r = reg st1.data r := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨(Match.reg_eq (match_nil _) hm3 rfl rfl).trans (r2 _ (by simp)),
      (Match.reg_eq (match_nil _) hm3 rfl rfl).trans (r2 _ (by simp)),
      (Match.reg_eq (match_nil _) hm3 rfl rfl).trans (r2 _ (by simp)),
      (Match.reg_eq (match_nil _) hm3 rfl rfl).trans (r2 _ (by simp)),
      (Match.reg_eq (match_nil _) hm3 rfl rfl).trans (r2 _ (by simp)),
      (Match.reg_eq (match_nil _) hm3 rfl rfl).trans (r2 _ (by simp)),
      (Match.reg_eq (match_nil _) hm3 rfl rfl).trans (r2 _ (by simp))⟩
  have hs3 := hs2.trans (Match.saved (match_nil _) hm3 (Env.wf_nil _) rfl (by decide))
  have hpc3 := pc_cond (P := 0x1fffefc0 - h < n) hpc3 (by
    rw [eval_cmp_ult]
    show decide ((reg st2.data .r8).toNat < (reg st2.data .rdx).toNat) = _
    rw [r2 _ (by simp), hr81, r2 _ (by simp), hrdx1, en])
  by_cases hf2 : 0x1fffefc0 - h < n
  · rw [ite_eq_left hf2, lbl hp (i := 45) rfl] at hpc3
    exact memalign_fail hp hpre hpc3 hd3 hs3 ((r3 _ (by simp)).trans hrsp1)
      fun h' hi' _ => by rw [huq h' hi', en]; omega
  rw [ite_eq_right hf2] at hpc3
  -- the block `q` and the filler's size
  refine run0 hp rfl (by simp [pn3]) e_pn3 (fun _ h => nomatch h) hpc3 fun st4 hm4 hpc4 => ?_
  simp only [PcOk] at hpc4
  have hd4 : st4.data.dmem = m.dmem := (hm4.dmem_eq (Env.wf_nil _) rfl).trans hd3
  have hs4 := hs3.trans (Match.saved (match_nil _) hm4 (Env.wf_nil _) rfl (by decide))
  have a3 : st3.data.regs.get64 .rax = BitVec.ofNat 64 h := (r3 .rax (by simp)).trans hrax1
  have s3 : st3.data.regs.get64 .rsi = reg m .rsi := (r3 .rsi (by simp)).trans hrsi1
  have d3 : st3.data.regs.get64 .rdx = reg m .rdx := (r3 .rdx (by simp)).trans hrdx1
  have hhw : (BitVec.ofNat 64 h).toNat = h := by rw [BitVec.toNat_ofNat]; omega
  generalize hqd : reg st4.data .r8 = qw
  obtain ⟨q, hq⟩ : ∃ q, qw.toNat = q := ⟨_, rfl⟩
  have hqe : q = (h + 47 + a) / 2 ^ ka * 2 ^ ka := by
    rw [← hq, ← hqd]
    show (st4.data.regs.get64 .r8).toNat = _
    rw [hm4.regs .r8 _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, a3, s3]
    exact align_toNat ea ha (by omega)
  have hka : 5 ≤ ka := by
    apply Classical.byContradiction
    intro hk
    have : 2 ^ ka ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hqa : q % a = 0 := by rw [hqe, ha]; exact Nat.mul_mod_left _ _
  have hq1 : h + 48 ≤ q ∧ q ≤ h + 47 + a := by
    have h1 := Nat.div_add_mod (h + 47 + a) (2 ^ ka)
    have h2 := Nat.mod_lt (h + 47 + a) (Nat.two_pow_pos ka)
    rw [Nat.mul_comm] at h1
    omega
  have h16 : q % 16 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans
    (show 2 ^ 4 ∣ a by rw [ha]; exact Nat.pow_dvd_pow 2 (by omega)) (Nat.dvd_of_mod_eq_zero hqa))
  obtain rfl : BitVec.ofNat 64 q = qw := by rw [← hq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h8 := hqd
  change st4.data.regs.get64 .r8 = _ at h8
  rw [hm4.regs .r8 _ rfl] at h8
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, a3, s3] at h8
  have hr10 : (st4.data.regs.get64 .r10).toNat = q - h - 32 := by
    rw [hm4.regs .r10 _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, a3, s3, h8]
    exact pad_toNat (by omega) (by omega)
  have hsi4 : (st4.data.regs.get64 .rsi).toNat = bumpNext (q - 16) n := by
    rw [hm4.regs .rsi _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, a3, s3, d3, h8]
    exact bump_toNat en (by omega) (by omega)
  have r4 : reg st4.data .rsp = rspOf m ∧ reg st4.data .rcx = bumpW ∧ reg st4.data .rax = BitVec.ofNat 64 h ∧
      reg st4.data .rdx = reg m .rdx ∧ reg st4.data .r9 = reg m .rdi :=
    ⟨(Match.reg_eq (match_nil _) hm4 rfl rfl).trans ((r3 _ (by simp)).trans hrsp1),
      (Match.reg_eq (match_nil _) hm4 rfl rfl).trans ((r3 _ (by simp)).trans hrcx1),
      (Match.reg_eq (match_nil _) hm4 rfl rfl).trans a3, (Match.reg_eq (match_nil _) hm4 rfl rfl).trans d3,
      (Match.reg_eq (match_nil _) hm4 rfl rfl).trans ((r3 _ (by simp)).trans hr91)⟩
  obtain ⟨sp4, cx4, ax4, dx4, r94⟩ := r4
  -- the stores
  have hbw : bumpW.toNat = 0x10000000 := rfl
  have hq16 : (BitVec.ofNat 64 (q - 16)).toNat = q - 16 := by rw [BitVec.toNat_ofNat]; omega
  let env := Env.ofMachine st4.data [(bumpW, 8), (BitVec.ofNat 64 h, 16), (BitVec.ofNat 64 (q - 16), 16)]
  have hfree : ∀ x, h ≤ x → x < 0x20000000 → (m.dmem.get? (BitVec.ofNat 64 x)).isSome := fun x h1 h2 =>
    (hi.free _ (by rw [BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_ofNat]; show _ < 0x20000000; omega)).2
  have hwf : env.WF := by
    refine Env.wf_of ⟨⟨by rw [Env.ofMachine_mem0, hd4]; exact hi.bump.1, by unfold NoWrap; decide⟩,
      ⟨fun i hi' => ?_, by unfold NoWrap; dsimp only; omega⟩, ⟨fun i hi' => ?_, by unfold NoWrap; dsimp only; omega⟩,
      trivial⟩ ?_
    · rw [Env.ofMachine_mem0, hd4, ← BitVec.ofNat_add]
      dsimp only at hi'
      exact hfree _ (by omega) (by omega)
    · rw [Env.ofMachine_mem0, hd4, ← BitVec.ofNat_add]
      dsimp only at hi'
      exact hfree _ (by omega) (by omega)
    · refine List.pairwise_cons.mpr ⟨fun r hr => ?_, List.pairwise_pair.mpr ?_⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · show bumpW.toNat + 8 ≤ (BitVec.ofNat 64 h).toNat ∨ _
          omega
        · obtain rfl := List.mem_singleton.mp hr
          show bumpW.toNat + 8 ≤ (BitVec.ofNat 64 (q - 16)).toNat ∨ _
          omega
      · show (BitVec.ofNat 64 h).toNat + 16 ≤ (BitVec.ofNat 64 (q - 16)).toNat ∨ _
        omega
  have e16 : BitVec.ofNat 64 q = BitVec.ofNat 64 (q - 16) + 16#64 := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add, Nat.sub_add_cancel (by omega)]
  have hmE : Match env sPn4 st4.data := match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
    ⟨by simp [Sym.eval, Env.base_ofMachine_eq]; exact cx4,
     by simp [Sym.eval, Env.base_ofMachine_eq]; exact ax4,
     by simp [Sym.eval, Env.base_ofMachine_eq]; exact hqd.trans e16, trivial⟩ trivial trivial trivial
  refine exec_at (blk hp rfl (by simp [pn4])) e_pn4 hwf (fun _ h => nomatch h) hpc4 hmE fun st5 hm5 hpc5 => ?_
  simp only [PcOk] at hpc5
  rw [lbl hp (i := 43) rfl] at hpc5
  have hw0 : WordAt st5.data.dmem bumpW 8 (bumpNext (q - 16) n) := by
    have hb := hm5.bytesAt_write (r := 0) (o := 0) (n := 8) (b := bumpW) (sz := 8) rfl (by omega)
      (fun i hi' => findWrite_head hi')
    simp only [BitVec.add_zero] at hb
    exact (congrArg (WordAt _ _ 8) hsi4).mp (wordAt_of_byteOf hb)
  have hw2 : WordAt st5.data.dmem (BitVec.ofNat 64 (q - 8)) 8 n := by
    have hb := hm5.bytesAt_write (r := 2) (o := 8) (n := 8) (b := BitVec.ofNat 64 (q - 16)) (sz := 16) rfl
      (by omega) (fun i hi' => by
        rw [findWrite_cons, ite_neg (by simp)]
        exact findWrite_head hi')
    rw [← BitVec.ofNat_add, show q - 16 + 8 = q - 8 by omega] at hb
    refine (congrArg (WordAt _ _ 8) ?_).mp (wordAt_of_byteOf hb)
    exact (congrArg BitVec.toNat dx4).trans en
  have hw1 : WordAt st5.data.dmem (BitVec.ofNat 64 (h + 8)) 8 (q - h - 32) := by
    have hb := hm5.bytesAt_write (r := 1) (o := 8) (n := 8) (b := BitVec.ofNat 64 h) (sz := 16) rfl
      (by omega) (fun i hi' => by
        rw [findWrite_cons, ite_neg (by simp), findWrite_cons, ite_neg (by simp)]
        exact findWrite_head hi')
    rw [← BitVec.ofNat_add] at hb
    exact (congrArg (WordAt _ _ 8) hr10).mp (wordAt_of_byteOf hb)
  have hout : ∀ p : BitVec 64, ¬ (0x10000000 ≤ p.toNat ∧ p.toNat < 0x10000008) →
      ¬ (h + 8 ≤ p.toNat ∧ p.toNat < h + 16) → ¬ (q - 8 ≤ p.toNat ∧ p.toNat < q) →
      st5.data.dmem.get? p = m.dmem.get? p := by
    intro p h1 h2 h3
    rw [hm5.get?_mem0 hwf, Env.ofMachine_mem0, hd4]
    rintro ⟨w, hw, b, sz, hb, hb1, hb2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> cases hb <;> dsimp only at hb1 hb2
    · rw [hbw] at hb1 hb2; exact h1 (by omega)
    · rw [hq16] at hb1 hb2; exact h3 (by omega)
    · rw [hhw] at hb1 hb2; exact h2 (by omega)
  obtain ⟨σ', T, I⟩ := aligned_ok hi hpre.2.2.1 hpre.2.2.2.2.1 hpos hq1.1 h16 (by omega) hw0 hw1 hw2 hout
    fun p hp' => hm5.kept hwf p (by rw [Env.ofMachine_mem0, hd4]; exact hp')
  refine memalign_tail (σ' := σ') hp hm hpc5 (by rw [en]; exact T)
    (hs4.trans (Match.saved hmE hm5 hwf rfl (by decide))) ((Match.reg_eq hmE hm5 rfl rfl).trans sp4) ?_
    ((Match.reg_eq hmE hm5 rfl rfl).trans r94) (by rw [ea, hq]; exact hqa) fun h' hi' => ⟨_, I, ?_⟩
  · show st5.data.regs.get64 .rax = _
    rw [hm5.regs .rax _ rfl]
    simp only [Sym.eval, Env.base_ofMachine_eq, env, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.getD_some]
    exact e16.symm
  · rw [huq h' hi', en]
    unfold bumpNext
    omega

/-- **A call of `posix_memalign`**, for the witness's runtime; with room in the heap and an alignment of at most 4096 it
does not fail. -/
theorem memalign_room (hp : Placed (libcOf N) k) (hdf : DfKept) (σ : RtState) : Spec (Kraken.label! "posix_memalign")
    (fun m ↦ PosixMemalignPre (wrt B) S σ m ∧ m.df = false)
    (fun m m' ↦ (∃ σ', MemalignEnd B S σ σ' m m' ∧ MemalignRoom σ σ' m m') ∧ m'.df = false) := by
  refine spec_df' hdf (fun _ h => h.2) fun m ⟨hm, _⟩ => ?_
  obtain ⟨hpre, ⟨ka, hka, ha⟩, -, -, -, -, hpos⟩ := id hm
  rw [lbl hp (i := 41) rfl]
  refine run0 hp rfl (by simp [pm0]) e_pm0 (fun _ h => nomatch h) rfl fun st1 hm1 hpc1 => ?_
  have hd1 : st1.data.dmem = m.dmem := hm1.dmem_eq (Env.wf_nil _) rfl
  have hs1 : Saved m st1.data := Match.saved (match_nil _) hm1 (Env.wf_nil _) rfl (by decide)
  have hsp1 : reg st1.data .rsp = rspOf m := Match.reg_eq (match_nil _) hm1 rfl rfl
  have hpc1 := pc_cond (P := 16 < (reg m .rsi).toNat) hpc1 (by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult, Env.ofMachine_regs]
    rw [toNat_eq_iff]
    simp only [BitVec.toNat_ofNat]
    by_cases h : 16 < (m.regs.get64 .rsi).toNat
    · simp [h, show ¬ (m.regs.get64 .rsi).toNat < 16 by omega,
        show (m.regs.get64 .rsi).toNat ≠ 16 by omega]
    · simp only [h, decide_false]
      simp
      omega)
  by_cases hbig : 16 < (reg m .rsi).toNat
  · rw [ite_eq_left hbig, lbl hp (i := 79) rfl] at hpc1
    refine memalign_pal hp hm hbig hpc1 hd1 hs1 ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨hsp1, Match.reg_eq (match_nil _) hm1 rfl rfl, Match.reg_eq (match_nil _) hm1 rfl rfl,
      Match.reg_eq (match_nil _) hm1 rfl rfl⟩
  rw [ite_eq_right hbig] at hpc1
  have hk4 : ka ≤ 4 := by
    apply Classical.byContradiction
    intro hk
    have : 2 ^ 5 ≤ 2 ^ ka := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine run0 hp rfl (by simp [pm1]) e_pm1 (fun _ h => nomatch h) hpc1 fun st2 hm2 hpc2 => ?_
  simp only [PcOk] at hpc2
  rw [lbl hp (i := 23) rfl] at hpc2
  have hd2 := (hm2.dmem_eq (Env.wf_nil _) rfl).trans hd1
  have hs2 := hs1.trans (Match.saved (match_nil _) hm2 (Env.wf_nil _) rfl (by decide))
  have hsp2 : reg st2.data .rsp = rspOf m := (Match.reg_eq (match_nil _) hm2 rfl rfl).trans hsp1
  have hrdi2 : reg st2.data .rdi = reg m .rdx := by
    show st2.data.regs.get64 .rdi = _
    rw [hm2.regs .rdi _ rfl]
    exact Match.reg_eq (r := .rdx) (match_nil _) hm1 rfl rfl
  have hr92 : reg st2.data .r9 = reg m .rdi := by
    show st2.data.regs.get64 .r9 = _
    rw [hm2.regs .r9 _ rfl]
    exact Match.reg_eq (r := .rdi) (match_nil _) hm1 rfl rfl
  have hr82 : (reg st2.data .r8).toNat = 3 := by
    show (st2.data.regs.get64 .r8).toNat = _
    rw [hm2.regs .r8 _ rfl]
    rfl
  refine Eventually.bind (core_room hp hpre hpc2 hd2 (by rw [hrdi2]; exact hpos))
    fun st3 ⟨hpc3, hk3, hres⟩ => ?_
  rw [hrdi2] at hres
  refine disp hp hpc3 (by rw [hk3.r8, hr82]) fun st4 hpc4 hk4' ha4 hd4 => ?_
  have hs4 := hs2.trans (hk3.saved.trans hk4'.saved)
  have hsp4 : reg st4.data .rsp = rspOf m := hk4'.rsp.trans (hk3.rsp.trans hsp2)
  rcases hres with ⟨h0, hd3, h, hi, hno⟩ | ⟨hA, h, hi, hI⟩
  · -- the core failed
    refine run0 hp (i := 43) rfl (by simp [pm2]) e_pm2 (fun _ h => nomatch h) hpc4 fun st5 hm5 hpc5 => ?_
    have hpc5 := pc_cond (P := True) hpc5 (by
      rw [eval_test_self]
      simp only [Sym.eval, Env.ofMachine_regs]
      rw [show st4.data.regs.get64 .rax = 0 from ha4.trans h0]
      rfl)
    rw [ite_eq_left trivial, lbl hp (i := 45) rfl] at hpc5
    refine memalign_fail hp hpre hpc5 ((hm5.dmem_eq (Env.wf_nil _) rfl).trans (hd4.trans hd3))
      (hs4.trans (Match.saved (match_nil _) hm5 (Env.wf_nil _) rfl (by decide)))
      ((Match.reg_eq (match_nil _) hm5 rfl rfl).trans hsp4) fun h' hi' _ => ?_
    have := hi.bump.2.symm.trans hi'.bump.2
    omega
  · refine memalign_tail (σ' := grant σ (reg st3.data .rax) (reg m .rdx).toNat) hp hm hpc4 (by rw [hd4]; exact hA.taken)
      hs4 hsp4 ha4 (hk4'.r9.trans (hk3.r9.trans hr92)) (by rw [ha]; exact aligned16 hA.al hk4)
      fun h' hi' =>
      ⟨bumpNext h (reg m .rdx).toNat, ?_, ?_⟩
    · rw [hd4]
      exact hI
    · have := hi.bump.2.symm.trans hi'.bump.2
      unfold bumpNext
      omega

/-- **`posix_memalign` meets its contract**, for the witness's runtime. -/
theorem posixMemalign_spec (hp : Placed (libcOf N) k) (hdf : DfKept) (hR : Host.refuses := by trivial) : PosixMemalignSpec (wrt B) S := fun σ m h =>
  (memalign_room hp hdf σ m ⟨h.1, h.2.df⟩).mono fun _ ⟨h1, h2, ⟨σ', ⟨h3, h4⟩, _⟩, h5⟩ =>
    ⟨h1, h2, ⟨σ', h3.imp (fun ⟨e, q, _, hq⟩ => ⟨e, q, hq⟩) fun ⟨a, b, c⟩ ↦ ⟨a, b, c, hR⟩, h4⟩, h5⟩

end

end

#guard_axioms posixMemalign_spec

end ProverAsm.Runtime.LibcWitness
