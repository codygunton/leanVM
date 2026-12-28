module

public import ProverX64V3Clmul.Hints.Closure.Turn

/-!
# `TABLE`'s closure: the probe of `index` for `g^j`

`probe_step`: from `b15` with the slot count in RDI, the mask in RCX and the home slot in R13:
`b15` (the count is not zero), `b16` (the slots), the loop `b17`-`b19`
(`FindProof.probe_loop`). An empty slot misses `g^j` (on to `b9`); the key is found (on to
`b20`).
-/

namespace ProverX64V3Clmul.Hints.ClosureProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Calib LeanVM.Parameters
open ProverX64V3Clmul.Execute.HintsGPowClosure02
open ProverX64V3Clmul.Hints.ExtendProof (add_off inRange_elim apart_of_pred load_word
  alignAt_eval align_eval)
open ProverX64V3Clmul.Hints (wordAt_of_kword apart_symm)

public section

variable [Host] {k : Nat} {c : CCall}

/-- The probe loop's state at `b17`, offset `jj` from the home slot of `y` in `ci`: the slots'
pointer in RAX, the mask in RCX, the slot in R13. -/
structure PAt (k : Nat) (c : CCall) (j : Nat) (d0 : MachineData) (ci : FindProof.Co)
    (y : BitVec 64) (jj : Nat) (st : MachineState) : Prop where
  q : QAt k c j b17Offset d0 y st
  rcx : reg st.data .rcx = BitVec.ofNat 64 (ci.n - 1)
  rax : reg st.data .rax = ci.slots
  r13 : reg st.data .r13 = BitVec.ofNat 64 ((FindProof.homeOf ci y + jj) % ci.n)

theorem QAt.keep {j o o' : Nat} {d0 : MachineData} {y : BitVec 64} {st st' : MachineState}
    (Q : QAt k c j o d0 y st) (hpc : st'.pc = Host.addrOf (k + o'))
    (hr : reg st'.data .rsp = reg st.data .rsp) (hdf : st'.data.df = st.data.df)
    (hk : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r14, .rsi, .rdx, .r15], reg st'.data r = reg st.data r)
    (hd : st'.data.dmem = st.data.dmem) : QAt k c j o' d0 y st' :=
  ⟨hpc, hr.trans Q.rsp, hdf.trans Q.df,
    Q.regs.keep fun r hr' ↦ hk r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; tauto),
    hd.trans Q.mem, (hk .rsi (by simp)).trans Q.rsi, (hk .rdx (by simp)).trans Q.rdx,
    (hk .r15 (by simp)).trans Q.r15⟩

/-- **The probe of `index` for `y`**, from `b15` with the slot count in RDI, the mask in RCX and the
home slot in R13: `b15` (the count is not zero), `b16` (the slots), the loop `b17`-`b19`. An empty
slot misses `y` (on to `b9`); the key `y` is found (on to `b20`). -/
theorem probe_step (hp : Placed code k) (C : CCtx c) {j : Nat} {σ : RtState}
    {h : GPowHdr} {d0 : MachineData} (cr : CCarry c σ (h.blocks (tAt j)) d0)
    (hg : GPowAt d0.dmem c.loc h (tAt j)) (hinv : (tAt j).Inv) {y : BitVec 64} {st : MachineState}
    {R : MachineState → Prop} (Q : QAt k c j b15Offset d0 y st)
    (hrdi : reg st.data .rdi = BitVec.ofNat 64 (LogMissProof.idxOf h (tAt j)).n)
    (hrcx : reg st.data .rcx = BitVec.ofNat 64 ((LogMissProof.idxOf h (tAt j)).n - 1))
    (hr13 : reg st.data .r13 = BitVec.ofNat 64 (FindProof.homeOf (LogMissProof.idxOf h (tAt j)) y))
    (hmiss : ∀ st', QAt k c j b9Offset d0 y st' → (tAt j).index.find (FindProof.kOf y) = none →
      Eventually c.run.tr R st')
    (hfound : ∀ st', QAt k c j b20Offset d0 y st' →
      ((tAt j).index.find (FindProof.kOf y)).isSome → Eventually c.run.tr R st') :
    Eventually c.run.tr R st := by
  set t := tAt j with ht
  have hco := co_at cr hg hinv
  set ci := LogMissProof.idxOf h t with hci
  have hnle := hco.n_le
  have hn2 := hco.n_pos
  have w64 := (gp_words hg).2.2.1
  have cr0 := cr.congr C Q.mem
  -- `b15`: the slot count is not zero.
  refine run_fr C cr0 (b15_in_code.trans hp.1 (List.cons_ne_nil _ _)) q15.run
    (fun _ h ↦ by rw [q15_exit] at h; cases h) Q.pc Q.rsp q15_mem fun st1 hpc1 hr1 hd1 hdf1 ↦ ?_
  have k1 : ∀ r, reg st1.data r = reg st.data r := fun r ↦ keep_frS q15_regs Q.rsp hr1 (mem_allRegs r)
  rw [q15_exit] at hpc1
  have hc15 : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rdi) (.reg .rdi)) (.lit 0)).eval
      (frEnv c st.data 0) = false := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .rdi) (reg st.data .rdi))
      (BitVec.ofNat 64 0) = false
    rw [hrdi]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    rw [eq_ofNat (by omega) (by decide)]
    simp only [decide_eq_false_iff_not]
    omega
  simp only [PcOk, hc15, Bool.false_eq_true, ↓reduceIte] at hpc1
  have er1 : rspOf st1.data = c.base + 8#64 := (k1 .rsp).trans Q.rsp
  -- `b16`: the slots' pointer.
  refine run_fr C (cr0.congr C hd1) (b16_in_code.trans hp.1 (List.cons_ne_nil _ _)) q16.run
    (fun _ h ↦ by rw [q16_exit] at h; cases h) (by rw [hpc1, Nat.add_assoc, b15_next]) er1 q16_mem
    fun st2 hpc2 hr2 hd2 hdf2 ↦ ?_
  obtain ⟨hrax2, hk2⟩ := q16_regs
  rw [q16_exit] at hpc2
  simp only [PcOk] at hpc2
  have k12 : ∀ r, r ≠ .rax → reg st2.data r = reg st.data r := fun r hr' ↦
    (keep_frS hk2 er1 hr2 (mem_erase_all hr')).trans (k1 r)
  have eax2 : reg st2.data .rax = ci.slots :=
    (hr2 _ _ hrax2).trans (by
      show (frEnv c st1.data 0).load 0 64 8 = ci.slots
      rw [ld0 (by rw [hd1, Q.mem]; exact w64), BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rfl)
  have L0 : PAt k c j d0 ci y 0 st2 :=
    ⟨Q.keep (by rw [hpc2, Nat.add_assoc, b16_next]) (k12 .rsp (by decide)) (hdf2.trans hdf1)
        (fun r hr' ↦ k12 r (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
          rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) (hd2.trans hd1),
      (k12 .rcx (by decide)).trans hrcx, eax2,
      by rw [k12 .r13 (by decide), hr13, Nat.add_zero, Nat.mod_eq_of_lt (hco.home_lt y)]⟩
  -- The loop.
  refine FindProof.probe_loop hco.wf (y := y) (PAt k c j d0 ci y)
    (fun jj st P hj hfull next ↦ ?_) L0
  set q := (FindProof.homeOf ci y + jj) % ci.n with hq
  have hqlt : q < ci.n := Nat.mod_lt _ (by omega)
  have crP := cr.congr C P.q.mem
  -- `b17`: the slot's key.
  have hkw := wordAt_of_kword (hco.key q hqlt)
  have hsa : (ci.slots + BitVec.ofNat 64 (16 * q)).toNat = ci.slots.toNat + 16 * q :=
    FindProof.toNat_off (by decide) hco.slotsNW hqlt
  set envS := Env.ofMachine st.data [(ci.slots + BitVec.ofNat 64 (16 * q), 8)] (fun _ ↦ 0) 0
    with henvS
  have hsb : (h.index.slots, 16 * (tAt j).index.slots.size) ∈ h.blocks (tAt j) := by
    simp [GPowHdr.blocks, IndexHdr.blocks]
  have hwfS : envS.WF := by
    have hnw := hco.slotsNW
    unfold NoWrap at hnw
    refine Env.wf_of ⟨⟨fun o ho ↦ by
        show (st.data.dmem.get? _).isSome
        rw [P.q.mem]; exact hkw.1 o ho,
      by show (ci.slots + BitVec.ofNat 64 (16 * q)).toNat + 8 ≤ 2 ^ 64; rw [hsa]; omega⟩, trivial⟩
      (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)
  have hmS : Match envS slotS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial ⟨?_, trivial⟩
    simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, Env.ofMachine_regs,
      shiftCount, shiftMask]
    rw [show st.data.regs.get64 .rax = reg st.data .rax from rfl, P.rax,
      show st.data.regs.get64 .r13 = reg st.data .r13 from rfl, P.r13,
      show ((4#64).setWidth 8).toNat &&& 63 = 4 from rfl, FindProof.shl4_ofNat (by omega),
      show envS.base 0 = ci.slots + BitVec.ofNat 64 (16 * q) from rfl,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine run_blk C.ok.toOk (b17_in_code.trans hp.1 (List.cons_ne_nil _ _)) q17.run hwfS (.cons (crP.blkIn C hsb (by
      have : ci.n = (tAt j).index.slots.size := rfl
      omega)) .nil)
    (fun _ h ↦ by rw [q17_exit] at h; cases h) P.q.pc hmS fun st8 hm8 hpc8 hdf8 ↦ ?_
  obtain ⟨hr88, hk8⟩ := q17_regs
  have hd8 : st8.data.dmem = st.data.dmem := hm8.dmem_eq hwfS q17_mem
  have hkey : envS.load 0 0 8 = (ci.t.slots[q]!).1.lane.toBitVec := by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf,
      show envS.base 0 = ci.slots + BitVec.ofNat 64 (16 * q) from rfl,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Env.ofMachine_mem0, P.q.mem, hkw.2,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have k8 : ∀ r, r ≠ .rdi → reg st8.data r = reg st.data r := fun r hr' ↦
    hm8.regs _ _ (hk8 r (mem_erase_all hr'))
  have hk8' : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r14, .rsi, .rdx, .r15], reg st8.data r = reg st.data r :=
    fun r hr' ↦ k8 r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  rw [q17_exit] at hpc8
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low, ext, Width.bits,
    BitVec.setWidth_eq, hkey, BitVec.and_self] at hpc8
  by_cases h0 : (ci.t.slots[q]!).1 = 0
  · -- An empty slot: `y` missed.
    have : (ci.t.slots[q]!).1.lane.toBitVec = 0#64 := by rw [h0]; rfl
    simp only [this, beq_self_eq_true, ↓reduceIte] at hpc8
    rw [hp.label label_23_at, label_23_eq] at hpc8
    exact hmiss st8 (P.q.keep hpc8 (k8 .rsp (by decide)) hdf8 hk8' hd8)
      (FindProof.find_of_empty hco.wf hj hfull h0)
  have hne0 : ((ci.t.slots[q]!).1.lane.toBitVec == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro he
    exact h0 ((FindProof.kOf_eq he).trans rfl)
  simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hpc8
  have er8 : rspOf st8.data = c.base + 8#64 := (k8 .rsp (by decide)).trans P.q.rsp
  have h88 : reg st8.data .rdi = (ci.t.slots[q]!).1.lane.toBitVec := (hm8.regs _ _ hr88).trans hkey
  -- `b18`: the key against `y`.
  refine run_fr C (crP.congr C hd8) (b18_in_code.trans hp.1 (List.cons_ne_nil _ _)) q18.run
    (fun _ h ↦ by rw [q18_exit] at h; cases h) (by rw [hpc8, Nat.add_assoc, b17_next]) er8 q18_mem
    fun st9 hpc9 hr9 hd9 hdf9 ↦ ?_
  have k9 : ∀ r, reg st9.data r = reg st8.data r := fun r ↦ keep_frS q18_regs er8 hr9 (mem_allRegs r)
  have hk9' : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r14, .rsi, .rdx, .r15], reg st9.data r = reg st.data r :=
    fun r hr' ↦ (k9 r).trans (hk8' r hr')
  rw [q18_exit] at hpc9
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, low_W64, Env.ofMachine_regs] at hpc9
  rw [show st8.data.regs.get64 .rdi = reg st8.data .rdi from rfl, h88,
    show st8.data.regs.get64 .rsi = reg st8.data .rsi from rfl, hk8' .rsi (by simp), P.q.rsi] at hpc9
  by_cases heq : (ci.t.slots[q]!).1.lane.toBitVec = y
  · -- The key `y`: found.
    simp only [heq, beq_self_eq_true, ↓reduceIte] at hpc9
    rw [hp.label label_21_at, label_21_eq] at hpc9
    have hy : (ci.t.slots[q]!).1 = FindProof.kOf y := FindProof.kOf_eq heq
    have hfind := FindProof.find_of_found hco.wf (fun h ↦ h0 (hy.trans h))
      (hy ▸ FindProof.slot_some hqlt)
    exact hfound st9 (P.q.keep hpc9 ((k9 .rsp).trans (k8 .rsp (by decide))) (hdf9.trans hdf8) hk9'
      (hd9.trans hd8)) (by show (ci.t.find (FindProof.kOf y)).isSome = true; rw [hfind]; rfl)
  simp only [(beq_eq_false_iff_ne).mpr heq, Bool.false_eq_true, ↓reduceIte] at hpc9
  have er9 : rspOf st9.data = c.base + 8#64 := (k9 .rsp).trans er8
  -- `b19`: the next slot.
  refine run_fr C ((crP.congr C hd8).congr C hd9) (b19_in_code.trans hp.1 (List.cons_ne_nil _ _))
    q19.run (fun _ h ↦ by rw [q19_exit] at h; cases h) (by rw [hpc9, Nat.add_assoc, b18_next]) er9
    q19_mem fun st10 hpc10 hr10 hd10 hdf10 ↦ ?_
  obtain ⟨hr1310, hk10⟩ := q19_regs
  have k10 : ∀ r, r ≠ .r13 → reg st10.data r = reg st9.data r := fun r hr' ↦
    keep_frS hk10 er9 hr10 (mem_erase_all hr')
  rw [q19_exit] at hpc10
  simp only [PcOk] at hpc10
  rw [hp.label label_19_at, label_19_eq] at hpc10
  have hne' : (ci.t.slots[q]!).1 ≠ FindProof.kOf y := fun h ↦
    heq ((congrArg (fun a : K ↦ a.lane.toBitVec) h).trans (UInt64.toBitVec_ofBitVec y))
  refine next st10 h0 hne' ⟨P.q.keep hpc10 ((k10 .rsp (by decide)).trans ((k9 .rsp).trans
      (k8 .rsp (by decide)))) (hdf10.trans (hdf9.trans hdf8))
      (fun r hr' ↦ (k10 r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
        rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hk9' r hr'))
      (hd10.trans (hd9.trans hd8)),
    by rw [k10 .rcx (by decide), k9 .rcx, k8 .rcx (by decide)]; exact P.rcx,
    by rw [k10 .rax (by decide), k9 .rax, k8 .rax (by decide)]; exact P.rax, ?_⟩
  rw [hr10 _ _ hr1310]
  simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, Env.ofMachine_regs]
  rw [show st9.data.regs.get64 .r13 = reg st9.data .r13 from rfl, k9 .r13, k8 .r13 (by decide), P.r13,
    show st9.data.regs.get64 .rcx = reg st9.data .rcx from rfl, k9 .rcx, k8 .rcx (by decide), P.rcx,
    hco.n_sub]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show q < 2 ^ 64 by omega),
    show (1 : Nat) % 2 ^ 64 = 1 from rfl, Nat.mod_eq_of_lt (show q + 1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 2 ^ ci.e - 1 < 2 ^ 64 by rw [← hco.pow]; omega),
    Nat.and_two_pow_sub_one_eq_mod, ← hco.pow,
    Nat.mod_eq_of_lt (show (FindProof.homeOf ci y + (jj + 1)) % ci.n < 2 ^ 64 by
      have := Nat.mod_lt (FindProof.homeOf ci y + (jj + 1)) (show 0 < ci.n by omega); omega), hq,
    Nat.mod_add_mod, Nat.add_assoc]

end


end ProverX64V3Clmul.Hints.ClosureProof
