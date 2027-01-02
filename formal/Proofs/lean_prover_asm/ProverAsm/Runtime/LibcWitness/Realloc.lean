module

public import ProverAsm.Runtime.LibcWitness.Alloc

/-!
# `realloc` meets its contract

`realloc_fits`, `realloc_spec`: `realloc(p, n)` reads the old block's size `n0` from its header, allocates `n`
bytes by the core and, on success, copies the old block's first `min n0 n` bytes by a tail call of
`memcpy`. The old block stays where it was, no longer live; the runtime does not take its bytes
back.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

public section

theorem bytesOf_congr' {d d' : DataMem} {a : BitVec 64} {n : Nat}
    (h : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    NativeRustcX64.bytesOf d' a n = NativeRustcX64.bytesOf d a n :=
  List.map_congr_left fun i hi => by rw [h i (List.mem_range.mp hi)]

theorem inRange_mono {q p : BitVec 64} {l n : Nat} (h : InRange q l p) (hl : l ≤ n) :
    InRange q n p := by
  unfold InRange at h ⊢
  omega

section
variable [Host] {k B S : Nat} {N : Names}

/-- **A call of `realloc`**, for the witness's runtime, with `memcpy`'s contract; with room in the heap it does not
fail, and the bump word goes to `bumpNext`. -/
theorem realloc_fits (hp : Placed (libcOf N) k) (hdf : DfKept)
    (hmemcpy : Spec (Kraken.label! "memcpy") MemcpyPre MemcpyPost) : ∀ σ n0, Spec (Kraken.label! "realloc")
    (fun m ↦ RtPre (wrt B) S σ m ∧ (reg m .rdi, n0) ∈ σ.live ∧ Mapped m.dmem (reg m .rdi) n0 ∧
      NoWrap (reg m .rdi) n0 ∧ (∀ i < n0, ¬ scratchRet m S (reg m .rdi + BitVec.ofNat 64 i)) ∧
      0 < (reg m .rsi).toNat ∧ m.df = false)
    (fun m m' ↦ let p := reg m .rdi; let n := (reg m .rsi).toNat; let q := reg m' .rax
      (∃ σ', (((q = 0 ∧ RtPost (wrt B) S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live) ∨
        (q ≠ 0 ∧ RtPostRel (wrt B) S σ σ' (InRange p n0) (InRange p n0) m m' ∧
          Handed S σ σ' (InRange p n0) m m' q n ∧
          MallocAligned n q ∧ BytesAt m'.dmem q (NativeRustcX64.bytesOf m.dmem p (min n0 n)) ∧
          σ'.live = (q, n) :: σ.live.erase (p, n0))) ∧ HoleKept m m') ∧
        ∀ h, HeapInv σ m.dmem h → h + n ≤ 0x1fffffe0 → q ≠ 0 ∧ HeapInv σ' m'.dmem (bumpNext h n)) ∧ m'.df = false) := by
  intro σ n0
  refine spec_df' hdf (fun _ h => h.2.2.2.2.2.2) fun m ⟨hpre, hlive, hmap, hnw, _, hpos, _⟩ => ?_
  have hstk0 := stackOk_zero hpre.1
  obtain ⟨h, hi⟩ := hpre.2.1
  obtain ⟨a1, -, hhdr, -⟩ := hi.live _ hlive
  have a1' : 0x10000010 + 16 ≤ (reg m .rdi).toNat := a1
  have hn0 : n0 < 2 ^ 64 := by
    have e : wordOf m.dmem (reg m .rdi - 8#64) 8 = n0 := hhdr.2
    rw [← e]
    exact wordOf_lt _ _
  rw [lbl hp (i := 37) rfl]
  let p := reg m .rdi
  let env := Env.ofMachine m [(p - 8#64, 8)]
  have hp8 : (p - 8#64).toNat = p.toNat - 8 := by
    show (reg m .rdi - 8#64).toNat = (reg m .rdi).toNat - 8
    bv_omega
  have hwf : env.WF := Env.wf_of ⟨⟨hhdr.1, by unfold NoWrap; rw [hp8]; omega⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm : Match env sHdr m := match_ofMachine ⟨rfl, trivial⟩
    ⟨by simp [Sym.eval, Env.base_ofMachine_eq, p, BitVec.sub_add_cancel], trivial⟩ trivial trivial
    trivial
  refine exec_then (blk hp rfl (by simp [re0])) e_re0 hwf (fun _ h => nomatch h) hm
    fun st1 hm1 hpc1 => ?_
  simp only [PcOk] at hpc1
  rw [lbl hp (i := 23) rfl] at hpc1
  have hload : env.load 0 0 8 = BitVec.ofNat 64 n0 := load_of_wordAt (by
    rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0, BitVec.add_zero]
    exact hhdr)
  have hd1 : st1.data.dmem = m.dmem := hm1.dmem_eq hwf rfl
  have hs1 : Saved m st1.data := Match.saved hm hm1 hwf rfl (by decide)
  have hsp1 : reg st1.data .rsp = rspOf m := Match.reg_eq hm hm1 rfl rfl
  have hmin : ∀ r : Reg64, st1.data.regs.get64 r = (Sym.ite
      ((SBool.cmp .ult .W64 (.load 0 0 8) (.reg .rsi)).not.and
        (SBool.cmp .eq .W64 (.load 0 0 8) (.reg .rsi)).not) (.reg .rsi) (.load 0 0 8)).eval env →
      (st1.data.regs.get64 r).toNat = min n0 (reg m .rsi).toNat := by
    intro r hr
    rw [hr]
    simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64, hload, env, Env.ofMachine_regs]
    have hn : (BitVec.ofNat 64 n0).toNat = n0 := by rw [BitVec.toNat_ofNat]; omega
    by_cases hc : n0 < (reg m .rsi).toNat ∨ n0 = (reg m .rsi).toNat
    · have : (!(BitVec.ofNat 64 n0).ult (reg m .rsi) && !(BitVec.ofNat 64 n0 == reg m .rsi)) =
          false := by
        rcases hc with hc | hc
        · simp [BitVec.ult, hn, hc]
        · have : BitVec.ofNat 64 n0 = reg m .rsi := BitVec.eq_of_toNat_eq (by rw [hn]; exact hc)
          simp [this]
      rw [this]
      simp only [Bool.false_eq_true, ite_false, hn]
      omega
    · have : (!(BitVec.ofNat 64 n0).ult (reg m .rsi) && !(BitVec.ofNat 64 n0 == reg m .rsi)) =
          true := by
        have h1 : ¬ n0 < (reg m .rsi).toNat := fun h => hc (.inl h)
        have h2 : BitVec.ofNat 64 n0 ≠ reg m .rsi := fun h => hc (.inr (by rw [← h, hn]))
        simp [BitVec.ult, hn, h1, h2]
      rw [this]
      simp only [ite_true]
      show (reg m .rsi).toNat = _
      omega
  have hr10 : (reg st1.data .r10).toNat = min n0 (reg m .rsi).toNat := hmin .r10 (hm1.regs .r10 _ rfl)
  have hr91 : reg st1.data .r9 = p := by
    show st1.data.regs.get64 .r9 = _
    rw [hm1.regs .r9 _ rfl]
    simp [Sym.eval, Env.base_ofMachine_eq, env, BitVec.sub_add_cancel]
  have hrdi1 : reg st1.data .rdi = reg m .rsi := hm1.regs .rdi _ rfl
  have hr81 : (reg st1.data .r8).toNat = 2 := by
    show (st1.data.regs.get64 .r8).toNat = _
    rw [hm1.regs .r8 _ rfl]
    rfl
  refine Eventually.bind (core_room hp hpre hpc1 hd1 (by rw [hrdi1]; exact hpos))
    fun st3 ⟨hpc3, hk3, hres⟩ => ?_
  rw [hrdi1] at hres
  refine disp hp hpc3 (by rw [hk3.r8, hr81]) fun st4 hpc4 hk4 ha4 hd4 => ?_
  have hs4 := hs1.trans (hk3.saved.trans hk4.saved)
  have hsp4 : reg st4.data .rsp = rspOf m := hk4.rsp.trans (hk3.rsp.trans hsp1)
  refine run0 hp (i := 38) rfl (by simp [re1]) e_re1 (fun _ h => nomatch h) hpc4
    fun st5 hm5 hpc5 => ?_
  have hd5 := (hm5.dmem_eq (Env.wf_nil _) rfl).trans hd4
  have hs5 := hs4.trans (Match.saved (match_nil _) hm5 (Env.wf_nil _) rfl (by decide))
  have hsp5 : reg st5.data .rsp = rspOf m := (Match.reg_eq (match_nil _) hm5 rfl rfl).trans hsp4
  have ha5 : reg st5.data .rax = reg st3.data .rax := (Match.reg_eq (match_nil _) hm5 rfl rfl).trans ha4
  have hpc5 := pc_cond (P := reg st3.data .rax = 0) hpc5 (by
    rw [eval_test_self]
    simp only [Sym.eval, Env.ofMachine_regs]
    rw [show st4.data.regs.get64 .rax = reg st3.data .rax from ha4, Bool.eq_iff_iff, beq_iff_eq,
      decide_eq_true_iff]
    rfl)
  by_cases h0 : reg st3.data .rax = 0
  · rw [ite_eq_left h0, lbl hp (i := 40) rfl] at hpc5
    have hd3 : st3.data.dmem = m.dmem := by
      rcases hres with ⟨_, h, _⟩ | hA
      · exact h
      · exact absurd h0 hA.1.ne
    have hno : ∀ h, HeapInv σ m.dmem h → ¬ h + (reg m .rsi).toNat ≤ 0x1fffffe0 := fun h hi hr => by
      rcases hres with ⟨_, _, h', hi', hf⟩ | hA
      · obtain rfl : h = h' := hi.bump.2.symm.trans hi'.bump.2
        omega
      · exact hA.1.ne h0
    refine Eventually.mono (ret0 hp (i := 40) rfl (by simp [re3]) e_re3 rfl rfl rfl (by decide) hpc5
      hstk0 hsp5 (hd5.trans hd3)) fun st6 ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, ?_⟩
    exact ⟨σ, ⟨.inl ⟨by rw [h4, ha5, h0], rtPost_same hpre (hs5.trans h5) h3 _, rfl⟩, holeKept_of_eq h3⟩,
      fun h hi hr => absurd hr (hno h hi)⟩
  rw [ite_eq_right h0] at hpc5
  obtain ⟨h0', -⟩ | ⟨hA, hb, hib, hinvb⟩ := hres
  · exact absurd h0' h0
  generalize hn : (reg m .rsi).toNat = n at hA hr10 hinvb
  generalize hqd : reg st3.data .rax = q at hA ha5 h0 hinvb
  have hmn : min n0 n ≤ n := Nat.min_le_right _ _
  have hmn0 : min n0 n ≤ n0 := Nat.min_le_left _ _
  refine run0 hp (i := 39) rfl (by simp [re2]) e_re2 (fun _ h => nomatch h) hpc5
    fun st6 hm6 hpc6 => ?_
  simp only [PcOk] at hpc6
  have hd6 : st6.data.dmem = st3.data.dmem := (hm6.dmem_eq (Env.wf_nil _) rfl).trans hd5
  have hs6 := hs5.trans (Match.saved (match_nil _) hm6 (Env.wf_nil _) rfl (by decide))
  have hsp6 : reg st6.data .rsp = rspOf m := (Match.reg_eq (match_nil _) hm6 rfl rfl).trans hsp5
  have hdi6 : reg st6.data .rdi = q := by
    show st6.data.regs.get64 .rdi = _
    rw [hm6.regs .rdi _ rfl]
    exact ha5
  have hsi6 : reg st6.data .rsi = p := by
    show st6.data.regs.get64 .rsi = _
    rw [hm6.regs .rsi _ rfl]
    show st5.data.regs.get64 .r9 = _
    rw [Match.reg_eq (r := .r9) (match_nil _) hm5 rfl rfl]
    show reg st4.data .r9 = _
    rw [hk4.r9, hk3.r9, hr91]
  have hdx6 : (reg st6.data .rdx).toNat = min n0 n := by
    show (st6.data.regs.get64 .rdx).toNat = _
    rw [hm6.regs .rdx _ rfl]
    show (st5.data.regs.get64 .r10).toNat = _
    rw [Match.reg_eq (r := .r10) (match_nil _) hm5 rfl rfl]
    show (reg st4.data .r10).toNat = _
    rw [hk4.r10, hk3.r10, hr10]
  have hslot := slot_same hpre hA.same
  have hnotown : ∀ i < n0, ¬ σ.own (p + BitVec.ofNat 64 i) := hpre.2.2.1.1 _ hlive
  have hpsame : ∀ i < n0, st3.data.dmem.get? (p + BitVec.ofNat 64 i) =
      m.dmem.get? (p + BitVec.ofNat 64 i) := fun i hi => hA.same _ (hnotown i hi)
  have hpre6 : MemcpyPre st6.data := by
    refine ⟨StackOk.of_kept hstk0 hsp6 (fun p hp' => by rw [hd6]; exact hA.kept p hp'), ?_, ?_, ?_,
      ?_, ?_, ?_⟩ <;> simp only [hdi6, hdx6, hsi6]
    · rw [hd6]
      exact fun i hi => hA.mapped i (by omega)
    · rw [hd6]
      exact fun i hi => hA.kept _ (hmap i (by omega))
    · have := hA.nowrap
      unfold NoWrap at this ⊢
      omega
    · unfold NoWrap at hnw ⊢
      exact Nat.le_trans (Nat.add_le_add_left hmn0 _) hnw
    · by_cases hz : min n0 n = 0
      · rw [hz]
        unfold Apart
        omega
      · exact apart_of_disjoint (by have := hA.nowrap; unfold NoWrap at this ⊢; omega)
          (by unfold NoWrap at hnw ⊢; exact Nat.le_trans (Nat.add_le_add_left hmn0 _) hnw)
          (by omega)
          fun i hi j hj he => hnotown j (by omega) (he ▸ hA.own i (by omega))
    · rw [show rspOf st6.data = rspOf m from hsp6]
      exact hA.apart_slot' hpre hmn
  refine Eventually.mono (Spec.apply hmemcpy hpc6 hpre6) fun st7 ⟨h1, h2, h3⟩ => ?_
  obtain ⟨h3a, h3b, h3c, h3d⟩ := h3
  have hret : retOf st6.data = retOf m := retOf_eq hsp6 (by rw [hd6]; exact hslot)
  have hs7 : Saved m st7.data := hs6.trans h3d
  have hsame7 : ∀ p', ¬ InRange q n p' → st7.data.dmem.get? p' = st3.data.dmem.get? p' :=
    fun p' hp' => by
      rw [h3c p' (by simp only [hdi6, hdx6]; exact fun h => hp' (inRange_mono h hmn)), hd6]
  have hk37 : Kept st3.data.dmem st7.data.dmem := fun p' hp' => h3d.2 p' (by rw [hd6]; exact hp')
  refine ⟨by rw [h1, hret], by rw [h2, show rspOf st6.data = rspOf m from hsp6], ?_⟩
  rw [show reg st7.data .rax = q from h3a.trans hdi6]
  have hsub : ((q, n) :: σ.live.erase (p, n0)).Sublist (grant σ q n).live :=
    List.erase_sublist.cons_cons _
  have hI : HeapInv ⟨(grant σ q n).own, (q, n) :: σ.live.erase (p, n0), σ.tls, σ.thr, σ.arg⟩ st7.data.dmem
      (bumpNext hb n) :=
    (hinvb.frame fun p' hp' => hsame7 p' hp'.2.1).sub fun _ hb => hsub.subset hb
  refine ⟨⟨(grant σ q n).own, (q, n) :: σ.live.erase (p, n0), σ.tls, σ.thr, σ.arg⟩, ⟨.inr ⟨hA.ne,
    ⟨savedOff_of_saved hs7,
      ⟨_, hI⟩,
      LiveApart.kept (liveApart_sub hA.apart hsub) hk37,
      fun p' hp' => ?_, fun _ h => .inl h.1, gotSlots_sub (hA.got_frame hsame7) hsub, rfl, rfl⟩, hA.handed hpre _ hk37,
    fun j hj _ => aligned16 hA.al hj, ?_, rfl⟩, hA.holeKept fun p' hu => hsame7 p'
      (not_inRange_of_unm hA.mapped (by rw [hA.unm p' hu]; exact hu))⟩, fun h hi _ => ⟨hA.ne, ?_⟩⟩
  · have hno : ¬ σ.own p' := fun h => hp' (.inl h)
    rw [hsame7 p' (fun hr => hno (hA.inRange_own hr))]
    exact hA.same p' hno
  · have := h3b
    simp only [hdi6, hdx6, hsi6, hd6] at this
    rw [bytesOf_congr' fun i hi => hpsame i (by omega)] at this
    exact this
  · obtain rfl : h = hb := hi.bump.2.symm.trans hib.bump.2
    exact hI

/-- **`realloc` meets its contract**, for the witness's runtime, with `memcpy`'s contract. -/
theorem realloc_spec (hp : Placed (libcOf N) k) (hdf : DfKept)
    (hmemcpy : Spec (Kraken.label! "memcpy") MemcpyPre MemcpyPost) (hR : Host.refuses := by trivial) : ReallocSpec (wrt B) S := fun σ n0 m hm =>
  (realloc_fits hp hdf hmemcpy σ n0 m ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.df⟩).mono fun _ ⟨h1, h2, ⟨σ', h, _⟩, hd⟩ =>
    ⟨h1, h2, ⟨σ', h.imp_left fun h ↦ h.imp_left fun ⟨a, b, c⟩ ↦ ⟨a, b, c, hR⟩⟩, hd⟩

end

end

end ProverAsm.Runtime.LibcWitness
