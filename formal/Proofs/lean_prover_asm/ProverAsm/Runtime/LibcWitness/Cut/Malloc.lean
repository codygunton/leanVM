module

public import ProverAsm.Runtime.LibcWitness.Cut.Basic
import ProverAsm.Heavy
public import ProverAsm.Runtime.LibcWitness.Alloc

/-!
# `malloc` of a library in pieces

HELD, a pilot. Written by `w1l-standin/cut.py` from main's proofs: only the places of the blocks are other ones (`LibAt`).
-/

namespace ProverAsm.Runtime.LibcWitness.Cut

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

public section

variable [Host] {κ : Nat → Nat} {B S : Nat} {N : Names}

/-- The heap is full: `libcw_fail` sets RAX to `0` and goes to `libcw_disp`. -/
theorem fail_path (hp : LibAt N κ) {st : MachineState} (hpc : st.pc = Host.addrOf (κ 30))
    {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (κ 26) → KeepR st.data st'.data →
      reg st'.data .rax = 0 → st'.data.dmem = st.data.dmem → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  run0 hp rfl (by simp [fa0]) e_fa0 (fun _ h => nomatch h) hpc fun st' hm hpc' => by
    simp only [PcOk] at hpc'
    exact cont st' (hpc'.trans (lbl hp (i := 26) rfl))
      (KeepR.run0 hm rfl rfl rfl rfl (by decide)) (hm.regs .rax _ rfl)
      (hm.dmem_eq (Env.wf_nil _) rfl)

/-- **The allocator's core**: it fails only with no room, and it moves the bump word to `bumpNext`. -/
theorem core_room (hp : LibAt N κ) {σ : RtState} {m : MachineData} (hpre : RtPre (wrt B) S σ m)
    {st : MachineState} (hpc : st.pc = Host.addrOf (κ 23)) (hd : st.data.dmem = m.dmem)
    (hn0 : 0 < (reg st.data .rdi).toNat) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (κ 26) ∧
      KeepR st.data st'.data ∧ ((reg st'.data .rax = 0 ∧ st'.data.dmem = m.dmem ∧ ∃ h, HeapInv σ m.dmem h ∧ 0x1fffffe0 < h + (reg st.data .rdi).toNat) ∨
        (AllocOk σ m st'.data.dmem (reg st'.data .rax) (reg st.data .rdi).toNat ∧ ∃ h, HeapInv σ m.dmem h ∧
          HeapInv (grant σ (reg st'.data .rax) (reg st.data .rdi).toNat) st'.data.dmem (bumpNext h (reg st.data .rdi).toNat)))) st := by
  obtain ⟨h, hi⟩ := hpre.2.1
  have hlo : 0x10000010 ≤ h := hi.lo
  have hhi : h ≤ 0x20000000 := hi.hi
  let env0 := Env.ofMachine st.data [(bumpW, 8)]
  have hwf0 : env0.WF := Env.wf_of ⟨⟨by rw [Env.ofMachine_mem0, hd]; exact hi.bump.1,
    by unfold NoWrap; decide⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env0 sBump st.data := match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial
    ⟨by simp [Sym.eval, Env.base_ofMachine_eq], trivial⟩
  refine exec_at (blk hp rfl (by simp [co0])) e_co0 hwf0 (fun _ h => nomatch h) hpc hm0
    fun st1 hm1 hpc1 => ?_
  have hload : env0.load 0 0 8 = BitVec.ofNat 64 h := load_of_wordAt (by
    rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0, hd, BitVec.add_zero]
    exact hi.bump)
  have hd1 : st1.data.dmem = m.dmem := (hm1.dmem_eq hwf0 rfl).trans hd
  have hk1 : KeepR st.data st1.data := ⟨Match.reg_eq hm0 hm1 rfl rfl, Match.reg_eq hm0 hm1 rfl rfl,
    Match.reg_eq hm0 hm1 rfl rfl, Match.reg_eq hm0 hm1 rfl rfl,
    Match.saved hm0 hm1 hwf0 rfl (by decide)⟩
  have hrax1 : reg st1.data .rax = BitVec.ofNat 64 h := by
    show st1.data.regs.get64 .rax = _
    rw [hm1.regs .rax _ rfl]
    exact hload
  have hrdi1 : reg st1.data .rdi = reg st.data .rdi := Match.reg_eq hm0 hm1 rfl rfl
  have hpc1 := pc_cond (P := 0x1fffffe0 < h) hpc1 (by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult, hload]
    simp only [BitVec.toNat_ofNat, decide_eq_decide, Width.bits]
    rw [Nat.mod_eq_of_lt (show h < 2 ^ 64 by omega)])
  rw [nxt hp (i := 23) rfl] at hpc1
  by_cases hf0 : 0x1fffffe0 < h
  · rw [ite_eq_left hf0, lbl hp (i := 30) rfl] at hpc1
    exact fail_path hp hpc1 fun st' h1 h2 h3 h4 => .done _ ⟨h1, hk1.trans h2, .inl ⟨h3, h4.trans hd1, h, hi, by omega⟩⟩
  rw [ite_eq_right hf0] at hpc1
  refine run0 hp rfl (by simp [co1]) e_co1 (fun _ h => nomatch h) hpc1 fun st2 hm2 hpc2 => ?_
  have hd2 : st2.data.dmem = m.dmem := (hm2.dmem_eq (Env.wf_nil _) rfl).trans hd1
  have hk2 : KeepR st.data st2.data := hk1.trans (KeepR.run0 hm2 rfl rfl rfl rfl (by decide))
  have hrdi2 : reg st2.data .rdi = reg st.data .rdi :=
    (Match.reg_eq (match_nil _) hm2 rfl rfl).trans hrdi1
  have hrax2 : reg st2.data .rax = BitVec.ofNat 64 h :=
    (Match.reg_eq (match_nil _) hm2 rfl rfl).trans hrax1
  have hrcx2 : reg st2.data .rcx = bumpW := by
    show st2.data.regs.get64 .rcx = _
    rw [Match.reg_eq (r := .rcx) (match_nil _) hm2 rfl rfl]
    show st1.data.regs.get64 .rcx = _
    rw [hm1.regs .rcx _ rfl]
    rfl
  have hrdx1 : (st1.data.regs.get64 .rdx).toNat = 0x1fffffe0 - h := by
    rw [hm1.regs .rdx _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hload]
    rw [BitVec.toNat_sub_of_le (by simp; omega)]
    simp
    omega
  have hpc2 := pc_cond (P := 0x1fffffe0 - h < (reg st.data .rdi).toNat) hpc2 (by
    rw [eval_cmp_ult]
    show decide ((st1.data.regs.get64 .rdx).toNat < (reg st1.data .rdi).toNat) = _
    rw [hrdx1, hrdi1])
  by_cases hf1 : 0x1fffffe0 - h < (reg st.data .rdi).toNat
  · rw [ite_eq_left hf1, lbl hp (i := 30) rfl] at hpc2
    exact fail_path hp hpc2 fun st' h1 h2 h3 h4 => .done _ ⟨h1, hk2.trans h2, .inl ⟨h3, h4.trans hd2, h, hi, by omega⟩⟩
  rw [ite_eq_right hf1] at hpc2
  -- The allocation: the block `q = h + 16` of `n` bytes, its header at `h + 8`.
  have hn : h + (reg st.data .rdi).toNat ≤ 0x1fffffe0 := by omega
  let n := (reg st.data .rdi).toNat
  let q : BitVec 64 := BitVec.ofNat 64 (h + 16)
  have hq : q.toNat = h + 16 := by simp only [q, BitVec.toNat_ofNat]; omega
  have hqn : NoWrap q n := by unfold NoWrap; omega
  have hbw : bumpW.toNat = 0x10000000 := rfl
  have hhw : (BitVec.ofNat 64 h).toNat = h := by rw [BitVec.toNat_ofNat]; omega
  let env2 := Env.ofMachine st2.data [(bumpW, 8), (BitVec.ofNat 64 h, 16)]
  have hwf2 : env2.WF := by
    refine Env.wf_of ⟨⟨by rw [Env.ofMachine_mem0, hd2]; exact hi.bump.1,
      by unfold NoWrap; decide⟩, ⟨fun i hi' => ?_, ?_⟩, trivial⟩ (List.pairwise_pair.mpr ?_)
    · rw [Env.ofMachine_mem0, hd2]
      simp only at hi'
      have e : (BitVec.ofNat 64 h + BitVec.ofNat 64 i).toNat = h + i := by
        rw [toNat_add_ofNat _ _ (by omega), hhw]
      exact (hi.free _ (by rw [e]; omega) (by rw [e]; show h + i < 0x20000000; omega)).2
    · show (BitVec.ofNat 64 h).toNat + 16 ≤ 2 ^ 64
      omega
    · show bumpW.toNat + 8 ≤ (BitVec.ofNat 64 h).toNat ∨ _
      omega
  have hm2' : Match env2 sCo2 st2.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨by simp [Sym.eval, Env.base_ofMachine_eq]; exact hrcx2,
     by simp [Sym.eval, Env.base_ofMachine_eq]; exact hrax2, trivial⟩ trivial trivial trivial
  refine exec_at (blk hp rfl (by simp [co2])) e_co2 hwf2 (fun _ h => nomatch h) hpc2 hm2'
    fun st3 hm3 hpc3 => .done _ ⟨?_, ?_, .inr ?_⟩
  · simp only [PcOk] at hpc3
    rw [hpc3, nxt hp (i := 25) rfl]
  · exact hk2.trans ⟨Match.reg_eq hm2' hm3 rfl rfl, Match.reg_eq hm2' hm3 rfl rfl,
      Match.reg_eq hm2' hm3 rfl rfl, Match.reg_eq hm2' hm3 rfl rfl,
      Match.saved hm2' hm3 hwf2 rfl (by decide)⟩
  have hrax3 : reg st3.data .rax = q := by
    show st3.data.regs.get64 .rax = _
    rw [hm3.regs .rax _ rfl]
    simp only [Sym.eval, Env.base_ofMachine_eq, env2]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some, q]
    rw [BitVec.ofNat_add]
    rfl
  rw [hrax3]
  have hk3 : Kept m.dmem st3.data.dmem := fun p hp' => hm3.kept hwf2 p (by rw [Env.ofMachine_mem0, hd2]; exact hp')
  have hrdi2' : (st2.data.regs.get64 .rdi).toNat = n := congrArg BitVec.toNat hrdi2
  have hw0 : WordAt st3.data.dmem bumpW 8 (bumpNext h n) := by
    have hb := hm3.bytesAt_write (r := 0) (o := 0) (n := 8) (b := bumpW) (sz := 8) rfl (by omega)
      (fun i hi' => findWrite_head hi')
    simp only [BitVec.add_zero] at hb
    refine (congrArg (WordAt _ _ 8) ?_).mp (wordAt_of_byteOf hb)
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.base_ofMachine_eq, env2,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some,
      Env.ofMachine_regs]
    rw [show shiftCount Width.W64 4#64 = 4 from rfl, show BitVec.ofInt 64 16 = 16#64 from rfl]
    have hx : (BitVec.ofNat 64 h + 16#64 + st2.data.regs.get64 .rdi).toNat = h + 16 + n := by
      rw [BitVec.toNat_add, BitVec.toNat_add, hhw, hrdi2']
      simp only [BitVec.toNat_ofNat]
      omega
    rw [round_toNat _ (by rw [hx]; omega), hx]
    rfl
  have hq8 : q - 8#64 = BitVec.ofNat 64 h + BitVec.ofNat 64 8 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hq, toNat_add_ofNat _ _ (by rw [hhw]; omega), hhw]
    simp only [BitVec.toNat_ofNat]
    omega
  have hwH : WordAt st3.data.dmem (q - 8#64) 8 n := by
    have hb := hm3.bytesAt_write (r := 1) (o := 8) (n := 8) (b := BitVec.ofNat 64 h) (sz := 16) rfl
      (by omega) (fun i hi' => by
        rw [findWrite_cons, ite_neg (by simp)]
        exact findWrite_head hi')
    rw [hq8]
    refine (congrArg (WordAt _ _ 8) ?_).mp (wordAt_of_byteOf hb)
    exact hrdi2'
  have hout : ∀ p : BitVec 64, ¬ (0x10000000 ≤ p.toNat ∧ p.toNat < 0x10000008) →
      ¬ (h + 8 ≤ p.toNat ∧ p.toNat < h + 16) → st3.data.dmem.get? p = m.dmem.get? p := by
    intro p h1 h2
    rw [hm3.get?_mem0 hwf2, Env.ofMachine_mem0, hd2]
    rintro ⟨w, hw, b, sz, hb, hb1, hb2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · cases hb
      exact h1 ⟨by rw [hbw] at hb1; omega, by rw [hbw] at hb2; omega⟩
    · cases hb
      rw [hhw] at hb1 hb2
      exact h2 ⟨by omega, by omega⟩
  have hnotq : ∀ p : BitVec 64, p.toNat < h + 16 ∨ h + 16 + n ≤ p.toNat → ¬ InRange q n p := by
    intro p hp'
    rw [inRange_iff hqn, hq]
    omega
  have hhdr : ∀ x : BitVec 64, ∀ i < 8, 8 ≤ x.toNat →
      (x - 8#64 + BitVec.ofNat 64 i).toNat = x.toNat - 8 + i := by
    intro x i hi' hx
    rw [BitVec.toNat_add, BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    omega
  have hfree : ∀ p : BitVec 64, h ≤ p.toNat → p.toNat < 0x20000000 → σ.own p ∧ (m.dmem.get? p).isSome :=
    fun p h1 h2 => hi.free p h1 h2
  have hqi' : ∀ i < max n 1, (q + BitVec.ofNat 64 i).toNat = h + 16 + i := fun i hi' => by
    rw [toNat_add_ofNat _ _ (by omega), hq]
  have hqi : ∀ i < n, (q + BitVec.ofNat 64 i).toNat = h + 16 + i := fun i hi' => hqi' i (by omega)
  have hne : q ≠ 0 := fun h0 => by
    have := congrArg BitVec.toNat h0
    rw [hq] at this
    simp at this
  have hsame3 : SameOutside m.dmem st3.data.dmem σ.own := by
    intro p hp'
    refine hout p (fun ⟨h1, h2⟩ => hp' ?_) (fun ⟨h1, h2⟩ => hp' (hfree p (by omega) (by omega)).1)
    have e : p = bumpW + BitVec.ofNat 64 (p.toNat - 0x10000000) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by rw [hbw]; omega), hbw]
      omega
    rw [e]
    exact hi.ownBump _ (by omega)
  have hmap3 : Mapped st3.data.dmem q n := fun i hi' =>
    hk3 _ (hfree _ (by rw [hqi i hi']; omega) (by rw [hqi i hi']; omega)).2
  have hown3 : ∀ i < max n 1, σ.own (q + BitVec.ofNat 64 i) := fun i hi' =>
    (hfree _ (by rw [hqi' i hi']; omega) (by rw [hqi' i hi']; omega)).1
  have hunm3 : ∀ p, (m.dmem.get? p).isNone → st3.data.dmem.get? p = m.dmem.get? p := by
    intro p hu
    have hns : ¬ (m.dmem.get? p).isSome := fun hs => by
      rw [Option.isNone_iff_eq_none.mp hu] at hs; cases hs
    refine hout p (fun ⟨h1, h2⟩ => hns ?_) (fun ⟨h1, h2⟩ => hns (hfree p (by omega) (by omega)).2)
    have e : p = bumpW + BitVec.ofNat 64 (p.toNat - 0x10000000) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by rw [hbw]; omega), hbw]
      omega
    rw [e]
    exact hi.bump.1 _ (by omega)
  -- What the runtime owns after it: the bump word, the heap from the new bump value on, the headers.
  obtain ⟨hs, xs, v, hwalk, hv, hthr, hown⟩ := hi.owns
  have hhs := all_bounds hwalk hthr
  have hog : ∀ p, (grant σ q n).own p ↔ InRange bumpW 16 p ∨ (bumpNext h n ≤ p.toNat ∧ p.toNat < heapEnd) ∨
      InHdr (xs ++ hs ++ [h + 8]) p :=
    own_grant hi.lo hi.al (by unfold bumpNext; show _ ≤ 0x20000000; omega) hhs hown
  have hhd : ∀ p : BitVec 64, p.toNat < h ∨ (h + 8 ≤ p.toNat ∧ p.toNat < h + 16) → ¬ InRange q n p ∧ ¬ Pad q n p := by
    intro p hp'
    refine ⟨hnotq p (.inl (by omega)), ?_⟩
    unfold Pad
    rw [hq]
    omega
  have hfr : ∀ p, InHdr (xs ++ hs) p → st3.data.dmem.get? p = m.dmem.get? p := fun p hp' => by
    have := hp'.addr hhs (by omega)
    have h3 : heapStart = 0x10000010 := rfl
    exact hout p (by omega) (by omega)
  have hv3 : WordAt st3.data.dmem thrW 8 v := hv.of_agree fun i hi' => by
    have e : (thrW + BitVec.ofNat 64 i).toNat = 0x10000008 + i := by
      rw [toNat_add_ofNat _ _ (by simp; omega)]; simp
    exact hout _ (by rw [e]; omega) (by rw [e]; omega)
  have hthr3 : Thr (grant σ q n) st3.data.dmem (bumpNext h n) v (hs ++ [h + 8]) xs :=
    (hthr.frame (by omega) hfr).mono (by unfold bumpNext; omega) (by omega) rfl rfl rfl fun b hb => by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact .inr (Nat.le_of_eq hq.symm)
      · exact .inl hb
  have hI : HeapInv (grant σ q n) st3.data.dmem (bumpNext h n) := by
    · refine ⟨hw0, by unfold bumpNext; show 0x10000010 ≤ _; omega,
        by unfold bumpNext; show _ ≤ 0x20000000; omega, by unfold bumpNext; omega,
        fun i hi' => (hog _).2 (.inl ?_), fun p h1 h2 => ?_, fun b hb => ?_,
        ⟨hs ++ [h + 8], xs, v, hwalk.snoc (fun p hp' => hfr p (InHdr.append.2 (.inr hp'))) (by
          rw [hq8, ← BitVec.ofNat_add] at hwH; exact hwH), hv3, hthr3, fun p => by rw [← List.append_assoc]; exact hog p⟩⟩
      · exact inRange_ofNat hi' (by decide)
      · have h2' : p.toNat < 0x20000000 := h2
        have hb' : h ≤ p.toNat := by unfold bumpNext at h1; omega
        exact ⟨(hog p).2 (.inr (.inl ⟨h1, h2⟩)), hk3 _ (hfree p hb' h2').2⟩
      · simp only [grant, List.mem_cons] at hb
        rcases hb with rfl | hb
        · refine ⟨by rw [hq]; show 0x10000010 + 16 ≤ _; omega, by rw [hq]; unfold bumpNext; omega,
            hwH, fun i hi' => ?_⟩
          have e := hhdr q i hi' (by rw [hq]; omega)
          rw [hq] at e
          exact ⟨(hfree _ (by rw [e]; omega) (by rw [e]; omega)).1, hhd _ (.inr (by rw [e]; omega))⟩
        · obtain ⟨a1, a2, a3, a4⟩ := hi.live b hb
          have a1' : 0x10000010 + 16 ≤ b.1.toNat := a1
          refine ⟨a1, by unfold bumpNext; omega, a3.of_agree fun i hi' => ?_, fun i hi' => ?_⟩
          · have e := hhdr b.1 i hi' (by omega)
            exact hout _ (by rw [e]; omega) (by rw [e]; omega)
          · have e := hhdr b.1 i hi' (by omega)
            exact ⟨a4 i hi', hhd _ (.inl (by rw [e]; omega))⟩
  refine ⟨⟨⟨bumpNext h n, hI⟩, ?_, hsame3, hunm3, hk3, hmap3, hqn, hown3,
    by rw [hq]; have := hi.al; omega, hne, ?_⟩, h, hi, hI⟩
  · refine ⟨fun b hb i hi' ⟨ho, hn', _⟩ => ?_, List.pairwise_cons.mpr ⟨fun b hb => .inr ?_,
      hpre.2.2.1.2.1⟩, fun b hb => ?_⟩
    · simp only [grant, List.mem_cons] at hb
      rcases hb with rfl | hb
      · apply hn'
        rw [inRange_iff hqn, hqi i hi', hq]
        omega
      · exact hpre.2.2.1.1 b hb i hi' ho
    -- A live block ends below `h`: its byte at `h` would be the runtime's.
    · obtain ⟨-, a2, -, -⟩ := hi.live b hb
      rw [hq]
      refine Classical.byContradiction fun hc => hpre.2.2.1.1 b hb (h - b.1.toNat) (by omega) ?_
      have e : (b.1 + BitVec.ofNat 64 (h - b.1.toNat)).toNat = h := by
        rw [toNat_add_ofNat _ _ (by omega)]
        omega
      exact (hfree _ (by rw [e]; exact Nat.le_refl _) (by rw [e]; omega)).1
    · simp only [grant, List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact ⟨hmap3, hqn, hne, by omega, hn0, by rw [hq]; omega⟩
      · exact ⟨fun i hi' => hk3 _ ((hpre.2.2.1.2.2 b hb).1 i hi'), (hpre.2.2.1.2.2 b hb).2⟩
  · refine gotSlots_post (σ' := grant σ q n) (m' := st3.data) (G := fun _ => False) hpre.2.2.2.2.1 hpre.2.2.2.2.2
      (fun p hp' => hsame3 p fun ho => hp' (.inl ho)) (fun _ _ _ _ h => h) (fun _ h => .inl h.1)
      fun b hb => ?_
    simp only [grant, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact gotApart_of_own hpre.2.2.2.2.1 fun i hi' => hown3 i (by omega)
    · exact hpre.2.2.2.2.1.2.1 b hb

/-- A `retq` block from a state at the entry's RSP whose return address is unchanged. -/
theorem ret1 (hp : LibAt N κ) {i : Nat} {b : List Directive} (hb : (blocksOf N)[i]? = some b)
    (hne : b ≠ []) {S' : SState} (hx : exec b sRet = some (S', .ret (.load 0 0 8)))
    (hrsp : S'.reg .rsp = some (.ptr 0 8)) (hrax : S'.reg .rax = some (.reg .rax))
    (hmem : S'.mem = []) (hk : keeps sRet S' = true) {m : MachineData} {st : MachineState}
    (hpc : st.pc = Host.addrOf (κ i)) (hstk : StackOk m 0)
    (hsp : reg st.data .rsp = rspOf m)
    (hslot : ∀ i < 8, st.data.dmem.get? (rspOf m + BitVec.ofNat 64 i) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 i)) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m ∧
      rspOf st'.data = rspOf m + 8#64 ∧ st'.data.dmem = st.data.dmem ∧
      reg st'.data .rax = reg st.data .rax ∧ Saved st.data st'.data) st :=
  ret_then (blk hp hb hne) hx hrsp hrax hmem hk hpc hstk hsp hslot

/-- **The dispatch on the mode** in R8: to `dispTarget md`, registers and memory kept. -/
theorem disp (hp : LibAt N κ) {st : MachineState} (hpc : st.pc = Host.addrOf (κ 26))
    {md : Nat} (hmd : (reg st.data .r8).toNat = md) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (κ (dispTarget md)) → KeepR st.data st'.data →
      reg st'.data .rax = reg st.data .rax → st'.data.dmem = st.data.dmem →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hc : ∀ (env : Env) (c : Nat), env.regs .r8 = reg st.data .r8 → c < 2 ^ 64 →
      (SBool.cmp .eq .W64 (.reg .r8) (.lit c)).eval env = decide (md = c) := by
    intro env c he hc
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, he]
    rw [toNat_eq_iff, hmd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  refine run0 hp rfl (by simp [di0]) e_di0 (fun _ h => nomatch h) hpc fun st1 hm1 hpc1 => ?_
  have hk1 := KeepR.run0 hm1 rfl rfl rfl rfl (by decide)
  have ha1 : reg st1.data .rax = reg st.data .rax := Match.reg_eq (match_nil _) hm1 rfl rfl
  have hd1 := hm1.dmem_eq (Env.wf_nil _) rfl
  have hpc1 := pc_cond (P := md = 1) hpc1 (hc _ 1 rfl (by decide))
  by_cases h1 : md = 1
  · rw [ite_eq_left h1, lbl hp (i := 33) rfl] at hpc1
    exact cont st1 (by rw [h1]; exact hpc1) hk1 ha1 hd1
  rw [ite_eq_right h1] at hpc1
  refine run0 hp rfl (by simp [di1]) e_di1 (fun _ h => nomatch h) hpc1 fun st2 hm2 hpc2 => ?_
  have hk2 := hk1.trans (KeepR.run0 hm2 rfl rfl rfl rfl (by decide))
  have ha2 : reg st2.data .rax = reg st.data .rax := (Match.reg_eq (match_nil _) hm2 rfl rfl).trans ha1
  have hd2 := (hm2.dmem_eq (Env.wf_nil _) rfl).trans hd1
  have hpc2 := pc_cond (P := md = 2) hpc2 (hc _ 2 hk1.r8 (by decide))
  by_cases h2 : md = 2
  · rw [ite_eq_left h2, lbl hp (i := 38) rfl] at hpc2
    exact cont st2 (by rw [h2]; exact hpc2) hk2 ha2 hd2
  rw [ite_eq_right h2] at hpc2
  refine run0 hp rfl (by simp [di2]) e_di2 (fun _ h => nomatch h) hpc2 fun st3 hm3 hpc3 => ?_
  have hk3 := hk2.trans (KeepR.run0 hm3 rfl rfl rfl rfl (by decide))
  have ha3 : reg st3.data .rax = reg st.data .rax := (Match.reg_eq (match_nil _) hm3 rfl rfl).trans ha2
  have hd3 := (hm3.dmem_eq (Env.wf_nil _) rfl).trans hd2
  have hpc3 := pc_cond (P := md = 3) hpc3 (hc _ 3 hk2.r8 (by decide))
  by_cases h3 : md = 3
  · rw [ite_eq_left h3, lbl hp (i := 43) rfl] at hpc3
    exact cont st3 (by rw [h3]; exact hpc3) hk3 ha3 hd3
  rw [ite_eq_right h3] at hpc3
  exact cont st3 (by
    rw [hpc3]
    match md, h1, h2, h3 with
    | 0, _, _, _ => rfl
    | n + 4, _, _, _ => rfl) hk3 ha3 hd3

/-- `malloc` from the bump word on. -/
theorem malloc_bump (hp : LibAt N κ) {σ : RtState} {m : MachineData} (hpre : RtPre (wrt B) S σ m)
    (hpos : 0 < (reg m .rdi).toNat) {st0 : MachineState} (hpc0 : st0.pc = Host.addrOf (κ 22))
    (hd0 : st0.data.dmem = m.dmem) (hs0 : Saved m st0.data)
    (hsp0 : reg st0.data .rsp = rspOf m) (hdi0 : reg st0.data .rdi = reg m .rdi) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ∃ σ', Allocated (wrt B) S σ σ' m st.data (reg st.data .rax) (reg m .rdi).toNat
        (MallocAligned (reg m .rdi).toNat) ∧ ∀ h, HeapInv σ m.dmem h → h + (reg m .rdi).toNat ≤ 0x1fffffe0 →
          reg st.data .rax ≠ 0 ∧ HeapInv σ' st.data.dmem (bumpNext h (reg m .rdi).toNat)) st0 := by
  refine run0 hp rfl (by simp [ma0]) e_ma0 (fun _ h => nomatch h) hpc0 fun st1 hm1 hpc1 => ?_
  simp only [PcOk] at hpc1
  have hd1 : st1.data.dmem = m.dmem := (hm1.dmem_eq (Env.wf_nil _) rfl).trans hd0
  have hs1 : Saved m st1.data := hs0.trans (Match.saved (match_nil _) hm1 (Env.wf_nil _) rfl (by decide))
  have hsp1 : reg st1.data .rsp = rspOf m := (Match.reg_eq (match_nil _) hm1 rfl rfl).trans hsp0
  have hdi1 : reg st1.data .rdi = reg m .rdi := (Match.reg_eq (match_nil _) hm1 rfl rfl).trans hdi0
  have hr81 : (reg st1.data .r8).toNat = 0 := by
    show (st1.data.regs.get64 .r8).toNat = 0
    rw [hm1.regs .r8 _ rfl]
    rfl
  refine Eventually.bind (core_room hp hpre hpc1 hd1 (by rw [hdi1]; exact hpos))
    fun st2 ⟨hpc2, hk2, hres⟩ => ?_
  rw [hdi1] at hres
  refine disp hp hpc2 (by rw [hk2.r8, hr81]) fun st3 hpc3 hk3 ha3 hd3 => ?_
  have hsame : SameOutside m.dmem st2.data.dmem σ.own := by
    rcases hres with ⟨-, h, -⟩ | h
    · exact fun _ _ => by rw [h]
    · exact h.1.same
  refine Eventually.mono (ret1 hp (i := 29) rfl (by simp [di3]) e_di3 rfl rfl rfl (by decide) hpc3
    (stackOk_zero hpre.1) (hk3.rsp.trans (hk2.rsp.trans hsp1))
    (by rw [hd3]; exact slot_same hpre hsame)) fun st4 ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, ?_⟩
  have hs4 : Saved m st4.data := hs1.trans (hk2.saved.trans (hk3.saved.trans h5))
  have hd4 : st4.data.dmem = st2.data.dmem := h3.trans hd3
  rw [h4, ha3]
  rcases hres with ⟨h0, hd, h, hi, hno⟩ | ⟨hA, h, hi, hI⟩
  · refine ⟨σ, ⟨rtPost_same hpre hs4 (hd4.trans hd) _, .inl ⟨h0, rfl⟩, holeKept_of_eq (hd4.trans hd)⟩, fun h' hi' hr => ?_⟩
    have := WordAt.inj hi.bump hi'.bump
    omega
  · rw [← hd4] at hA hI
    exact ⟨_, ⟨hA.rtPost hs4 _, .inr ⟨hA.ne, hA.handed hpre _ (fun _ h => h), fun j hj _ =>
      aligned16 hA.al hj, rfl⟩, hA.holeKept fun _ _ => rfl⟩, fun h' hi' _ =>
        ⟨hA.ne, by rw [← WordAt.inj hi.bump hi'.bump]; exact hI⟩⟩

/-- **`malloc` meets its contract, and what it takes of the heap**: `malloc_room`, and for each size the bump word goes
to at most `bumpNext`. -/
theorem malloc_fits (hp : LibAt N κ) (hdf : DfKept) (σ : RtState) : Spec (Kraken.label! "malloc")
    (fun m ↦ RtPre (wrt B) S σ m ∧ 0 < (reg m .rdi).toNat ∧ m.df = false)
    (fun m m' ↦ ((∃ σ', Allocated (wrt B) S σ σ' m m' (reg m' .rax) (reg m .rdi).toNat
      (MallocAligned (reg m .rdi).toNat) ∧ ∀ h, HeapInv σ m.dmem h → h + (reg m .rdi).toNat ≤ 0x1fffffe0 →
        reg m' .rax ≠ 0 ∧ (¬ (17 ≤ (reg m .rdi).toNat ∧ (reg m .rdi).toNat ≤ 24) →
          HeapInv σ' m'.dmem (bumpNext h (reg m .rdi).toNat)) ∧
          ∃ h' ≤ bumpNext h (reg m .rdi).toNat, HeapInv σ' m'.dmem h') ∧
      ∀ v, Cached m.dmem v (reg m .rdi).toNat → reg m' .rax = BitVec.ofNat 64 (v + 336)) ∧ m'.df = false) := by
  refine spec_df' hdf (fun _ h => h.2.2) fun m ⟨hpre, hpos, _⟩ => ?_
  obtain ⟨h, hi⟩ := hpre.2.1
  have hhi : h ≤ 0x20000000 := hi.hi
  have hS : heapStart = 0x10000010 := rfl
  obtain ⟨hs, xs, v, hw, hv, ht, ho⟩ := hi.owns
  have hvl : v < 2 ^ 64 := by rw [← hv.2]; exact wordOf_lt_pow _ _ 8
  -- Each way out of the test goes on at the bump word.
  have go : ∀ st0 : MachineState, st0.pc = Host.addrOf (κ 22) → st0.data.dmem = m.dmem → Saved m st0.data → reg st0.data .rsp = rspOf m →
      reg st0.data .rdi = reg m .rdi → ¬ Cached m.dmem v (reg m .rdi).toNat → Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧
        rspOf st.data = rspOf m + 8#64 ∧ (∃ σ', Allocated (wrt B) S σ σ' m st.data (reg st.data .rax) (reg m .rdi).toNat
          (MallocAligned (reg m .rdi).toNat) ∧ ∀ h, HeapInv σ m.dmem h → h + (reg m .rdi).toNat ≤ 0x1fffffe0 →
            reg st.data .rax ≠ 0 ∧ (¬ (17 ≤ (reg m .rdi).toNat ∧ (reg m .rdi).toNat ≤ 24) →
              HeapInv σ' st.data.dmem (bumpNext h (reg m .rdi).toNat)) ∧
              ∃ h' ≤ bumpNext h (reg m .rdi).toNat, HeapInv σ' st.data.dmem h') ∧
          ∀ v, Cached m.dmem v (reg m .rdi).toNat → reg st.data .rax = BitVec.ofNat 64 (v + 336)) st0 := fun st0 a b c d e hno =>
    (malloc_bump hp hpre hpos a b c d e).mono fun _ ⟨g1, g2, σ', g3, g4⟩ =>
      ⟨g1, g2, ⟨σ', g3, fun h' i1 i2 => ⟨(g4 h' i1 i2).1, fun _ => (g4 h' i1 i2).2, _, Nat.le_refl _, (g4 h' i1 i2).2⟩⟩,
        fun v' hc' => absurd (WordAt.inj hv hc'.1 ▸ hc') hno⟩
  rw [lbl hp (i := 73) rfl]
  let env0 := Env.ofMachine m [(thrW, 8)]
  have hwf0 : env0.WF := Env.wf_of ⟨⟨by rw [Env.ofMachine_mem0]; exact hv.1, by unfold NoWrap; decide⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env0 sThr m := match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial ⟨by simp [Sym.eval, Env.base_ofMachine_eq], trivial⟩
  refine exec_at (blk hp rfl (by simp [mb0])) e_mb0 hwf0 (fun _ h => nomatch h) (st := ⟨m, _⟩) rfl hm0 fun st1 hm1 hpc1 => ?_
  have hl0 : env0.load 0 0 8 = BitVec.ofNat 64 v := load_of_wordAt (by
    rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0, BitVec.add_zero]; exact hv)
  have hd1 : st1.data.dmem = m.dmem := hm1.dmem_eq hwf0 rfl
  have hs1 : Saved m st1.data := Match.saved hm0 hm1 hwf0 rfl (by decide)
  have hsp1 : reg st1.data .rsp = rspOf m := Match.reg_eq hm0 hm1 rfl rfl
  have hdi1 : reg st1.data .rdi = reg m .rdi := Match.reg_eq hm0 hm1 rfl rfl
  have hdx1 : st1.data.regs.get64 .rdx = BitVec.ofNat 64 v := by rw [hm1.regs .rdx _ rfl]; exact hl0
  have hvz : BitVec.ofNat 64 v = 0#64 ↔ v = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvl]; rfl
  have hpc1 := pc_cond (P := v = 0) hpc1 (by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, hl0]
    by_cases hz : v = 0
    · simp [hz]
    · have := beq_eq_false_iff_ne.mpr fun h' => hz (hvz.1 h')
      simp [hz, this])
  by_cases hv0 : v = 0
  · rw [ite_eq_left hv0, lbl hp (i := 22) rfl] at hpc1
    exact go st1 hpc1 hd1 hs1 hsp1 hdi1 fun hc => hc.2.1 hv0
  rw [ite_eq_right hv0, nxt hp (i := 73) rfl] at hpc1
  obtain ⟨m1, m2, m3, m4, m5, c, n, w1, w2, m6, m7, m8, rfl⟩ := ht.2.2.resolve_left fun h' => hv0 h'.1
  refine run0 hp rfl (by simp [mb1]) e_mb1 (fun _ h => nomatch h) hpc1 fun st2 hm2 hpc2 => ?_
  have hd2 : st2.data.dmem = m.dmem := (hm2.dmem_eq (Env.wf_nil _) rfl).trans hd1
  have hs2 : Saved m st2.data := hs1.trans (Match.saved (match_nil _) hm2 (Env.wf_nil _) rfl (by decide))
  have hsp2 : reg st2.data .rsp = rspOf m := (Match.reg_eq (match_nil _) hm2 rfl rfl).trans hsp1
  have hdi2 : reg st2.data .rdi = reg m .rdi := (Match.reg_eq (match_nil _) hm2 rfl rfl).trans hdi1
  have hdx2 : st2.data.regs.get64 .rdx = BitVec.ofNat 64 v := (Match.reg_eq (match_nil _) hm2 rfl rfl).trans hdx1
  have hdi1' : st1.data.regs.get64 .rdi = reg m .rdi := hdi1
  have hpc2 := pc_cond (P := ¬ (17 ≤ (reg m .rdi).toNat ∧ (reg m .rdi).toNat ≤ 24)) hpc2 (size_cond _ hdi1')
  by_cases hsz : 17 ≤ (reg m .rdi).toNat ∧ (reg m .rdi).toNat ≤ 24
  rotate_left
  · rw [ite_eq_left hsz, lbl hp (i := 22) rfl] at hpc2
    exact go st2 hpc2 hd2 hs2 hsp2 hdi2 fun hc => hsz hc.2.2.2.2
  rw [ite_eq_right (not_not_intro hsz)] at hpc2
  have num : ∀ o, o ≤ 368 → (BitVec.ofNat 64 (v + o)).toNat = v + o := fun o ho => by rw [BitVec.toNat_ofNat]; omega
  -- `CURRENT`.
  let env2 := Env.ofMachine st2.data [(BitVec.ofNat 64 (v + 216), 8)]
  have hwf2 : env2.WF := Env.wf_of ⟨⟨by rw [Env.ofMachine_mem0, hd2]; exact w1.1, by unfold NoWrap; dsimp only; rw [num _ (by decide)]; omega⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm2' : Match env2 sCur st2.data := match_ofMachine ⟨rfl, trivial⟩ ⟨by
    simp only [Sym.eval, Env.base_ofMachine_eq, List.getElem?_cons_zero, Option.map_some, Option.getD_some]
    exact hdx2.trans (below216 v), trivial⟩ trivial trivial trivial
  refine exec_at (blk hp rfl (by simp [mb2])) e_mb2 hwf2 (fun _ h => nomatch h) hpc2 hm2' fun st3 hm3 hpc3 => ?_
  have hl2 : env2.load 0 0 8 = BitVec.ofNat 64 c := load_of_wordAt (by
    rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0, BitVec.add_zero, hd2]; exact w1)
  have hd3 : st3.data.dmem = m.dmem := (hm3.dmem_eq hwf2 rfl).trans hd2
  have hs3 : Saved m st3.data := hs2.trans (Match.saved hm2' hm3 hwf2 rfl (by decide))
  have hsp3 : reg st3.data .rsp = rspOf m := (Match.reg_eq hm2' hm3 rfl rfl).trans hsp2
  have hdi3 : reg st3.data .rdi = reg m .rdi := (Match.reg_eq hm2' hm3 rfl rfl).trans hdi2
  have hdx3 : st3.data.regs.get64 .rdx = BitVec.ofNat 64 v := (Match.reg_eq (r := .rdx) hm2' hm3 rfl rfl).trans hdx2
  have hcl : c < 2 ^ 64 := by rw [← w1.2]; exact wordOf_lt_pow _ _ 8
  have hpc3 := pc_cond (P := c = 0) hpc3 (by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hl2, toNat_eq_iff, BitVec.toNat_ofNat, decide_eq_decide]
    rw [Nat.mod_eq_of_lt hcl])
  by_cases hc0 : c = 0
  · rw [ite_eq_left hc0, lbl hp (i := 22) rfl] at hpc3
    exact go st3 hpc3 hd3 hs3 hsp3 hdi3 fun hc => hc.2.2.1 (hc0 ▸ w1)
  rw [ite_eq_right hc0, nxt hp (i := 75) rfl] at hpc3
  -- The start block's header.
  let env3 := Env.ofMachine st3.data [(BitVec.ofNat 64 (v + 328), 8)]
  have hwf3 : env3.WF := Env.wf_of ⟨⟨by rw [Env.ofMachine_mem0, hd3]; exact w2.1, by unfold NoWrap; dsimp only; rw [num _ (by decide)]; omega⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have mk : ∀ s : MachineState, s.data.regs.get64 .rdx = BitVec.ofNat 64 v → Match (Env.ofMachine s.data [(BitVec.ofNat 64 (v + 328), 8)]) sSb s.data :=
    fun s hs => match_ofMachine ⟨rfl, trivial⟩ ⟨by
      simp only [Sym.eval, Env.base_ofMachine_eq, List.getElem?_cons_zero, Option.map_some, Option.getD_some]
      exact hs.trans (below328 v), trivial⟩ trivial trivial trivial
  refine exec_at (blk hp rfl (by simp [mb3])) e_mb3 hwf3 (fun _ h => nomatch h) hpc3 (mk st3 hdx3) fun st4 hm4 hpc4 => ?_
  have hl3 : env3.load 0 0 8 = BitVec.ofNat 64 n := load_of_wordAt (by
    rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0, BitVec.add_zero, hd3]; exact w2)
  have hd4 : st4.data.dmem = m.dmem := (hm4.dmem_eq hwf3 rfl).trans hd3
  have hs4 : Saved m st4.data := hs3.trans (Match.saved (mk st3 hdx3) hm4 hwf3 rfl (by decide))
  have hsp4 : reg st4.data .rsp = rspOf m := (Match.reg_eq (mk st3 hdx3) hm4 rfl rfl).trans hsp3
  have hdi4 : reg st4.data .rdi = reg m .rdi := (Match.reg_eq (mk st3 hdx3) hm4 rfl rfl).trans hdi3
  have hdx4 : st4.data.regs.get64 .rdx = BitVec.ofNat 64 v := (Match.reg_eq (r := .rdx) (mk st3 hdx3) hm4 rfl rfl).trans hdx3
  have hnl : n < 2 ^ 64 := by rw [← w2.2]; exact wordOf_lt_pow _ _ 8
  have hpc4 := pc_cond (P := ¬ n = 32) hpc4 (by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hl3, toNat_eq_iff, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hnl, ← decide_not])
  by_cases hn : n = 32
  rotate_left
  · rw [ite_eq_left hn, lbl hp (i := 22) rfl] at hpc4
    exact go st4 hpc4 hd4 hs4 hsp4 hdi4 fun hc => hn (WordAt.inj w2 hc.2.2.2.1)
  rw [ite_eq_right (not_not_intro hn), nxt hp (i := 76) rfl] at hpc4
  subst hn
  let env4 := Env.ofMachine st4.data [(BitVec.ofNat 64 (v + 328), 8)]
  have hwf4 : env4.WF := Env.wf_of ⟨⟨by rw [Env.ofMachine_mem0, hd4]; exact w2.1, by unfold NoWrap; dsimp only; rw [num _ (by decide)]; omega⟩, trivial⟩
    (List.pairwise_singleton _ _)
  refine exec_at (blk hp rfl (by simp [mb4])) e_mb4 hwf4 (fun _ h => nomatch h) hpc4 (mk st4 hdx4) fun st5 hm5 hpc5 => ?_
  simp only [PcOk] at hpc5
  rw [nxt hp (i := 77) rfl] at hpc5
  have wh : WordAt st5.data.dmem (BitVec.ofNat 64 (v + 328)) 8 (reg m .rdi).toNat := by
    have hb := hm5.bytesAt_write (r := 0) (o := 0) (n := 8) (b := BitVec.ofNat 64 (v + 328)) (sz := 8) rfl (by omega) (fun i hi' => findWrite_head hi')
    simp only [BitVec.add_zero] at hb
    refine (congrArg (WordAt _ _ 8) ?_).mp (wordAt_of_byteOf hb)
    simp only [Sym.eval, env4, Env.ofMachine_regs]
    exact congrArg BitVec.toNat hdi4
  have hout : ∀ p : BitVec 64, ¬ (v + 328 ≤ p.toNat ∧ p.toNat < v + 336) → st5.data.dmem.get? p = m.dmem.get? p := by
    intro p h1
    rw [hm5.get?_mem0 hwf4, Env.ofMachine_mem0, hd4]
    rintro ⟨w, hw, b, sz, hb, hb1, hb2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    cases hb
    dsimp only at hb1 hb2
    rw [num _ (by decide)] at hb1 hb2
    omega
  have hk : Kept m.dmem st5.data.dmem := fun p hp' => hm5.kept hwf4 p (by rw [Env.ofMachine_mem0, hd4]; exact hp')
  have hax : reg st5.data .rax = BitVec.ofNat 64 (v + 336) := by
    show st5.data.regs.get64 .rax = _
    rw [hm5.regs .rax _ rfl]
    simp only [Sym.eval, Env.base_ofMachine_eq, env4, List.getElem?_cons_zero, Option.map_some, Option.getD_some]
    exact (BitVec.ofNat_add (v + 328) 8).symm
  have hA := reuse_ok (σ := σ) (m := m) (d := st5.data.dmem) hi hpre.2.2.1 hpre.2.2.2.2.1 hw hv ht.1 ht.2.1 ⟨m1, m2, m3, m4, m5, c, 32, w1, w2, m6, m7, m8, rfl⟩ ho
    (fun h' => hc0 (WordAt.inj w1 h')) w2 hsz wh hout hk
  have hs5 : Saved m st5.data := hs4.trans (Match.saved (mk st4 hdx4) hm5 hwf4 rfl (by decide))
  refine Eventually.mono (ret1 hp (i := 78) rfl (by simp [mb5]) e_mb5 rfl rfl rfl (by decide) hpc5
    (stackOk_zero hpre.1) ((Match.reg_eq (mk st4 hdx4) hm5 rfl rfl).trans hsp4) (slot_same hpre hA.same)) fun st6 ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, ?_⟩
  have hs6 : Saved m st6.data := hs5.trans h5
  -- The bump word is as at the entry.
  have hbw : ∀ i < 8, st6.data.dmem.get? (bumpW + BitVec.ofNat 64 i) = m.dmem.get? (bumpW + BitVec.ofNat 64 i) :=
    fun i hi8 => by
      have e : (bumpW + BitVec.ofNat 64 i).toNat = 0x10000000 + i := by
        rw [show bumpW = BitVec.ofNat 64 0x10000000 from rfl, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
        omega
      rw [h3]
      exact hout _ (by rw [e]; omega)
  rw [h4, hax]
  rw [← h3] at hA
  exact ⟨⟨_, ⟨hA.rtPost hs6 _, .inr ⟨hA.ne, hA.handed hpre _ (fun _ h => h), fun j hj _ => aligned16 hA.al hj, rfl⟩, hA.holeKept fun _ _ => rfl⟩,
    fun h2 i1 _ => ⟨hA.ne, fun h' => absurd hsz h', by
      obtain ⟨h1, hI⟩ := hA.inv
      refine ⟨h1, ?_, hI⟩
      rw [WordAt.inj hI.bump (i1.bump.of_agree hbw)]
      have := lt_bumpNext h2 (reg m .rdi).toNat
      omega⟩⟩, fun v' hc' => by rw [WordAt.inj hv hc'.1]⟩

/-- **`malloc` meets its contract**, for the witness's runtime; with room in the heap it does not fail; and it hands out the start block of a
thread that has started (`Cached`). -/
theorem malloc_room (hp : LibAt N κ) (hdf : DfKept) (σ : RtState) : Spec (Kraken.label! "malloc")
    (fun m ↦ RtPre (wrt B) S σ m ∧ 0 < (reg m .rdi).toNat ∧ m.df = false)
    (fun m m' ↦ ((∃ σ', Allocated (wrt B) S σ σ' m m' (reg m' .rax) (reg m .rdi).toNat
      (MallocAligned (reg m .rdi).toNat) ∧ ∀ h, HeapInv σ m.dmem h → h + (reg m .rdi).toNat ≤ 0x1fffffe0 →
        reg m' .rax ≠ 0 ∧ (¬ (17 ≤ (reg m .rdi).toNat ∧ (reg m .rdi).toNat ≤ 24) → HeapInv σ' m'.dmem (bumpNext h (reg m .rdi).toNat))) ∧
      ∀ v, Cached m.dmem v (reg m .rdi).toNat → reg m' .rax = BitVec.ofNat 64 (v + 336)) ∧ m'.df = false) :=
  fun m hm => (malloc_fits hp hdf σ m hm).mono fun _ ⟨p1, p2, ⟨⟨σ', h1, h2⟩, h3⟩, h4⟩ =>
    ⟨p1, p2, ⟨⟨σ', h1, fun h i1 i2 => ⟨(h2 h i1 i2).1, (h2 h i1 i2).2.1⟩⟩, h3⟩, h4⟩

/-- **`malloc` meets its contract**, for the witness's runtime. -/
theorem malloc_spec (hp : LibAt N κ) (hdf : DfKept) : MallocSpec (wrt B) S := fun σ m h =>
  (malloc_room hp hdf σ m h).mono fun _ ⟨h1, h2, ⟨⟨σ', h3, _⟩, _⟩, h4⟩ => ⟨h1, h2, ⟨σ', h3⟩, h4⟩

#guard_axioms malloc_spec

end

end ProverAsm.Runtime.LibcWitness.Cut
