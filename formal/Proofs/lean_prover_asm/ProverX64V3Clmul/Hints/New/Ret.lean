module

public import ProverX64V3Clmul.Hints.New.Fin

/-!
# `GPow::new`: the copy out and the return

`copy_ret`: `b30` (`memcpy(out, GPow, 648)`), `b31` (the pops, `ret`): the contract's outcome.
-/

namespace ProverX64V3Clmul.Hints.NewProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Calib LeanVM.Parameters
open ProverX64V3Clmul.Execute.GPowNew ProverAsm.FieldE
open ProverX64V3Clmul.Hints.ExtendProof (add_off inRange_elim not_inRange_of_apart)

public section

variable [Host] {k : Nat} {c : NCall}

/-- **From `b30` to the return.** -/
theorem copy_ret (hp : Placed code k) (C : NCtx c)
    {st : MachineState} (H : AtCopy k c st) : Eventually c.run.tr (Done c) st := by
  obtain ⟨hpc, hrsp, hdf, σ, h, cr, hgp, hrbx, hkeep⟩ := H
  have hT := C.T; have htop := C.top; have hb := C.base_toNat; have := c.N_eq; have := c.S_eq
  -- `b30`: `memcpy(out, GPow, 648)`.
  let ret30 := (Host.addrOf (k + b30Offset + b30.length)).toBitVec
  have hwf := cpEnv_wf C cr (reg st.data .r15) ret30
  refine run_blkRo C.ok.toOk [1] (b30_in_code.trans hp.1 (List.cons_ne_nil _ _)) q30_ro hwf rfl
    (.cons C.frIn (.cons (C.ok.has_got memcpy_rt (by decide) (by decide)) .nil)) (fun _ _ ↦ rfl) hpc
    (cpEnv_match cr hrsp rfl ret30) fun st1 hm1 hpc1 hdf1 ↦ ?_
  rw [q30_exit] at hpc1
  obtain ⟨hrsp1, hrdi1, hrsi1, hrdx1, hkr1⟩ := q30_regs
  obtain ⟨cr1, ag1⟩ := blk_step C cr hm1 hwf rfl rfl (lo := 0) (hi := 0) (by decide) fun w hw ↦ by
    rw [q30_mem, List.mem_singleton] at hw; subst hw; exact ⟨rfl, .inl (by decide)⟩
  have ersp1 : rspOf st1.data = c.base :=
    (hm1.regs _ _ hrsp1).trans ((ptr_eval 0).trans (BitVec.add_zero _))
  have er1 : ∀ r ∈ [Reg64.rbx, .r14, .rbp, .r12, .r13], reg st1.data r = reg st.data r :=
    fun r hr ↦ hm1.regs _ _ (hkr1 r hr)
  have hg : gpowBytes = 648 := rfl
  have hoa := C.out_apart
  have hon := C.out_noWrap
  unfold NoWrap at hon
  have hlocfr : ∀ i < 648, FrameByte c (c.loc + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [loc_off]; exact (frame_byte C (by omega)).1
  have hlocn : (c.loc).toNat = c.base.toNat + 128 := fr_off C (by decide)
  have hgp1 : GPowAt st1.data.dmem c.loc h (tNew c) := GPowAt.of_agree hgp fun q hq ↦ by
    rcases hq with hq | hq
    · obtain ⟨i, hi, rfl⟩ := inRange_elim hq
      simp only [gpowBytes] at hi
      rw [loc_off i]
      exact ag1 _ (.inl (frame_byte C (by omega)).1) (avoid_off C (by omega) (by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> (dsimp only; omega)))
    · exact ag1 q (.inr hq) (cr.avoid C hq (by decide))
  refine memcpy_call C cr1 (hno := fun i hi ↦ cr1.out_not_own C (inRange_off0 hi)) ersp1 (hdf1.trans hdf) (dst := c.out) (src := c.loc) (n := 648)
    ((hm1.regs _ _ hrdi1).trans hrbx)
    ((hm1.regs _ _ hrsi1).trans (ptr_eval 128))
    (by rw [show reg st1.data .rdx = _ from hm1.regs _ _ hrdx1]; rfl)
    (cr1.out_mapped C) (fun i hi ↦ cr1.stk_mapped C (hlocfr i hi).1) hon
    (by unfold NoWrap; omega) (by unfold Apart; rw [hlocn]; omega) (by unfold Apart; omega)
    (fun q hq ↦ (C.fr_mine (o := 128) (n := 648) (by decide) q hq _).1) (fun q hq ↦ (C.self q hq _).2) (by omega) hpc1
    fun st2 hpc2 hrsp2 hdf2 hsv2 hk2 hcp2 hso2 ↦ ?_
  -- The table copied to `out`.
  have hblk : ∀ q, InRegions (h.blocks (tNew c)) q → ¬ InRange c.out 648 q ∧ ¬ scratch st1.data c.S q :=
    fun q hq ↦ by
      obtain ⟨b, hb', hq'⟩ := hq
      refine ⟨fun hin ↦ not_inRange_of_apart (cr1.disj.1 b (by simp [hb']))
        C.out_noWrap (apart_symm (List.rel_of_pairwise_cons (List.pairwise_cons.mp cr1.disj.2).2 hb'))
        hq' hin, fun hs ↦ cr1.blk_not_stk C ⟨b, hb', hq'⟩ ?_⟩
      rw [scratch_iff (by rw [ersp1]; omega), ersp1] at hs
      rw [C.stk_iff]; omega
  have hgp2 : GPowAt st2.data.dmem c.out h (tNew c) :=
    GPowAt.of_copy hgp1 hcp2 fun q hq ↦ hso2 q (hblk q hq).1 (hblk q hq).2
  -- The frame above the base: not `out`, not the callee's stack.
  have hfr2 : ∀ q, FrameByte c q → ¬ InRange c.out 648 q ∧ ¬ scratch st1.data c.S q := fun q hq ↦ by
    obtain ⟨hs, hq2⟩ := hq
    rw [C.stk_iff] at hs
    refine ⟨fun hin ↦ ?_, fun hsc ↦ ?_⟩
    · rw [ProverX64V3Clmul.Runtime.inRange_iff hon] at hin; omega
    · rw [scratch_iff (by rw [ersp1]; omega), ersp1] at hsc; omega
  -- `b31`: the pops, `ret`.
  let ret31 := (Host.addrOf (k + b31Offset + b31.length)).toBitVec
  have hfw : SameOutside st1.data.dmem st2.data.dmem
      (fun q ↦ InRange c.out 648 q ∨ scratch st1.data c.S q) :=
    fun q hq ↦ hso2 q (fun h ↦ hq (.inl h)) fun h ↦ hq (.inr h)
  have hsaves2 : ∀ x ∈ saved, WordAt st2.data.dmem (c.base + BitVec.ofNat 64 x.1) 8 (reg c.m0 x.2).toNat :=
    fun x hx ↦ (cr1.saves x hx).of_agree fun i hi ↦ by
      have hx' : 1288 ≤ x.1 ∧ x.1 + 8 ≤ 1312 := by
        simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      rw [add_off]
      have := (frame_byte C (j := x.1 + i) (by omega)).1
      exact hso2 _ (hfr2 _ this).1 (hfr2 _ this).2
  have hret2 : ∀ j < 8, st2.data.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 j) =
      c.m0.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 j) := fun j hj ↦ by
    have e : rspOf c.m0 + BitVec.ofNat 64 j = c.base + BitVec.ofNat 64 (1312 + j) :=
      (frame_add (m0 := c.m0) 1312 j).symm
    have := (frame_byte C (j := 1312 + j) (by omega)).1
    rw [e, hso2 _ (hfr2 _ this).1 (hfr2 _ this).2, ← e]
    exact cr1.ret j hj
  have hrsp2' : rspOf st2.data = c.base + 8#64 := by rw [hrsp2]
  let env := Env.ofMachine st2.data [(c.base, 1320)] (fun _ ↦ 0) ret31
  have hwf2 : env.WF := by
    have hstk : ∀ i < 1320, (st2.data.dmem.get? (c.base + BitVec.ofNat 64 i)).isSome := fun i hi ↦
      hk2 _ (cr1.stk_mapped C (frame_byte C hi).1.1)
    exact Env.wf_of ⟨⟨hstk, by show c.base.toNat + 1320 ≤ 2 ^ 64; omega⟩, trivial⟩
      (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)
  refine run_blk C.ok.toOk (b31_in_code.trans hp.1 (List.cons_ne_nil _ _)) q31.run hwf2 (.cons C.frIn .nil)
    (fun _ h ↦ by rw [q31_exit] at h; cases h) (by rw [hpc2, Nat.add_assoc, b30_next])
    (frEnv_match hrsp2' ret31) fun st3 hm3 hpc3 hdf3 ↦ .done _ ?_
  rw [q31_exit] at hpc3
  obtain ⟨hrsp3, hsv3, hkr3⟩ := q31_regs
  have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 q31_mem
  -- The registers.
  have hload : ∀ x ∈ saved, reg st3.data x.2 = reg c.m0 x.2 := fun x hx ↦ by
    rw [show reg st3.data x.2 = _ from hm3.regs _ _ (hsv3 x hx)]
    show env.load 0 x.1 8 = _
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, show env.base 0 = c.base from rfl, Env.ofMachine_mem0,
      (hsaves2 x hx).2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsv : ∀ r, calleeSaved r = true → st3.data.regs.get64 r = c.m0.regs.get64 r := by
    intro r hr'
    have hk : ∀ r ∈ [Reg64.rbp, .r12, .r13], reg st3.data r = reg c.m0 r := fun r hr ↦ by
      rw [show reg st3.data r = _ from hm3.regs _ _ (hkr3 r hr)]
      show reg st2.data r = _
      have h1 := hsv2 r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> rfl)
      have hr1 : r ∈ [Reg64.rbx, .r14, .rbp, .r12, .r13] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> simp
      have e1 : reg st2.data r = reg st1.data r := h1
      have e2 : reg st1.data r = reg st.data r := er1 r hr1
      exact e1.trans (e2.trans (hkeep r hr))
    cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr' <;>
      first
      | exact hload (1288, .rbx) (by simp [saved]) | exact hload (1296, .r14) (by simp [saved])
      | exact hload (1304, .r15) (by simp [saved]) | exact hk .rbp (by simp)
      | exact hk .r12 (by simp) | exact hk .r13 (by simp)
  -- The runtime's state.
  have hfr : Frame c.rt c.σ0 σ (fun q ↦ Wn c q ∨ (InRange c.out 648 q ∨ scratch st1.data c.S q))
      (InRange c.out 648) c.m0 st3.data :=
    ((KeccakGkr.Frame.ext cr1.fr hk2 hfw (fun q hq ↦ hq.elim (cr1.out_not_own C) fun hq ↦
      cr1.stk_not_own C (by
        rw [scratch_iff (by rw [ersp1]; omega), ersp1] at hq
        rw [C.stk_iff]; omega))
      (fun l hl i hi hq ↦ hq.elim (C.heap.2.2.2.2 l hl i hi) fun hq ↦ C.rtpre.2.2.2.2.2 l hl i hi (by
        rw [scratch_iff (by rw [ersp1]; omega), ersp1] at hq
        rw [C.stk_iff]; omega))).congr hd3).mono (fun _ h ↦ h) fun _ h ↦ h.elim
  have hhk : HoleKept c.m0 st3.data := fun p hp hn ↦ by
    rw [hd3]
    refine (cr1.hole.trans (HoleKept.of_sameOutside hfw fun q hq ↦ ?_)) p hp hn
    rcases hq with hq | hq
    · obtain ⟨i, hi, rfl⟩ := inRange_elim hq
      exact cr1.out_mapped C i hi
    · refine cr1.stk_mapped C ?_
      rw [scratch_iff (by rw [ersp1]; omega), ersp1] at hq
      rw [C.stk_iff]; omega
  refine ⟨hpc3.trans ?_, ?_, hdf3.trans hdf2, σ, h, IndexNewProof.rtPost_of_frame hsv hfr (fun q hq ↦ ?_) (fun q hq _ _ ↦ by
      rw [hd3]; exact hk2 q ((cr1.out_mapped C).isSome_of_inRange hq)),
    fun q hq ↦ cr1.out_not_own C ?_, by rw [hd3]; exact hgp2, cr1.swap, fun b hb' ↦ ?_,
    ⟨fun b hb' ↦ cr1.disj.1 b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb')),
      (List.pairwise_cons.mp (List.pairwise_cons.mp cr1.disj.2).2).2⟩, hhk⟩
  · exact load_ret (rest := []) (ProverX64V3Clmul.Runtime.StackOk.mono C.rtpre.1
      (S' := gpowNewFrame) (by simp only [gpowNewFrame]; omega)) hret2
  · show st3.data.regs.get64 .rsp = _
    rw [hm3.regs _ _ hrsp3]
    exact (ptr_eval (c := c) (rs := []) 1320).trans (frame_add (m0 := c.m0) 1312 8)
  · simp only [Wn, Fresh0] at hq
    rcases hq with (hq | hq | hq) | hq | hq
    · exact .inl hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr hq))
    · left
      rw [scratch_iff (by rw [ersp1]; omega), ersp1] at hq
      show scratch c.m0 c.N q
      rw [C.scr_iff]; omega
  · obtain ⟨r, hr, hq⟩ := hq
    rw [List.mem_singleton] at hr
    subst hr
    exact hq
  · obtain ⟨hl, hmap, hnw⟩ := cr1.live b hb'
    refine ⟨fun i hi ↦ by rw [hd3]; exact hk2 _ (hmap i hi), hnw, fun i hi ↦ ⟨?_, cr1.fr.2.2.1.1 b hl i hi,
      fun hs ↦ cr1.blk_not_stk C ⟨b, hb', inRange_off0 hi⟩ hs⟩⟩
    rcases cr1.fresh b hb' i hi with h' | h'
    · exact .inl h'
    · exact .inr (.inl h')

end

end ProverX64V3Clmul.Hints.NewProof
