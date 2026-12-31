module

public import ProverAsm.Transcript.X64Tier.Announce.Env

/-!
# `announce_public` inlined into `cpu::prove_execution`: one inlined `add_scalar`

`append_step`: from a site's append `W`, with room for the scalar after the proof's bytes (`PushMidRt`), the walk stores
the scalar and the new length: the virtual call has returned (`PushMidRt.done`), and the state before the next scalar
holds (`St.grown`).

`store_step`: from a site's start `P` (fewer than four scalars wait) to the next site: the store makes the sponge that
observed the scalar (`fs_stored`); with 24 bytes free the append follows (`push_room`), else
`do_reserve_and_handle` grows the proof's block (`reserve_pre`, `push_grow_rt`) or the allocation failed (`AllocStop`):
the `Vec` is full there and the proof is short, so the capacity does not overflow.
-/

namespace ProverAsm.Transcript.X64Tier.Announce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg NativeRustcX64.Hasher
open ProverAsm.Runtime ProverAsm.Contract.Transcript NativeProver.Transcript
open ProverAsm.Statement.Commit.X64 (frameAt)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Commit.X64 (InRange.exists)
open ProverAsm.Runtime.X64.ReserveFs (ReserveGrowSpec full_of)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

@[expose] public section

/-- The virtual call of a scalar's push. -/
def callOf (rt : Runtime) (n : Nat) (σ : RtState) (sponge : Sponge) (proof : List UInt8) (pv : VecHdr)
    (R0 : Reg64s) (d : MachineData) : PsCall :=
  ⟨rt, n, σ, sponge, proof, [], heapOf pv, vm R0 d⟩

/-- **The state at the next site**: the scalar `x` observed and sent, the registers `qs`. -/
def After [Kraken.Labels] (rt : Runtime) (n : Nat) (σ0 : RtState) (m0 : MachineData) (v : Nat → BitVec 64)
    (sponge : Sponge) (proof : List UInt8) (qs : List (Reg64 × Sym)) (d : MachineData) : Prop :=
  (∃ σ' pv', St rt n σ0 m0 σ' sponge proof pv' d) ∧ RegsHold m0 v (rspR :: qs) d

/-- A site's shape, by name. -/
theorem Site.wf_spec {s : Site} (h : s.wf = true) : s.n < 4 ∧ simple (.var s.val) = true ∧
    (∀ q ∈ s.regs, simple q.2 = true) ∧ (∀ q ∈ s.regsR, simple q.2 = true) ∧ (∀ q ∈ s.regsW, simple q.2 = true) ∧
    (∀ q ∈ s.regsN, simple q.2 = true) ∧
    ∀ w ∈ s.words, w.r = 0 ∧ w.n = 8 ∧ 16 ≤ w.off ∧ w.off ≤ 480 ∧ simple w.v = true := by
  simp only [Site.wf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, fun w hw => ⟨(h7 w hw).1.1.1.1, (h7 w hw).1.1.1.2, (h7 w hw).1.1.2, (h7 w hw).1.2,
    (h7 w hw).2⟩⟩

section
variable [Kraken.Labels] {rt : Runtime} {n : Nat} {σ0 : RtState} {m0 : MachineData} {σ : RtState} {sponge : Sponge}
  {proof : List UInt8} {pv : VecHdr} {d : MachineData} {v : Nat → BitVec 64}

/-- The frame region is data memory along the fragment. -/
theorem frame_some (hb : Base rt n σ0 m0) {d : MachineData} (hd : ∀ p, Held σ0 m0 p → (d.dmem.get? p).isSome) :
    ∀ i < 2896, (d.dmem.get? (Fragment.fragBase m0 + BitVec.ofNat 64 i)).isSome := fun i hi => by
  have h1 := hb.low
  have h2 := hb.low16
  have h3 := hb.noWrap
  unfold NoWrap at h3
  have hfb := Fragment.fragBase_toNat (m := m0) (by omega)
  refine hd _ (hb.held _ (hb.stk_iff.mpr ?_))
  rw [toNat_add_ofNat _ _ (by rw [hfb]; omega), hfb]
  omega

/-- A frame byte between `8(%rsp)` and `480(%rsp)` is not written along the fragment. -/
theorem low_word (hb : Base rt n σ0 m0) {o : Nat} (h1 : 8 ≤ o) (h2 : o < 480) :
    ¬ Wr σ0 n m0 (frameAt m0 o) := by
  have hN := Init.slotN hb.noWrap (o := o) (by omega)
  rintro (h | h | h | h)
  · exact (hb.slot_held (by omega)).not_rt h
  · rw [hb.low_iff, hN] at h
    omega
  · have := (Init.slot_inRange (o := 960) (n := 288) hb.noWrap (by decide) (by decide)).mp h
    omega
  · have := (Init.slot_inRange (o := 480) (n := 24) hb.noWrap (by decide) (by decide)).mp h
    omega

/-- **A site's words hold along the fragment.** -/
theorem words_keep (hb : Base rt n σ0 m0) {ws : List Write} (hw : WordsHold m0 v ws m0)
    (hws : ∀ w ∈ ws, 16 ≤ w.off ∧ w.off ≤ 480) (hs : SameOutside m0.dmem d.dmem (Wr σ0 n m0)) :
    WordsHold m0 v ws d := fun w hm i hi => by
  have := hws w hm
  rw [hs _ (low_word hb (o := w.off - 8 + i) (by omega) (by omega))]
  exact hw w hm i hi

/-- What a virtual call has written so far, from the fragment's start. -/
theorem mid_same (hst : St rt n σ0 m0 σ sponge proof pv d) {R0 : Reg64s} (hR : VRegs m0 R0) {d' : MachineData}
    (hs : SameOutside d.dmem d'.dmem (PsX (callOf rt n σ sponge proof pv R0 d) n)) :
    SameOutside m0.dmem d'.dmem (Wr σ0 n m0) := by
  have hrsp : rspOf (vm R0 d) = frameAt m0 8 := hR.1
  have hrdi : reg (vm R0 d) .rdi = frameAt m0 960 := hR.2
  refine (hst.same.trans hs).mono fun p hp => ?_
  rcases hp with h | h | h | (h | h | h) | h
  · exact h
  · exact .inl (hst.own p h)
  · refine .inr (.inl ?_)
    have h' : scratch (vm R0 d) n p := h
    unfold scratch at h'
    rwa [hrsp] at h'
  · refine .inr (.inr (.inl ?_))
    have h' : InRange (reg (vm R0 d) .rdi) psSize p := h
    rwa [hrdi] at h'
  · exact .inl (hst.rt0 (.inr (.inr h)))
  · exact h.elim
  · exact .inl (hst.rt0 (.inr (.inl h)))

/-- A held byte is still data memory after what a virtual call did so far. -/
theorem mid_some (hst : St rt n σ0 m0 σ sponge proof pv d) {R0 : Reg64s} {s' : Sponge} {nb : Nat} {σ1 : RtState}
    {pv1 : VecHdr} {d' : MachineData}
    (hmid : PushMidRt (callOf rt n σ sponge proof pv R0 d) n s' nb σ1 pv1 d') {p : BitVec 64}
    (hp : Held σ0 m0 p) : (d'.dmem.get? p).isSome :=
  hmid.kept.getRt (fun h => hp.not_rt (hst.rt0 (h.elim .inl fun h => .inr (.inr h)))) (hst.held hp).1

end

section
variable [Host] {k : Nat} {rt : Runtime} {n Sr : Nat} {σ0 : RtState} {m0 : MachineData} {σ : RtState}
  {sponge s' : Sponge} {proof : List UInt8} {pv : VecHdr} {d0 : MachineData} {v : Nat → BitVec 64} {R0 : Reg64s}
  {s : Site} {T1 T2 TR TW : SState}

/-- **From the append to the next site.** -/
theorem append_step (hp : Placed code k) (hb : Base rt n σ0 m0) (hR : VRegs m0 R0)
    (hst : St rt n σ0 m0 σ sponge proof pv d0) (ok : SiteOk s T1 T2 TR TW) (hwf : s.wf = true)
    (hw : WordsHold m0 v s.words m0) {σ1 : RtState} {pv1 : VecHdr} {st : MachineState}
    (hmid : PushMidRt (callOf rt n σ sponge proof pv R0 d0) n s' 24 σ1 pv1 st.data)
    (hpc : st.pc = Host.addrOf (k + s.iW)) (hdf : st.data.df = false) (hr : RegsHold m0 v (rspR :: s.regsW) st.data)
    (hsi : reg st.data .rsi = BitVec.ofNat 64 proof.length) (hh : HoleKept d0 st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + s.iN) ∧
      After rt n σ0 m0 v s' (proof ++ (sizeE (v s.val)).toBytes) s.regsN st'.data) st := by
  obtain ⟨-, hval, -, -, hsW, hsN, hws⟩ := Site.wf_spec hwf
  have hnw := hb.noWrap
  have h16 := hb.low16
  have hlow := hb.low
  have hfb := Fragment.fragBase_toNat (m := m0) (by omega)
  have hrdi : (callOf rt n σ sponge proof pv R0 d0).ps = frameAt m0 960 := hR.2
  have hcp : (callOf rt n σ sponge proof pv R0 d0).proof = proof := rfl
  -- the proof's block and the 24 bytes after the proof's
  have hroom : proof.length + 24 ≤ pv1.cap.toNat := hmid.room
  have hbl := hmid.vec.2.1 (pv1.ptr, 1 * pv1.cap.toNat) (by
    rw [VecHdr.block_of_lt (size := 1) (show proof.length < pv1.cap.toNat by omega)]
    exact List.mem_singleton_self _)
  rw [Nat.one_mul] at hbl
  have hmem1 : (pv1.ptr, 1 * pv1.cap.toNat) ∈ pv1.block 1 := by
    rw [VecHdr.block_of_lt (size := 1) (show proof.length < pv1.cap.toNat by omega)]
    exact List.mem_singleton_self _
  have hnwB : pv1.ptr.toNat + pv1.cap.toNat ≤ 2 ^ 64 := hbl.2.2
  obtain ⟨slot, hslot⟩ : ∃ x, x = pv1.ptr + BitVec.ofNat 64 proof.length := ⟨_, rfl⟩
  have hslN : slot.toNat = pv1.ptr.toNat + proof.length := by
    rw [hslot]; exact toNat_add_ofNat _ _ (by omega)
  have hslB : ∀ i < 24, slot + BitVec.ofNat 64 i = pv1.ptr + BitVec.ofNat 64 (proof.length + i) := fun i _ => by
    rw [hslot, addr_add]
  have hslRt : ∀ i < 24, Rt0 σ0 m0 (slot + BitVec.ofNat 64 i) := fun i hi => by
    rw [hslB i hi]
    exact hst.rt0 (hmid.handed _ hmem1 _ (by rw [Nat.one_mul]; omega))
  have hslMap : Mapped st.data.dmem slot 24 := fun i hi => by
    rw [hslB i hi]
    exact hbl.2.1 _ (by omega)
  have hsome := frame_some hb (d := st.data) fun p hp => mid_some hst hmid hp
  have hfrH : ∀ p, InRange (Fragment.fragBase m0) 2896 p → Held σ0 m0 p := fun p hp => by
    obtain ⟨i, hi, rfl⟩ := InRange.exists hp
    refine hb.held _ (hb.stk_iff.mpr ?_)
    unfold NoWrap at hnw
    rw [toNat_add_ofNat _ _ (by rw [hfb]; omega), hfb]
    omega
  have hap : Apart slot 24 (Fragment.fragBase m0) 2896 :=
    apart_of_bytes (by decide) (by decide) (by unfold NoWrap; omega) fun i hi hin => (hfrH _ hin).not_rt (hslRt i hi)
  obtain ⟨g, hg⟩ : ∃ g, g = gS m0 v (BitVec.ofNat 64 proof.length) slot := ⟨_, rfl⟩
  have hreg : (s.W.envAt k g st.data).regions = [(Fragment.fragBase m0, 2896), (slot, 24)] := by rw [hg]; rfl
  have hv : ∀ j, (Sym.var j).eval (s.W.envAt k g st.data) = gS m0 v (BitVec.ofNat 64 proof.length) slot j := by
    rw [hg]; exact fun _ => rfl
  have h0 : (s.W.envAt k g st.data).regions[0]? = some (Fragment.fragBase m0, 2896) := by rw [hreg]; rfl
  have h1 : (s.W.envAt k g st.data).regions[1]? = some (slot, 24) := by rw [hreg]; rfl
  have hb0 : (s.W.envAt k g st.data).base 0 = Fragment.fragBase m0 := Env.base_eq h0
  have hb1 : (s.W.envAt k g st.data).base 1 = slot := Env.base_eq h1
  have hmem0 : (s.W.envAt k g st.data).mem0 = st.data.dmem := rfl
  have hwfE : (s.W.envAt k g st.data).WFRo := by
    refine ⟨fun r b m hr' => ?_, fun r b m hr' => ?_, fun r r' b b' m m' _ hne hr' hr'' => ?_⟩ <;> rw [hreg] at hr'
    · match r, hr' with
      | 0, hr' => cases hr'; unfold NoWrap at hnw; omega
      | 1, hr' => cases hr'; omega
    · match r, hr' with
      | 0, hr' => cases hr'; exact hsome
      | 1, hr' => cases hr'; exact hslMap
    · rw [hreg] at hr''
      unfold Apart at hap
      match r, r', hr', hr'' with
      | 0, 0, _, _ => exact absurd rfl hne
      | 0, 1, hr', hr'' => cases hr'; cases hr''; omega
      | 1, 0, hr', hr'' => cases hr'; cases hr''; omega
      | 1, 1, _, _ => exact absurd rfl hne
  -- the `Vec`'s pointer
  have hptr : (s.W.envAt k g st.data).load 0 1216 8 = pv1.ptr := by
    have h2 := hmid.vec.1.2.1
    rw [hrdi, Init.frame_add] at h2
    have h3 : WordAt (s.W.envAt k g st.data).mem0 ((s.W.envAt k g st.data).base 0 + BitVec.ofNat 64 1216) 8
        pv1.ptr.toNat := by
      rw [hb0, Init.frag_at m0 (by decide)]
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, Init.frame_add] at h2
      exact h2
    rw [load_of_wordAt h3, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hvs : ∀ q, simple q = true → q.eval (s.W.envAt k g st.data) = ev m0 v q := fun q hq => ev_eval hv hb0 hq
  have hwd := words_keep (d := st.data) hb hw (fun w hm => ⟨(hws w hm).2.2.1, (hws w hm).2.2.2.1⟩)
    (mid_same hst hR hmid.frame)
  have hmatch : Match (s.W.envAt k g st.data) s.W.S st.data := by
    refine Cut2.match_of (fun q hq => ?_) (fun w hw' i hi => ?_) (fun q hq => by simp [Site.W] at hq) (fun q hq => ?_)
      (fun q hq => by simp [Site.W] at hq) (fun q hq => by simp [Site.W] at hq)
    · simp only [Site.W, List.mem_cons] at hq
      rcases hq with rfl | rfl | hq
      · exact (hr _ List.mem_cons_self).trans (hvs _ rfl).symm
      · refine hsi.trans (Eq.trans ?_ (hv 28).symm)
        rfl
      · exact (hr q (List.mem_cons_of_mem _ hq)).trans (hvs _ (hsW q hq)).symm
    · obtain ⟨hr0, hn, ho1, ho2, hs⟩ := hws w hw'
      rw [hn] at hi
      have h2 := hwd w hw' i hi
      rw [show w.off - 8 + i = w.off + i - 8 by omega, ← Init.frag_at m0 (by omega)] at h2
      refine Eq.trans ?_ (h2.trans (congrArg (fun x => some (byteOf x i)) (hvs _ hs).symm))
      rw [hr0]
      exact congrArg (fun a => st.data.dmem.get? (a + BitVec.ofNat 64 (w.off + i))) hb0
    · simp only [Site.W, List.mem_singleton] at hq
      subst hq
      show (s.W.envAt k g st.data).load 0 1216 8 + (Sym.var 28).eval (s.W.envAt k g st.data) =
        (s.W.envAt k g st.data).base 1 + BitVec.ofInt 64 0
      rw [hptr, hv 28, hb1, hslot]
      exact (BitVec.add_zero _).symm
  refine walk_then hp ok.hW hwfE ⟨trivial, trivial⟩ hpc hmatch ⟨fun st' ⟨hm, _, hpc'⟩ => .done _ ⟨hpc', ?_⟩, trivial⟩
  have hpush := ok.push
  simp only [Site.pushOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hpush
  obtain ⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩ := hpush
  have hk := hm.kept_ro hwfE
  have hso := hm.sameOutside_within hwfE p1
  have hregs : RegsHold m0 v (rspR :: s.regsN) st'.data :=
    regs_of_leaf hv hb0 hm p2 fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hq
      · rfl
      · exact hsN q hq
  refine ⟨?_, hregs⟩
  have hbl24 := sizeE_length (v s.val)
  have hlenN : (BitVec.ofNat 64 (proof.length + 24)).toNat = proof.length + 24 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := pv1.cap.isLt; omega)
  refine St.grown hb hR hst (d' := st'.data) (PushMidRt.done (c := callOf rt n σ sponge proof pv R0 d0)
    (St.pre hb hR hst) (bs := (sizeE (v s.val)).toBytes) (d := st.data) (d' := vm R0 st'.data) (hbl24.symm ▸ hmid)
    (by omega) hk (hso.mono fun a ha => ?_) ?_ ?_ (fun _ _ => rfl) (hm.df.trans hdf))
    fun p h2 h3 => hole_of hso (fun a ha => ?_) p h2 (hh p h2 h3)
  · -- the two writes
    rcases inLim_cons ha with ha | ha
    · refine .inr (.inl ?_)
      rw [hrdi, Init.frame_add]
      obtain ⟨q, hq, e1, e2⟩ := Init.lim_addr h0 (by omega) (by decide) ha
      rw [List.mem_singleton] at hq
      subst hq
      exact (Init.slot_inRange (o := 1216) (n := 8) hnw (by decide) (by decide)).mpr (by simp only at e1 e2; omega)
    · refine .inr (.inr ?_)
      rw [hbl24]
      show InRange (pv1.ptr + BitVec.ofNat 64 proof.length) 24 a
      rw [← hslot]
      exact inLim_single h1 (by unfold NoWrap; omega) ha
  · -- the new length
    rw [hrdi, Init.frame_add, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, Init.frame_add, hcp,
      List.length_append, hbl24, ← hlenN]
    refine wordAt_of_bytes fun i hi => ?_
    rw [Init.frame_add]
    refine (Init.slot_written (m := m0) h0 hm (o := 1216) (by decide) (fun i hi => p3 i hi) i hi).trans ?_
    refine congrArg (fun x => some (byteOf x i)) ?_
    show BitVec.ofNat 64 24 + (Sym.var 28).eval (s.W.envAt k g st.data) = _
    rw [hv 28, BitVec.ofNat_add, BitVec.add_comm]
    rfl
  · -- the scalar's bytes
    rw [hcp, ← hslot, sizeE_bytes]
    refine Init.table_of_words fun t ht i hi => ?_
    have hw1 : ∀ (o : Nat) (q : Sym), o + 8 ≤ 24 → (∀ i < 8, findWrite 1 (o + i) TW.mem = some (q, i)) →
        st'.data.dmem.get? (slot + BitVec.ofNat 64 (o + i)) =
          some (byteOf (q.eval (s.W.envAt k g st.data)) i) := fun o q ho hq => by
      have h3 := hm.bytesAt_write h1 ho hq i (by simpa using hi)
      rw [addr_add] at h3
      simpa using h3
    match t, ht with
    | 0, _ =>
      refine (hw1 0 (.var s.val) (by decide) fun i hi => ?_).trans ?_
      · rw [Nat.zero_add]; exact p4 i hi
      · rw [hvs _ hval]; rfl
    | 1, _ =>
      refine (hw1 8 (.lit 0) (by decide) fun i hi => ?_).trans rfl
      rw [p5 i (by omega), Nat.mod_eq_of_lt hi]
    | 2, _ =>
      refine (hw1 16 (.lit 0) (by decide) fun i hi => ?_).trans rfl
      rw [show 16 + i = 8 + (8 + i) by omega, p5 (8 + i) (by omega), Nat.add_mod_left, Nat.mod_eq_of_lt hi]
  · -- the two writes are to data memory
    rcases inLim_cons ha with ha | ha
    · obtain ⟨q, hq, e1, e2⟩ := Init.lim_addr h0 (by omega) (by decide) ha
      rw [List.mem_singleton] at hq
      subst hq
      simp only at e1 e2
      exact mid_some hst hmid (hb.held a (hb.stk_iff.mpr (by omega)))
    · obtain ⟨i, hi, rfl⟩ := InRange.exists (inLim_single h1 (by unfold NoWrap; omega) ha)
      exact hslMap i hi

omit [Host] in
/-- Fewer than 24 bytes are not free: the compare's two flags are clear. -/
theorem free_of {cap len : BitVec 64} (hle : len.toNat ≤ cap.toNat)
    (h1 : ¬ (cap - len).toNat < 23) (h2 : cap - len ≠ 23#64) : len.toNat + 24 ≤ cap.toNat := by
  have hs : (cap - len).toNat = cap.toNat - len.toNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hle)]
  have h3 : (cap - len).toNat ≠ 23 := fun h => h2 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  omega

/-- **From a site's start to the next site**, or to the stop of a failed allocation. -/
theorem store_step (hp : Placed code k) (hRS : ReserveGrowSpec rt Sr) (hlen : proof.length + 24 < 2 ^ 62)
    (hSr : Sr + 16 ≤ n) (hb : Base rt n σ0 m0)
    (ok : SiteOk s T1 T2 TR TW) (hwf : s.wf = true) (hw : WordsHold m0 v s.words m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + s.i)) (hst : St rt n σ0 m0 σ sponge proof pv st.data)
    (hr : RegsHold m0 v (rspR :: s.regs) st.data) (hg : sponge.ground = none) (hn : sponge.pending.length = s.n) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + s.iN) ∧
      After rt n σ0 m0 v (observed sponge (sizeE (v s.val))) (proof ++ (sizeE (v s.val)).toBytes) s.regsN st'.data) ∨
      AllocStop st') st := by
  obtain ⟨R0, hR⟩ := vregs_exists m0
  obtain ⟨h4, hval, hsP, hsR, hsW, -, hws⟩ := Site.wf_spec hwf
  have hnw := hb.noWrap
  have h16 := hb.low16
  have hlow := hb.low
  have hfb := Fragment.fragBase_toNat (m := m0) (by omega)
  have hpre := St.pre hb hR hst
  have hrdi : (callOf rt n σ sponge proof pv R0 st.data).ps = frameAt m0 960 := hR.2
  have hrsp0 : rspOf (vm R0 st.data) = frameAt m0 8 := hR.1
  obtain ⟨g, hge⟩ : ∃ g, g = gS m0 v 0 0 := ⟨_, rfl⟩
  have hreg : (s.P.envAt k g st.data).regions = [(Fragment.fragBase m0, 2896)] := by rw [hge]; rfl
  have hv : ∀ j, (Sym.var j).eval (s.P.envAt k g st.data) = gS m0 v 0 0 j := by rw [hge]; exact fun _ => rfl
  have h0 : (s.P.envAt k g st.data).regions[0]? = some (Fragment.fragBase m0, 2896) := by rw [hreg]; rfl
  have hb0 : (s.P.envAt k g st.data).base 0 = Fragment.fragBase m0 := Env.base_eq h0
  have hmem0 : (s.P.envAt k g st.data).mem0 = st.data.dmem := rfl
  have hsome := frame_some hb (d := st.data) fun p hp => (hst.held hp).1
  have hwfE : (s.P.envAt k g st.data).WFRo := by
    rw [hge]; exact cutF_wf (by omega) hnw hsome
  have hwd := words_keep (d := st.data) hb hw (fun w hm => ⟨(hws w hm).2.2.1, (hws w hm).2.2.2.1⟩) hst.same
  have hmatch : Match (s.P.envAt k g st.data) s.P.S st.data := by
    obtain ⟨ht, hc⟩ := fs_words hst.ps.1 hg
    rw [hge]
    refine cutF_match hr hsP (fun w hw' i hi => ?_) fun w hw' => ?_
    · rcases List.mem_append.mp hw' with hw' | hw'
      · simp only [fsW, List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl
        · have := ht i hi
          rwa [Init.frame_add] at this
        · have := hc i hi
          rw [Init.frame_add, hn, show 960 + (232 + i) = 1192 + i by omega] at this
          exact this
      · exact hwd w hw' i hi
    · rcases List.mem_append.mp hw' with hw' | hw'
      · simp only [fsW, List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl <;> exact ⟨rfl, rfl, Nat.le_of_ble_eq_true rfl, rfl⟩
      · obtain ⟨e1, e2, e3, -, e5⟩ := hws w hw'
        exact ⟨e1, e2, by omega, e5⟩
  -- the `Vec`'s header as the walk loads it
  have hvh := hst.ps.2.1.1
  have hle : proof.length ≤ pv.cap.toNat := hvh.2.2.2
  have hlenN : (BitVec.ofNat 64 proof.length).toNat = proof.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := pv.cap.isLt; omega)
  have hldcap : (s.P.envAt k g st.data).load 0 1208 8 = pv.cap := by
    have h2 : WordAt (s.P.envAt k g st.data).mem0 ((s.P.envAt k g st.data).base 0 + BitVec.ofNat 64 1208) 8
        pv.cap.toNat := by
      rw [hb0, Init.frag_at m0 (by decide)]
      have := hvh.1
      rwa [Init.frame_add] at this
    rw [load_of_wordAt h2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hldlen : (s.P.envAt k g st.data).load 0 1224 8 = BitVec.ofNat 64 proof.length := by
    refine load_of_wordAt ?_
    rw [hb0, Init.frag_at m0 (by decide)]
    have := hvh.2.2.1
    rwa [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, Init.frame_add, Init.frame_add] at this
  -- what the store writes
  have hfine : ∀ T d, Match (s.P.envAt k g st.data) T d → writesWithin T limP = true →
      Kept st.data.dmem d.dmem ∧ SameOutside st.data.dmem d.dmem (Fine (callOf rt n σ sponge proof pv R0 st.data) n) :=
    fun T d hm hwr => ⟨hm.kept_ro hwfE, (hm.sameOutside_within hwfE hwr).mono fun a ha => by
      obtain ⟨q, hq, e1, e2⟩ := Init.lim_addr h0 (by omega) (by decide) ha
      simp only [limP, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · refine .inl ?_
        show InRange (rspOf (vm R0 st.data) - BitVec.ofNat 64 n) n a
        rw [hrsp0, hb.low_iff]
        simp only at e1 e2
        omega
      · refine .inr ?_
        rw [hrdi]
        exact (Init.slot_inRange (o := 960) (n := 240) hnw (by decide) (by decide)).mpr
          (by simp only at e1 e2; omega)⟩
  have hfineM : ∀ a, Fine (callOf rt n σ sponge proof pv R0 st.data) n a → (st.data.dmem.get? a).isSome :=
      fun a ha => by
    rcases ha with ha | ha
    · replace ha : InRange (rspOf (vm R0 st.data) - BitVec.ofNat 64 n) n a := ha
      rw [hrsp0, hb.low_iff] at ha
      exact (hst.held (hb.held a (hb.stk_iff.mpr (by omega)))).1
    · replace ha : InRange (callOf rt n σ sponge proof pv R0 st.data).ps 240 a := ha
      rw [hrdi] at ha
      have h2 := (Init.slot_inRange (o := 960) (n := 240) hnw (by decide) (by decide)).mp ha
      exact (hst.held (hb.held a (hb.stk_iff.mpr (by omega)))).1
  have hfs : ∀ T d, Match (s.P.envAt k g st.data) T d → storedIn s T = true →
      FsAt d.dmem (frameAt m0 960) (observed sponge (sizeE (v s.val))) := fun T d hm hsd => by
    refine fs_stored h0 hm hsd ((ev_eval hv hb0 hval).trans rfl) hst.ps.1 hn h4 fun i hi => ?_
    refine hm.kept_ro hwfE _ ?_
    rw [Init.frame_add]
    exact (hst.held (hb.slot_held (by omega))).1
  refine walk_then hp ok.hP hwfE ⟨rfl, trivial, trivial⟩ hpc hmatch
    ⟨fun st1 ⟨hm, hc, hpc1⟩ => ?_, fun st1 ⟨hm, hc, hpc1⟩ => ?_, trivial⟩
  · -- fewer than 24 bytes free: `do_reserve_and_handle`
    have hres := ok.res
    simp only [Site.resOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hres
    obtain ⟨⟨⟨⟨⟨⟨⟨r1, r2⟩, r3⟩, r4⟩, r5⟩, r6⟩, r7⟩, r8⟩ := hres
    obtain ⟨hk1, hs1⟩ := hfine _ _ hm r2
    have hfs1 := hfs _ _ hm r1
    have hrsp1 : rspOf st1.data = Fragment.fragBase m0 := by
      refine (hm.regs _ _ r3).trans ?_
      show (s.P.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [hb0]
      exact BitVec.add_zero _
    have hrdi1 : reg st1.data .rdi =
        (callOf rt n σ sponge proof pv R0 st.data).ps + BitVec.ofNat 64 proofOff := by
      refine (hm.regs _ _ r4).trans ?_
      show (s.P.envAt k g st.data).base 0 + BitVec.ofInt 64 ((1208 : Nat) : Int) = _
      rw [hb0, BitVec.ofInt_natCast, Init.frag_at m0 (by decide), hrdi, Init.frame_add,
        show 1208 - 8 = 960 + proofOff from rfl]
    have hrsi1 : (reg st1.data .rsi).toNat = proof.length := by
      rw [show reg st1.data .rsi = _ from hm.regs _ _ r5]
      show ((s.P.envAt k g st.data).load 0 1224 8).toNat = _
      rw [hldlen, hlenN]
    have hrdx1 : (reg st1.data .rdx).toNat = 24 := by
      rw [show reg st1.data .rdx = _ from hm.regs _ _ r6]
      rfl
    have hsubN : (rspOf st1.data - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 8 - Sr := by
      rw [hrsp1, Fragment.sub_toNat (by rw [hfb]; omega), hfb]
    have hnw' : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := hnw
    have hstkr : stackRegion (vm R0 st.data) n = (frameAt m0 8 - BitVec.ofNat 64 n, n + 8) := by
      unfold stackRegion
      rw [hrsp0]
    have hlowN : (frameAt m0 8 - BitVec.ofNat 64 n).toNat = (rspOf m0).toNat + 8 - n := hb.stk_toNat
    have hin : ∀ p, scratchRet st1.data Sr p →
        InRange (stackRegion (vm R0 st.data) n).1 (stackRegion (vm R0 st.data) n).2 p := fun p hp' => by
      unfold scratchRet at hp'
      rw [inRange_iff (by rw [hsubN]; omega), hsubN] at hp'
      rw [hstkr]
      dsimp only
      rw [inRange_iff (by rw [hlowN]; omega), hlowN]
      omega
    have hsc : ∀ p, scratch st1.data Sr p → scratch (vm R0 st.data) n p := fun p hp' => by
      unfold scratch at hp'
      rw [inRange_iff (by rw [hsubN]; omega), hsubN] at hp'
      show InRange (rspOf (vm R0 st.data) - BitVec.ofNat 64 n) n p
      rw [hrsp0, hb.low_iff]
      omega
    have hpreR := reserve_pre (c := callOf rt n σ sponge proof pv R0 st.data) (Sr := Sr) hpre hk1 hs1
      (hm.df.trans hst.df) (by rw [hrsp1, hfb]; omega) (by rw [hrsp1, hfb]; omega) hin hrdi1 hrsi1
      (by rw [hrsp1, hfb]; have := hb.align; omega)
    have hcap : pv.cap.toNat < proof.length + 24 := by
      have hc1 : fullC.eval (s.P.envAt k g st.data) = true := hc.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, hldcap, hldlen,
        Bool.or_eq_true] at hc1
      refine full_of (len := BitVec.ofNat 64 proof.length) (by rw [hlenN]; exact hle) hlenN ?_
      exact hc1.imp (fun h => by simpa [BitVec.ult] using h) fun h => by simpa using h
    refine call_leafS hpc1 (Stp := AllocStopIf True) (P := fun m => ReservePreFor 1 1 false rt Sr σ pv m ∧ (True →
      pv.cap.toNat < (reg m .rsi).toNat + (reg m .rdx).toNat ∧ (reg m .rsi).toNat + (reg m .rdx).toNat < 2 ^ 62))
      (fun m h => hRS True σ pv m h.1 h.2)
      ⟨hpreR, fun _ => ⟨by rw [hrsi1, hrdx1]; exact hcap, by rw [hrsi1, hrdx1]; exact hlen⟩⟩
      (fun st2 hpc2 hsp2 hq => ?_) fun st2 hs => .done _ (.inr (hs.2 trivial))
    obtain ⟨σ1, pv1, hmid⟩ := push_grow_rt (c := callOf rt n σ sponge proof pv R0 st.data) (Sr := Sr) hpre hk1 hs1
      (hrdi.symm ▸ hfs1) hsc hrdi1 hrsi1 hrdx1 (by decide) hq
    obtain ⟨_, _, hpost, -, -, -, -, -, -, -, -, -, -, hh2, hdf2⟩ := hq
    have hh1 : HoleKept st.data st1.data := hole_of hs1 hfineM
    have hr2 : RegsHold m0 v (rspR :: s.regsR) st2.data := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · refine hsp2.trans ?_
        rw [hrsp1]
        rfl
      · exact (hpost.1.1 q.1 (r8 q hq)).trans ((hm.regs _ _ (by
          simpa using List.all_eq_true.mp r7 q hq)).trans (ev_eval hv hb0 (hsR q hq)))
    -- the walk to the append
    obtain ⟨g2, hg2⟩ : ∃ g, g = gS m0 v 0 0 := ⟨_, rfl⟩
    have hreg2 : (s.R.envAt k g2 st2.data).regions = [(Fragment.fragBase m0, 2896)] := by rw [hg2]; rfl
    have hv2 : ∀ j, (Sym.var j).eval (s.R.envAt k g2 st2.data) = gS m0 v 0 0 j := by rw [hg2]; exact fun _ => rfl
    have h02 : (s.R.envAt k g2 st2.data).base 0 = Fragment.fragBase m0 := Env.base_eq (n := 2896) (by rw [hreg2]; rfl)
    have hsome2 := frame_some hb (d := st2.data) fun p hp => mid_some hst hmid hp
    have hwf2 : (s.R.envAt k g2 st2.data).WFRo := by rw [hg2]; exact cutF_wf (by omega) hnw hsome2
    have hwd2 := words_keep (d := st2.data) hb hw (fun w hm => ⟨(hws w hm).2.2.1, (hws w hm).2.2.2.1⟩)
      (mid_same hst hR hmid.frame)
    have hmatch2 : Match (s.R.envAt k g2 st2.data) s.R.S st2.data := by
      rw [hg2]
      exact cutF_match hr2 hsR hwd2 fun w hw' => ⟨(hws w hw').1, (hws w hw').2.1, by have := (hws w hw').2.2.1; omega,
        (hws w hw').2.2.2.2⟩
    refine walk_then hp ok.hR hwf2 ⟨trivial, trivial⟩ hpc2 hmatch2 ⟨fun st3 ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
    have hret := ok.ret
    simp only [Site.retOk, Bool.and_eq_true, List.isEmpty_iff] at hret
    have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq_ro hwf2 hret.1
    have hr3 := List.all_eq_true.mp hret.2
    refine (append_step hp hb hR hst ok hwf hw (hmid.congr hd3) hpc3 (hm3.df.trans hdf2) ?_ ?_
      fun p h2 h3 => by rw [hd3]; exact hh2 p h2 (hh1 p h2 h3)).mono fun _ h => .inl h
    · intro q hq
      refine (hm3.regs _ _ (by simpa using hr3 q (by
        rcases List.mem_cons.mp hq with rfl | hq
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)))).trans (ev_eval hv2 h02 ?_)
      rcases List.mem_cons.mp hq with rfl | hq
      · rfl
      · exact hsW q hq
    · refine (hm3.regs _ _ (by
        simpa using hr3 ((.rsi, .load 0 1224 8) : Reg64 × Sym) (List.mem_cons_of_mem _ List.mem_cons_self))).trans ?_
      show (s.R.envAt k g2 st2.data).load 0 1224 8 = _
      refine load_of_wordAt ?_
      rw [h02, Init.frag_at m0 (by decide)]
      have h2 := hmid.vec.1.2.2.1
      rw [hrdi, Init.frame_add, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, Init.frame_add] at h2
      exact h2
  · -- 24 bytes free
    have happ := ok.app
    simp only [Site.appOk, Bool.and_eq_true] at happ
    obtain ⟨⟨a1, a2⟩, a3⟩ := happ
    obtain ⟨hk1, hs1⟩ := hfine _ _ hm a2
    have hroom : proof.length + 24 ≤ pv.cap.toNat := by
      have hc1 : fullC.eval (s.P.envAt k g st.data) = false := hc.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, hldcap, hldlen,
        Bool.or_eq_false_iff] at hc1
      have h2 := free_of (cap := pv.cap) (len := BitVec.ofNat 64 proof.length) (by rw [hlenN]; exact hle)
        (by simpa [BitVec.ult] using hc1.1) (by simpa using hc1.2)
      rwa [hlenN] at h2
    have hmid := (push_room (c := callOf rt n σ sponge proof pv R0 st.data) (nb := 24) hpre hk1 hs1
      (hrdi.symm ▸ hfs _ _ hm a1) hroom).toRt
    have hr3 := List.all_eq_true.mp a3
    refine (append_step hp hb hR hst ok hwf hw hmid hpc1 (hm.df.trans hst.df) ?_ ?_
      (hole_of hs1 hfineM)).mono fun _ h => .inl h
    · intro q hq
      refine (hm.regs _ _ (by simpa using hr3 q (by
        rcases List.mem_cons.mp hq with rfl | hq
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)))).trans (ev_eval hv hb0 ?_)
      rcases List.mem_cons.mp hq with rfl | hq
      · rfl
      · exact hsW q hq
    · exact (hm.regs _ (.load 0 1224 8) (by
        simpa using hr3 ((.rsi, .load 0 1224 8) : Reg64 × Sym)
          (List.mem_cons_of_mem _ List.mem_cons_self))).trans hldlen

end

end

end ProverAsm.Transcript.X64Tier.Announce
