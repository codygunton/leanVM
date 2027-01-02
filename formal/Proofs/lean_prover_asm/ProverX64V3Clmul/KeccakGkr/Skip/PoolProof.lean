module

public import ProverX64V3Clmul.KeccakGkr.Skip.PoolRun
import ProverAsm.Heavy

/-!
# A claim of the skip phase on the pool, proved (x86-64)

- `store_body`: from `b42` with an empty slot's blocks made, the slot's words and the claim to its return, in any run.
- `empty_go`: the claim on an empty slot after `__tls_get_addr`. `claim_go`: a claim's walk. `skipRuns`: `SkipRuns`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Placed
open ProverAsm.Model.KeccakGkr ProverAsm.Model.KeccakGkr.Clmul ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

public section

section
variable [Host] {σ0 σ : RtState} {m0 : MachineData} {S : Nat} {W : BitVec 64} {pl : Place} {d : DataMem} {E : SkipEnv} {w : Nat}

omit [Host] in
/-- The slot's words are the new blocks' addresses. -/
theorem NewSlot.place (h : NewSlot σ0 σ m0 S W (slotAddr E w) pl d) : (slotPlace d E w).box = pl.box ∧ (slotPlace d E w).buf = pl.buf ∧
    (∀ c < 3, (slotPlace d E w).wb c = pl.wb c) ∧ (slotPlace d E w).blocks = pl.blocks := by
  have e1 : (slotPlace d E w).box = pl.box := by
    have := h.slotW 0 (by decide)
    rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at this
    exact wordAt_eq this
  have e2 : (slotPlace d E w).buf = pl.buf := wordAt_eq (h.slotW 2 (by decide))
  have e3 : ∀ c < 3, (slotPlace d E w).wb c = pl.wb c := fun c hc ↦ by
    show wordAt d (hdrAddr (slotPlace d E w).box c 1) = _
    rw [e1, hdrAddr_eq]
    have := h.box.2 (3 * c + 1) (by omega)
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl <;> exact wordAt_eq this
  refine ⟨e1, e2, e3, ?_⟩
  simp only [Place.blocks]
  rw [e1, e2, e3 0 (by decide), e3 1 (by decide), e3 2 (by decide)]

/-- **A new slot holds the fresh state.** -/
theorem NewSlot.holds {M : SkipModel} (h : NewSlot σ0 σ m0 S W (slotAddr E w) pl d) (hn : 1600 ≤ M.ws.size) (hg : GotSlots σ0 m0.dmem)
    (hw : ∀ c < 3, ∀ j < 1600, wordOf m0.dmem (W + BitVec.ofNat 64 (8 * c + 24 * j)) 8 = ((M.ws.getD j fun _ ↦ 0) c).toNat) : SlotHolds E w M.fresh d := by
  obtain ⟨e1, e2, e3, e4⟩ := h.place
  have hh : ∀ c < 3, ∀ t < 3, WordAt d (hdrAddr pl.box c t) 8
      ([1600#64, pl.wb 0, 1600#64, 1600#64, pl.wb 1, 1600#64, 1600#64, pl.wb 2, 1600#64].getD (3 * c + t) 0).toNat := fun c hc t ht ↦ by
    rw [hdrAddr_eq]
    exact h.box.2 _ (by omega)
  refine ⟨by rw [e1, e2]; exact h.slotW, ?_, ?_, ?_, by rw [e4]; exact h.apart, by rw [e4]; exact fun b hb ↦ (h.blocks b hb).1, by rw [e1]; exact h.boxAl, ?_⟩
  · rw [e1]
    intro c hc
    rw [e3 c hc]
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl
    · exact ⟨hh 0 (by decide) 0 (by decide), hh 0 (by decide) 1 (by decide), hh 0 (by decide) 2 (by decide)⟩
    · exact ⟨hh 1 (by decide) 0 (by decide), hh 1 (by decide) 1 (by decide), hh 1 (by decide) 2 (by decide)⟩
    · exact ⟨hh 2 (by decide) 0 (by decide), hh 2 (by decide) 1 (by decide), hh 2 (by decide) 2 (by decide)⟩
  · intro c hc j hj
    show WordAt d _ 8 (((SkipBlock.new M.ws).weights c).getD j 0).toNat
    rw [e3 c hc, getD_new_weights hj hn, ← hw c hc j hj]
    exact (h.vec c hc).words j hj
  · rw [e2]
    exact fun i hi t ht ↦ wordAt_zero fun q hq ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact h.bufZero _ (by omega)
  · rw [e4]
    exact fun b hb ↦ gotApart_of_bytes fun p hp ↦ by
      obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
      exact gotApart_of_own hg ((h.blocks b hb).2 i hi).1

end

section
variable [Host] {k kL : Nat} {rt : Runtime} {S S' : Nat} {tb : BitVec 64} {E : SkipEnv} {M : SkipModel} {V : WitLayer.WitV} {e : DataMem} {c : Claim} {ks : List Claim} {m : MachineData}
  {stop : MachineState → Prop}

/-- **An empty slot's last segment** in any run, from `b42`, the slot's blocks made from the memory `g`: the slot's words, and the claim to its return. -/
theorem store_body {C : Conf} (x : Cx rt S S' tb E M V e c ks m) (hp : Placed code k) (hpL : Placed WitnessLayer.code kL) {rt' : Runtime} (hms : MemsetC C rt' S')
    {g : DataMem} {σ σ3 : RtState} (h0 : RtPre rt' (S - 56) σ (belowPushes m g)) {pl : Place} {s3 : MachineState}
    (hF3 : Frame rt' σ σ3 (fun p ↦ False ∨ scratchRet (belowPushes m g) (S - 56) p ∨ ∃ b ∈ pl.blocks, InRange b.1 b.2 p) (fun _ ↦ False) (belowPushes m g) s3.data)
    (hN : NewBlocks σ σ3 (belowPushes m g) (S - 56) E.weights pl s3.data.dmem)
    (hown : ∀ p, SkipRs E M V c p ∨ scratchRet m S p → ¬ σ.own p ∧ (g.get? p).isSome) (hge : ∀ p, SkipR E M V p → g.get? p = e.get? p) (hsv : Saves m g)
    (hret : ∀ i < 8, g.get? (rspOf m + BitVec.ofNat 64 i) = m.dmem.get? (rspOf m + BitVec.ofNat 64 i))
    (hpc : s3.pc = Host.addrOf (k + b42Offset)) (hrsp : rspOf s3.data = Skip.frm m) (hrax : reg s3.data .rax = pl.buf) (hr15 : reg s3.data .r15 = pl.box)
    (hr14 : (reg s3.data .r14).toNat = c.start) (hr12 : reg s3.data .r12 = slotAddr E c.worker) (hr13 : reg s3.data .r13 = E.fold) (hrbp : reg s3.data .rbp = rspOf m - 8#64)
    (hdf : s3.data.df = false) (hstop : WordAt s3.data.dmem (Skip.frm m + 248#64) 8 c.stop)
    (hCs : ∀ p, scratchRet m S p → C.Rd p ∧ C.Wr p) (hCb : ∀ b ∈ pl.blocks, ∀ p, InRange b.1 b.2 p → C.Rd p ∧ C.Wr p)
    (hCl : ∀ p, InRange (slotAddr E c.worker) 32 p → C.Wr p) (hCJ : ∀ p, SkipRs E M V c p → C.Rd p) (hCG : ∀ p, InRange (gotAddr "memset") 8 p → C.Rd p) :
    Eventually C.tr (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ (∀ r, calleeSaved r = true → reg st'.data r = reg m r) ∧
      st'.data.df = false ∧ SlotHolds E c.worker (M.claim M.fresh c) st'.data.dmem ∧ (slotPlace st'.data.dmem E c.worker).blocks = pl.blocks) s3 := by
  obtain ⟨hF32, hF1, hF2, hF8, hfr, hS, hS0, htop⟩ := x.frm
  have hI := x.inn.inv
  have hNw : NoWrap E.weights (24 * M.ws.size) := hI.noWrap.2.2.2.2.2.2.2.2.2.2.1
  have hsc0 : ∀ {p : BitVec 64}, scratchRet (belowPushes m g) (S - 56) p ↔ (rspOf m).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m).toNat - 48 :=
    scratchRet_belowPushes (by omega) hS0
  have hsc : ∀ {p}, scratchRet (belowPushes m g) (S - 56) p → scratchRet m S p := fun h ↦ by
    rw [hsc0] at h; rw [scratchRet_iff hS0 htop]; omega
  have hlJ : ∀ p, InRange (slotAddr E c.worker) 32 p → SkipRs E M V c p := fun _ h ↦ .inr h
  have own3 : ∀ p, SkipRs E M V c p ∨ scratchRet m S p → ¬ σ3.own p ∧ (s3.data.dmem.get? p).isSome := fun p h ↦ by
    obtain ⟨h1, h2⟩ := hown p h
    refine ⟨fun ho ↦ ?_, hF3.kept_at h2 h1 id⟩
    rcases hF3.2.2.2.2.1 p ho with h' | h' | h'
    exacts [h1 h', not_isNone_of_isSome h2 h', h']
  have hlN : NoWrap (slotAddr E c.worker) 32 := slotAddr_noWrap x.inn.slotsNw x.cl.2.2
  have hlS : ∀ p, InRange (slotAddr E c.worker) 32 p → ¬ InRange (Skip.frm m - 8#64) 33896 p := fun p h h' ↦ x.rOff (.inl (hlJ p h)) (hfr p h')
  have hbf := hN.blocks
  -- A byte of a new block was the ghost runtime's or unmapped.
  have hfresh : ∀ b ∈ pl.blocks, ∀ p, InRange b.1 b.2 p → ¬ (SkipRs E M V c p ∨ scratchRet m S p) := fun b hb p hp h ↦ by
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
    exact ((hbf b hb).2 i hi).1.elim (hown _ h).1 (not_isNone_of_isSome (hown _ h).2)
  refine (slot_store (C := C) hp hpc hrsp (fun i hi ↦ (own3 _ (.inr (hfr _ (inRange_add (by decide) hi)))).2) (by omega) hr12
    (fun i hi ↦ (own3 _ (.inl (hlJ _ (inRange_add (by decide) hi)))).2) hlN hlS hstop (fun p h ↦ (hCs p (hfr p h)).1) fun p h ↦ ⟨hCJ p (hlJ p h), hCl p h⟩).bindR
    fun s4 ⟨hpc4, hrsp4, hrdi4, hcs4, hdf4, hk4, hs4, hw4⟩ ↦ ?_
  rw [hr14, ite_eq_left x.cl.1] at hpc4
  rw [hr15, hrax] at hw4
  have hF4 : Frame rt' σ3 σ3 (InRange (slotAddr E c.worker) 32) (fun _ ↦ False) s3.data s4.data :=
    Frame.of_heap_writes hF3.2.1 hF3.2.2.1 hF3.2.2.2.2.2.1 hk4 hs4 (fun p h ↦ (own3 p (.inl (hlJ p h))).1) (fun p h ↦ (own3 p (.inl (hlJ p h))).2)
      fun l hl i hi h ↦ x.inn.got _ (x.jB (hlJ _ h)) l hl i hi (by simp [InRange])
  have hFA := (hF3.trans hF4).mono (W' := fun p ↦ (False ∨ scratchRet (belowPushes m g) (S - 56) p ∨ ∃ b ∈ pl.blocks, InRange b.1 b.2 p) ∨ InRange (slotAddr E c.worker) 32 p)
    (G' := fun _ ↦ False) (fun _ h ↦ h) fun _ h ↦ h.elim id id
  have hNS : NewSlot σ σ3 (belowPushes m g) (S - 56) E.weights (slotAddr E c.worker) pl s4.data.dmem :=
    ⟨hN.store hk4 hs4 fun p h ↦ hown p (.inl (hlJ p h)), hw4⟩
  have hH : SlotHolds E c.worker M.fresh s4.data.dmem := hNS.holds hI.enough h0.2.2.2.2.1 fun c' hc j hj ↦ by
    have hw := hI.weights j (by have := hI.enough; omega) c' hc
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm] at hw
    unfold NoWrap at hNw
    have := hI.enough
    exact (hw.of_agree fun i hi ↦ hge _ (.weights (inRange_off (by omega) (by omega)))).2
  obtain ⟨-, -, -, e4⟩ := hNS.place
  -- What the run from `g` kept.
  have keep : ∀ p, SkipRs E M V c p ∨ scratchRet m S p → ¬ InRange (slotAddr E c.worker) 32 p → ¬ scratchRet (belowPushes m g) (S - 56) p → s4.data.dmem.get? p = g.get? p :=
    fun p h h1 h2 ↦ hFA.get_eq (hown p h).1 (fun hw ↦ by
      rcases hw with (hw | hw | ⟨b, hb, hw⟩) | hw
      exacts [hw, h2 hw, hfresh b hb p hw h, h1 hw]) id (hown p h).2
  have own4 : ∀ p, SkipRs E M V c p ∨ scratchRet m S p → ¬ σ3.own p ∧ (s4.data.dmem.get? p).isSome := fun p h ↦ ⟨(own3 p h).1, hk4 p (own3 p h).2⟩
  have hpush : ∀ p, (rspOf m).toNat - 48 ≤ p.toNat → p.toNat < (rspOf m).toNat + 8 → s4.data.dmem.get? p = g.get? p := fun p h1 h2 ↦ by
    have hs : scratchRet m S p := by rw [scratchRet_iff hS0 htop]; omega
    exact keep p (.inr hs) (fun h ↦ x.rOff (.inl (hlJ p h)) hs) fun h ↦ by rw [hsc0] at h; omega
  have hcs : ∀ {r v}, calleeSaved r = true → reg s3.data r = v → reg s4.data r = v := fun hr h ↦ (hcs4 _ hr).trans h
  refine (pool_body (C := C) (st := s4) hp hpL x.inn hms x.stack x.align x.cl (fun p hs h ↦ x.rOff (.inl h) hs) h0 hFA hpc4 hrsp4
    (by rw [hrdi4, ← hr14, BitVec.ofNat_toNat, BitVec.setWidth_eq]) (hcs rfl hr12) (hcs rfl hr13) (hcs rfl hrbp) (hdf4.trans hdf)
    (hstop.of_agree fun i hi ↦ hs4 _ fun h ↦ hlS _ h ?_) (hsv.of_same (by omega) fun p hp ↦ ?_) (fun p h ↦ own4 p (.inr h))
    (fun i hi ↦ ?_) (fun p h ↦ ?_) hH (fun i hi ↦ (own4 _ (.inl (hlJ _ (inRange_add (by decide) hi)))).2) (by
      rw [e4]
      intro b hb p hp
      have hn := hfresh b hb p hp
      have hg := gotApart_of_mem (hH.got b (by rw [e4]; exact hb)) hp
      obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
      exact ⟨((hbf b hb).2 i hi).2.1, fun h ↦ hn (.inr h), fun h ↦ hn (.inl h), hg, hk4 _ ((hbf b hb).2 i hi).2.2⟩)
    (fun p h ↦ (own4 p (.inl h)).1) hCs (by rw [e4]; exact hCb) hCJ hCG).monoR fun st' ⟨q1, q2, q3, q4, q5, q6⟩ ↦ ⟨q1, q2, q3, q4, q5, q6.trans e4⟩
  · rw [show Skip.frm m + 248#64 + BitVec.ofNat 64 i = Skip.frm m - 8#64 + BitVec.ofNat 64 (256 + i) by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; congr 1; bv_omega]
    exact inRange_add (by decide) (by omega)
  · have : (rspOf m - 48#64).toNat = (rspOf m).toNat - 48 := by bv_omega
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), this] at hp
    exact hpush p (by omega) (by omega)
  · have e : (rspOf m + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + i := toNat_add_ofNat _ _ (by omega)
    rw [hpush _ (by omega) (by omega)]
    exact hret i hi
  · refine (keep p (.inl (.inl h)) (fun hl ↦ hI.slotsApart p (x.inn.line_slots x.cl.2.2 hl) h.ofNoCell) fun hs ↦ x.rOff (.inl (.inl h)) (hsc hs)).trans (hge p h)

/-- A failed call's exit reads the program counter and the registers. -/
theorem skipCalls_exit {s : LibSite} (hs : s ∈ skipCalls k) (st : MachineState) (d : DataMem) (h : s.exit ⟨{ st.data with dmem := d }, st.pc⟩) : s.exit st := by
  simp only [skipCalls, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> exact h

/-- **The claim on an empty slot**, from `b7`. -/
theorem empty_go (x : Cx rt S S' tb E M V e c ks m) (hp : Placed code k) (hpL : Placed WitnessLayer.code kL) (hst : ∀ s, SkipStop k s → stop s)
    (hemp : ¬ SlotFull m.dmem E c.worker) {st st5 : MachineState} (h4 : AtSlot k E m tb st) (hk : Kp S tb E M V c m st.data.dmem) (h5 : At5 k E m c b7Offset st st5) :
    ∃ n, Go rt S tb E M V c m stop n [] st5 := by
  obtain ⟨hF32, hF1, hF2, hF8, hfr, hS, hS0, htop⟩ := x.frm
  have hI := x.inn.inv
  obtain ⟨-, -, hNrun, hNinitS, -, -, -, -, -, -, hNw, -, -, -, -⟩ := hI.noWrap
  have hnil : (skipSlots E M).H c.worker m.dmem = [] := skipSlots_empty hemp
  have hWl : ∀ q, CW E M m c q → InRange (slotAddr E c.worker) 32 q := fun q h ↦ h.elim id fun ⟨b, hb, _⟩ ↦ (nomatch (hnil ▸ hb : b ∈ []))
  have hWR : ∀ q, CW E M m c q → CR tb E M V c q := fun q h ↦ .inl (.inr (hWl q h))
  obtain ⟨d, hd1, hd2, hd3, hd4, hd5⟩ := exists_own x hk
  obtain ⟨hsv, hstop⟩ := h4.stack x hd1
  set R := CR tb E M V c with hR
  -- The ghost run's first state: the claim's bytes are data memory off the hole.
  have gm : ∀ q, GBase S R (fun _ ↦ False) (fun _ ↦ False) m q → (m.dmem.get? q).isSome := fun q hq ↦ by
    have got : ∀ l ∈ runtimeSyms, InRange (gotAddr l) 8 q → (m.dmem.get? q).isSome := fun l hl h ↦ (x.got.1 l hl).1.1.isSome_of_inRange h
    rcases hq with (hq | hq | hq | ⟨l, hl, -, hq⟩ | ⟨_, h, -⟩) | ⟨l, hl, hq⟩ | hq
    exacts [x.rMap hq, hq.elim, mapped_of_scratchRet x.stack hq, got l hl hq, (nomatch h), got l hl hq, hq.elim]
  have hh : ∀ q, GBase S R (fun _ ↦ False) (fun _ ↦ False) m q → ¬ InHole q := fun q hq hh ↦ not_isNone_of_isSome (gm q hq) (x.hole q hh)
  have dm : ∀ q, GBase S R (fun _ ↦ False) (fun _ ↦ False) m q → (d.get? q).isSome := fun q hq ↦ by
    by_cases hs : scratchRet m S q
    · rw [hd1 q hs]; exact hk.stk q hs
    · rw [hd2 q hs]; exact gm q hq
  let s : MachineState := ⟨{ st5.data with dmem := d }, st5.pc⟩
  obtain ⟨g, σ, hsim, hrt, hlive, hg⟩ := ghost_start (rt := rt) (S := S) (tb := tb) (R := R) (W := fun _ ↦ False) (X := fun _ ↦ False) (m := m) (H := []) (st := s)
    dm hh (fun l hl ↦ ⟨hd5 l hl, (x.got.1 l hl).2⟩) x.inn.gotApart (fun _ h ↦ (nomatch h)) .nil (fun _ ⟨_, h, _⟩ ↦ (nomatch h)) fun _ h ↦ (nomatch h)
  have hgi : GInv S tb R (fun _ ↦ False) (fun _ ↦ False) m σ g := hrt.1
  have base : ∀ q, GBase S R (fun _ ↦ False) (fun _ ↦ False) m q → g.get? q = d.get? q := fun q hq ↦ hg q (.inl hq)
  have bR : ∀ {q}, R q → GBase S R (fun _ ↦ False) (fun _ ↦ False) m q := fun h ↦ .inl (.inl h)
  have bS : ∀ {q}, scratchRet m S q → GBase S R (fun _ ↦ False) (fun _ ↦ False) m q := fun h ↦ .inl (.inr (.inr (.inl h)))
  have own : ∀ {q}, GBase S R (fun _ ↦ False) (fun _ ↦ False) m q → ¬ σ.own q ∧ (g.get? q).isSome := fun h ↦
    ⟨fun ho ↦ ((hgi.own _).mp ho).1 h, by rw [base _ h]; exact dm _ h⟩
  have hown : ∀ p, SkipRs E M V c p ∨ scratchRet m S p → ¬ σ.own p ∧ (g.get? p).isSome := fun p h ↦ own (h.elim (fun h ↦ bR (.inl h)) bS)
  have hge : ∀ p, SkipR E M V p → g.get? p = e.get? p := fun p h ↦
    (base p (bR (.inl (.inl h)))).trans ((hd2 p (x.rOff (.inl (.inl h)))).trans (x.same p h))
  have hgS : ∀ p, scratchRet m S p → g.get? p = d.get? p := fun p h ↦ base p (bS h)
  have hsim5 : Sim S tb R (fun _ ↦ False) (fun _ ↦ False) m ⟨{ s.data with dmem := g }, s.pc⟩ st5 ([] ++ []) :=
    hsim.others (d' := st5.data.dmem) fun q hq ↦ by
      rw [h5.mem]
      exact hd3 q (by rw [allocRd_front hWR] at hq; exact hq)
  -- The ghost run.
  have hrt0 : RtPre (ghostRt rt S tb R (fun _ ↦ False) (fun _ ↦ False) m) S σ { m with dmem := g } :=
    ⟨⟨x.stack.1, x.stack.2.1, fun i hi ↦ (hown _ (.inr (inRange_ofNat hi (by omega)))).2⟩, hrt.1, hrt.2.1, fun p h ↦ (hown p (.inr h)).1, hrt.2.2,
      fun l hl i hi hs ↦ x.got.2 _ hs l hl i hi (by simp [InRange])⟩
  have h0 : RtPre (ghostRt rt S tb R (fun _ ↦ False) (fun _ ↦ False) m) (S - 56) σ (belowPushes m g) :=
    RtPre.belowPushes hrt0 (Frame.refl (W := fun _ ↦ False) hrt0) (by omega)
  have hsc0 : ∀ {p : BitVec 64}, scratchRet (belowPushes m g) (S - 56) p ↔ (rspOf m).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m).toNat - 48 :=
    scratchRet_belowPushes (by omega) hS0
  have hsc : ∀ q, scratchRet (belowPushes m g) (S - 56) q → scratchRet m S q := fun q h ↦ by
    rw [hsc0] at h; rw [scratchRet_iff hS0 htop]; omega
  have hE := allocRun_claim (rt := rt) (T := S) (S' := S') (S := S - 56) (m0 := belowPushes m g) (tb := tb) (R := R) (W := fun _ ↦ False) (m := m) (In := SkipR E M V)
    x.inn.budget hh hsc fun q hq ↦ .inl (.inl (.inl hq))
  have hapF : ∀ {b : BitVec 64} {n : Nat}, 0 < n → n < 2 ^ 64 → (∀ p, InRange b n p → SkipR E M V p) → Apart (Skip.frm m - 8#64) 33896 b n :=
    fun hn hn' hr ↦ apart_of_not_inRange (by omega) (by decide) hn fun i hi h ↦ x.rOff (.inl (.inl (hr _ (inRange_add hn' hi)))) (hfr _ h)
  have hMp : ∀ {a : BitVec 64} {n : Nat}, n ≤ 2 ^ 64 → (∀ p, InRange a n p → SkipR E M V p) → Mapped g a n := fun hn hr i hi ↦ (hown _ (.inl (.inl (hr _ (inRange_ofNat hi hn))))).2
  have hW0 : ∀ {a : BitVec 64} {n v : Nat}, 8 ≤ n → n ≤ 2 ^ 64 → (∀ p, InRange a n p → SkipR E M V p) → WordAt e a 8 v → WordAt g a 8 v :=
    fun ho hn hr h ↦ h.of_agree fun i hi ↦ hge _ (hr _ (inRange_ofNat (by omega) hn))
  have hn2 : WordAt g (E.initS + 8#64) 8 M.ws.size := by
    have := hI.initS 1 (by decide)
    change WordAt e (E.initS + BitVec.ofNat 64 8) 8 (BitVec.ofNat 64 M.ws.size).toNat at this
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold NoWrap at hNw; omega)] at this
    exact WordAt.of_region hge (n := 16) (o := 8) (by decide) (by decide) (fun _ h ↦ .initS h) this
  have hrun := empty_front (k := k) (st := ⟨{ s.data with dmem := g }, s.pc⟩) (V := fun _ ↦ False) hp hE h0
    ((Frame.refl (W := fun _ ↦ False) h0).congr rfl) (fun _ h ↦ h.elim) h5.pc h5.rsp (j := (rspOf m - 56#64).toNat - (Skip.frm m - 8#64).toNat)
    (by rw [rspOf_belowPushes]; bv_omega) (by rw [show (rspOf m - 56#64).toNat = (rspOf m).toNat - 56 by bv_omega]; omega)
    (fun p h ↦ by
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at h
      rw [hsc0]
      omega) (by omega) hF32 h5.rcx (hMp (by decide) fun _ h ↦ .run h) hNrun (hMp (by decide) fun _ h ↦ .initS h) hNinitS
    (hW0 (by decide) (by decide) (fun _ h ↦ .run h) hI.run.1) (hW0 (by decide) (by decide) (fun _ h ↦ .initS h) (hI.initS.zero' (by decide))) hn2 hI.enough
    (hapF (by decide) (by decide) fun _ h ↦ .run h) (hapF (by decide) (by decide) fun _ h ↦ .initS h) hNw
    (fun p h ↦ ⟨(hown p (.inl (.inl (.weights h)))).1, (hown p (.inl (.inl (.weights h)))).2, fun hs ↦ x.rOff (.inl (.inl (.weights h))) (hsc p hs)⟩)
    (stop := c.stop) (hstop.of_agree fun i hi ↦ hgS _ (hfr _ (by
      rw [show Skip.frm m + 248#64 + BitVec.ofNat 64 i = Skip.frm m - 8#64 + BitVec.ofNat 64 (256 + i) by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; congr 1; bv_omega]
      exact inRange_add (by decide) (by omega)))) h5.df (fun _ h ↦ .run h) (fun _ h ↦ .initS h) fun _ h ↦ .weights h
  obtain ⟨n, hn⟩ := ghost_alloc (stop := stop) hrun [] st5 hsim5
  have eR : (fun q ↦ R q ∨ InWords [] q) = R := funext fun q ↦ propext ⟨fun h ↦ h.resolve_right fun ⟨_, h, _⟩ ↦ (nomatch h), .inl⟩
  rw [eR] at hn
  refine ⟨n, AllocGo.front hWR (fun q h ↦ x.wOff h) (fun bs d' hu ↦ ?_) (fun bs s3 ⟨g3, hs3, hq⟩ hu ↦ ?_) n [] st5
    (fun q hq ↦ ⟨by rw [h5.mem]; exact hk.keep q (.inr (.inl hq)) (x.wOff hq), fun ⟨_, h, _⟩ ↦ (nomatch h)⟩) hn⟩
  · -- Between the segments the slot is empty.
    have : (skipSlots E M).H c.worker d' = [] := skipSlots_empty fun h ↦ hemp ((slotFull_eq fun q hq ↦ (hu q (.inl hq)).1).1 h)
    exact ⟨fun b hb ↦ (nomatch (hnil ▸ hb : b ∈ [])), fun b hb ↦ (nomatch (this ▸ hb : b ∈ []))⟩
  rcases hq with ⟨ls, hls, hf, why⟩ | ⟨σ3, pl, hpc3, hrsp3, hrax3, hr153, hcs3, hdf3, hF3, hl3, hN, hstop3⟩
  · -- A failed call: the code alone goes on to its exit.
    have := FailAt.lift (calls := skipCalls k) hls hs3 hf (skipCalls_exit hls) fun _ _ ↦ why
    rw [eR] at this
    exact (this.of_imp fun _ _ ↦ runStepIn_mono (fun q hq ↦ by rwa [allocRd_front hWR] at hq) fun _ ↦ allocWr_front).monoR fun _ h ↦ .inl (hst _ h)
  -- The claim holds the new blocks.
  have hmem : ∀ b ∈ pl.blocks, b ∈ bs := fun b hb ↦ by
    obtain ⟨σ', hi', hla', hpm⟩ := hs3.own
    have h1 := (GInv.live_perm hF3.2.1 hi' hF3.2.2.1 hla').trans hpm
    rw [List.append_nil] at h1
    refine h1.mem_iff.1 ?_
    rw [hl3]
    simp only [Place.blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;> simp [boxBytes, wBytes, totBytes]
  have hreg : ∀ {r v}, calleeSaved r = true → r ≠ .rbx → r ≠ .r15 → reg st5.data r = v → reg g3.data r = v := fun h1 h2 h3 h ↦ (hcs3 _ h1 h2 h3).trans h
  have hbody := store_body (C := CC rt S tb E M V c m bs) x hp hpL (memsetC_claim x.inn.budget) h0 hF3 hN hown hge
    (hsv.of_same (by omega) fun p hp ↦ hgS p (by
      have : (rspOf m - 48#64).toNat = (rspOf m).toNat - 48 := by bv_omega
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), this] at hp
      rw [scratchRet_iff hS0 htop]
      omega))
    (fun i hi ↦ by
      have hs : scratchRet m S (rspOf m + BitVec.ofNat 64 i) := by
        rw [scratchRet_iff hS0 htop, toNat_add_ofNat _ _ (by omega)]
        omega
      exact (hgS _ hs).trans ((hd1 _ hs).trans (hk.ret i hi)))
    hpc3 hrsp3 hrax3 hr153 ((congrArg BitVec.toNat (hreg rfl (by decide) (by decide) rfl)).trans h5.r14) (hreg rfl (by decide) (by decide) h5.r12)
    (hreg rfl (by decide) (by decide) h5.r13) (hreg rfl (by decide) (by decide) h5.rbp) hdf3 hstop3
    (fun p h ↦ ⟨.inr (.inr (.inl h)), .inr (.inl h)⟩) (fun b hb p h ↦ ⟨.inr (.inr (.inr (.inr ⟨b, hmem b hb, h⟩))), .inr (.inr ⟨b, hmem b hb, h⟩)⟩)
    (fun p h ↦ .inl (.inl h)) (fun p h ↦ .inl (.inl h)) fun p h ↦ .inr (.inr (.inr (.inl ⟨"memset", by decide, by decide, h⟩)))
  have hrd : ∀ q, AllocRd S R (CW E M m c) m bs q → s3.data.dmem.get? q = g3.data.dmem.get? q := fun q hq ↦ hs3.rd q (by
    rw [List.append_nil, allocRd_front hWR]
    exact hq)
  have hpair := eventually_pair hbody s3.data.dmem (Rd := AllocRd S R (CW E M m c) m bs) (Wr := AllocWr S (CW E M m c) m bs) (d₂₀ := s3.data.dmem)
    (.init (fun _ h _ ↦ h) (fun _ h _ ↦ h) hrd fun q hq hs ↦ by rw [hrd q (allocWr_rd hq)]; exact hs)
  have es : (⟨{ g3.data with dmem := s3.data.dmem }, g3.pc⟩ : MachineState) = s3 := by
    rw [← hs3.data, ← hs3.pc]
  rw [es] at hpair
  refine hpair.monoR fun st' ⟨d1, hf, q1, q2, q3, q4, q5, q6⟩ ↦ .inr ⟨⟨fun q hq ↦ (hf.out q hq).2, hf.kept⟩, ?_⟩
  have q6 : (slotPlace d1 E c.worker).blocks = pl.blocks := q6
  have l1 : ∀ q, InRange (slotAddr E c.worker) 32 q → st'.data.dmem.get? q = d1.get? q := fun q hq ↦ hf.rd q (.inl (.inl (.inr hq)))
  have l2 : ∀ q, InWords (slotPlace d1 E c.worker).blocks q → st'.data.dmem.get? q = d1.get? q := fun q ⟨b, hb, hq⟩ ↦
    hf.rd q (.inr (.inr (.inr (.inr ⟨b, hmem b (q6 ▸ hb), hq⟩))))
  have q7 : (slotPlace st'.data.dmem E c.worker).blocks = pl.blocks := (slotBlocks_eq l1 fun q hq ↦ l2 q ⟨_, mem_blocks_box _, boxHdr_in hq⟩).2.trans q6
  refine slotEnd_of x q1 q2 q3 q4 (q5.congr l1 l2) (fun ks' hI ↦ ?_) (fun b hb ↦ .inr (hmem b (q7 ▸ hb))) fun b hb ↦ (nomatch (hnil ▸ hb : b ∈ []))
  have : ks' = [] := Classical.byContradiction fun h ↦ hemp (hI.2 h).1
  subst this
  exact ⟨rfl, rfl, fun _ _ _ _ ↦ rfl⟩

/-- **A claim's walk**, from its entry. -/
theorem claim_go (x : Cx rt S S' tb E M V e c ks m) (hp : Placed code k) (hpL : Placed WitnessLayer.code kL) (hst : ∀ s, SkipStop k s → stop s) :
    ∃ n, Go rt S tb E M V c m stop n [] ⟨m, Host.addrOf (k + b0Offset)⟩ := by
  obtain ⟨hF32, hF1, hF2, hF8, hfr, hS, hS0, htop⟩ := x.frm
  have hI := x.inn.inv
  -- After `__tls_get_addr`.
  obtain ⟨N, hN⟩ := uniform (stop := stop) x (P := fun st ↦ AtSlot k E m tb st ∧ Kp S tb E M V c m st.data.dmem) fun st ⟨h4, hk⟩ ↦ by
    by_cases hf : SlotFull m.dmem E c.worker
    · exact ⟨0, full_go x hp hpL hf h4 hk⟩
    · obtain ⟨N, hN⟩ := uniform (stop := stop) x (P := At5 k E m c b7Offset st) fun st5 h5 ↦ empty_go x hp hpL hst hf h4 hk h5
      exact ⟨N, .run ((ran_of (slot_seg x hp h4 hk)).monoR fun st5 ⟨h, hr⟩ ↦ .inr ⟨hr, hN st5 (h.resolve_left fun h ↦ hf h.1).2⟩)⟩
  refine ⟨N + 1, ?_⟩
  rw [Go, AllocGo]
  have hag : ∀ q, SkipR E M V q → m.dmem.get? q = e.get? q := x.same
  have hm : Mapped m.dmem E.env 16 := fun i hi ↦ x.rMap (tb := tb) (.inl (.inl (.env (inRange_ofNat hi (by decide)))))
  refine (ran_of (entry_call (C := CC rt S tb E M V c m []) (E := E) hp (Nat.le_trans (Nat.le_add_right _ _) x.inn.room) x.stack x.align x.rdi
    ((hI.env.zero' (by decide)).of_agree fun i hi ↦ hag _ (.env (inRange_ofNat (by omega) (by decide)))) hm hI.noWrap.1 x.inn.tls
    (fun p hs h ↦ x.rOff (.inl (.inl (.env h))) hs) x.df (fun p h ↦ ⟨.inr (.inr (.inl h)), .inr (.inl h)⟩) fun p h ↦ .inl (.inl (.inl (.env h))))).monoR fun st3 ⟨h3, hr⟩ ↦ ?_
  have hroom := x.inn.budget
  have hcall := x.inn.call
  have hsub : ∀ q, scratchRet st3.data S' q → (rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (Skip.frm m).toNat := fun q h ↦ by
    rw [scratchRet_iff (by rw [h3.rsp]; omega) (by rw [h3.rsp]; omega), h3.rsp] at h
    omega
  have hsS : ∀ q, scratchRet st3.data S' q → scratchRet m S q := fun q h ↦ by
    have := hsub q h
    rw [scratchRet_iff hS0 htop]
    omega
  have hst3 : ∀ q, scratchRet m S q → (st3.data.dmem.get? q).isSome := fun q h ↦ h3.kept q (mapped_of_scratchRet x.stack h)
  refine .inr ⟨hr, .tls (S' := S') ⟨hroom, ⟨by rw [h3.rsp]; omega, by rw [h3.rsp]; omega, fun i hi ↦ hst3 _ (hsS _ (inRange_ofNat hi (by omega)))⟩, hsS,
    ⟨by rw [h3.rsp]; omega, h3.df⟩⟩ h3.pc (by rw [h3.rdi]; exact fun q h ↦ .inl (.inl (.tls h))) (by rw [h3.rdi]; exact hI.noWrap.2.2.2.2.2.2.2.2.2.1) fun st4 hb hrax ↦ ?_⟩
  -- The stack's bytes from the frame's base up are as at the call.
  have hkeep : ∀ p, scratchRet m S p → (Skip.frm m - 8#64).toNat ≤ p.toNat → st4.data.dmem.get? p = st3.data.dmem.get? p := fun p hs hge ↦
    hb.mem p (.inr (.inr (.inl hs))) (fun h ↦ by rw [scratch_iff (by rw [h3.rsp]; omega), h3.rsp] at h; omega) id
  have hout : ∀ p, ¬ scratchRet m S p → ¬ InRange (Skip.frm m - 8#64) ((rspOf m).toNat - (Skip.frm m - 8#64).toNat) p := fun p hs h ↦ hs (by
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at h
    rw [scratchRet_iff hS0 htop]
    omega)
  have hk : Kp S tb E M V c m st4.data.dmem := by
    refine ⟨fun q hq hs ↦ (hb.mem q hq (fun h ↦ hs (hsS q (ret_of_scratch h))) id).trans (h3.same q (hout q hs)), fun q hs ↦ hb.mapped q (.inr (.inr (.inl hs))) (hst3 q hs), fun i hi ↦ ?_⟩
    have e1 : (rspOf m + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + i := toNat_add_ofNat _ _ (by omega)
    rw [hkeep _ (by rw [scratchRet_iff hS0 htop]; omega) (by omega)]
    exact h3.same _ fun h ↦ by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at h; omega
  have h0w : wordOf st3.data.dmem (reg st3.data .rdi + 8#64) 8 = 0 := by
    rw [h3.rdi]
    refine ((WordAt.of_region hag (n := 16) (o := 8) (by decide) (by decide) (fun _ h ↦ .tls h) hI.tls.2).of_agree fun i hi ↦ h3.same _ (hout _ ?_)).2
    exact x.rOff (tb := tb) (.inl (.inl (.tls (inRange_off (o := 8) (n := 16) (by omega) (by decide)))))
  have h4 : AtSlot k E m tb st4 := h3.back x.stack (Nat.le_trans (Nat.le_add_right _ _) x.inn.room) x.align hb.pc hb.rsp hb.regs hb.df
    (hrax.trans (by rw [h0w]; exact BitVec.add_zero _)) fun p hs hge _ ↦ hkeep p hs hge
  refine ⟨?_, hN st4 ⟨h4, hk⟩⟩
  have e1 : (skipSlots E M).H c.worker st4.data.dmem = (skipSlots E M).H c.worker m.dmem := x.inn.use.blocks _ _ _ fun q hq ↦ by
    have hq : CW E M m c q := hq
    exact hk.keep q (.inr (.inl hq)) (x.wOff hq)
  exact ⟨fun b hb ↦ e1 ▸ hb, fun b hb ↦ .inl (e1 ▸ hb)⟩

omit [Host] in
/-- **Each claim of the skip phase in its own bytes.** -/
theorem skipRuns : SkipRuns := by
  intro _ k kL S S' rt tbs cell vt stop e hp hpL hst E M V h
  have one : ∀ c, ∃ N, ∀ m, (∃ ks, Cx rt S S' (tbs c.worker) E M V e c ks m) → Go rt S (tbs c.worker) E M V c m stop N [] ⟨m, Host.addrOf (k + b0Offset)⟩ := fun c ↦ by
    have hbd : Bdd MachineData := state_bdd.surj (·.data) fun d ↦ ⟨⟨d, 0⟩, rfl⟩
    refine hbd (fun m n ↦ (∃ ks, Cx rt S S' (tbs c.worker) E M V e c ks m) → Go rt S (tbs c.worker) E M V c m stop n [] ⟨m, Host.addrOf (k + b0Offset)⟩)
      (fun m n j h ⟨ks, x⟩ ↦ .moreMid (end_stable x) j n _ _ (h ⟨ks, x⟩)) fun m ↦ ?_
    by_cases h' : ∃ ks, Cx rt S S' (tbs c.worker) E M V e c ks m
    · obtain ⟨ks, x⟩ := id h'
      exact (claim_go x hp hpL hst).imp fun _ h _ ↦ h
    · exact ⟨0, fun h ↦ absurd h h'⟩
  choose N hN using one
  refine ⟨N, fun c hc m ks ⟨p1, p2, p3, p4, p5, p6, _, _, _, p10⟩ hgs hns hJm hhm ho hpast hheld ↦ ?_⟩
  have hent : (skipJob E M vt).entry = Host.addrOf (k + b0Offset) := entry_label hp
  rw [hent]
  exact hN c m ⟨ks, h, hc, p1, p2, p3, p4, p5, p6, p10, hgs, hns trivial, hJm, hhm,
    fun q hq ↦ ho q ⟨.inl (.inl hq), fun hl ↦ h.inv.slotsApart q (h.line_slots hc.2.2 hl) hq.ofNoCell⟩, hpast, hheld⟩

#guard_axioms skipRuns

end

end

end ProverX64V3Clmul.KeccakGkr.Skip
