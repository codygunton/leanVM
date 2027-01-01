module

public import ProverAsm.Transcript.X64Tier.Announce.Spec
public import ProverAsm.Transcript.X64Tier.Init.Spec
public import ProverAsm.Transcript.X64Tier.Callees

/-!
# `cpu::prove_execution` from `ProverState::new` to `commit_keeping`: the two fragments together

`frame_of_init`: `ProverState::new` keeps the frame, the round constants and the runtime (`ProveFrame`), so its return
state (`InitPost`) is the announcement's entry state (`announcePre_of_init`).

**`start_spec`**: from `.LBB325_466` (2950) to `commit_keeping`'s start (3267), `StartPost`, or a stop, with
`prove_execution`'s and `duplex`'s code placed and `do_reserve_and_handle`'s contract; **`start_spec_placed`**: with
`do_reserve_and_handle`'s and `finish_grow`'s code placed too, under the contracts of `malloc` and `realloc`.
-/

namespace ProverAsm.Transcript.X64Tier.Announce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Transcript
open ProverAsm.Statement.Commit.X64 (frameAt frameWord)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {iv pi : Digest256} {m m1 : MachineData}

omit [Kraken.Labels] in
/-- What `ProverState::new` writes: a byte of the stack or of a frame's slot. -/
theorem init_write (hnw : NoWrap (rspOf m) 2888) {p : BitVec 64}
    (hp : scratch m S p ∨ InRegions (initFrame m) p) :
    scratch m S p ∨ ∃ s ∈ initSlots, (rspOf m).toNat + s.1 ≤ p.toNat ∧ p.toNat < (rspOf m).toNat + s.1 + s.2 := by
  refine hp.imp_right fun ⟨r, hr, hin⟩ => ?_
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  have : ∀ s ∈ initSlots, 0 < s.2 ∧ s.1 + s.2 ≤ 2888 := by decide
  exact ⟨s, hs, (Init.slot_inRange hnw (this s hs).1 (this s hs).2).mp hin⟩

/-- A byte `ProverState::new` writes is held by the caller: not the runtime's, no GOT slot, no round constant. -/
theorem init_held (h : ProveFrame rt S σ m) {p : BitVec 64} (hp : scratch m S p ∨ InRegions (initFrame m) p) :
    ¬ σ.own p ∧ (∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ p) ∧
      ∀ i < rcSize, Statement.TranscriptTier.rcAddr + BitVec.ofNat 64 i ≠ p := by
  have hnw := h.noWrap
  have h1 := h.rtPre.1.1
  have hsN := Fragment.sub_toNat h1
  have hnw' : (rspOf m).toNat + 2888 ≤ 2 ^ 64 := hnw
  have hnum : (rspOf m).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m).toNat + 2888 ∧
      (scratch m S p ∨ (rspOf m).toNat ≤ p.toNat) := by
    rcases init_write hnw hp with hq | ⟨s, hs, e1, e2⟩
    · have hq' := hq
      unfold scratch at hq'
      rw [inRange_iff (by rw [hsN]; omega), hsN] at hq'
      exact ⟨by omega, by omega, .inl hq⟩
    · have : ∀ s ∈ initSlots, s.1 + s.2 ≤ 2888 := by decide
      have := this s hs
      exact ⟨by omega, by omega, .inr (by omega)⟩
  obtain ⟨n1, n2, n3⟩ := hnum
  have h2 : (rspOf m).toNat - S + (S + 2888) = (rspOf m).toNat + 2888 := by omega
  refine ⟨?_, fun l hl i hi he => ?_, fun i hi he => ?_⟩
  · rcases n3 with hq | hq
    · refine h.rtPre.2.2.2.1 p ?_
      unfold scratch at hq
      unfold scratchRet
      rw [inRange_iff (by rw [hsN]; omega), hsN] at hq ⊢
      omega
    · have := h.own (p.toNat - (rspOf m).toNat) (by omega)
      rwa [show frameAt m (p.toNat - (rspOf m).toNat) = p from BitVec.eq_of_toNat_eq (by
        rw [Init.slotN hnw (by omega)]; omega)] at this
  · rcases n3 with hq | hq
    · refine h.rtPre.2.2.2.2.2 l hl i hi ?_
      rw [he]
      unfold scratch at hq
      rw [inRange_iff (by rw [hsN]; omega), hsN] at hq
      show InRange (rspOf m - BitVec.ofNat 64 S) (S + 8) p
      rw [inRange_iff (by rw [hsN]; omega), hsN]
      omega
    · refine h.got l hl i hi ?_
      rw [he, inRange_iff hnw']
      omega
  · refine not_inRange_of_apart h.rcApart h.rcNoWrap ?_ hi ?_
    · unfold NoWrap
      rw [hsN, h2]
      exact hnw'
    · rw [he, inRange_iff (by rw [hsN, h2]; exact hnw'), hsN, h2]
      exact ⟨n1, n2⟩

/-- **`ProverState::new` keeps the frame, the round constants and the runtime.** -/
theorem frame_of_init (h : StartPre rt S σ iv pi m) (hp : InitPost S iv pi m m1) : ProveFrame rt S σ m1 := by
  obtain ⟨hal, ⟨hstk, hinv, hla, hown, hgot, hoff⟩, hnw, hfr, hfo, hfg, hrc, hrn, hro, hra⟩ := h.base
  have hrsp := hp.rsp
  have hk : Kept m.dmem m1.dmem := hp.saved.2
  have hheld := fun p hq => init_held h.base (p := p) hq
  refine ⟨by rw [hrsp]; exact hal, ⟨⟨by rw [hrsp]; exact hstk.1, by rw [hrsp]; exact hstk.2.1, fun i hi => ?_⟩, ?_, ?_,
    fun p hq => hown p (by unfold scratchRet at hq ⊢; rwa [hrsp] at hq), ?_, ?_⟩, by rw [hrsp]; exact hnw,
    fun i hi => ?_, fun i hi => ?_, by rw [hrsp]; exact hfg, ?_, hrn, hro, by rw [hrsp]; exact hra⟩
  · rw [hrsp]; exact hk _ (hstk.2.2 i hi)
  · exact rt.inv_frame σ _ _ hinv fun p hq => hp.same p fun hc => (hheld p hc).1 hq
  · exact LibcWitness.LiveApart.kept hla hk
  · exact LibcWitness.GotSlots.frame hgot fun l hl i hi => hp.same _ fun hc => (hheld _ hc).2.1 l hl i hi rfl
  · intro l hl i hi hc
    refine hoff l hl i hi ?_
    unfold scratchRet at hc ⊢
    rwa [hrsp] at hc
  · rw [hrsp]; exact hk _ (hfr i hi)
  · have := hfo i hi
    unfold frameAt at this ⊢
    rwa [hrsp]
  · exact BytesAt.keep hrc hp.same fun i hi hc => (hheld _ hc).2.2 i (Init.length_rc ▸ hi) rfl

/-- **`ProverState::new`'s return state is the announcement's entry state.** -/
theorem announcePre_of_init (h : StartPre rt S σ iv pi m) (hp : InitPost S iv pi m m1) :
    AnnouncePre rt S σ (seeded iv pi) m1 := by
  have hnw := h.base.noWrap
  refine ⟨hp.df, frame_of_init h hp, ?_, rfl, rfl⟩
  have h1 := hp.proverState (σ := σ) (by
    have hP : psSize = 288 := rfl
    unfold NoWrap at hnw ⊢
    rw [Init.slotN h.base.noWrap (by decide)]
    omega)
  unfold frameAt at h1 ⊢
  rwa [hp.rsp]

/-- `ProverState::new` keeps the sizes. -/
theorem sizes_of_init (h : StartPre rt S σ iv pi m) (hp : InitPost S iv pi m m1) : sizesOf m1 = sizesOf m := by
  have hnw := h.base.noWrap
  have hsN := Fragment.sub_toNat h.base.rtPre.1.1
  have hnw' : (rspOf m).toNat + 2888 ≤ 2 ^ 64 := hnw
  have h1 := h.base.rtPre.1.1
  refine List.map_congr_left fun o ho => congrArg (BitVec.ofNat 64) ?_
  have hsl : ∀ o ∈ sizeSlots, o + 8 ≤ 2888 ∧ ∀ s ∈ initSlots, o + 8 ≤ s.1 ∨ s.1 + s.2 ≤ o := by decide
  obtain ⟨h2, h3⟩ := hsl o ho
  show wordOf m1.dmem (frameAt m1 o) 8 = wordOf m.dmem (frameAt m o) 8
  rw [show frameAt m1 o = frameAt m o by unfold frameAt; rw [hp.rsp]]
  unfold wordOf
  refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
  have hi' := List.mem_range.mp hi
  rw [hp.same _ fun hc => ?_]
  have hN : (frameAt m o + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + (o + i) := by
    rw [Init.frame_add, Init.slotN hnw (by omega)]
  rcases init_write hnw hc with hc | ⟨s, hs, e1, e2⟩
  · unfold scratch at hc
    rw [inRange_iff (by rw [hsN]; omega), hsN, hN] at hc
    omega
  · have := h3 s hs
    rw [hN] at e1 e2
    omega

/-- **The two effects one after the other.** -/
theorem startPost_of (h : StartPre rt S σ iv pi m) (hp : InitPost S iv pi m m1) {m2 : MachineData} {σ' : RtState}
    {pv : VecHdr} (ha : AnnouncePost rt S σ announceSlots (seeded iv pi) (sizesOf m1) m1 m2 σ' pv) :
    StartPost rt S σ iv pi m m2 σ' pv := by
  have hnw := h.base.noWrap
  have h1 := h.base.rtPre.1.1
  have hsN := Fragment.sub_toNat h1
  have hnw' : (rspOf m).toNat + 2888 ≤ 2 ^ 64 := hnw
  have hk : Kept m.dmem m1.dmem := hp.saved.2
  have hfrE : ∀ o, frameAt m1 o = frameAt m o := fun o => by unfold frameAt; rw [hp.rsp]
  have hnone : ∀ p, (m1.dmem.get? p).isNone → (m.dmem.get? p).isNone := fun p hn => by
    cases hc : m.dmem.get? p with
    | none => rfl
    | some y =>
      have := hk p (by rw [hc]; rfl)
      rw [Option.isNone_iff_eq_none.mp hn] at this
      cases this
  have hscr : ∀ p, scratch m1 S p → scratch m S p := fun p hq => by unfold scratch at hq ⊢; rwa [hp.rsp] at hq
  have hreg : ∀ p, InRegions (announceSlots.map fun s ↦ (frameAt m1 s.1, s.2)) p →
      InRegions (announceSlots.map fun s ↦ (frameAt m s.1, s.2)) p := fun p ⟨r, hr, hq⟩ => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    exact ⟨_, List.mem_map.mpr ⟨s, hs, rfl⟩, by rw [← hfrE]; exact hq⟩
  refine ⟨⟨ha.df, ha.rsp.trans hp.rsp, ha.rbp, ha.inv, ha.liveApart, ha.got, ha.threads, ha.live, ha.newLive,
    fun p hq => (ha.own p hq).imp_right (hnone p), ?_, ?_, fun b hb i hi => (ha.block b hb i hi).imp_right (hnone _),
    fun p h2 h3 => ha.kept p h2 (hk p h3), fun p h2 h3 => ha.hole p h2 (hole_of hp.same (fun a ha' => ?_) p h2 h3), ?_⟩,
    fun w hw => ?_⟩
  · have := ha.ps
    rwa [hfrE, sizes_of_init h hp] at this
  · have := ha.ground
    rwa [sizes_of_init h hp] at this
  · rcases ha' with ha' | ⟨r, hr, hq⟩
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists ha'
      exact h.base.rtPre.1.2.2 i (by omega)
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      have h4 : ∀ s ∈ initSlots, s.1 + s.2 ≤ 2888 := by decide
      have h5 := h4 s hs
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
      rw [Init.frame_add]
      exact h.base.frame _ (by omega)
  · refine (hp.same.trans ha.same).mono fun p hq => ?_
    rcases hq with (hq | ⟨r, hr, hq⟩) | hq | hq | hq | hq
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr ⟨r, by rw [List.map_append]; exact List.mem_append_left _ hr, hq⟩))
    · exact .inl hq
    · exact .inr (.inl (hnone p hq))
    · exact .inr (.inr (.inl (hscr p hq)))
    · obtain ⟨r, hr, hq⟩ := hreg p hq
      exact .inr (.inr (.inr ⟨r, by rw [List.map_append]; exact List.mem_append_right _ hr, hq⟩))
  · have hsl : ∀ o ∈ (initWords pi m).map (·.1), o + 8 ≤ 2888 ∧ ∀ s ∈ announceSlots, o + 8 ≤ s.1 ∨ s.1 + s.2 ≤ o := by
      show ∀ o ∈ [896, 904, 912, 1336, 128, 112, 144], _
      decide
    obtain ⟨h2, h3⟩ := hsl w.1 (List.mem_map_of_mem hw)
    refine (hp.words w hw).of_agree fun i hi => ha.same _ fun hc => ?_
    have hN : (frameAt m w.1 + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + (w.1 + i) := by
      rw [Init.frame_add, Init.slotN hnw (by omega)]
    have hm : (m1.dmem.get? (frameAt m w.1 + BitVec.ofNat 64 i)).isSome := (hp.words w hw).1 i hi
    rcases hc with hc | hc | hc | hc
    · refine h.base.own (w.1 + i) (by omega) ?_
      rwa [Init.frame_add] at hc
    · rw [Option.isNone_iff_eq_none.mp hc] at hm
      cases hm
    · have hc := hscr _ hc
      unfold scratch at hc
      rw [inRange_iff (by rw [hsN]; omega), hsN, hN] at hc
      omega
    · obtain ⟨r, hr, hq⟩ := hreg _ hc
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      have h4 : ∀ s ∈ announceSlots, 0 < s.2 ∧ s.1 + s.2 ≤ 2888 := by decide
      have h5 := (Init.slot_inRange hnw (h4 s hs).1 (h4 s hs).2).mp hq
      have h6 := h3 s hs
      rw [hN] at h5
      omega

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ : RtState} {iv pi : Digest256} {m : MachineData}

/-- **From `ProverState::new` to `commit_keeping`**: the seeded `ProverState` announced the eight sizes, or the run
stopped in `do_reserve_and_handle` (`Stp`). `do_reserve_and_handle`'s contract is a premise (`start_spec_placed`
proves it from the runtime's). -/
theorem start_spec {Stp : MachineState → Prop} (hp : Placed code k) {kd : Nat}
    (hd : Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kd)
    (hRS : ProverAsm.Runtime.X64.ReserveFs.ReserveFull Stp rt Sr)
    (hSd : duplexStack + 16 ≤ S) (hSr : Sr + 16 ≤ S) (h : StartPre rt S σ iv pi m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 3267) ∧
      ∃ σ' pv, StartPost rt S σ iv pi m st.data σ' pv) ∨ Stp st) ⟨m, Host.addrOf (k + 2950)⟩ := by
  refine (Init.init_spec_placed hp hd (S := S) (by omega) h.init).bind fun ⟨d1, pc1⟩ ⟨hpc, hq⟩ => ?_
  obtain rfl : pc1 = Host.addrOf (k + 3004) := hpc
  exact (announce_spec hp Stp rt S Sr hSd hSr (Duplex.duplex_spec hd) hRS σ _ d1 (announcePre_of_init h hq)).mono
    fun st h' => h'.imp_left fun ⟨p1, σ', pv, ha⟩ => ⟨p1, σ', pv, startPost_of h hq ha⟩

/-- **The same with every callee of the prover's own code placed**: only `malloc`'s and `realloc`'s contracts are
left. -/
theorem start_spec_placed (hp : Placed code k) {kd kr kf : Nat}
    (hd : Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kd)
    (hr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf) (hmal : MallocSpec rt Sr)
    (hre : ReallocSpec rt Sr) (hSd : duplexStack + 16 ≤ S) (hSr : Sr + 96 ≤ S) (h : StartPre rt S σ iv pi m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 3267) ∧
      ∃ σ' pv, StartPost rt S σ iv pi m st.data σ' pv) ∨ AllocStop st) ⟨m, Host.addrOf (k + 2950)⟩ :=
  start_spec hp hd (ProverAsm.Runtime.X64.ReserveFs.reserve_grow_spec hr hf hmal hre (Nat.le_refl _)).full hSd (by omega) h

#guard_axioms announce_spec
#guard_axioms start_spec
#guard_axioms start_spec_placed

end

end

end ProverAsm.Transcript.X64Tier.Announce
