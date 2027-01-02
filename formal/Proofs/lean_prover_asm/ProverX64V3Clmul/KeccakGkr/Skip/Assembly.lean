module

public import ProverX64V3Clmul.KeccakGkr.Skip.AssemblyClaim
public import ProverX64V3Clmul.KeccakGkr.Skip.Slot
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Run
import ProverAsm.Heavy

/-!
# Closure1's run on a claim (x86-64)

`closure1_run`: from Closure1's entry on a claim, its entry (`entry_run`), the worker's slot
(`slot_run`), on an empty slot the new blocks (`empty_run`), then the claim to the return
(`claim_run`): `Closure1RunStatement`. `closure1_contract`: with `closure1_contract_of_run` and
`SkipBlock::run`'s contract (`Stage.stageSpec`), Closure1's contract.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Model.KeccakGkr ProverAsm.Model.KeccakGkr.Clmul
open ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

public section

/-- A byte the runtime owns, or unmapped, is no byte of its GOT slots. -/
theorem gotApart_of_own [Kraken.Labels] {σ : RtState} {d : DataMem} (hg : GotSlots σ d)
    {p : BitVec 64} (h : σ.own p ∨ (d.get? p).isNone) : GotApart p 1 := fun l hl i hi hin ↦ by
  have e := eq_of_inRange_one hin
  rw [← e] at h
  rcases h with h | h
  · exact (hg.1 l hl).2.2 i hi h
  · exact not_isNone_of_isSome ((hg.1 l hl).1.1 i hi) h

/-- A `Frame` from a state with the same memory. -/
theorem Frame.congr_left [Kraken.Labels] {rt : Runtime} {σ σ' : RtState} {W G : BitVec 64 → Prop}
    {m1 m2 m' : MachineData} (h : Frame rt σ σ' W G m1 m') (hd : m2.dmem = m1.dmem) :
    Frame rt σ σ' W G m2 m' := by
  unfold Frame HoleKept at *
  rw [hd]
  exact h

/-- Word `0` of `n` words. -/
theorem WordsAt.zero' {d : DataMem} {a : BitVec 64} {n : Nat} {f : ℕ → BitVec 64}
    (h : WordsAt d a n f) (hn : 0 < n) : WordAt d a 8 (f 0).toNat := by
  have := h 0 hn
  rwa [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at this

variable [Host] {k : Nat} {rt : Runtime} {S S' : Nat} {tbs : Nat → BitVec 64} {off : Nat}
  {E : SkipEnv} {M : SkipModel} {vt : BitVec 64} {WitInv : DataMem → Prop}
  {WitFp Keep : BitVec 64 → Prop} {Has : ℕ → ℕ → Prop}

theorem entry_label (hp : Placed code k) :
    Kraken.label! SkipClmulSkipBlockClosure1.entryLabel = Host.addrOf (k + b0Offset) :=
  hp.label (j := b0Offset) (by decide +kernel)

/-- **Closure1's run on every claim**: from `JobSpec`'s precondition, the entry, the worker's slot,
on an empty slot its new blocks, the claim's tasks and the return, with `ClaimOut`. -/
theorem closure1_run : Closure1RunStatement k rt S S' tbs off E M vt WitInv WitFp Keep Has := by
  unfold Closure1RunStatement Closure1Run ProverAsm.Contract.Commit.Room.SpecVia
  dsimp only
  intro hp hS hmal hca hpm hms hmc htls hplt hcell htlsL hlay hhas hwfr _ Ready c hcl σ lines m hP
  obtain ⟨⟨hrdi, hrsi, hrdx, hst, hal, hsJ, hcellW, hI, -, hdf⟩, hheap, hrt, -, hoffJ⟩ := hP
  obtain ⟨hstart, hstopT, hwT⟩ := hcl
  rw [show (skipJob E M vt).entry = Host.addrOf (k + b0Offset) from entry_label hp]
  -- The stack and the frame as numbers.
  have hS' : 33968 + S' ≤ S := hS
  have hS0 := hst.1
  have htop := hst.2.1
  obtain ⟨hF32, hF1, hF2⟩ := frm_toNat (m := m) (by omega) hal
  set F := frm m with hFdef
  have hF8 : (F - 8#64).toNat = F.toNat - 8 := by bv_omega
  have hfrN : (F - 8#64).toNat + 33896 ≤ 2 ^ 64 := by omega
  have hscS : ∀ {p : BitVec 64}, scratchRet m S p ↔
      (rspOf m).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m).toNat + 8 := scratchRet_iff hS0 htop
  have hsc0 : ∀ {d : DataMem} {p : BitVec 64}, scratchRet (belowPushes m d) (S - 56) p ↔
      (rspOf m).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m).toNat - 48 :=
    scratchRet_belowPushes (by omega) hS0
  have hsc0S : ∀ {d : DataMem} {p : BitVec 64}, scratchRet (belowPushes m d) (S - 56) p →
      scratchRet m S p := fun h ↦ by rw [hsc0] at h; rw [hscS]; omega
  have hfrS : ∀ p, InRange (F - 8#64) 33896 p → scratchRet m S p := fun p h ↦ by
    rw [ProverX64V3Clmul.Runtime.inRange_iff hfrN] at h
    rw [hscS]
    omega
  have hfr0 : ∀ {d : DataMem} p, InRange (F - 8#64) 33896 p → scratchRet (belowPushes m d) (S - 56) p :=
    fun p h ↦ by
      rw [ProverX64V3Clmul.Runtime.inRange_iff hfrN] at h
      rw [hsc0]
      omega
  -- The job's bytes and the stack: mapped, off the runtime.
  obtain ⟨hNenv, hNview, hNrun, hNinitS, hNfold, hNwp, hNnbp, hNlay, hNgv, hNtls, hNw, hNrnds,
    hNgp, hNslots, hNcell⟩ := hI.noWrap
  have hJm : ∀ p, SkipJ E M WitFp Keep p → (m.dmem.get? p).isSome := fun p h ↦
    h.elim (hI.mapped p) fun h ↦ by
      obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange h
      exact hI.slotsMapped i hi
  have hJo : ∀ p, SkipJ E M WitFp Keep p → ¬ σ.own p ∧ GotApart p 1 := fun p h ↦
    ⟨(hoffJ p (.inl h)).1, (hoffJ p (.inl h)).2.1⟩
  have hso : ∀ p, scratchRet m S p → ¬ σ.own p ∧ GotApart p 1 := fun p h ↦
    ⟨(hoffJ p (.inr h)).1, (hoffJ p (.inr h)).2.1⟩
  have hpre : RtPre rt S σ m := ⟨hst, hrt.1, hrt.2.1, fun p hp ↦ (hso p hp).1, hrt.2.2,
    fun l hl i hi hp ↦ (hso _ hp).2 l hl i hi (by simp [InRange])⟩
  have hsM : ∀ p, scratchRet m S p → (m.dmem.get? p).isSome := fun p h ↦
    RtPre.scratchRet_mapped hpre h
  have hslS : ∀ p, InRange (slotAddr E c.worker) 32 p → InRange E.slots (128 * M.T) p :=
    fun p h ↦ slots_of_slot hNslots hwT h
  have hsl : ∀ p, InRange (slotAddr E c.worker) 32 p → SkipJ E M WitFp Keep p :=
    fun p h ↦ .inr (hslS p h)
  have hSJ : ∀ p, SlotJ E M WitFp Keep c.worker p → SkipJ E M WitFp Keep p := fun p h ↦ h.elim .inl (hsl p)
  have hret : ∀ i < 8, scratchRet m S (rspOf m + BitVec.ofNat 64 i) ∧
      ¬ scratch m S (rspOf m + BitVec.ofNat 64 i) := fun i hi ↦ by
    have e : (rspOf m + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + i :=
      toNat_add_ofNat _ _ (by omega)
    rw [hscS, scratch_iff hS0, e]
    omega
  -- `b0` to `b3`: the entry.
  have hview : WordAt m.dmem E.env 8 E.view.toNat := hI.env.zero' (by decide)
  refine (entry_run hp htls hplt hS hst hal hrdi hview
    (fun i hi ↦ hI.mapped _ (.env (inRange_ofNat hi (by decide)))) hNenv hI.tls.1 hNtls hI.tls.2
    (htlsL.trans rfl) (fun p hp ↦ ⟨fun h ↦ hsJ p hp (.inl (.env h)), fun h ↦ hsJ p hp (.inl (.tls h))⟩)
    hso hrt hdf).bind
    fun st1 ⟨⟨hpc1, hrsp1, hrbx1, hr151, hr141, hrax1, hrbp1, hr121, hr131, hsv1, hstop1, hdf1⟩, σ1,
      hFe, hlive1⟩ ↦ ?_
  have hk1 : ∀ p, ¬ σ.own p → (m.dmem.get? p).isSome → (st1.data.dmem.get? p).isSome := fun p ho h ↦
    hFe.kept_at h ho id
  have hkJ : ∀ p, SkipJ E M WitFp Keep p → (st1.data.dmem.get? p).isSome := fun p h ↦
    hk1 p (hJo p h).1 (hJm p h)
  have hkS : ∀ p, scratchRet m S p → (st1.data.dmem.get? p).isSome := fun p h ↦
    hk1 p (hso p h).1 (hsM p h)
  have hag1 : ∀ p, SkipJ E M WitFp Keep p → st1.data.dmem.get? p = m.dmem.get? p := fun p h ↦
    hFe.get_eq (hJo p h).1 (fun hs ↦ hsJ p (scratchRet_of_scratch hs) h) id (hJm p h)
  have hret1 : ∀ i < 8, st1.data.dmem.get? (rspOf m + BitVec.ofNat 64 i) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 i) := fun i hi ↦
    hFe.get_eq (hso _ (hret i hi).1).1 (hret i hi).2 id (hsM _ (hret i hi).1)
  have hown1 : ∀ p, σ1.own p → σ.own p ∨ (m.dmem.get? p).isNone := fun p h ↦
    (hFe.2.2.2.2.1 p h).imp_right fun h ↦ h.elim id False.elim
  have hnown1 : ∀ p, ¬ σ.own p → (m.dmem.get? p).isSome → ¬ σ1.own p := fun p h1 h2 h3 ↦
    (hown1 p h3).elim h1 (not_isNone_of_isSome h2)
  have hW1 : ∀ {a : BitVec 64} {n v : Nat}, (∀ i < n, SkipJ E M WitFp Keep (a + BitVec.ofNat 64 i)) →
      WordAt m.dmem a n v → WordAt st1.data.dmem a n v := fun hR h ↦
    h.of_agree fun i hi ↦ hag1 _ (hR i hi)
  have hRd : ∀ {a : BitVec 64} {n : Nat} (o : Nat), o + 8 ≤ n → n ≤ 2 ^ 64 →
      (∀ p, InRange a n p → SkipRd E M WitFp Keep p) →
      ∀ i < 8, SkipJ E M WitFp Keep (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun o ho hn hR i hi ↦ .inl (hR _ (inRange_off (by omega) hn))
  have hRd0 : ∀ {a : BitVec 64} {n : Nat}, 8 ≤ n → n ≤ 2 ^ 64 →
      (∀ p, InRange a n p → SkipRd E M WitFp Keep p) →
      ∀ i < 8, SkipJ E M WitFp Keep (a + BitVec.ofNat 64 i) :=
    fun ho hn hR i hi ↦ .inl (hR _ (inRange_ofNat (by omega) hn))
  have hMJ : ∀ {a : BitVec 64} {n : Nat}, n ≤ 2 ^ 64 → (∀ p, InRange a n p → SkipJ E M WitFp Keep p) →
      Mapped st1.data.dmem a n := fun hn hR i hi ↦ hkJ _ (hR _ (inRange_ofNat hi hn))
  have hT : M.T < 2 ^ 64 := by unfold NoWrap at hNslots; omega
  -- `b3` to `b6`: the worker's slot.
  have hview2 : WordAt m.dmem (E.view + 16#64) 8 M.T := by
    have := hI.view 2 (by decide)
    change WordAt m.dmem (E.view + 16#64) 8 (BitVec.ofNat 64 M.T).toNat at this
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hT] at this
  have hin : SlotIn E M.T c.worker c.stop F st1.data.dmem :=
    { frM := fun i hi ↦ hkS _ (hfrS _ (inRange_add (by decide) hi))
      frN := hfrN
      stop := by rw [← hrdx]; exact hstop1
      view := ⟨hW1 (hRd0 (by decide) (by decide) fun _ h ↦ .view h) (hI.view.zero' (by decide)),
        hW1 (hRd 8 (by decide) (by decide) fun _ h ↦ .view h) (hI.view 1 (by decide)),
        hW1 (hRd 16 (by decide) (by decide) fun _ h ↦ .view h) hview2⟩
      viewM := hMJ (by decide) fun _ h ↦ .inl (.view h)
      viewN := hNview
      run := hW1 (hRd 8 (by decide) (by decide) fun _ h ↦ .env h) (hI.env 1 (by decide))
      envM := hMJ (by decide) fun _ h ↦ .inl (.env h)
      envN := hNenv
      fold := hW1 (hRd 16 (by decide) (by decide) fun _ h ↦ .run h) hI.run.2
      runM := hMJ (by decide) fun _ h ↦ .inl (.run h)
      runN := hNrun
      cell := hW1 (hRd0 (by decide) (by decide) fun _ h ↦ .cell h) hcellW
      cellN := hNcell
      wT := hwT
      T64 := hT
      slotM := hMJ (by decide) hsl
      slotN := slotAddr_noWrap hNslots hwT
      apart := fun p h ↦ ⟨fun h' ↦ hsJ p (hfrS p h) (.inl (.view h')),
        fun h' ↦ hsJ p (hfrS p h) (.inl (.env h')), fun h' ↦ hsJ p (hfrS p h) (.inl (.run h')),
        fun h' ↦ hsJ p (hfrS p h) (.inl (.cell h')), fun h' ↦ hsJ p (hfrS p h) (hsl p h')⟩ }
  refine (slot_run (C := .all) hp hpc1 hin hrsp1 hrbx1 hr151 (by rw [hrax1, hcell]; rfl) (fun _ _ ↦ ⟨trivial, trivial⟩) fun _ _ ↦ trivial).bind
    fun st2 ⟨hd2, hrsp2, _, _, hr142, hrdi2, hr122, hr132, hrcx2, hregs2, hdf2, hbr⟩ ↦ ?_
  have hr14 : (reg st1.data .r14).toNat = c.start := by rw [hr141]; exact hrsi
  have hlt : (reg st1.data .r14).toNat < c.stop := by rw [hr14]; exact hstart
  have hrdi' : reg st2.data .rdi = BitVec.ofNat 64 c.start := by
    rw [hrdi2, hr141, ← hrsi, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hrbp2 : reg st2.data .rbp = rspOf m - 8#64 := (hregs2 .rbp (by simp)).trans hrbp1
  have hstop2 : WordAt st2.data.dmem (F + 248#64) 8 c.stop := by rw [hd2, ← hrdx]; exact hstop1
  have hfullE : SlotFull st1.data.dmem E c.worker ↔ SlotFull m.dmem E c.worker := by
    unfold SlotFull
    rw [wordAt_eq_of_agree fun i hi ↦ hag1 _ (hsl _ (inRange_off (by omega) (by decide)))]
  have h0 : RtPre rt (S - 56) σ1 (belowPushes m st1.data.dmem) :=
    RtPre.belowPushes hpre hFe (by omega)
  have hf0 : Frame rt σ1 σ1 (fun _ ↦ False) (fun _ ↦ False) (belowPushes m st1.data.dmem) st2.data :=
    (Frame.refl h0).congr hd2
  rcases hbr with ⟨hpc2, hnf⟩ | ⟨hfull, hpc2⟩
  · -- An empty slot: its new blocks (`empty_run`), then the claim on them.
    have hnfm : ¬ SlotFull m.dmem E c.worker := fun h ↦ hnf (hfullE.2 h)
    have hJ0 : ∀ p, SkipJ E M WitFp Keep p → ¬ σ1.own p ∧ (st1.data.dmem.get? p).isSome ∧
        ¬ scratchRet (belowPushes m st1.data.dmem) (S - 56) p := fun p h ↦
      ⟨hnown1 p (hJo p h).1 (hJm p h), hkJ p h, fun hs ↦ hsJ p (hsc0S hs) h⟩
    have hag2 : ∀ p, SkipJ E M WitFp Keep p → st2.data.dmem.get? p = m.dmem.get? p := fun p h ↦ by
      rw [hd2]; exact hag1 p h
    have hW2 : ∀ {a : BitVec 64} {n v : Nat}, (∀ i < n, SkipJ E M WitFp Keep (a + BitVec.ofNat 64 i)) →
        WordAt m.dmem a n v → WordAt st2.data.dmem a n v := fun hR h ↦
      h.of_agree fun i hi ↦ hag2 _ (hR i hi)
    have hM2 : ∀ {a : BitVec 64} {n : Nat}, n ≤ 2 ^ 64 →
        (∀ p, InRange a n p → SkipJ E M WitFp Keep p) → Mapped st2.data.dmem a n := fun hn hR ↦ by
      rw [hd2]; exact hMJ hn hR
    have hn16 := hI.enough
    have hws64 : M.ws.size < 2 ^ 64 := by unfold NoWrap at hNw; omega
    have hn2 : WordAt st2.data.dmem (E.initS + 8#64) 8 M.ws.size := by
      have := hI.initS 1 (by decide)
      change WordAt m.dmem (E.initS + 8#64) 8 (BitVec.ofNat 64 M.ws.size).toNat at this
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hws64] at this
      exact hW2 (hRd 8 (by decide) (by decide) fun _ h ↦ .initS h) this
    have hapF : ∀ {b : BitVec 64} {n : Nat}, 0 < n → n < 2 ^ 64 →
        (∀ p, InRange b n p → SkipRd E M WitFp Keep p) → Apart (F - 8#64) 33896 b n :=
      fun hn hn' hR ↦ apart_of_not_inRange hfrN (by decide) hn fun i hi h ↦
        hsJ _ (hfrS _ h) (.inl (hR _ (inRange_add hn' hi)))
    refine (empty_run hp hmal hms hmc hpm hca h0 hf0 (fun _ h ↦ h.elim) hpc2 hrsp2
      (j := (rspOf m - 56#64).toNat - (F - 8#64).toNat)
      (by rw [rspOf_belowPushes]; bv_omega) (by rw [show (rspOf m - 56#64).toNat = (rspOf m).toNat - 56 by bv_omega]; omega)
      (fun p h ↦ hfr0 p h) hfrN hF32 hrcx2 (hM2 (by decide) fun _ h ↦ .inl (.run h)) hNrun
      (hM2 (by decide) fun _ h ↦ .inl (.initS h)) hNinitS
      (hW2 (hRd0 (by decide) (by decide) fun _ h ↦ .run h) hI.run.1)
      (hW2 (hRd0 (by decide) (by decide) fun _ h ↦ .initS h) (hI.initS.zero' (by decide))) hn2 hn16
      (hapF (by decide) (by decide) fun _ h ↦ .run h) (hapF (by decide) (by decide) fun _ h ↦ .initS h)
      hNw (fun p h ↦ hJ0 p (.inl (.weights h))) hr122 (slotAddr_noWrap hNslots hwT)
      (fun p h ↦ hJ0 p (hsl p h)) (gotApart_of_bytes fun p h ↦ (hJo p (hsl p h)).2) hstop2
      (hdf2.trans hdf1)).bind fun st3 h3 ↦ ?_
    rcases h3 with h3 | ⟨σ2, pl, hpc3, hrsp3, hrdi3, hcs3, hdf3, hF3, hlive3, hN, hstop3⟩
    · exact .done _ (.inr h3)
    rw [hr142] at hpc3
    simp only [hlt, ↓reduceIte] at hpc3
    have hblk := hN.blocks
    -- The new run's writes: off the bytes mapped at the entry and not the runtime's.
    have hkeep3 : ∀ p, ¬ σ1.own p → ¬ scratchRet (belowPushes m st1.data.dmem) (S - 56) p →
        ¬ InRange (slotAddr E c.worker) 32 p → (st1.data.dmem.get? p).isSome →
        st3.data.dmem.get? p = st1.data.dmem.get? p := fun p ho hs hsl' hm ↦ by
      refine hF3.get_eq ho ?_ id hm
      rintro (h | h | ⟨b, hb, hin⟩ | h)
      · exact h
      · exact hs h
      · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hin
        rcases ((hblk b hb).2 i hi).1 with h | h
        · exact ho h
        · exact not_isNone_of_isSome hm h
      · exact hsl' h
    have hown3 : ∀ p, σ2.own p → σ1.own p ∨ (st1.data.dmem.get? p).isNone := fun p h ↦
      (hF3.2.2.2.2.1 p h).imp_right fun h ↦ h.elim id False.elim
    have hJ2 : ∀ p, SkipJ E M WitFp Keep p → ¬ σ2.own p := fun p h ho ↦
      (hown3 p ho).elim (hJ0 p h).1 (not_isNone_of_isSome (hJ0 p h).2.1)
    have hsO : ∀ p, scratchRet m S p → ¬ σ1.own p ∧ (st1.data.dmem.get? p).isSome := fun p hp ↦
      ⟨hnown1 p (hso p hp).1 (hsM p hp), hkS p hp⟩
    have hR : SlotReady σ2 m S E M WitFp Keep c.worker pl st3.data.dmem := by
      refine slotReady_new hN (fun p h ↦ ⟨fun hs ↦ ?_, fun hJ ↦ ?_, gotApart_of_own hFe.2.2.2.2.2.1 h⟩)
        (fun p h ↦ hJ2 p (hSJ p h)) fun i hi ↦ by
          have h := hJ0 _ (hsl _ (inRange_ofNat hi (by decide)))
          exact hF3.kept_at h.2.1 h.1 id
      · rcases h with h | h
        exacts [(hsO p hs).1 h, not_isNone_of_isSome (hsO p hs).2 h]
      · rcases h with h | h
        exacts [(hJ0 p (hSJ p hJ)).1 h, not_isNone_of_isSome (hJ0 p (hSJ p hJ)).2.1 h]
    -- The pushes and the return address, off the new run's writes.
    have hpush : ∀ p, (rspOf m).toNat - 48 ≤ p.toNat → p.toNat < (rspOf m).toNat + 8 →
        st3.data.dmem.get? p = st1.data.dmem.get? p := fun p h1 h2 ↦ by
      have hs : scratchRet m S p := by rw [hscS]; omega
      refine hkeep3 p (hsO p hs).1 (fun h ↦ by rw [hsc0] at h; omega)
        (fun h ↦ hsJ p hs (hsl p h)) (hsO p hs).2
    have hsv3 : Saves m st3.data.dmem := hsv1.of_same (by omega) fun p hp ↦ by
      have : (rspOf m - 48#64).toNat = (rspOf m).toNat - 48 := by bv_omega
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), this] at hp
      exact hpush p (by omega) (by omega)
    have hret3 : ∀ i < 8, st3.data.dmem.get? (rspOf m + BitVec.ofNat 64 i) =
        m.dmem.get? (rspOf m + BitVec.ofNat 64 i) := fun i hi ↦ by
      have e : (rspOf m + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + i :=
        toNat_add_ofNat _ _ (by omega)
      rw [hpush _ (by omega) (by omega)]
      exact hret1 i hi
    have hagR : ∀ p, SkipRd E M WitFp Keep p → st3.data.dmem.get? p = m.dmem.get? p := fun p h ↦
      (hkeep3 p (hJ0 p (.inl h)).1 (hJ0 p (.inl h)).2.2
        (fun h' ↦ hI.slotsApart p (hslS p h') h) (hJ0 p (.inl h)).2.1).trans (hag1 p (.inl h))
    -- The weights, from the closure's `initS`.
    have hwgt : ∀ c' < 3, ∀ j < 1600, wordOf st1.data.dmem
        (E.weights + BitVec.ofNat 64 (8 * c' + 24 * j)) 8 = ((M.ws.getD j fun _ ↦ 0) c').toNat :=
      fun c' hc j hj ↦ by
        have hw := hI.weights j (by omega) c' hc
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm] at hw
        have hNw' := hNw
        unfold NoWrap at hNw'
        exact (hw.of_agree fun i hi ↦ hag1 _ (.inl (.weights (inRange_off (by omega) (by omega))))).2
    refine (claim_run (C := .all) hp (memsetC_seq hms) hS (layerHasW_seq hlay) hhas hwfr (Stage.stageSpecW hp) hst hal ⟨hstart, hstopT, hwT⟩ hI (fun p h h' ↦ hsJ p h (hSJ p h')) h0 hF3 hpc3
      hrsp3 (by rw [hrdi3, hr142, ← hrdi2]; exact hrdi')
      ((hcs3 .r12 (by decide) (by decide) (by decide)).trans hr122)
      ((hcs3 .r13 (by decide) (by decide) (by decide)).trans hr132)
      ((hcs3 .rbp (by decide) (by decide) (by decide)).trans hrbp2) hdf3 hstop3 hsv3
      (fun p hp ↦ ⟨fun ho ↦ (hown3 p ho).elim (hsO p hp).1 (not_isNone_of_isSome (hsO p hp).2),
        hF3.kept_at (hsO p hp).2 (hsO p hp).1 id⟩) hret3 hagR hR (mst := (SkipBlock.new M.ws, fun _ _ ↦ 0#64))
      (fun c' hc j hj ↦ by
        rw [getD_new_weights hj hn16, ← hwgt c' hc j hj]
        exact (hN.vec c' hc).words j hj)
      (fun i hi t ht ↦ wordAt_zero fun q hq ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hN.bufZero _ (by omega)) (fun _ _ ↦ ⟨trivial, trivial⟩) (fun _ _ _ _ ↦ ⟨trivial, trivial⟩) (fun _ _ ↦ trivial) fun _ _ ↦ trivial).mono fun st' h ↦ ?_
    obtain ⟨hpc', hrsp', hcs', hdf', hF', htot'⟩ := h
    -- What the claim keeps: the bytes off the box's sums and the totals.
    have hkeepB : ∀ b ∈ pl.blocks, ∀ p, InRange b.1 b.2 p → ¬ InRange pl.box 30016 p →
        ¬ InRange pl.buf 3640 p → st'.data.dmem.get? p = st3.data.dmem.get? p :=
      fun b hb p hp h1 h2 ↦ by
        obtain ⟨ho, hs, -, -, hm⟩ := hR.blk b hb p hp
        refine hF'.get_eq ho ?_ id hm
        rintro (h | h | h)
        exacts [hs (hsc0S h), h1 h, h2 h]
    have hkeepJ : ∀ p, SlotJ E M WitFp Keep c.worker p → st'.data.dmem.get? p = st3.data.dmem.get? p :=
      fun p hJ ↦ by
        refine hF'.get_eq (hJ2 p (hSJ p hJ)) ?_ id (hF3.kept_at (hJ0 p (hSJ p hJ)).2.1 (hJ0 p (hSJ p hJ)).1 id)
        rintro (h | h | h)
        · exact hsJ p (hsc0S h) (hSJ p hJ)
        · exact (hR.blk _ (mem_blocks_box pl) p (inBox h)).2.2.1 hJ
        · exact (hR.blk _ (mem_blocks_buf pl) p h).2.2.1 hJ
    have hboxN : NoWrap pl.box 30112 := hN.boxN
    have hbufN : NoWrap pl.buf 3640 := hN.bufN
    obtain ⟨hbW, hbb, hwb⟩ := Place.apart_of hN.apart
    refine .inl ⟨hpc', hrsp', σ2, pl, hcs', hdf', ?_,
      fun b hb ↦ by rw [hlive3, hlive1]; simp [hb], .inr ⟨hnfm, ?_⟩, fun b hb hnb ↦ ⟨hnfm, ?_⟩,
      fun i hi ↦ ?_⟩
    · refine ((hFe.trans (Frame.congr_left hF3 rfl)).trans hF').mono (fun p h ↦ ?_)
        fun _ h ↦ h.elim (fun h ↦ h.elim id id) id
      rcases h with (h | h | h | ⟨b, hb, hin⟩ | h) | h | h | h
      · exact .inl h
      · exact h.elim
      · exact .inl (scratch_of_belowPushes (by omega) hS0 h)
      · exact .inr (.inr (.inr ⟨hnfm, .inr ⟨b, hb, hin⟩⟩))
      · exact .inr (.inr (.inr ⟨hnfm, .inl h⟩))
      · exact .inl (scratch_of_belowPushes (by omega) hS0 h)
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
    · refine
        { live := fun b hb ↦ ?_
          ne := fun b hb ↦ ?_
          noWrap := fun b hb ↦ (hblk b hb).1
          fresh := fun b hb j hj ↦ ?_
          notOwn := fun b hb j hj ↦ ((hblk b hb).2 j hj).2.1
          apart := hN.apart
          boxAl := hN.boxAl
          ws := hn16
          slotW := fun t ht ↦ (hN.slotW t ht).of_agree fun i hi ↦
            hkeepJ _ (.inr (inRange_off (by omega) (by decide)))
          hdr := fun t ht ↦ (hN.box.2 t ht).of_agree fun i hi ↦ ?_
          weights := fun c' hc e he ↦ ?_ }
      · rw [hlive3]
        simp only [Place.blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl <;> simp [boxBytes, wBytes, totBytes]
      · simp only [Place.blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl
        exacts [hN.boxNe, (hN.vec 0 (by decide)).ne, (hN.vec 1 (by decide)).ne,
          (hN.vec 2 (by decide)).ne, hN.bufNe]
      · rcases ((hblk b hb).2 j hj).1 with h | h
        · exact hown1 _ h
        · exact hFe.fresh_at h
      · -- A header's byte: in the box, past its sums.
        rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        have hb := hboxN
        unfold NoWrap at hb
        refine hkeepB _ (mem_blocks_box pl) _ (inRange_ofNat (by omega) (by omega)) (fun h ↦ ?_)
          (not_inRange_of_apart' hboxN hbufN hbb (inRange_ofNat (by omega) (by omega)))
        unfold InRange at h
        rw [add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
        omega
      · have hw := (hN.vec c' hc).words e he
        change WordAt _ _ 8 (wordOf st1.data.dmem (E.weights + BitVec.ofNat 64 (8 * c' + 24 * e)) 8) at hw
        rw [wordOf_congr (fun i hi ↦ hag1 _ (.inl (.weights ?_)))] at hw
        · refine hw.of_agree fun i hi ↦ ?_
          have hwN : NoWrap (pl.wb c') 12800 := (hN.vec c' hc).noWrap
          have hin : InRange (pl.wb c') 12800 (pl.wb c' + BitVec.ofNat 64 (8 * e) + BitVec.ofNat 64 i) :=
            inRange_off (by omega) (by decide)
          exact hkeepB _ (mem_blocks_wb pl hc) _ hin
            (fun h ↦ not_inRange_of_apart' hwN hboxN (apart_symm (hbW c' hc)) hin
              (by unfold InRange at h ⊢; omega))
            (not_inRange_of_apart' hwN hbufN (hwb c' hc) hin)
        · have hNw' := hNw
          unfold NoWrap at hNw'
          exact inRange_off (by omega) (by omega)
    · rw [hlive3, hlive1] at hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | hb
      all_goals first | exact absurd hb hnb | simp [Place.blocks, boxBytes, wBytes, totBytes]
    · simp only [claimModel, slotAbs_empty hnfm]
      exact htot' i hi
  · -- A full slot: the claim on it in place.
    have hfm : SlotFull m.dmem E c.worker := hfullE.1 hfull
    simp only [hlt, ↓reduceIte] at hpc2
    set pl := slotPlace m.dmem E c.worker with hpl
    have hmem : ∀ b ∈ pl.blocks, b ∈ skipHeap E M m.dmem := fun b hb ↦
      mem_skipHeap.2 ⟨c.worker, hwT, hfm, hb⟩
    have hH : ∀ b ∈ pl.blocks, ∀ p, InRange b.1 b.2 p →
        ¬ σ.own p ∧ GotApart p 1 ∧ ¬ scratchRet m S p := fun b hb p h ↦
      ⟨((hheap.1 b (hmem b hb)).2 p h).1, ((hheap.1 b (hmem b hb)).2 p h).2.1, hheap.2 b (hmem b hb) p h⟩
    have hag1' : ∀ p, ¬ σ.own p → ¬ scratchRet m S p → (m.dmem.get? p).isSome →
        st2.data.dmem.get? p = m.dmem.get? p := fun p ho hs hm ↦ by
      rw [hd2]
      exact hFe.get_eq ho (fun h ↦ hs (scratchRet_of_scratch h)) id hm
    have hR : SlotReady σ1 m S E M WitFp Keep c.worker pl st2.data.dmem :=
      slotReady_full hI hwT hfm hH (fun p h ↦ ⟨(hJo p h).1, fun hs ↦ hsJ p hs h⟩) hown1
        (by rw [hd2]; exact hk1) hag1'
    obtain ⟨-, -, -, -, hbl, -⟩ := hI.slotsWf c.worker hwT hfm
    -- A word of the slot's blocks, as in the entry's memory.
    have hblkW : ∀ b ∈ pl.blocks, ∀ o, o + 8 ≤ b.2 → WordAt st2.data.dmem (b.1 + BitVec.ofNat 64 o) 8
        (wordAt m.dmem (b.1 + BitVec.ofNat 64 o)).toNat := fun b hb o ho ↦ by
      have hN := (hbl b hb).2.2.1
      unfold NoWrap at hN
      have hin : ∀ i < 8, InRange b.1 b.2 (b.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
        fun i hi ↦ inRange_off (by omega) (by omega)
      exact wordAt_of_agree (fun i hi ↦ (hR.blk b hb _ (hin i hi)).2.2.2.2) fun i hi ↦
        hag1' _ (hH b hb _ (hin i hi)).1 (hH b hb _ (hin i hi)).2.2
          (mapped_of_inRange (hbl b hb).2.1 (hin i hi))
    refine (claim_run (C := .all) hp (memsetC_seq hms) hS (layerHasW_seq hlay) hhas hwfr (Stage.stageSpecW hp) hst hal ⟨hstart, hstopT, hwT⟩ hI (fun p h h' ↦ hsJ p h (hSJ p h')) h0 hf0 hpc2
      hrsp2 hrdi' hr122 hr132 hrbp2 (hdf2.trans hdf1) hstop2 (by rw [hd2]; exact hsv1)
      (fun p hp ↦ ⟨hnown1 p (hso p hp).1 (hsM p hp), by rw [hd2]; exact hkS p hp⟩)
      (fun i hi ↦ by rw [hd2]; exact hret1 i hi) (fun p h ↦ by rw [hd2]; exact hag1 p (.inl h)) hR
      (mst := (slotVal m.dmem E c.worker).model M.ws)
      (fun c' hc j hj ↦ by
        simp only [SlotVal.model]
        rw [getD_ofFn hj]
        simp only [slotVal, hc, hj, and_self, ↓reduceIte]
        exact hblkW _ (mem_blocks_wb pl hc) _ (by omega))
      (fun i hi t ht ↦ by
        show WordAt _ _ 8 ((slotVal m.dmem E c.worker).tot i t).toNat
        simp only [slotVal, hi, ht, and_self, ↓reduceIte]
        exact hblkW _ (mem_blocks_buf pl) _ (by omega)) (fun _ _ ↦ ⟨trivial, trivial⟩) (fun _ _ _ _ ↦ ⟨trivial, trivial⟩) (fun _ _ ↦ trivial) fun _ _ ↦ trivial).mono fun st' h ↦ ?_
    obtain ⟨hpc', hrsp', hcs', hdf', hF', htot'⟩ := h
    refine .inl ⟨hpc', hrsp', σ1, pl, hcs', hdf',
      ?_, fun b hb ↦ by rw [hlive1]; exact hb, .inl ⟨hfm, rfl⟩, fun b hb hnb ↦ (hnb (by rw [← hlive1]; exact hb)).elim,
      fun i hi ↦ ?_⟩
    · refine (hFe.trans (Frame.congr_left hF' hd2.symm)).mono (fun p h ↦ ?_) fun _ h ↦ h.elim id id
      rcases h with h | h | h | h
      · exact .inl h
      · exact .inl (scratch_of_belowPushes (by omega) hS0 h)
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
    · simp only [claimModel, slotAbs_full hfm]
      exact htot' i hi

/-- **Closure1 meets its contract**: its run (`closure1_run`) and `SkipBlock::run`'s contract
(`Stage.stageSpec`). -/
theorem closure1_contract : Closure1Statement k rt S S' tbs off E M vt WitInv WitFp Keep Has :=
  fun hp ↦ closure1_contract_of_run closure1_run (Stage.stageSpec hp) hp

end

end ProverX64V3Clmul.KeccakGkr.Skip

#guard_axioms ProverX64V3Clmul.KeccakGkr.Skip.Stage.stageSpec
#guard_axioms ProverX64V3Clmul.KeccakGkr.Skip.closure1_contract
