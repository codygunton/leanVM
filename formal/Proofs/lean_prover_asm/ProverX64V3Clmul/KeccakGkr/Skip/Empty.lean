module

public import ProverX64V3Clmul.KeccakGkr.Skip.Box

/-!
# An empty slot, filled (x86-64)

On an empty slot Closure1 runs `get_or_insert_with`'s closure (`b7` to `b42`): the three weight
vectors (`init_run`), the box (`box_copy`) and the totals with the slot's words (`box_run`).

- `NewBlocks`: the slot's new blocks at a placement; `NewSlot`: also the slot's words, as the contract's `SlotWf` asks of them.
- `empty_front`: from `b7` to `b42`, the blocks, in the program's own run or a claim's.
- `empty_run`: from `b7` to `b43` or `b135`, the slot filled, in the program's own run.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

@[expose] public section

/-- **A slot's new blocks at `pl`**, in memory `d` with the runtime in state `σ`, after a run from
`m0` (the runtime in `σ0`, its stack of `S` bytes): the three weight vectors (`NewVec`, word `c` of
the weights `W`'s entries); the box `BoxAt`, nonzero, `32`-aligned; the totals `3640` zero bytes,
nonzero; each block data memory not wrapping around, its bytes the runtime's or unmapped in `m0`
and not the runtime's now; the blocks pairwise apart. -/
structure NewBlocks (σ0 σ : RtState) (m0 : MachineData) (S : Nat) (W : BitVec 64) (pl : Place)
    (d : DataMem) : Prop where
  vec : ∀ c < 3, NewVec σ0 σ m0 W c (pl.wb c) d
  box : BoxAt d pl.box (pl.wb 0) (pl.wb 1) (pl.wb 2)
  boxNe : pl.box ≠ 0
  boxAl : pl.box.toNat % 32 = 0
  boxN : NoWrap pl.box 30112
  boxM : Mapped d pl.box 30112
  boxFresh : ∀ i < 30112, (σ0.own (pl.box + BitVec.ofNat 64 i) ∨
    (m0.dmem.get? (pl.box + BitVec.ofNat 64 i)).isNone) ∧ ¬ σ.own (pl.box + BitVec.ofNat 64 i)
  bufZero : ∀ i < 3640, d.get? (pl.buf + BitVec.ofNat 64 i) = some 0
  bufNe : pl.buf ≠ 0
  bufN : NoWrap pl.buf 3640
  bufM : Mapped d pl.buf 3640
  bufFresh : ∀ i < 3640, (σ0.own (pl.buf + BitVec.ofNat 64 i) ∨
    (m0.dmem.get? (pl.buf + BitVec.ofNat 64 i)).isNone) ∧ ¬ σ.own (pl.buf + BitVec.ofNat 64 i)
  apart : pl.blocks.Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2)

/-- **A filled slot**: its new blocks (`NewBlocks`), and its words the box, `65`, the totals and `65`. -/
structure NewSlot (σ0 σ : RtState) (m0 : MachineData) (S : Nat) (W slot : BitVec 64) (pl : Place) (d : DataMem) : Prop
    extends NewBlocks σ0 σ m0 S W pl d where
  slotW : WordsAt d slot 4 (fun t ↦ [pl.box, 65#64, pl.buf, 65#64].getD t 0)

end

public section
variable [Host] {k : Nat}

omit [Host] in
/-- The new blocks, where a run has written bytes that were data memory before them and not the runtime's: the slot's. -/
theorem NewBlocks.store {σ0 σ : RtState} {m0 : MachineData} {S : Nat} {W slot : BitVec 64} {pl : Place} {d d' : DataMem} (h : NewBlocks σ0 σ m0 S W pl d)
    (hk : Kept d d') (hs : SameOutside d d' (InRange slot 32)) (hsl : ∀ p, InRange slot 32 p → ¬ σ0.own p ∧ (m0.dmem.get? p).isSome) :
    NewBlocks σ0 σ m0 S W pl d' := by
  have off : ∀ p, σ0.own p ∨ (m0.dmem.get? p).isNone → d'.get? p = d.get? p := fun p hp ↦ hs p fun h ↦
    hp.elim (hsl p h).1 (not_isNone_of_isSome (hsl p h).2)
  have hv : ∀ c < 3, NewVec σ0 σ m0 W c (pl.wb c) d' := fun c hc ↦
    have v := h.vec c hc
    { v with
      mapped := fun i hi ↦ hk _ (v.mapped i hi)
      words := fun j hj ↦ (v.words j hj).of_agree fun i hi ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact off _ (v.fresh _ (by omega)) }
  exact
    { h with
      vec := hv
      box := ⟨fun i hi ↦ (off _ (h.boxFresh i (by omega)).1).trans (h.box.1 i hi), fun t ht ↦ (h.box.2 t ht).of_agree fun i hi ↦ by
        rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        exact off _ (h.boxFresh _ (by omega)).1⟩
      boxM := fun i hi ↦ hk _ (h.boxM i hi)
      bufZero := fun i hi ↦ (off _ (h.bufFresh i hi).1).trans (h.bufZero i hi)
      bufM := fun i hi ↦ hk _ (h.bufM i hi) }

/-- **An empty slot's blocks** (`b7` to `b42`), from Closure1's entry `m0`: at `b7`, RSP `F`
(`32`-aligned), RCX `run` whose word `0` is the closure `initS` holding the weights `W` and their
count `n`, the claim's end `stop` at `F + 248`; after a run from `m0` with no gifts,
the frame's `33896` bytes from `F - 8` on `m0`'s stack, `j` bytes below `m0`'s RSP, the weights'
bytes data memory off it and not the runtime's at `m0`. A failed allocation, or `1600 ≤ n` and, at `b42`, the slot's new
blocks at a placement `pl` (`NewBlocks`), live, the box at R15 and the totals at RAX; the claim's end kept; the run's effect a `Frame` that writes
`m0`'s stack and the new blocks, and gives the runtime nothing. -/
theorem empty_front {m0 : MachineData} (hp : Placed code k) {E : RunCfg} {rt : Runtime} {S S' j : Nat} {In : BitVec 64 → Prop} (hE : AllocRun E rt S' m0 S In) {σ0 σ : RtState} {V : BitVec 64 → Prop}
    (h0 : RtPre rt S σ0 m0) {F run initS W : BitVec 64} {n stop : Nat} {st : MachineState}
    (hf : Frame rt σ0 σ V (fun _ ↦ False) m0 st.data)
    (hV : ∀ p, V p → scratchRet m0 S p ∨ σ0.own p ∨ (m0.dmem.get? p).isNone)
    (hpc : st.pc = Host.addrOf (k + b7Offset)) (hrsp : rspOf st.data = F)
    (hj : (F - 8#64).toNat + j = (rspOf m0).toNat) (hS : S' + j ≤ S)
    (hfr : ∀ p, InRange (F - 8#64) 33896 p → scratchRet m0 S p)
    (hfrN : (F - 8#64).toNat + 33896 ≤ 2 ^ 64) (hal : F.toNat % 32 = 0)
    (hrcx : reg st.data .rcx = run)
    (hrunM : Mapped st.data.dmem run 24) (hrunN : NoWrap run 24)
    (hiM : Mapped st.data.dmem initS 16) (hiN : NoWrap initS 16)
    (hrun : WordAt st.data.dmem run 8 initS.toNat) (hWa : WordAt st.data.dmem initS 8 W.toNat)
    (hn : WordAt st.data.dmem (initS + 8#64) 8 n) (hn16 : 1600 ≤ n)
    (hapR : Apart (F - 8#64) 33896 run 24) (hapI : Apart (F - 8#64) 33896 initS 16)
    (hWN : NoWrap W (24 * n))
    (hW : ∀ p, InRange W (24 * n) p →
      ¬ σ0.own p ∧ (m0.dmem.get? p).isSome ∧ ¬ scratchRet m0 S p)
    (hstop : WordAt st.data.dmem (F + 248#64) 8 stop)
    (hdf : st.data.df = false)
    (hrI : ∀ p, InRange run 24 p → In p) (hiI : ∀ p, InRange initS 16 p → In p) (hWI : ∀ p, InRange W (24 * n) p → In p) :
    Eventually E.tr (fun st' ↦ SkipFail E k st' ∨ ∃ (σ' : RtState) (pl : Place), st'.pc = Host.addrOf (k + b42Offset) ∧
      rspOf st'.data = F ∧ reg st'.data .rax = pl.buf ∧ reg st'.data .r15 = pl.box ∧
      (∀ r, calleeSaved r = true → r ≠ .rbx → r ≠ .r15 → reg st'.data r = reg st.data r) ∧
      st'.data.df = false ∧
      Frame rt σ0 σ' (fun p ↦ V p ∨ scratchRet m0 S p ∨ ∃ b ∈ pl.blocks, InRange b.1 b.2 p) (fun _ ↦ False) m0 st'.data ∧
      σ'.live = (pl.buf, 3640) :: (pl.box, 30112) :: (pl.wb 2, 12800) :: (pl.wb 1, 12800) ::
        (pl.wb 0, 12800) :: σ.live ∧
      NewBlocks σ0 σ' m0 S W pl st'.data.dmem ∧ WordAt st'.data.dmem (F + 248#64) 8 stop) st := by
  have hFr : ∀ {p : BitVec 64}, InRange (F - 8#64) 33896 p ↔
      (F - 8#64).toNat ≤ p.toNat ∧ p.toNat < (F - 8#64).toNat + 33896 :=
    ProverX64V3Clmul.Runtime.inRange_iff hfrN
  -- `b7` to `b34`: the weight vectors.
  refine (init_run hp hE h0 hf hV hpc hrsp hj hS hfr hfrN hrcx hrunM hrunN hiM hiN hrun hWa hn hn16
    hapR hapI hWN hW hdf (by omega) hrI hiI hWI).bindR fun s1 h1 ↦ ?_
  rcases h1 with h1 | ⟨σ1, wb, hpc1, hrsp1, hrax1, hrbx1, hcs1, hdf1, hF1, hl1, hv1, hap1,
    hh0, hh1, hk1⟩
  · exact .done _ (.inl h1)
  -- `b35` to `b39`: the box.
  refine (box_copy hp hE h0 hF1 hpc1 hrsp1 hj hS hfr hfrN hal hrax1 hh0 hh1
    hdf1).bindR fun s2 h2 ↦ ?_
  rcases h2 with h2 | ⟨σ2, q, hpc2, hrsp2, hr152, hcs2, hdf2, hF2, hl2, hq0, hq32, hqN, hqM, hqf,
    hbox, hfk2⟩
  · exact .done _ (.inl h2)
  have hF12 := hF1.trans hF2
  have hF248 : ∀ i < 8, F + 248#64 + BitVec.ofNat 64 i = F - 8#64 + BitVec.ofNat 64 (256 + i) :=
    fun i hi ↦ by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; congr 1; bv_omega
  have hn248 : ∀ i < 8, (F - 8#64 + BitVec.ofNat 64 (256 + i)).toNat = (F - 8#64).toNat + 256 + i :=
    fun i hi ↦ by rw [toNat_add_ofNat _ _ (by omega)]; omega
  have hstop2 : WordAt s2.data.dmem (F + 248#64) 8 stop := hstop.of_agree fun i hi ↦ by
    rw [hF248 i hi]
    have hin := hn248 i hi
    rw [hfk2 _ (hFr.2 (by omega)) (by omega) (by omega) (by omega), hk1 _ (hFr.2 (by omega))
      (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]; omega)
      (by rw [inRange_win (by omega) (by decide)]; omega)]
  -- `b40`, `b41`: the totals.
  refine (totals_run hp hE h0 (hF12.mono (fun _ h ↦ h) fun _ h ↦ h.elim id id) hpc2
    hrsp2 hj hS hfr hfrN hal hdf2).monoR fun s3 h3 ↦ ?_
  rcases h3 with h3 | ⟨σ3, tot, hpc3, hrsp3, hrax3, hcs3, hdf3, hF3, hl3, ht0, htN, htM, htf, htz, hfk3⟩
  · exact .inl h3
  -- The bytes of `m0`'s stack are mapped and not the runtime's at `b35`.
  have hstk1 : ∀ p, scratchRet m0 S p → ¬ σ1.own p ∧ (s1.data.dmem.get? p).isSome := fun p h ↦
    ⟨fun ho ↦ by
      rcases hF1.2.2.2.2.1 p ho with h' | h' | h'
      · exact h0.2.2.2.1 p h h'
      · exact not_isNone_of_isSome (RtPre.scratchRet_mapped h0 h) h'
      · exact h',
    hF1.stk' h0 h⟩
  -- The box's bytes: not on `m0`'s stack, not the totals'.
  have hqf1 : ∀ i < 30112, σ1.own (q + BitVec.ofNat 64 i) ∨
      (s1.data.dmem.get? (q + BitVec.ofNat 64 i)).isNone := fun i hi ↦ (hqf i hi).1
  have hqS : ∀ i < 30112, ¬ scratchRet m0 S (q + BitVec.ofNat 64 i) := fun i hi h ↦ by
    rcases hqf1 i hi with h' | h'
    · exact (hstk1 _ h).1 h'
    · exact not_isNone_of_isSome (hstk1 _ h).2 h'
  have htf2 : ∀ i < 3640, σ2.own (tot + BitVec.ofNat 64 i) ∨
      (s2.data.dmem.get? (tot + BitVec.ofNat 64 i)).isNone := fun i hi ↦ (htf i hi).1
  have hqtot : ∀ i < 30112, ¬ InRange tot 3640 (q + BitVec.ofNat 64 i) := fun i hi h ↦ by
    obtain ⟨i', hi', he⟩ := eq_add_of_inRange h
    rcases htf2 i' hi' with h' | h'
    · exact (hqf i hi).2 (he ▸ h')
    · exact not_isNone_of_isSome (hqM i hi) (he ▸ h')
  have hkq : ∀ i < 30112, s3.data.dmem.get? (q + BitVec.ofNat 64 i) =
      s2.data.dmem.get? (q + BitVec.ofNat 64 i) := fun i hi ↦
    hF3.get_eq (hqf i hi).2 (fun h ↦ by
      rcases h with h | h
      · exact hqS i hi h
      · exact hqtot i hi h) id (hqM i hi)
  -- The weight vectors, kept.
  have hv3 : ∀ c < 3, NewVec σ0 σ3 m0 W c (wb c) s3.data.dmem := fun c hc ↦ by
    have hv := hv1 c hc
    have hv2 := hv.of_frame hF2 (fun i hi h ↦ h.elim (hv.not_scratchRet h0 i hi)
      (hv.not_inRange hqf1 i hi)) fun _ _ h ↦ h
    exact hv2.of_frame hF3 (fun i hi h ↦ by
      rcases h with h | h
      · exact hv2.not_scratchRet h0 i hi h
      · exact hv2.not_inRange htf2 i hi h) fun _ _ h ↦ h
  -- The blocks pairwise apart.
  have hqwb : ∀ c < 3, Apart q 30112 (wb c) 12800 := fun c hc ↦
    apart_of_not_inRange hqN (by decide) (by decide) ((hv1 c hc).not_inRange hqf1)
  have htwb : ∀ c < 3, Apart (wb c) 12800 tot 3640 := fun c hc ↦ by
    have hv2 := (hv1 c hc).of_frame hF2 (fun i hi h ↦ h.elim ((hv1 c hc).not_scratchRet h0 i hi)
      ((hv1 c hc).not_inRange hqf1 i hi)) fun _ _ h ↦ h
    have h := apart_of_not_inRange htN (by decide) (by decide) (hv2.not_inRange htf2)
    unfold Apart at h ⊢
    exact h.symm
  have hqt : Apart q 30112 tot 3640 :=
    apart_of_not_inRange hqN (by decide) (by decide) fun i hi h ↦ by
      obtain ⟨i', hi', he⟩ := eq_add_of_inRange h
      rcases htf2 i hi with h' | h'
      · exact (hqf i' hi').2 (he ▸ h')
      · exact not_isNone_of_isSome (hqM i' hi') (he ▸ h')
  refine .inr ⟨σ3, ⟨q, wb, tot⟩, hpc3, hrsp3, hrax3, (hcs3 .r15 rfl).trans hr152,
    fun r hr hrb hr15 ↦ (hcs3 r hr).trans ((hcs2 r hr hr15).trans (hcs1 r hr hrb)), hdf3, ?_, ?_,
    ⟨hv3, ⟨fun i hi ↦ by rw [hkq i (by omega)]; exact hbox.1 i hi, fun t ht ↦ ?_⟩, hq0, hq32, hqN,
      fun i hi ↦ hF3.kept_at (hqM i hi) (hqf i hi).2 id, fun i hi ↦ ⟨?_, ?_⟩, htz, ht0, htN, htM, fun i hi ↦ ⟨?_, (htf i hi).2⟩,
      ?_⟩, ?_⟩
  · refine (hF12.trans hF3).mono (fun p h ↦ ?_) fun p h ↦ ?_
    · rcases h with ((h | h | ⟨c, hc, h⟩) | h | h) | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · refine .inr (.inr ⟨(wb c, 12800), ?_, h⟩)
        simp only [Place.blocks, List.mem_cons, List.not_mem_nil, or_false]
        rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl <;> simp
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨(q, 30112), by simp [Place.blocks], h⟩)
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨(tot, 3640), by simp [Place.blocks], h⟩)
    · rcases h with (h | h) | h <;> exact h.elim
  · rw [hl3, hl2, hl1]
  · refine (hbox.2 t ht).of_agree fun i hi ↦ ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hkq _ (by omega)
  · rcases hqf1 i hi with h | h
    · rcases hF1.2.2.2.2.1 _ h with h' | h' | h'
      · exact .inl h'
      · exact .inr h'
      · exact h'.elim
    · exact hF1.fresh_at h
  · intro ho
    rcases hF3.2.2.2.2.1 _ ho with h' | h' | h'
    · exact (hqf i hi).2 h'
    · exact not_isNone_of_isSome (hqM i hi) h'
    · exact h'
  · rcases htf2 i hi with h | h
    · rcases hF12.2.2.2.2.1 _ h with h' | h' | h' | h'
      · exact .inl h'
      · exact .inr h'
      · exact h'.elim
      · exact h'.elim
    · exact hF12.fresh_at h
  · simp only [Place.blocks, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
    refine ⟨⟨hqwb 0 (by decide), hqwb 1 (by decide), hqwb 2 (by decide), hqt⟩,
      ⟨hap1 0 (by decide) 1 (by decide) (by decide), hap1 0 (by decide) 2 (by decide) (by decide),
        htwb 0 (by decide)⟩, ⟨hap1 1 (by decide) 2 (by decide) (by decide), htwb 1 (by decide)⟩,
      htwb 2 (by decide), fun _ h ↦ h.elim⟩
  · refine hstop2.of_agree fun i hi ↦ ?_
    rw [hF248 i hi]
    have hin := hn248 i hi
    exact hfk3 _ (hFr.2 (by omega)) (by omega)
      (by rw [inRange_win (by omega) (by decide)]; omega)


/-- **An empty slot, filled** (`b7` to `b42`), from Closure1's entry `m0`: at `b7`, RSP `F`
(`32`-aligned), RCX `run` whose word `0` is the closure `initS` holding the weights `W` and their
count `n`, R12 the worker's slot (`32` bytes of data memory off `m0`'s stack and the GOT slots, not
the runtime's at `m0`), the claim's end `stop` at `F + 248`; after a run from `m0` with no gifts,
the frame's `33896` bytes from `F - 8` on `m0`'s stack, `j` bytes below `m0`'s RSP, the weights'
bytes data memory off it and not the runtime's at `m0`. A stop, or `1600 ≤ n` and the slot's new
blocks at a placement `pl` (`NewSlot`), live; RDI the claim's start (R14), to `b43` when it is
below `stop` and to `b135` when not; the claim's end kept; the run's effect a `Frame` that writes
`m0`'s stack, the new blocks and the slot, and gives the runtime nothing. -/
theorem empty_run (hp : Placed code k) {rt : Runtime} {S S' j : Nat} (hmal : MallocSpec rt S')
    (hms : MemsetSpec rt S') (hmc : MemcpySpec rt S') (hpm : PosixMemalignSpec rt S')
    (hca : CallocSpec rt S') {σ0 σ : RtState} {m0 : MachineData} {V : BitVec 64 → Prop}
    (h0 : RtPre rt S σ0 m0) {F run initS W slot : BitVec 64} {n stop : Nat} {st : MachineState}
    (hf : Frame rt σ0 σ V (fun _ ↦ False) m0 st.data)
    (hV : ∀ p, V p → scratchRet m0 S p ∨ σ0.own p ∨ (m0.dmem.get? p).isNone)
    (hpc : st.pc = Host.addrOf (k + b7Offset)) (hrsp : rspOf st.data = F)
    (hj : (F - 8#64).toNat + j = (rspOf m0).toNat) (hS : S' + j ≤ S)
    (hfr : ∀ p, InRange (F - 8#64) 33896 p → scratchRet m0 S p)
    (hfrN : (F - 8#64).toNat + 33896 ≤ 2 ^ 64) (hal : F.toNat % 32 = 0)
    (hrcx : reg st.data .rcx = run)
    (hrunM : Mapped st.data.dmem run 24) (hrunN : NoWrap run 24)
    (hiM : Mapped st.data.dmem initS 16) (hiN : NoWrap initS 16)
    (hrun : WordAt st.data.dmem run 8 initS.toNat) (hWa : WordAt st.data.dmem initS 8 W.toNat)
    (hn : WordAt st.data.dmem (initS + 8#64) 8 n) (hn16 : 1600 ≤ n)
    (hapR : Apart (F - 8#64) 33896 run 24) (hapI : Apart (F - 8#64) 33896 initS 16)
    (hWN : NoWrap W (24 * n))
    (hW : ∀ p, InRange W (24 * n) p →
      ¬ σ0.own p ∧ (m0.dmem.get? p).isSome ∧ ¬ scratchRet m0 S p)
    (hr12 : reg st.data .r12 = slot) (hslN : NoWrap slot 32)
    (hsl : ∀ p, InRange slot 32 p → ¬ σ0.own p ∧ (m0.dmem.get? p).isSome ∧ ¬ scratchRet m0 S p)
    (hslG : GotApart slot 32) (hstop : WordAt st.data.dmem (F + 248#64) 8 stop)
    (hdf : st.data.df = false) :
    Eventually (step1 Host.exe) (fun st' ↦ SkipStop k st' ∨ ∃ (σ' : RtState) (pl : Place),
      st'.pc = (if (reg st.data .r14).toNat < stop then Host.addrOf (k + b43Offset)
        else Host.addrOf (k + b135Offset)) ∧
      rspOf st'.data = F ∧ reg st'.data .rdi = reg st.data .r14 ∧
      (∀ r, calleeSaved r = true → r ≠ .rbx → r ≠ .r15 → reg st'.data r = reg st.data r) ∧
      st'.data.df = false ∧
      Frame rt σ0 σ' (fun p ↦ V p ∨ scratchRet m0 S p ∨ (∃ b ∈ pl.blocks, InRange b.1 b.2 p) ∨
          InRange slot 32 p) (fun _ ↦ False) m0 st'.data ∧
      σ'.live = (pl.buf, 3640) :: (pl.box, 30112) :: (pl.wb 2, 12800) :: (pl.wb 1, 12800) ::
        (pl.wb 0, 12800) :: σ.live ∧
      NewSlot σ0 σ' m0 S W slot pl st'.data.dmem ∧ WordAt st'.data.dmem (F + 248#64) 8 stop) st := by
  refine (empty_front hp (allocRun_seq hmal hca hpm hms hmc (In := fun _ ↦ True)) h0 hf hV hpc hrsp hj hS hfr hfrN hal hrcx hrunM hrunN hiM hiN hrun hWa hn hn16
    hapR hapI hWN hW hstop hdf (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) fun _ _ ↦ trivial).bind fun s3 h3 ↦ ?_
  rcases h3 with h3 | ⟨σ3, pl, hpc3, hrsp3, hrax3, hr153, hcs3, hdf3, hF3, hl3, hN, hstop3⟩
  · exact h3.stop.mono fun _ h ↦ .inl h
  have hsl3 : ∀ p, InRange slot 32 p → ¬ σ3.own p ∧ (s3.data.dmem.get? p).isSome := fun p h ↦
    ⟨fun ho ↦ by
      rcases hF3.2.2.2.2.1 p ho with h' | h' | h'
      · exact (hsl p h).1 h'
      · exact not_isNone_of_isSome (hsl p h).2.1 h'
      · exact h', hF3.kept_at (hsl p h).2.1 (hsl p h).1 id⟩
  refine (slot_store (C := .all) hp hpc3 hrsp3 (fun i hi ↦ hF3.stk' h0 (hfr _ (inRange_add (by decide) hi))) hfrN
    ((hcs3 .r12 rfl (by decide) (by decide)).trans hr12) (fun i hi ↦ (hsl3 _ (inRange_add (by decide) hi)).2) hslN
    (fun p h h' ↦ (hsl p h).2.2 (hfr p h')) hstop3 (fun _ _ ↦ trivial) fun _ _ ↦ ⟨trivial, trivial⟩).mono
    fun s4 ⟨hpc4, hrsp4, hrdi4, hcs4, hdf4, hk4, hs4, hw4⟩ ↦ ?_
  rw [hcs3 .r14 rfl (by decide) (by decide)] at hpc4 hrdi4
  rw [hr153, hrax3] at hw4
  have hF4 : Frame rt σ3 σ3 (InRange slot 32) (fun _ ↦ False) s3.data s4.data :=
    Frame.of_heap_writes hF3.2.1 hF3.2.2.1 hF3.2.2.2.2.2.1 hk4 hs4 (fun p h ↦ (hsl3 p h).1) (fun p h ↦ (hsl3 p h).2) fun l hl i hi h ↦ hslG l hl i hi h
  refine .inr ⟨σ3, pl, hpc4, hrsp4, hrdi4, fun r hr h1 h2 ↦ (hcs4 r hr).trans (hcs3 r hr h1 h2), hdf4.trans hdf3, (hF3.trans hF4).mono (fun p h ↦ ?_) fun _ h ↦ h.elim id id,
    hl3, ⟨hN.store hk4 hs4 fun p h ↦ ⟨(hsl p h).1, (hsl p h).2.1⟩, hw4⟩, hstop3.of_agree fun i hi ↦ hs4 _ fun h ↦ (hsl _ h).2.2 (hfr _ ?_)⟩
  · rcases h with (h | h | h) | h
    exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr h))]
  · rw [show F + 248#64 + BitVec.ofNat 64 i = F - 8#64 + BitVec.ofNat 64 (256 + i) by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; congr 1; bv_omega]
    exact inRange_add (by decide) (by omega)

end

end ProverX64V3Clmul.KeccakGkr.Skip
