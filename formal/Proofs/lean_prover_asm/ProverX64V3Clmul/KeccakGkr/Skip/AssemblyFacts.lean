module

public import ProverX64V3Clmul.KeccakGkr.Skip.Loop
public import ProverX64V3Clmul.KeccakGkr.Skip.Empty
public import ProverX64V3Clmul.KeccakGkr.Skip.EffectWrite

/-!
# Closure1's assembly: what the pieces need, from the contract (x86-64)

The pieces of Closure1's run (`entry_run`, `slot_run`, `empty_run`, `claim_start`, `claim_loop`,
`epilogue_run`) state what they read and keep in their own terms. These are the facts that turn the
contract's invariant (`SkipInv`) and the slot's state into them.

- `belowPushes`: the entry's state below its six pushes, the caller the pieces after the entry see.
- `taskAddrs`: the tasks' addresses for a worker's slot at a placement.
- `taskEnv_of`: the tasks' memory (`TaskEnv`) in a memory that agrees with the invariant's on the
  bytes the job reads, from the slot's words, headers and weights there.
- `taskWrap_of`: the tasks' regions do not wrap around.
- `round_le`, `taskRow_fit`: the rounds and the rows fit the machine's words.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Model.KeccakGkr

@[expose] public section

/-- **The entry's state below its pushes**: `m`'s registers but RSP `56` lower (the six pushes and
the return address above it), with memory `d`. The pieces after the entry run on its stack below
the pushes, as on the stack of a caller there. -/
def belowPushes (m : MachineData) (d : DataMem) : MachineData :=
  { m with regs := { m.regs with rsp := UInt64.ofBitVec (rspOf m - 56#64) }, dmem := d }

/-- The tasks' addresses for the worker `w`'s slot at the placement `pl`. -/
def taskAddrs (E : SkipEnv) (w : Nat) (pl : Place) : TaskAddrs :=
  ⟨E.fold, E.writtenP, E.nbP, E.layer, E.groupsV, E.rounds, E.wit, slotAddr E w, pl.box, pl.buf,
    pl.wb, E.groups⟩

end

public section

variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem rspOf_belowPushes (m : MachineData) (d : DataMem) :
    rspOf (belowPushes m d) = rspOf m - 56#64 := rfl

omit [Kraken.Labels] in
/-- Below the pushes, the scratch stack and the return address are the entry's stack below the
pushes. -/
theorem scratchRet_belowPushes {m : MachineData} {d : DataMem} {S : Nat} (hS : 56 ≤ S)
    (hst : S ≤ (rspOf m).toNat) {p : BitVec 64} :
    scratchRet (belowPushes m d) (S - 56) p ↔ (rspOf m).toNat - S ≤ p.toNat ∧
      p.toNat < (rspOf m).toNat - 48 := by
  have h56 : (rspOf m - 56#64).toNat = (rspOf m).toNat - 56 := by bv_omega
  rw [scratchRet_iff (by rw [rspOf_belowPushes, h56]; omega) (by rw [rspOf_belowPushes, h56]; omega),
    rspOf_belowPushes, h56]
  omega

omit [Kraken.Labels] in
theorem scratch_of_belowPushes {m : MachineData} {d : DataMem} {S : Nat} (hS : 56 ≤ S)
    (hst : S ≤ (rspOf m).toNat) {p : BitVec 64} (h : scratchRet (belowPushes m d) (S - 56) p) :
    scratch m S p := by
  rw [scratchRet_belowPushes hS hst] at h
  rw [scratch_iff hst]
  omega

/-- **The runtime's precondition below the pushes**, after a run from the entry that gives the
runtime nothing. -/
theorem RtPre.belowPushes {rt : Runtime} {S : Nat} {σ σ' : RtState} {m m' : MachineData}
    {W : BitVec 64 → Prop} (h : RtPre rt S σ m) (hf : Frame rt σ σ' W (fun _ ↦ False) m m')
    (hS : 56 ≤ S) : RtPre rt (S - 56) σ' (belowPushes m m'.dmem) :=
  RtPre.of_frame_below (j := 56) h (hf.congr rfl) (by
    rw [rspOf_belowPushes]
    have := h.1.1
    bv_omega) (by omega) fun _ h ↦ h.elim

/-! ## The bytes the job reads -/

variable {E : SkipEnv} {M : SkipModel} {WitFp Keep : BitVec 64 → Prop} {p : BitVec 64}

theorem SkipRd.env (h : InRange E.env 16 p) : SkipRd E M WitFp Keep p := .inl h
theorem SkipRd.view (h : InRange E.view 24 p) : SkipRd E M WitFp Keep p := .inr <| .inl h
theorem SkipRd.run (h : InRange E.run 24 p) : SkipRd E M WitFp Keep p := .inr <| .inr <| .inl h
theorem SkipRd.initS (h : InRange E.initS 16 p) : SkipRd E M WitFp Keep p :=
  .inr <| .inr <| .inr <| .inl h
theorem SkipRd.tls (h : InRange E.tlsIndex 16 p) : SkipRd E M WitFp Keep p :=
  .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl h
theorem SkipRd.cell (h : InRange E.cell 8 p) : SkipRd E M WitFp Keep p :=
  .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl h
theorem SkipRd.fold (h : InRange E.fold 32 p) : SkipRd E M WitFp Keep p :=
  .inr <| .inr <| .inr <| .inr <| .inl h
theorem SkipRd.writtenP (h : InRange E.writtenP 8 p) : SkipRd E M WitFp Keep p :=
  .inr <| .inr <| .inr <| .inr <| .inr <| .inl h
theorem SkipRd.nbP (h : InRange E.nbP 8 p) : SkipRd E M WitFp Keep p :=
  .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl h
theorem SkipRd.layer (h : InRange E.layer 32 p) : SkipRd E M WitFp Keep p :=
  .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl h
theorem SkipRd.groupsV (h : InRange E.groupsV 24 p) : SkipRd E M WitFp Keep p :=
  .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl h
theorem SkipRd.weights (h : InRange E.weights (24 * M.ws.size) p) : SkipRd E M WitFp Keep p :=
  .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl h
theorem SkipRd.rounds (h : InRange E.rounds (8 * (M.W.rounds M.step).length) p) :
    SkipRd E M WitFp Keep p :=
  .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <|
    .inl h
theorem SkipRd.groups (h : InRange E.groups (24 * M.nGroups) p) : SkipRd E M WitFp Keep p :=
  .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <|
    .inr <| .inl h
theorem SkipRd.consts (h : SkipConstFp p) : SkipRd E M WitFp Keep p :=
  .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <|
    .inr <| .inr <| .inl h
theorem SkipRd.wit (h : WitFp p) : SkipRd E M WitFp Keep p :=
  .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <|
    .inr <| .inr <| .inr <| .inl h

omit [Kraken.Labels] in
/-- A word of a region `R` reads in a memory that agrees on `R`. -/
theorem WordAt.of_region {d d' : DataMem} {R : BitVec 64 → Prop}
    (hag : ∀ p, R p → d'.get? p = d.get? p) {a : BitVec 64} {n o v : Nat} (hn : n ≤ 2 ^ 64)
    (ho : o + 8 ≤ n) (hR : ∀ p, InRange a n p → R p) (h : WordAt d (a + BitVec.ofNat 64 o) 8 v) :
    WordAt d' (a + BitVec.ofNat 64 o) 8 v :=
  h.of_agree fun i hi ↦ hag _ (hR _ (inRange_off (by omega) hn))

omit [Kraken.Labels] in
theorem Mapped.of_region {d d' : DataMem} {R : BitVec 64 → Prop}
    (hag : ∀ p, R p → d'.get? p = d.get? p) {a : BitVec 64} {n : Nat} (hn : n ≤ 2 ^ 64)
    (hR : ∀ p, InRange a n p → R p) (h : Mapped d a n) : Mapped d' a n := fun i hi ↦ by
  rw [hag _ (hR _ (inRange_ofNat hi hn))]
  exact h i hi

omit [Kraken.Labels] in
/-- Word `0` of `n` words. -/
theorem WordsAt.zero {d : DataMem} {a : BitVec 64} {n : Nat} {f : ℕ → BitVec 64} (h : WordsAt d a n f)
    (hn : 0 < n) : WordAt d (a + BitVec.ofNat 64 0) 8 (f 0).toNat := h 0 hn

omit [Kraken.Labels] in
/-- A mapped word is the word it holds. -/
theorem wordAt_wordAt {d : DataMem} {a : BitVec 64} (h : Mapped d a 8) :
    WordAt d a 8 (wordAt d a).toNat :=
  ⟨h, by
    rw [wordAt, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (lt_of_lt_of_eq (ProverX64V3Clmul.Pool.GPowers.wordOf_lt d a 8)
      (by norm_num))).symm⟩

omit [Kraken.Labels] in
/-- Eight zero bytes are the word `0`. -/
theorem wordAt_zero {d : DataMem} {a : BitVec 64} (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some 0) :
    WordAt d a 8 0 := by
  refine ⟨fun i hi ↦ by rw [h i hi]; rfl, ?_⟩
  unfold wordOf
  refine List.sum_eq_zero fun x hx ↦ ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  rw [h i (List.mem_range.mp hi)]
  simp

/-! ## The tasks' memory -/

omit [Kraken.Labels] in
/-- A round of a step: at most `24`. -/
theorem round_le (Wt : Layer.LayerWitness) (step s : Nat) : (Wt.rounds step).getD s 0 ≤ 24 := by
  unfold Layer.LayerWitness.rounds
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hs : s < Wt.shape.segments
  · rw [List.getElem?_range hs, Option.map_some, Option.getD_some]
    unfold Layer.Shape.round
    have h1 : Wt.shape.depth * (s + 1) ≤ Wt.shape.depth * Wt.shape.segments :=
      Nat.mul_le_mul_left _ hs
    have h2 : Wt.shape.depth * Wt.shape.segments ≤ 24 := by
      unfold Layer.Shape.segments
      exact Nat.mul_div_le 24 Wt.shape.depth
    omega
  · rw [List.getElem?_eq_none (by simp only [List.length_range]; omega), Option.map_none,
      Option.getD_none]
    omega

/-- **The constants as `SkipBlock::run` reads them** (`SkipConsts`), from the contract's
`SkipConstsAt` and the jump tables mapped. -/
theorem skipConsts_of {d : DataMem} (h : SkipConstsAt d)
    (hm : ∀ t < 2, Mapped d (addrOf (skipJt t)) 16) : SkipConsts d := by
  obtain ⟨hl, hj, hjN⟩ := h
  have ejt : ∀ t, addrOf (skipJt t) = jtAddr t := fun t ↦ by
    unfold addrOf skipJt jtAddr jtLabel jt0 jt1
    split <;> rfl
  have etg : ∀ t, skipJtTargets t = jtTargets t := fun t ↦ by rcases t with _ | t <;> rfl
  refine ⟨hl, fun t ht j hj' ↦ ?_, fun t ht ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨v, hv, hv'⟩ := hj t ht j hj'
    rw [ejt, etg] at hv'
    rw [ejt] at hv
    exact ⟨v, hv, hv'⟩
  · rw [← ejt]; exact hm t ht
  · rw [← ejt]; exact hjN t ht

/-- `SkipConsts` in a memory that agrees on the constants' bytes. -/
theorem SkipConsts.congr {d d' : DataMem} (h : SkipConsts d)
    (he : ∀ q, SkipConstFp q → d'.get? q = d.get? q) : SkipConsts d' := by
  obtain ⟨hl, hj, hjm⟩ := h
  have ejt : ∀ t, addrOf (skipJt t) = jtAddr t := fun t ↦ by
    unfold addrOf skipJt jtAddr jtLabel jt0 jt1
    split <;> rfl
  have hJ : ∀ t < 2, ∀ i < 16, SkipConstFp (jtAddr t + BitVec.ofNat 64 i) := fun t ht i hi ↦
    .inr ⟨t, ht, by rw [ejt]; exact inRange_ofNat hi (by decide)⟩
  refine ⟨fun n hn ↦ ⟨fun i hi ↦ ?_, (hl n hn).2⟩, fun t ht j hj' ↦ ?_, fun t ht ↦ ⟨?_, (hjm t ht).2⟩⟩
  · have hN := (hl n hn).2.1
    unfold NoWrap at hN
    rw [he _ (.inl ⟨n, hn, inRange_ofNat hi (by omega)⟩)]
    exact (hl n hn).1 i hi
  · obtain ⟨v, hv, hv'⟩ := hj t ht j hj'
    refine ⟨v, hv.of_agree fun i hi ↦ ?_, hv'⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact he _ (hJ t ht _ (by omega))
  · intro i hi
    rw [he _ (hJ t ht i hi)]
    exact (hjm t ht).1 i hi

/-- **The tasks' memory** in `d`, the worker `w`'s slot at `pl`, the weights `ws`: from the
invariant in `d0`, `d` agreeing with `d0` on the bytes the job reads; the slot's words, the box's
headers and the weights in `d`. -/
theorem taskEnv_of {WitInv : DataMem → Prop} {d0 d : DataMem}
    (hI : SkipInv E M WitInv WitFp Keep d0) (hwf : WitFrame WitInv WitFp)
    (hag : ∀ p, SkipRd E M WitFp Keep p → d.get? p = d0.get? p) {w : Nat} {pl : Place}
    {ws : ℕ → Array (BitVec 64)}
    (hs0 : WordAt d (slotAddr E w) 8 pl.box.toNat)
    (hs16 : WordAt d (slotAddr E w + 16#64) 8 pl.buf.toNat)
    (hs24 : WordAt d (slotAddr E w + 24#64) 8 65) (hslM : Mapped d (slotAddr E w) 32)
    (hhdr : ∀ c < 3, WordAt d (hdrAddr pl.box c 1) 8 (pl.wb c).toNat ∧
      WordAt d (hdrAddr pl.box c 2) 8 1600)
    (hw : ∀ c < 3, ∀ j < 1600,
      WordAt d (pl.wb c + BitVec.ofNat 64 (8 * j)) 8 ((ws c).getD j 0).toNat)
    (hwM : ∀ c < 3, Mapped d (pl.wb c) 12800) :
    TaskEnv (taskAddrs E w pl) M.W.written M.W.shape.nBlocks (M.W.rounds M.step).length M.nGroups
      (fun s ↦ (M.W.rounds M.step).getD s 0) ws M.gs WitInv WitFp d := by
  obtain ⟨hNenv, hNview, hNrun, hNinitS, hNfold, hNwp, hNnbp, hNlay, hNgv, hNtls, hNw, hNrnds,
    hNgp, hNslots, hNcell⟩ := hI.noWrap
  -- A word of the job's bytes, at offset `o` of a region of `n` bytes.
  have hW : ∀ {a : BitVec 64} {n o v : Nat}, n ≤ 2 ^ 64 → o + 8 ≤ n →
      (∀ p, InRange a n p → SkipRd E M WitFp Keep p) →
      WordAt d0 (a + BitVec.ofNat 64 o) 8 v → WordAt d (a + BitVec.ofNat 64 o) 8 v :=
    fun hn ho hR h ↦ WordAt.of_region hag hn ho hR h
  have hW0 : ∀ {a : BitVec 64} {n v : Nat}, n ≤ 2 ^ 64 → 8 ≤ n →
      (∀ p, InRange a n p → SkipRd E M WitFp Keep p) → WordAt d0 a 8 v → WordAt d a 8 v :=
    fun hn ho hR h ↦ by
      have := hW (o := 0) hn (by omega) hR (by rwa [BitVec.add_zero])
      rwa [BitVec.add_zero] at this
  have hM : ∀ {a : BitVec 64} {n : Nat}, n ≤ 2 ^ 64 →
      (∀ p, InRange a n p → SkipRd E M WitFp Keep p) → Mapped d a n :=
    fun hn hR i hi ↦ by
      rw [hag _ (hR _ (inRange_ofNat hi hn))]
      exact hI.mapped _ (hR _ (inRange_ofNat hi hn))
  have hfold : ∀ p, InRange E.fold 32 p → SkipRd E M WitFp Keep p := fun _ h ↦ .fold h
  have hlay : ∀ p, InRange E.layer 32 p → SkipRd E M WitFp Keep p := fun _ h ↦ .layer h
  have hgv : ∀ p, InRange E.groupsV 24 p → SkipRd E M WitFp Keep p := fun _ h ↦ .groupsV h
  have hgpN := hNgp
  unfold NoWrap at hgpN
  have hrnN := hNrnds
  unfold NoWrap at hrnN
  have hfold0 : WordAt d0 E.fold 8 E.writtenP.toNat := by
    have := hI.fold 0 (by decide); rwa [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at this
  refine { fc0 := hW0 (by decide) (by decide) hfold hfold0
           fc8 := hW (o := 8) (by decide) (by decide) hfold (hI.fold 1 (by decide))
           fc16 := hW (o := 16) (by decide) (by decide) hfold (hI.fold 2 (by decide))
           fc24 := hW (o := 24) (by decide) (by decide) hfold (hI.fold 3 (by decide))
           fcM := hM (by decide) hfold
           wr := hW0 (n := 8) (by decide) (by decide) (fun _ h ↦ .writtenP h) hI.written
           nb := hW0 (n := 8) (by decide) (by decide) (fun _ h ↦ .nbP h) hI.nb
           l8 := ?_, l16 := ?_, l24 := ?_
           lM := hM (by decide) hlay
           rd := fun s hs ↦ ?_
           s0 := hs0, s16 := hs16, s24 := hs24, slM := hslM, hdr := hhdr, w := hw, wM := hwM
           gvp := ?_, gvn := ?_
           gvM := hM (by decide) hgv
           grp := fun n hn k hk ↦ ?_
           gM := hM (by omega) fun _ h ↦ .groups h
           consts := ?_
           wit := hwf _ _ hI.wit fun p hp ↦ hag p (.wit hp)
           witM := fun p hp ↦ by rw [hag p (.wit hp)]; exact hI.mapped p (.wit hp) }
  · have := hI.layer 0 (by decide)
    rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at this
    exact hW (o := 8) (by decide) (by decide) hlay this
  · have := hI.layer 1 (by decide)
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 (8 * 1) = 16#64 from rfl] at this
    change WordAt d0 (E.layer + 16#64) 8 (BitVec.ofNat 64 (M.W.rounds M.step).length).toNat at this
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact hW (o := 16) (by decide) (by decide) hlay this
  · have := hI.layer 2 (by decide)
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 (8 * 2) = 24#64 from rfl] at this
    exact hW (o := 24) (by decide) (by decide) hlay this
  · have h := hI.rounds s hs
    have hr : (M.W.rounds M.step).getD s 0 < 2 ^ 64 := by have := round_le M.W M.step s; omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr] at h
    exact hW (n := 8 * (M.W.rounds M.step).length) (by omega) (by omega) (fun _ h ↦ .rounds h) h
  · have := hI.groupsV 0 (by decide)
    rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at this
    exact hW (o := 8) (by decide) (by decide) hgv this
  · have := hI.groupsV 1 (by decide)
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 (8 * 1) = 16#64 from rfl] at this
    change WordAt d0 (E.groupsV + 16#64) 8 (BitVec.ofNat 64 M.nGroups).toNat at this
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact hW (o := 16) (by decide) (by decide) hgv this
  · have := hI.groups n hn k hk
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
    exact hW (n := 24 * M.nGroups) (by omega) (by omega) (fun _ h ↦ .groups h) this
  · exact (skipConsts_of hI.consts fun t ht i hi ↦
      hI.mapped _ (.consts (.inr ⟨t, ht, inRange_ofNat hi (by decide)⟩))).congr
      fun q h ↦ hag q (.consts h)

/-- The tasks' regions do not wrap around, the slot's blocks not doing so. -/
theorem taskWrap_of {WitInv : DataMem → Prop} {d : DataMem} (hI : SkipInv E M WitInv WitFp Keep d)
    {w : Nat} (hw : w < M.T) {pl : Place} (hbox : NoWrap pl.box 30112) (hbuf : NoWrap pl.buf 3640)
    (hwb : ∀ c < 3, NoWrap (pl.wb c) 12800) :
    TaskWrap (taskAddrs E w pl) (M.W.rounds M.step).length M.nGroups := by
  obtain ⟨-, -, -, -, hNfold, hNwp, hNnbp, hNlay, hNgv, -, -, hNrnds, hNgp, hNslots, -⟩ := hI.noWrap
  exact ⟨hNfold, hNwp, hNnbp, hNlay, hNrnds, noWrap_sub hNslots (by omega) (by decide), hbox, hbuf,
    hwb, hNgv, hNgp⟩

omit [Kraken.Labels] in
/-- **The rows fit**: a task below `len · written` has `2 · row + 1` below `2 ^ 64` when the
model's sizes fit (`SkipInv.rowsFit`). -/
theorem taskRow_fit {written nb len t : Nat} (ht : t < len * written)
    (hfit : 2 * (written + nb * (len - 1)) + 1 < 2 ^ 64) : 2 * taskRow written nb t + 1 < 2 ^ 64 := by
  have hw : 0 < written := Nat.pos_of_ne_zero fun h ↦ by rw [h, Nat.mul_zero] at ht; omega
  have h1 : t % written < written := Nat.mod_lt _ hw
  have h2 : t / written ≤ len - 1 := by
    have := (Nat.div_lt_iff_lt_mul hw).2 ht
    omega
  have h3 : nb * (t / written) ≤ nb * (len - 1) := Nat.mul_le_mul_left _ h2
  unfold taskRow
  omega

end

end ProverX64V3Clmul.KeccakGkr.Skip
