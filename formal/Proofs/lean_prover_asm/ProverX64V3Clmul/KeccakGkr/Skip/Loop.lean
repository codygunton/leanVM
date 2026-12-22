module

public import ProverX64V3Clmul.KeccakGkr.Skip.Task
public import ProverX64V3Clmul.KeccakGkr.Skip.StageSpec

/-!
# The claim's tasks (x86-64)

Each task of a claim runs from `b44`: its head (`task_run`, to `b51`), `SkipBlock::run`
(`StageSpec`, to `b127`) and its reductions (`reduce_task`, to the next task's `b44` or `b135`).

- `TaskEnv`: what the tasks read in memory and never write: the task closure's chain, the slot's
  words, the box's vector headers, the weights, the groups, the constants, the witness.
- `TaskFp`: those bytes. `TaskEnv.congr`: `TaskEnv` holds in a memory that agrees on them.
- `task_step`: one task, from `b44` to the next task's `b44` or `b135`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Model.KeccakGkr.Clmul
open ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

@[expose] public section

/-- The addresses of the tasks' memory: the task closure `fc` (`written` at `wp`, `n_blocks` at
`nbp`, the layer `lay`, the groups' `Vec` `gv`), the layer's rounds `rnds` (`len` of them) and its
witness `wit`, the slot `slot` (the box `box`, the totals `buf`), the weights `wb c`, the groups
`gp` (`nG` of them). -/
structure TaskAddrs where
  fc : BitVec 64
  wp : BitVec 64
  nbp : BitVec 64
  lay : BitVec 64
  gv : BitVec 64
  rnds : BitVec 64
  wit : BitVec 64
  slot : BitVec 64
  box : BitVec 64
  buf : BitVec 64
  wb : ℕ → BitVec 64
  gp : BitVec 64

/-- **The bytes the tasks read and never write**: the task closure's chain, the rounds, the slot,
the box's vector headers, the weights, the groups, the constants and the witness's bytes `WitFp`. -/
def TaskFp [Kraken.Labels] (A : TaskAddrs) (len nG : Nat) (WitFp : BitVec 64 → Prop)
    (p : BitVec 64) : Prop :=
  InRange A.fc 32 p ∨ InRange A.wp 8 p ∨ InRange A.nbp 8 p ∨ InRange A.lay 32 p ∨
    InRange A.rnds (8 * len) p ∨ InRange A.slot 32 p ∨ InRange (A.box + 30016#64) 96 p ∨
    (∃ c < 3, InRange (A.wb c) 12800 p) ∨ InRange A.gv 24 p ∨ InRange A.gp (24 * nG) p ∨
    SkipConstFp p ∨ WitFp p

/-- **What the tasks read in memory `d`**: `written`, `n_blocks` (`nb`), the rounds (`len`, round
`s` the number `rounds s`), the witness's invariant `WitInv` and its bytes mapped; the slot's words
(the box, the totals, `65`); the box's vector headers (the weights `wb c`, `1600`); the weights'
words `ws c j`; the groups (`nG`, group `n`'s words `gs n`); the constants. -/
structure TaskEnv [Kraken.Labels] (A : TaskAddrs) (written nb len nG : Nat) (rounds : ℕ → ℕ)
    (ws : ℕ → Array (BitVec 64)) (gs : ℕ → ℕ → BitVec 64) (WitInv : DataMem → Prop)
    (WitFp : BitVec 64 → Prop) (d : DataMem) : Prop where
  fc0 : WordAt d A.fc 8 A.wp.toNat
  fc8 : WordAt d (A.fc + 8#64) 8 A.nbp.toNat
  fc16 : WordAt d (A.fc + 16#64) 8 A.lay.toNat
  fc24 : WordAt d (A.fc + 24#64) 8 A.gv.toNat
  fcM : Mapped d A.fc 32
  wr : WordAt d A.wp 8 written
  nb : WordAt d A.nbp 8 nb
  l8 : WordAt d (A.lay + 8#64) 8 A.rnds.toNat
  l16 : WordAt d (A.lay + 16#64) 8 len
  l24 : WordAt d (A.lay + 24#64) 8 A.wit.toNat
  lM : Mapped d A.lay 32
  rd : ∀ s < len, WordAt d (A.rnds + BitVec.ofNat 64 (8 * s)) 8 (rounds s)
  s0 : WordAt d A.slot 8 A.box.toNat
  s16 : WordAt d (A.slot + 16#64) 8 A.buf.toNat
  s24 : WordAt d (A.slot + 24#64) 8 65
  slM : Mapped d A.slot 32
  hdr : ∀ c < 3, WordAt d (hdrAddr A.box c 1) 8 (A.wb c).toNat ∧ WordAt d (hdrAddr A.box c 2) 8 1600
  w : ∀ c < 3, ∀ j < 1600,
    WordAt d (A.wb c + BitVec.ofNat 64 (8 * j)) 8 ((ws c).getD j 0).toNat
  wM : ∀ c < 3, Mapped d (A.wb c) 12800
  gvp : WordAt d (A.gv + 8#64) 8 A.gp.toNat
  gvn : WordAt d (A.gv + 16#64) 8 nG
  gvM : Mapped d A.gv 24
  grp : ∀ n < nG, ∀ k < 3, WordAt d (A.gp + BitVec.ofNat 64 (24 * n + 8 * k)) 8 (gs n k).toNat
  gM : Mapped d A.gp (24 * nG)
  consts : SkipConsts d
  wit : WitInv d
  witM : ∀ p, WitFp p → (d.get? p).isSome

/-- The regions' bytes do not wrap around. -/
structure TaskWrap (A : TaskAddrs) (len nG : Nat) : Prop where
  fc : NoWrap A.fc 32
  wp : NoWrap A.wp 8
  nbp : NoWrap A.nbp 8
  lay : NoWrap A.lay 32
  rnds : NoWrap A.rnds (8 * len)
  slot : NoWrap A.slot 32
  box : NoWrap A.box 30112
  buf : NoWrap A.buf 3640
  wb : ∀ c < 3, NoWrap (A.wb c) 12800
  gv : NoWrap A.gv 24
  gp : NoWrap A.gp (24 * nG)

end

public section

theorem inRange_of_add {a : BitVec 64} {n o l i : Nat} (ha : NoWrap a n) (hl : o + l ≤ n)
    (hi : i < l) : InRange a n (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  unfold NoWrap at ha
  rw [ProverX64V3Clmul.Runtime.inRange_iff ha, toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
    toNat_add_ofNat _ _ (by omega)]
  omega

theorem inRange_of_add' {a : BitVec 64} {n o : Nat} (ha : NoWrap a n) (ho : o < n) :
    InRange a n (a + BitVec.ofNat 64 o) := by
  unfold NoWrap at ha
  rw [ProverX64V3Clmul.Runtime.inRange_iff ha, toNat_add_ofNat _ _ (by omega)]
  omega

/-- **`TaskEnv` in a memory that agrees on the mapped bytes of `TaskFp`.** -/
theorem TaskEnv.congr [Kraken.Labels] {A : TaskAddrs} {written nb len nG : Nat}
    {rounds : ℕ → ℕ} {ws : ℕ → Array (BitVec 64)} {gs : ℕ → ℕ → BitVec 64}
    {WitInv : DataMem → Prop} {WitFp : BitVec 64 → Prop} {d d' : DataMem}
    (h : TaskEnv A written nb len nG rounds ws gs WitInv WitFp d) (hw : TaskWrap A len nG)
    (hwf : WitFrame WitInv WitFp)
    (he : ∀ p, TaskFp A len nG WitFp p → (d.get? p).isSome → d'.get? p = d.get? p) :
    TaskEnv A written nb len nG rounds ws gs WitInv WitFp d' := by
  -- A word at `a + o` inside a region `R` of `n` bytes from `a`.
  have hW : ∀ {a : BitVec 64} {n o v : Nat}, NoWrap a n → o + 8 ≤ n →
      (∀ p, InRange a n p → TaskFp A len nG WitFp p) →
      WordAt d (a + BitVec.ofNat 64 o) 8 v → WordAt d' (a + BitVec.ofNat 64 o) 8 v :=
    fun ha ho hR hv ↦ hv.of_agree fun i hi ↦ he _ (hR _ (inRange_of_add ha ho hi)) (hv.1 i hi)
  have hW0 : ∀ {a : BitVec 64} {n v : Nat}, NoWrap a n → 8 ≤ n →
      (∀ p, InRange a n p → TaskFp A len nG WitFp p) → WordAt d a 8 v → WordAt d' a 8 v :=
    fun ha ho hR hv ↦ by
      have := hW (o := 0) ha (by omega) hR (by rwa [BitVec.add_zero])
      rwa [BitVec.add_zero] at this
  have hM : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n →
      (∀ p, InRange a n p → TaskFp A len nG WitFp p) → Mapped d a n → Mapped d' a n :=
    fun ha hR hm i hi ↦ by rw [he _ (hR _ (inRange_of_add' ha hi)) (hm i hi)]; exact hm i hi
  have hfc : ∀ p, InRange A.fc 32 p → TaskFp A len nG WitFp p := fun _ h ↦ .inl h
  have hwp : ∀ p, InRange A.wp 8 p → TaskFp A len nG WitFp p := fun _ h ↦ .inr (.inl h)
  have hnbp : ∀ p, InRange A.nbp 8 p → TaskFp A len nG WitFp p := fun _ h ↦ .inr (.inr (.inl h))
  have hlay : ∀ p, InRange A.lay 32 p → TaskFp A len nG WitFp p :=
    fun _ h ↦ .inr (.inr (.inr (.inl h)))
  have hrn : ∀ p, InRange A.rnds (8 * len) p → TaskFp A len nG WitFp p :=
    fun _ h ↦ .inr (.inr (.inr (.inr (.inl h))))
  have hsl : ∀ p, InRange A.slot 32 p → TaskFp A len nG WitFp p :=
    fun _ h ↦ .inr (.inr (.inr (.inr (.inr (.inl h)))))
  have hhd : ∀ p, InRange (A.box + 30016#64) 96 p → TaskFp A len nG WitFp p :=
    fun _ h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
  have hwb : ∀ c < 3, ∀ p, InRange (A.wb c) 12800 p → TaskFp A len nG WitFp p :=
    fun c hc _ h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨c, hc, h⟩)))))))
  have hgv : ∀ p, InRange A.gv 24 p → TaskFp A len nG WitFp p :=
    fun _ h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
  have hgp : ∀ p, InRange A.gp (24 * nG) p → TaskFp A len nG WitFp p :=
    fun _ h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
  have hcs : ∀ p, SkipConstFp p → TaskFp A len nG WitFp p :=
    fun _ h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))
  have hwt : ∀ p, WitFp p → TaskFp A len nG WitFp p :=
    fun _ h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))))))
  have hbx : NoWrap (A.box + 30016#64) 96 := noWrap_sub (o := 30016) hw.box (by decide) (by decide)
  have hhdr : ∀ {c t v : Nat}, c < 3 → t < 3 → WordAt d (hdrAddr A.box c t) 8 v →
      WordAt d' (hdrAddr A.box c t) 8 v := fun {c t v} hc ht hv ↦ by
    have e : hdrAddr A.box c t = A.box + 30016#64 + BitVec.ofNat 64 (24 * c + 8 * t) := by
      rw [hdrAddr, BitVec.add_assoc, ← BitVec.ofNat_add, show hdrOff + 24 * c + 8 * t =
        30016 + (24 * c + 8 * t) by unfold hdrOff; omega]
    rw [e] at hv ⊢
    exact hW hbx (by omega) hhd hv
  refine ⟨hW0 hw.fc (by decide) hfc h.fc0, hW hw.fc (by decide) hfc h.fc8,
    hW hw.fc (by decide) hfc h.fc16, hW hw.fc (by decide) hfc h.fc24, hM hw.fc hfc h.fcM,
    hW0 hw.wp (by decide) hwp h.wr, hW0 hw.nbp (by decide) hnbp h.nb,
    hW hw.lay (by decide) hlay h.l8, hW hw.lay (by decide) hlay h.l16,
    hW hw.lay (by decide) hlay h.l24, hM hw.lay hlay h.lM,
    fun s hs ↦ hW hw.rnds (by omega) hrn (h.rd s hs), hW0 hw.slot (by decide) hsl h.s0,
    hW hw.slot (by decide) hsl h.s16, hW hw.slot (by decide) hsl h.s24, hM hw.slot hsl h.slM,
    fun c hc ↦ ⟨hhdr hc (by decide) (h.hdr c hc).1, hhdr hc (by decide) (h.hdr c hc).2⟩,
    fun c hc j hj ↦ hW (hw.wb c hc) (by omega) (hwb c hc) (h.w c hc j hj),
    fun c hc ↦ hM (hw.wb c hc) (hwb c hc) (h.wM c hc), hW hw.gv (by decide) hgv h.gvp,
    hW hw.gv (by decide) hgv h.gvn, hM hw.gv hgv h.gvM,
    fun n hn k hk ↦ hW hw.gp (by nlinarith) hgp (h.grp n hn k hk), hM hw.gp hgp h.gM, ?_,
    hwf _ _ h.wit fun p hp ↦ he p (hwt p hp) (h.witM p hp),
    fun p hp ↦ by rw [he p (hwt p hp) (h.witM p hp)]; exact h.witM p hp⟩
  -- The constants.
  obtain ⟨hl, hj, hjm⟩ := h.consts
  refine ⟨fun n hn ↦ ⟨fun i hi ↦ ?_, (hl n hn).2⟩, fun t ht j hj' ↦ ?_, fun t ht ↦ ⟨?_, (hjm t ht).2⟩⟩
  · rw [he _ (hcs _ (.inl ⟨n, hn, inRange_of_add' (hl n hn).2.1 hi⟩))
      (by rw [(hl n hn).1 i hi]; rfl)]
    exact (hl n hn).1 i hi
  · obtain ⟨v, hv, hv'⟩ := hj t ht j hj'
    refine ⟨v, hv.of_agree fun i hi ↦ he _ (hcs _ (.inr ⟨t, ht, ?_⟩)) (hv.1 i hi), hv'⟩
    exact inRange_of_add (hjm t ht).2 (show 4 * j + 4 ≤ 16 by omega) hi
  · exact hM (hjm t ht).2 (fun p hp ↦ hcs _ (.inr ⟨t, ht, hp⟩)) (hjm t ht).1

end

end ProverX64V3Clmul.KeccakGkr.Skip
