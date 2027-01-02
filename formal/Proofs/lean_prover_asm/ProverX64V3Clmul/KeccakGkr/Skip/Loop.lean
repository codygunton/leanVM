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
open ProverAsm.Model.KeccakGkr ProverAsm.Model.KeccakGkr.Clmul
open ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1
open ProverX64V3Clmul.Pool (load_eq_wordOf)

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

public section
variable [Host] {C : Conf} {k : Nat}

omit [Host] in
/-- A sub-range's bytes are the range's. -/
theorem inRange_mono {a p : BitVec 64} {n o l : Nat} (ha : NoWrap a n) (hl : o + l ≤ n)
    (hl0 : 0 < l) (h : InRange (a + BitVec.ofNat 64 o) l p) : InRange a n p := by
  unfold NoWrap at ha
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
    toNat_add_ofNat _ _ (by omega)] at h
  rw [ProverX64V3Clmul.Runtime.inRange_iff ha]
  omega

omit [Host] in
theorem apart_of_off {a b : BitVec 64} {n l : Nat} (ha : NoWrap a n) (hb : NoWrap b l)
    (hn : 0 < n) (hl : 0 < l) (h : ∀ p, InRange a n p → InRange b l p → False) : Apart a n b l :=
  apart_of_not_inRange ha hn hl fun _ hi hin ↦ h _ hin (inRange_of_add' hb hi)

/-- The row of task `t`: its block `t % written` in segment `t / written`. -/
abbrev taskRow (written nb t : Nat) : Nat := t % written + nb * (t / written)

/-- **One task** (`b44` to the next task's `b44` or `b135`), from Closure1's entry `m0`, the
runtime at `σ` after a run with no gifts: at `b44`, RSP `F`, RDI the
task `t`, R12 the slot, R13 the task closure, R14 `F + 3816`; the tasks' memory (`TaskEnv`, its
bytes `TaskFp` off the runtime, `m0`'s stack, the sums and the totals), the box and the totals off
the runtime, `m0`'s stack and the witness; the frame's words the task closure (`F + 240`), the
claim's end (`F + 248`), the slot (`F + 464`) and the masks (`F + 3680`); the totals `tot`. A stop,
or the next task's `b44` (`b135` after the last) with the totals `skipTask`'s, the frame's words
kept, the run's effect a `Frame` writing `m0`'s stack, the box's first `30016` bytes and the
totals. `SkipBlock::run` is `StageSpec`. -/
theorem task_step (hp : Placed code k) {rt : Runtime} {S S' j : Nat}
    (hms : MemsetC C rt S') {WitInv : DataMem → Prop} {WitFp : BitVec 64 → Prop}
    {blocks : ℕ → ℕ → ℕ → BitVec 64} {A : TaskAddrs} {written nb len nG : Nat} {rounds : ℕ → ℕ}
    {sb : SkipBlock} {gs : ℕ → ℕ → BitVec 64} {tot : ℕ → ℕ → BitVec 64} {F stop : BitVec 64}
    {t : Nat} {Has : ℕ → ℕ → Prop} (hlay : LayerHasW C S' A.wit WitInv WitFp Has blocks)
    (hhas : ∀ s < len, ∀ g < written, Has (rounds s) g) (hwfr : WitFrame WitInv WitFp)
    (hstg : StageSpecW C k) {σ0 σ : RtState} {m0 : MachineData} {W : BitVec 64 → Prop}
    (h0 : RtPre rt S σ0 m0) {st : MachineState} (hf : Frame rt σ0 σ W (fun _ ↦ False) m0 st.data)
    (hpc : st.pc = Host.addrOf (k + b44Offset)) (hrsp : rspOf st.data = F)
    (hj : (F - 8#64).toNat + j = (rspOf m0).toNat) (hS : S' + j ≤ S)
    (hfr : ∀ p, InRange (F - 8#64) 33896 p → scratchRet m0 S p)
    (hfrN : (F - 8#64).toNat + 33896 ≤ 2 ^ 64) (hal : F.toNat % 32 = 0)
    (hE : TaskEnv A written nb len nG rounds sb.weights gs WitInv WitFp st.data.dmem)
    (hw : TaskWrap A len nG)
    (hFp : ∀ p, TaskFp A len nG WitFp p → ¬ σ.own p ∧ ¬ scratchRet m0 S p ∧
      ¬ InRange A.box 30016 p ∧ ¬ InRange A.buf 3640 p)
    (hbx : ∀ p, InRange A.box 30112 p ∨ InRange A.buf 3640 p →
      ¬ σ.own p ∧ ¬ scratchRet m0 S p ∧ ¬ WitFp p)
    (hbW : ∀ c < 3, Apart A.box 30112 (A.wb c) 12800)
    (hcB : ∀ p, SkipConstFp p → ¬ InRange A.box 30112 p)
    (hbb : Apart A.box 30112 A.buf 3640) (hbAl : A.box.toNat % 32 = 0)
    (hbG : GotApart A.box 30112) (hbufG : GotApart A.buf 3640)
    (hbM : Mapped st.data.dmem A.box 30112) (hbufM : Mapped st.data.dmem A.buf 3640)
    (hr13 : reg st.data .r13 = A.fc) (hr12 : reg st.data .r12 = A.slot)
    (hr14 : reg st.data .r14 = F + 3816#64) (hrdi : reg st.data .rdi = BitVec.ofNat 64 t)
    (ht : t < len * written) (ht64 : t < 2 ^ 64) (hrow : 2 * taskRow written nb t + 1 < nG)
    (hfc240 : WordAt st.data.dmem (F + 240#64) 8 A.fc.toNat)
    (hstop : WordAt st.data.dmem (F + 248#64) 8 stop.toNat)
    (hs464 : WordAt st.data.dmem (F + 464#64) 8 A.slot.toNat)
    (hmask : BytesAt st.data.dmem (F + 3680#64) maskBytes)
    (htot : ∀ i < 65, TotAt st.data.dmem A.buf i (tot i)) (hdf : st.data.df = false)
    (hCm : ∀ p, scratchRet m0 S p → C.Rd p ∧ C.Wr p)
    (hCb : ∀ p, InRange A.box 30112 p → C.Rd p ∧ C.Wr p) (hCt : ∀ p, InRange A.buf 3640 p → C.Rd p ∧ C.Wr p)
    (hCr : ∀ p, TaskFp A len nG WitFp p → C.Rd p) (hCG : ∀ p, InRange (gotAddr "memset") 8 p → C.Rd p) :
    Eventually C.tr (fun st' ↦
      st'.pc = (if BitVec.ofNat 64 (t + 1) = stop then Host.addrOf (k + b135Offset)
        else Host.addrOf (k + b44Offset)) ∧
      rspOf st'.data = F ∧ reg st'.data .rdi = BitVec.ofNat 64 (t + 1) ∧
      reg st'.data .r12 = A.slot ∧ reg st'.data .r13 = A.fc ∧ reg st'.data .r14 = F + 3816#64 ∧
      reg st'.data .rbp = reg st.data .rbp ∧ st'.data.df = false ∧
      Frame rt σ σ (fun p ↦ scratchRet m0 S p ∨ InRange A.box 30016 p ∨ InRange A.buf 3640 p)
        (fun _ ↦ False) st.data st'.data ∧
      (∀ i < 65, TotAt st'.data.dmem A.buf i
        (addMul 4 3 (addMul 4 3 (tot i)
          (getW (sb.run embedR (blocks (rounds (t / written)) (t % written))) (slot 0 i))
          (gs (2 * taskRow written nb t)))
          (getW (sb.run embedR (blocks (rounds (t / written)) (t % written))) (slot 1 i))
          (gs (2 * taskRow written nb t + 1)))) ∧
      WordAt st'.data.dmem (F + 240#64) 8 A.fc.toNat ∧
      WordAt st'.data.dmem (F + 248#64) 8 stop.toNat ∧
      WordAt st'.data.dmem (F + 464#64) 8 A.slot.toNat ∧
      BytesAt st'.data.dmem (F + 3680#64) maskBytes) st := by
  have hFr : ∀ {p : BitVec 64}, InRange (F - 8#64) 33896 p ↔
      (F - 8#64).toNat ≤ p.toNat ∧ p.toNat < (F - 8#64).toNat + 33896 :=
    ProverX64V3Clmul.Runtime.inRange_iff hfrN
  have hF8 : (F - 8#64).toNat + 8 = F.toNat := by bv_omega
  have hwin : ∀ {o l : Nat} {p : BitVec 64}, o + l ≤ 33896 → 0 < l →
      (InRange (F - 8#64 + BitVec.ofNat 64 o) l p ↔
        (F - 8#64).toNat + o ≤ p.toNat ∧ p.toNat < (F - 8#64).toNat + o + l) :=
    fun h hl ↦ inRange_win (by omega) hl
  have eF : ∀ o : Nat, o + 8 ≤ 33896 → F + BitVec.ofNat 64 o = F - 8#64 + BitVec.ofNat 64 (o + 8) :=
    fun o ho ↦ by rw [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 o), ← BitVec.add_assoc,
      BitVec.sub_add_cancel]
  have hbN := hw.box
  have hbufN := hw.buf
  unfold NoWrap at hbN hbufN
  have hbI : ∀ {p : BitVec 64}, InRange A.box 30112 p ↔
      A.box.toNat ≤ p.toNat ∧ p.toNat < A.box.toNat + 30112 := ProverX64V3Clmul.Runtime.inRange_iff hbN
  have hbI' : ∀ {p : BitVec 64} {n : Nat}, n ≤ 30112 → (InRange A.box n p ↔
      A.box.toNat ≤ p.toNat ∧ p.toNat < A.box.toNat + n) :=
    fun hn ↦ ProverX64V3Clmul.Runtime.inRange_iff (by omega)
  have hbufI : ∀ {p : BitVec 64}, InRange A.buf 3640 p ↔
      A.buf.toNat ≤ p.toNat ∧ p.toNat < A.buf.toNat + 3640 :=
    ProverX64V3Clmul.Runtime.inRange_iff hbufN
  have hfS : ∀ p, InRange (F - 8#64) 33896 p → ¬ TaskFp A len nG WitFp p := fun p h hp ↦
    (hFp p hp).2.1 (hfr p h)
  have hwT : ∀ p, WitFp p → TaskFp A len nG WitFp p :=
    fun _ h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))))))
  have hwS : ∀ p, scratchRet m0 S p → ¬ WitFp p := fun p h hw' ↦ (hFp p (hwT p hw')).2.1 h
  have hseg : t / written < len := by
    have hwpos : 0 < written := Nat.pos_of_ne_zero fun h ↦ by rw [h, Nat.mul_zero] at ht; omega
    exact (Nat.div_lt_iff_lt_mul hwpos).2 ht
  have hrdN : NoWrap (A.rnds + BitVec.ofNat 64 (8 * (t / written))) 8 :=
    noWrap_sub hw.rnds (by omega) (by decide)
  have hbx' : ∀ {i : Nat}, i < 30112 → ¬ σ.own (A.box + BitVec.ofNat 64 i) ∧
      ¬ scratchRet m0 S (A.box + BitVec.ofNat 64 i) ∧ ¬ WitFp (A.box + BitVec.ofNat 64 i) :=
    fun hi ↦ hbx _ (.inl (inRange_of_add' hw.box hi))
  have hrd := hE.rd _ hseg
  -- `b44` to `b51`.
  have hwpos : 0 < written := Nat.pos_of_ne_zero fun h ↦ by rw [h, Nat.mul_zero] at ht; omega
  have hsl : t / written < len := (Nat.div_lt_iff_lt_mul hwpos).2 ht
  have hgl : t % written < written := Nat.mod_lt _ hwpos
  refine (task_run hp hms hlay (hhas _ hsl _ hgl) hwfr h0 hf hpc hrsp hj hS hfr hfrN hal hr13 hr12 hrdi ht ht64
    hE.fc0 hE.fc8 hE.fc16 hE.fcM hw.fc hE.wr hw.wp hE.nb hw.nbp hE.l8 hE.l16 hE.l24 hE.lM hw.lay
    hrd hrdN hE.s0 hE.s16 hE.s24 hE.slM hw.slot
    (fun p h ↦ ⟨fun h' ↦ hfS p h (.inl h'), fun h' ↦ hfS p h (.inr (.inl h')),
      fun h' ↦ hfS p h (.inr (.inr (.inr (.inr (.inr (.inl h')))))),
      fun h' ↦ hfS p h (.inr (.inr (.inr (.inl h')))), fun h' ↦ hfS p h (.inr (.inr (.inl h'))),
      fun h' ↦ hfS p h (.inr (.inr (.inr (.inr (.inl (inRange_mono hw.rnds (by omega) (by decide) h'))))))⟩)
    hE.wit hwS (fun i hi ↦ hbM i (by omega)) (by unfold NoWrap; omega)
    (fun _ hi ↦ (hbx' (by omega)).2.1) (fun _ hi ↦ (hbx' (by omega)).1)
    (fun l hl i hi h ↦ hbG l hl i hi (by unfold InRange at h ⊢; omega))
    (fun _ hi ↦ (hbx' (by omega)).2.2) (fun p hp ↦ ⟨(hFp p (hwT p hp)).1, hE.witM p hp⟩) hdf hCm hCb (fun p h ↦ hCr p (hwT p h)) hCG
    (fun p h ↦ hCr p (by
      rcases h with h | h | h | h | h | h
      exacts [.inl h, .inr (.inl h), .inr (.inr (.inr (.inr (.inr (.inl h))))), .inr (.inr (.inr (.inl h))), .inr (.inr (.inl h)),
        .inr (.inr (.inr (.inr (.inl (inRange_mono hw.rnds (by omega) (by decide) h)))))]))).bindR fun s1 h1 ↦ ?_
  obtain ⟨blk, hpc1, hrsp1, hr151, hreg1, hdf1, hF1, hwit1, hbuf1, hrow1, hnext1,
    hlen1, hblkw1, hblk1, hblkN, hblkW, hz1, hkeep1⟩ := h1
  -- What `b44` to `b51` keeps.
  have hk1 : ∀ p, ¬ σ.own p → ¬ scratchRet m0 S p → ¬ InRange A.box 16640 p →
      (st.data.dmem.get? p).isSome → s1.data.dmem.get? p = st.data.dmem.get? p :=
    fun p ho hs hb hm ↦ hF1.get_eq ho (fun h ↦ h.elim hs hb) id hm
  have hE1 : TaskEnv A written nb len nG rounds sb.weights gs WitInv WitFp s1.data.dmem :=
    hE.congr hw hwfr fun p hp hm ↦ hk1 p (hFp p hp).1 (hFp p hp).2.1
      (fun h ↦ (hFp p hp).2.2.1 (by unfold InRange at h ⊢; omega)) hm
  have hFo : ∀ {o i : Nat}, o + i < 33888 →
      (F + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = F.toNat + o + i := fun h ↦ by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
      toNat_add_ofNat _ _ (by omega)]
  have hfk1 : ∀ p : BitVec 64, F.toNat ≤ p.toNat → p.toNat < F.toNat + 33888 →
      (p.toNat < F.toNat + 16 ∨ F.toNat + 24 ≤ p.toNat) →
      (p.toNat < F.toNat + 472 ∨ F.toNat + 496 ≤ p.toNat) →
      (p.toNat < F.toNat + 528 ∨ F.toNat + 544 ≤ p.toNat) →
      s1.data.dmem.get? p = st.data.dmem.get? p := fun p h1 h2 h3 h4 h5 ↦ by
    refine hkeep1 p (hFr.2 (by omega)) h1 ?_ ?_ ?_
    · rw [eF 16 (by decide), hwin (by decide) (by decide)]; omega
    · rw [eF 472 (by decide), hwin (by decide) (by decide)]; omega
    · rw [eF 528 (by decide), hwin (by decide) (by decide)]; omega
  have hwk1 : ∀ {o v : Nat}, o + 8 ≤ 33888 → (o + 8 ≤ 16 ∨ 24 ≤ o) → (o + 8 ≤ 472 ∨ 496 ≤ o) →
      (o + 8 ≤ 528 ∨ 544 ≤ o) → WordAt st.data.dmem (F + BitVec.ofNat 64 o) 8 v →
      WordAt s1.data.dmem (F + BitVec.ofNat 64 o) 8 v := fun {o v} h0' h1 h2 h3 hv ↦
    hv.of_agree fun i hi ↦ by
      have := hFo (o := o) (i := i) (by omega)
      exact hfk1 _ (by omega) (by omega) (by omega) (by omega) (by omega)
  have hmask1 : BytesAt s1.data.dmem (F + 3680#64) maskBytes := fun i hi ↦ by
    have hl : maskBytes.length = 64 := rfl
    have := hFo (o := 3680) (i := i) (by omega)
    rw [hfk1 _ (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hmask i hi
  have hfc1 := hwk1 (o := 240) (by decide) (by decide) (by decide) (by decide) hfc240
  have hstop1 := hwk1 (o := 248) (by decide) (by decide) (by decide) (by decide) hstop
  have hs1 := hwk1 (o := 464) (by decide) (by decide) (by decide) (by decide) hs464
  have htot1 : ∀ i < 65, TotAt s1.data.dmem A.buf i (tot i) := fun i hi t' ht' ↦
    (htot i hi t' ht').of_agree fun y hy ↦ by
      have hin : InRange A.buf 3640 (A.buf + BitVec.ofNat 64 (56 * i + 8 * t') + BitVec.ofNat 64 y) :=
        inRange_of_add hw.buf (by omega) hy
      have hb := hbx _ (.inr hin)
      refine hk1 _ hb.1 hb.2.1 (fun h ↦ ?_) ((htot i hi t' ht').1 y hy)
      have := hbb
      unfold Apart at this
      rw [hbufI] at hin
      rw [hbI' (by decide)] at h
      omega
  -- `SkipBlock::run` (`b51` to `b127`).
  have hfrM1 : Mapped s1.data.dmem (F - 8#64) 33896 := fun i hi ↦
    (hf.trans hF1).stk' h0 (hfr _ (inRange_add (by decide) hi))
  have hblkN' : NoWrap blk 102400 := hblkN
  have hblkW' : ∀ p, InRange blk 102400 p → WitFp p := fun p h ↦ by
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange h
    exact hblkW i hi
  have hblkM : Mapped s1.data.dmem blk 102400 := fun x hx ↦ by
    have := (hblk1 (x / 8) (by show x / 8 < 12800; omega)).1 (x % 8) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (x / 8) + x % 8 = x by omega] at this
  have hfrNw : NoWrap (F - 8#64) 33896 := hfrN
  have hin1 : StageIn s1.data F A.box blk A.wb sb (blocks (rounds (t / written)) (t % written)) :=
    { rsp := hrsp1, frAl := hal, frM := hfrM1, frN := hfrN, r15 := hr151,
      r14 := (hreg1 .r14 (by simp)).trans hr14, boxAl := hbAl,
      boxM := fun i hi ↦ hF1.kept_at (hbM i hi) (hbx _ (.inl (inRange_add (by decide) hi))).1 id, boxN := hw.box,
      acc0 := fun i hi ↦ (hz1 i (by rw [List.length_replicate]; exact hi)).trans
        (by rw [List.getElem_replicate]), hdr := hE1.hdr, w := hE1.w,
      wM := fun c hc ↦ ⟨hE1.wM c hc, hw.wb c hc⟩, masks := hmask1, blkW := hblkw1,
      block := hblk1, blkM := hblkM, blkN := hblkN', consts := hE1.consts,
      frBox := apart_of_off hfrNw hw.box (by decide) (by decide) fun p h1 h2 ↦
        (hbx p (.inl h2)).2.1 (hfr p h1),
      frBlk := apart_of_off hfrNw hblkN' (by decide) (by decide) fun p h1 h2 ↦
        hwS p (hfr p h1) (hblkW' p h2),
      frW := fun c hc ↦ apart_of_off hfrNw (hw.wb c hc) (by decide) (by decide) fun p h1 h2 ↦
        hfS p h1 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨c, hc, h2⟩)))))))),
      boxBlk := apart_of_off hw.box hblkN' (by decide) (by decide) fun p h1 h2 ↦
        (hbx p (.inl h1)).2.2 (hblkW' p h2),
      boxW := hbW,
      constFr := fun p hp ↦ ⟨fun h ↦ hfS p h
        (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp))))))))))), hcB p hp⟩,
      df := hdf1 }
  refine (hstg s1 F A.box blk A.wb sb _ hpc1 hin1 (fun p h ↦ h.elim (fun h ↦ hCm p (hfr p (hFr.2 (by
      rw [ProverX64V3Clmul.Runtime.inRange_iff (show F.toNat + 6304 ≤ 2 ^ 64 by omega)] at h; omega)))) (hCb p))
    fun p h ↦ by
      rcases h with h | h | h
      · exact hCr p (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
      · exact hCr p (hwT p (hblkW' p h))
      · exact hCr p (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))))).bindR fun s2 h2 ↦ ?_
  obtain ⟨hpc2, hrsp2, hr152, hrbp2, hdf2, hacc2, hk2, hkeep2⟩ := h2
  have hFwin : ∀ {c n : Nat} {p : BitVec 64}, c + n ≤ 33888 → 0 < n →
      (InRange (F + BitVec.ofNat 64 c) n p ↔ F.toNat + c ≤ p.toNat ∧ p.toNat < F.toNat + c + n) :=
    fun h hn ↦ by
      rw [eF _ (by omega), hwin (by omega) hn]
      constructor <;> intro h <;> omega
  have hFin : ∀ {n : Nat} {p : BitVec 64}, n ≤ 33888 → InRange F n p → InRange (F - 8#64) 33896 p :=
    fun hn h ↦ by
      rw [ProverX64V3Clmul.Runtime.inRange_iff (show F.toNat + _ ≤ 2 ^ 64 by omega)] at h
      exact hFr.2 (by omega)
  have hkS : ∀ p, StageKeep F p → s2.data.dmem.get? p = s1.data.dmem.get? p := fun p hp ↦ by
    have hfp : InRange (F - 8#64) 33896 p := by
      unfold StageKeep at hp
      rcases hp with h | h | h | h | h
      · rw [hFwin (by decide) (by decide)] at h; exact hFr.2 (by omega)
      · rw [hFwin (by decide) (by decide)] at h; exact hFr.2 (by omega)
      · rw [hFwin (by decide) (by decide)] at h; exact hFr.2 (by omega)
      · rw [hFwin (by decide) (by decide)] at h; exact hFr.2 (by omega)
      · rw [hFwin (by decide) (by decide)] at h; exact hFr.2 (by omega)
    exact hkeep2 p (fun h ↦ (hbx p (.inl (by unfold InRange at h ⊢; omega))).2.1 (hfr p hfp))
      fun h ↦ h.2 hp
  have hw2 : ∀ {o v : Nat}, (16 ≤ o ∧ o + 8 ≤ 24 ∨ 240 ≤ o ∧ o + 8 ≤ 256 ∨ 464 ≤ o ∧ o + 8 ≤ 496 ∨
      528 ≤ o ∧ o + 8 ≤ 544) → WordAt s1.data.dmem (F + BitVec.ofNat 64 o) 8 v →
      WordAt s2.data.dmem (F + BitVec.ofNat 64 o) 8 v := fun {o v} ho hv ↦
    hv.of_agree fun i hi ↦ by
      have := hFo (o := o) (i := i) (by omega)
      refine hkS _ ?_
      unfold StageKeep
      rw [hFwin (c := 16) (by decide) (by decide), hFwin (c := 240) (by decide) (by decide),
        hFwin (c := 464) (by decide) (by decide), hFwin (c := 528) (by decide) (by decide)]
      omega
  have hE2 : TaskEnv A written nb len nG rounds sb.weights gs WitInv WitFp s2.data.dmem :=
    hE1.congr hw hwfr fun p hp _ ↦ hkeep2 p (hFp p hp).2.2.1 fun h ↦ hfS p h.1 hp
  have hbuf2 : ∀ p, InRange A.buf 3640 p → s2.data.dmem.get? p = s1.data.dmem.get? p := fun p hp ↦
    hkeep2 p (fun h ↦ by
        have := hbb; unfold Apart at this; rw [hbufI] at hp; rw [hbI' (by decide)] at h; omega)
      fun h ↦ (hbx p (.inr hp)).2.1 (hfr p h.1)
  have htot2 : ∀ i < 65, TotAt s2.data.dmem A.buf i (tot i) := fun i hi t' ht' ↦
    (htot1 i hi t' ht').of_agree fun y hy ↦ hbuf2 _ (inRange_of_add hw.buf (by omega) hy)
  -- The reductions (`b127` to `b44` or `b135`).
  set row := taskRow written nb t with hrowdef
  have hgpN := hw.gp
  unfold NoWrap at hgpN
  have hrow64 : row < 2 ^ 64 := by omega
  have hrsp2' : reg s2.data .rsp = F := hrsp2
  have hfrM2 : Mapped s2.data.dmem (F - 8#64) 33896 := fun i hi ↦ hk2 _ (hfrM1 i hi)
  have hstkM : ∀ {n : Nat}, n ≤ 33888 → Mapped s2.data.dmem F n := fun hn i hi ↦ by
    have := hfrM2 (8 + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
  have hFN : ∀ {n : Nat}, n ≤ 33888 → NoWrap F n := fun hn ↦ by unfold NoWrap; omega
  have hgsub : ∀ n < nG, 24 * n + 24 ≤ 24 * nG := fun n hn ↦ by omega
  have hgvT : ∀ p, InRange A.gv 24 p → TaskFp A len nG WitFp p :=
    fun _ h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
  have hgpT : ∀ n < nG, ∀ p, InRange (A.gp + BitVec.ofNat 64 (24 * n)) 24 p →
      TaskFp A len nG WitFp p := fun n hn _ h ↦
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inl (inRange_mono hw.gp (hgsub n hn) (by decide) h))))))))))
  have hgN' : ∀ n < nG, NoWrap (A.gp + BitVec.ofNat 64 (24 * n)) 24 :=
    fun n hn ↦ noWrap_sub hw.gp (hgsub n hn) (by decide)
  have hRedIn : ∀ n, n < nG →
      RedIn s2.data (sb.run embedR (blocks (rounds (t / written)) (t % written))) A.box A.buf A.gv
        A.gp n (gs n) := fun n hn ↦
    { acc := hacc2, gvp := hE2.gvp, gvn := ⟨nG, hE2.gvn, hn⟩,
      grp := fun k hk ↦ hE2.grp n hn k hk,
      boxMap := fun i hi ↦ hk2 _ (hF1.kept_at (hbM i (by omega)) (hbx _ (.inl (inRange_add (by decide) (by omega)))).1 id),
      boxNw := by unfold NoWrap; omega,
      bufMap := fun i hi ↦ hk2 _ (hF1.kept_at (hbufM i hi) (hbx _ (.inr (inRange_add (by decide) hi))).1 id), bufNw := hw.buf,
      gvMap := hE2.gvM, gvNw := hw.gv,
      gMap := mapped_sub hE2.gM (hgsub n hn), gNw := hgN' n hn,
      stkMap := by rw [hrsp2']; exact hstkM (by decide),
      stkNw := by rw [hrsp2']; exact hFN (by decide),
      apBox := by have := hbb; unfold Apart at this ⊢; omega,
      apStk := by
        rw [hrsp2']
        exact apart_of_off hw.buf (hFN (by decide)) (by decide) (by decide) fun p h1 h2 ↦
          (hbx p (.inr h1)).2.1 (hfr p (hFin (by decide) h2)),
      apGv := apart_of_off hw.buf hw.gv (by decide) (by decide) fun p h1 h2 ↦
        (hFp p (hgvT p h2)).2.2.2 h1,
      apG := apart_of_off hw.buf (hgN' n hn) (by decide) (by decide) fun p h1 h2 ↦
        (hFp p (hgpT n hn p h2)).2.2.2 h1,
      stkBox := by
        rw [hrsp2']
        exact apart_of_off (hFN (by decide)) (by unfold NoWrap; omega) (by decide) (by decide)
          fun p h1 h2 ↦ (hbx p (.inl (by unfold InRange at h2 ⊢; omega))).2.1
            (hfr p (hFin (by decide) h1)),
      stkGv := by
        rw [hrsp2']
        exact apart_of_off (hFN (by decide)) hw.gv (by decide) (by decide) fun p h1 h2 ↦
          hfS p (hFin (by decide) h1) (hgvT p h2),
      stkG := by
        rw [hrsp2']
        exact apart_of_off (hFN (by decide)) (hgN' n hn) (by decide) (by decide) fun p h1 h2 ↦
          hfS p (hFin (by decide) h1) (hgpT n hn p h2) }
  have hrw2 : WordAt s2.data.dmem (reg s2.data .rsp + 472#64) 8 row := by
    rw [hrsp2']
    have h := hw2 (o := 472) (by decide) hrow1
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrow64] at h
  have hsf : Apart F 512 A.fc 32 := apart_of_off (hFN (by decide)) hw.fc (by decide) (by decide)
    fun p h1 h2 ↦ hfS p (hFin (by decide) h1) (.inl h2)
  have hsb : Apart A.buf 3640 F 512 := apart_of_off hw.buf (hFN (by decide)) (by decide) (by decide)
    fun p h1 h2 ↦ (hbx p (.inr h1)).2.1 (hfr p (hFin (by decide) h2))
  refine (reduce_task hp s2 hpc2 hE2.gvn (hRedIn _ (by omega)) (hRedIn _ hrow) hw.gv
    (by
      rw [hrsp2']
      exact apart_of_off (hFN (by decide)) hw.gv (by decide) (by decide) fun p h1 h2 ↦
        hfS p (hFin (by decide) h1) (hgvT p h2))
    hw.buf hr152 hrow (by rw [hrsp2']; exact hstkM (by decide))
    (by rw [hrsp2']; exact hFN (by decide))
    hE2.fcM hw.fc
    (by rw [hrsp2']; exact hsf) (by rw [hrsp2']; exact hsb)
    (by rw [hrsp2']; exact hw2 (o := 488) (by decide) hlen1) hrw2
    (by rw [hrsp2']; exact hw2 (o := 16) (by decide) hbuf1)
    (by rw [hrsp2']; exact hw2 (o := 240) (by decide) hfc1) hE2.fc24
    (by rw [hrsp2']; exact hw2 (o := 480) (by decide) hnext1)
    (by rw [hrsp2']; exact hw2 (o := 248) (by decide) hstop1) htot2 hCt
    (by rw [hrsp2']; exact fun p h ↦ hCm p (hfr p (hFin (by decide) h))) (fun p h ↦ (hCb p (by unfold InRange at h ⊢; omega)).1)
    (fun p h ↦ hCr p (hgvT p h)) (fun p h ↦ hCr p (.inl h)) fun n hn p h ↦ hCr p (hgpT n (by omega) p h)).monoR fun s3 h3 ↦ ?_
  obtain ⟨hpc3, hdf3, hrdi3, hr133, hr123, hreg3, hr143, htot3, hkeep3, hk3⟩ := h3
  rw [hrsp2'] at hr123 hr143 hkeep3
  have hnoF : ∀ p, InRange (F - 8#64) 33896 p → ¬ InRange (F + 536#64) 8 p → ¬ σ.own p :=
    fun p hp hg ho ↦ by
      rcases hf.2.2.2.2.1 p ho with h | h | h
      · exact h0.2.2.2.1 p (hfr p hp) h
      · exact not_isNone_of_isSome (RtPre.scratchRet_mapped h0 (hfr p hp)) h
      · exact h.elim
  have hbox30 : ∀ {p : BitVec 64}, InRange A.box 30016 p → InRange A.box 30112 p := fun h ↦ by
    unfold InRange at h ⊢; omega
  have hF2 : Frame rt σ σ (fun p ↦ InRange A.box 30016 p ∨
      (InRange (F - 8#64) 33896 p ∧ ¬ StageKeep F p)) (fun _ ↦ False) s1.data s2.data :=
    Frame.of_heap_writes hF1.2.1 hF1.2.2.1 hF1.2.2.2.2.2.1 hk2
      (fun p hp ↦ hkeep2 p (fun h ↦ hp (.inl h)) fun h ↦ hp (.inr h))
      (fun p h ↦ by
        rcases h with h | ⟨h1, h2⟩
        · exact (hbx p (.inl (hbox30 h))).1
        · refine hnoF p h1 fun h ↦ h2 ?_
          unfold StageKeep
          rw [hFwin (c := 536) (by decide) (by decide)] at h
          rw [hFwin (c := 528) (by decide) (by decide)]
          omega)
      (fun p h ↦ by
        rcases h with h | ⟨h1, -⟩
        · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange (hbox30 h)
          exact hF1.kept_at (hbM i hi) (hbx _ (.inl (inRange_add (by decide) hi))).1 id
        · exact (hf.trans hF1).stk' h0 (hfr p h1))
      fun l hl i hi h ↦ by
        rcases h with h | ⟨h1, -⟩
        · exact hbG l hl i hi (hbox30 h)
        · exact h0.2.2.2.2.2 l hl i hi (hfr _ h1)
  have h32 : ∀ {p : BitVec 64}, InRange (F + 32#64) 8 p ∨ InRange (F + 16#64) 8 p →
      InRange (F - 8#64) 33896 p ∧ ¬ InRange (F + 536#64) 8 p := fun h ↦ by
    rw [hFwin (c := 32) (by decide) (by decide), hFwin (c := 16) (by decide) (by decide)] at h
    rw [hFwin (c := 536) (by decide) (by decide)]
    exact ⟨hFr.2 (by omega), by omega⟩
  have hF3 : Frame rt σ σ (fun p ↦ InRange A.buf 3640 p ∨ InRange (F + 32#64) 8 p ∨
      InRange (F + 16#64) 8 p) (fun _ ↦ False) s2.data s3.data :=
    Frame.of_heap_writes hF2.2.1 hF2.2.2.1 hF2.2.2.2.2.2.1 hk3
      (fun p hp ↦ hkeep3 p (fun h ↦ hp (.inl h)) (fun h ↦ hp (.inr (.inl h)))
        fun h ↦ hp (.inr (.inr h)))
      (fun p h ↦ by
        rcases h with h | h
        · exact (hbx p (.inr h)).1
        · exact hnoF p (h32 h).1 (h32 h).2)
      (fun p h ↦ by
        rcases h with h | h
        · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange h
          exact hk2 _ (hF1.kept_at (hbufM i hi) (hbx _ (.inr (inRange_add (by decide) hi))).1 id)
        · exact hk2 _ ((hf.trans hF1).stk' h0 (hfr p (h32 h).1)))
      fun l hl i hi h ↦ by
        rcases h with h | h
        · exact hbufG l hl i hi h
        · exact h0.2.2.2.2.2 l hl i hi (hfr _ (h32 h).1)
  -- What the reductions keep of the frame.
  have hk3F : ∀ p, InRange (F - 8#64) 33896 p → ¬ InRange (F + 32#64) 8 p →
      ¬ InRange (F + 16#64) 8 p → s3.data.dmem.get? p = s2.data.dmem.get? p :=
    fun p hp h1 h2 ↦ hkeep3 p (fun h ↦ (hbx p (.inr h)).2.1 (hfr p hp)) h1 h2
  have hw3 : ∀ {o v : Nat}, (240 ≤ o ∧ o + 8 ≤ 256 ∨ 464 ≤ o ∧ o + 8 ≤ 472) →
      WordAt st.data.dmem (F + BitVec.ofNat 64 o) 8 v →
      WordAt s3.data.dmem (F + BitVec.ofNat 64 o) 8 v := fun {o v} ho hv ↦ by
    have h2 := hw2 (o := o) (by omega) (hwk1 (by omega) (by omega) (by omega) (by omega) hv)
    refine h2.of_agree fun i hi ↦ ?_
    have := hFo (o := o) (i := i) (by omega)
    refine hk3F _ (hFr.2 (by omega)) ?_ ?_
    · rw [hFwin (c := 32) (by decide) (by decide)]; omega
    · rw [hFwin (c := 16) (by decide) (by decide)]; omega
  refine ⟨hpc3, (hreg3 .rsp (by simp)).trans hrsp2', hrdi3, ?_, hr133, hr143, ?_,
    hdf3.trans hdf2, ?_, htot3, hw3 (o := 240) (by decide) hfc240, hw3 (o := 248) (by decide) hstop,
    hw3 (o := 464) (by decide) hs464, fun i hi ↦ ?_⟩
  · rw [hr123, (hw2 (o := 464) (by decide) hs1).2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [hreg3 .rbp (by simp), hrbp2, hreg1 .rbp (by simp)]
  · refine ((hF1.trans hF2).trans hF3).mono (fun p h ↦ ?_) fun _ h ↦ ?_
    · rcases h with ((h | h) | h | ⟨h, -⟩) | h | h
      · exact .inl h
      · exact .inr (.inl (by unfold InRange at h ⊢; omega))
      · exact .inr (.inl h)
      · exact .inl (hfr p h)
      · exact .inr (.inr h)
      · exact .inl (hfr p (h32 h).1)
    · rcases h with ((h | h) | h) | h <;> exact h
  · have hl : maskBytes.length = 64 := rfl
    have := hFo (o := 3680) (i := i) (by omega)
    rw [hk3F _ (hFr.2 (by omega)) (by rw [hFwin (c := 32) (by decide) (by decide)]; omega)
      (by rw [hFwin (c := 16) (by decide) (by decide)]; omega),
      hkS _ (by unfold StageKeep; rw [hFwin (c := 3680) (by decide) (by decide)]; omega)]
    exact hmask1 i hi

omit [Host] in
/-- **`skipTask`, unfolded**: `SkipBlock::run` on the task's block, and each total's two `add_mul`s. -/
theorem skipTask_eq (Wt : Layer.LayerWitness) (step : ℕ) (blocks : ℕ → ℕ → ℕ → BitVec 64)
    (gs : ℕ → ℕ → BitVec 64) (mst : SkipBlock × (ℕ → ℕ → BitVec 64)) (t : ℕ) :
    (skipTask Wt step blocks gs mst t).1 =
        mst.1.run embedR (blocks ((Wt.rounds step).getD (t / Wt.written) 0) (t % Wt.written)) ∧
      ∀ i < 65, (skipTask Wt step blocks gs mst t).2 i =
        addMul 4 3 (addMul 4 3 (mst.2 i)
          (getW (mst.1.run embedR (blocks ((Wt.rounds step).getD (t / Wt.written) 0)
            (t % Wt.written))) (slot 0 i)) (gs (2 * taskRow Wt.written Wt.shape.nBlocks t)))
          (getW (mst.1.run embedR (blocks ((Wt.rounds step).getD (t / Wt.written) 0)
            (t % Wt.written))) (slot 1 i)) (gs (2 * taskRow Wt.written Wt.shape.nBlocks t + 1)) := by
  refine ⟨rfl, fun i hi ↦ ?_⟩
  simp only [skipTask, show List.range 2 = [0, 1] from rfl, List.foldl_cons, List.foldl_nil, hi,
    ↓reduceIte, taskRow, Nat.add_zero, Nat.mul_add]

/-- **The claim's tasks** from `t` to `stop` (`b44` to `b135`), from Closure1's entry `m0` and the
state `s0` at the first task's `b44`: each a `task_step`. The tasks' memory (`TaskEnv`) holds at
`s0`; at the task `t`, after a run from `s0` writing `m0`'s stack, the sums and the totals, RSP `F`,
RDI `t`, R12 the slot, R13 the task closure, R14 `F + 3816`, RBP `rbp0`, the frame's words, the
totals the model's state `mst`'s. A stop, or `b135` with the totals `skipTask`'s over the tasks
`t` to `stop`. -/
theorem claim_loop (hp : Placed code k) {rt : Runtime} {S S' j : Nat}
    (hms : MemsetC C rt S') {WitInv : DataMem → Prop} {WitFp : BitVec 64 → Prop}
    {blocks : ℕ → ℕ → ℕ → BitVec 64} {A : TaskAddrs} {Wt : Layer.LayerWitness} {step nG : Nat}
    {ws : ℕ → Array (BitVec 64)} {gs : ℕ → ℕ → BitVec 64} {F rbp0 : BitVec 64} {stopN : Nat}
    {Has : ℕ → ℕ → Prop} (hlay : LayerHasW C S' A.wit WitInv WitFp Has blocks)
    (hhas : ∀ s < (Wt.rounds step).length, ∀ g < Wt.written, Has ((Wt.rounds step).getD s 0) g) (hwfr : WitFrame WitInv WitFp)
    (hstg : StageSpecW C k) {σ0 σ : RtState} {m0 : MachineData} {W : BitVec 64 → Prop}
    (h0 : RtPre rt S σ0 m0) {s0 : MachineState} (hf0 : Frame rt σ0 σ W (fun _ ↦ False) m0 s0.data)
    (hj : (F - 8#64).toNat + j = (rspOf m0).toNat) (hS : S' + j ≤ S)
    (hfr : ∀ p, InRange (F - 8#64) 33896 p → scratchRet m0 S p)
    (hfrN : (F - 8#64).toNat + 33896 ≤ 2 ^ 64) (hal : F.toNat % 32 = 0)
    (hE : TaskEnv A Wt.written Wt.shape.nBlocks (Wt.rounds step).length nG
      (fun s ↦ (Wt.rounds step).getD s 0) ws gs WitInv WitFp s0.data.dmem)
    (hw : TaskWrap A (Wt.rounds step).length nG)
    (hFp : ∀ p, TaskFp A (Wt.rounds step).length nG WitFp p → ¬ σ.own p ∧ ¬ scratchRet m0 S p ∧
      ¬ InRange A.box 30016 p ∧ ¬ InRange A.buf 3640 p)
    (hbx : ∀ p, InRange A.box 30112 p ∨ InRange A.buf 3640 p →
      ¬ σ.own p ∧ ¬ scratchRet m0 S p ∧ ¬ WitFp p)
    (hbW : ∀ c < 3, Apart A.box 30112 (A.wb c) 12800)
    (hcB : ∀ p, SkipConstFp p → ¬ InRange A.box 30112 p)
    (hbb : Apart A.box 30112 A.buf 3640) (hbAl : A.box.toNat % 32 = 0)
    (hbG : GotApart A.box 30112) (hbufG : GotApart A.buf 3640)
    (hbM : Mapped s0.data.dmem A.box 30112) (hbufM : Mapped s0.data.dmem A.buf 3640)
    (hstopN : stopN ≤ (Wt.rounds step).length * Wt.written) (hstop64 : stopN < 2 ^ 64)
    (hrows : ∀ t < stopN, 2 * taskRow Wt.written Wt.shape.nBlocks t + 1 < nG)
    (hCm : ∀ p, scratchRet m0 S p → C.Rd p ∧ C.Wr p)
    (hCb : ∀ p, InRange A.box 30112 p → C.Rd p ∧ C.Wr p) (hCt : ∀ p, InRange A.buf 3640 p → C.Rd p ∧ C.Wr p)
    (hCr : ∀ p, TaskFp A (Wt.rounds step).length nG WitFp p → C.Rd p) (hCG : ∀ p, InRange (gotAddr "memset") 8 p → C.Rd p) :
    ∀ n t (st : MachineState) (mst : SkipBlock × (ℕ → ℕ → BitVec 64)), stopN = t + n + 1 →
      mst.1.weights = ws → st.pc = Host.addrOf (k + b44Offset) → rspOf st.data = F →
      reg st.data .rdi = BitVec.ofNat 64 t → reg st.data .r12 = A.slot →
      reg st.data .r13 = A.fc → reg st.data .r14 = F + 3816#64 → reg st.data .rbp = rbp0 →
      st.data.df = false →
      Frame rt σ σ (fun p ↦ scratchRet m0 S p ∨ InRange A.box 30016 p ∨ InRange A.buf 3640 p)
        (fun _ ↦ False) s0.data st.data →
      (∀ i < 65, TotAt st.data.dmem A.buf i (mst.2 i)) →
      WordAt st.data.dmem (F + 240#64) 8 A.fc.toNat →
      WordAt st.data.dmem (F + 248#64) 8 (BitVec.ofNat 64 stopN).toNat →
      WordAt st.data.dmem (F + 464#64) 8 A.slot.toNat →
      BytesAt st.data.dmem (F + 3680#64) maskBytes →
      Eventually C.tr (fun st' ↦
        st'.pc = Host.addrOf (k + b135Offset) ∧ rspOf st'.data = F ∧ reg st'.data .rbp = rbp0 ∧
        st'.data.df = false ∧
        Frame rt σ σ (fun p ↦ scratchRet m0 S p ∨ InRange A.box 30016 p ∨ InRange A.buf 3640 p)
          (fun _ ↦ False) s0.data st'.data ∧
        ∀ i < 65, TotAt st'.data.dmem A.buf i
          (((List.range' t (n + 1)).foldl (skipTask Wt step blocks gs) mst).2 i)) st := by
  intro n
  induction n with
  | zero =>
    intro t st mst hn hmw hpc hrsp hrdi hr12 hr13 hr14 hrbp hdf hFl htot hfc hstop hs hmask
    have hE' : TaskEnv A Wt.written Wt.shape.nBlocks (Wt.rounds step).length nG
        (fun s ↦ (Wt.rounds step).getD s 0) mst.1.weights gs WitInv WitFp st.data.dmem := by
      rw [hmw]
      exact hE.congr hw hwfr fun p hp hm ↦ hFl.get_eq (hFp p hp).1 (fun h ↦ by
        rcases h with h | h | h
        exacts [(hFp p hp).2.1 h, (hFp p hp).2.2.1 h, (hFp p hp).2.2.2 h]) id hm
    refine (task_step hp hms hlay hhas hwfr hstg h0
      ((hf0.trans hFl).mono (fun _ h ↦ h) fun _ h ↦ h.elim id id) hpc hrsp hj hS hfr hfrN hal hE' hw hFp hbx hbW hcB hbb
      hbAl hbG hbufG (fun i hi ↦ hFl.kept_at (hbM i hi) (hbx _ (.inl (inRange_add (by decide) hi))).1 id) (fun i hi ↦ hFl.kept_at (hbufM i hi) (hbx _ (.inr (inRange_add (by decide) hi))).1 id) hr13 hr12
      hr14 hrdi (by omega) (by omega) (hrows t (by omega)) hfc hstop hs hmask htot hdf hCm hCb hCt hCr hCG).monoR
      fun s' h ↦ ?_
    obtain ⟨hpc', hrsp', -, -, -, -, hrbp', hdf', hF', htot', -⟩ := h
    refine ⟨by rw [hpc']; simp [hn], hrsp', hrbp'.trans hrbp, hdf',
      (hFl.trans hF').mono (fun p h ↦ h.elim id id) (fun _ h ↦ h.elim id id), fun i hi ↦ ?_⟩
    show TotAt s'.data.dmem A.buf i ((skipTask Wt step blocks gs mst t).2 i)
    rw [(skipTask_eq Wt step blocks gs mst t).2 i hi]
    exact htot' i hi
  | succ n ih =>
    intro t st mst hn hmw hpc hrsp hrdi hr12 hr13 hr14 hrbp hdf hFl htot hfc hstop hs hmask
    have hE' : TaskEnv A Wt.written Wt.shape.nBlocks (Wt.rounds step).length nG
        (fun s ↦ (Wt.rounds step).getD s 0) mst.1.weights gs WitInv WitFp st.data.dmem := by
      rw [hmw]
      exact hE.congr hw hwfr fun p hp hm ↦ hFl.get_eq (hFp p hp).1 (fun h ↦ by
        rcases h with h | h | h
        exacts [(hFp p hp).2.1 h, (hFp p hp).2.2.1 h, (hFp p hp).2.2.2 h]) id hm
    refine (task_step hp hms hlay hhas hwfr hstg h0
      ((hf0.trans hFl).mono (fun _ h ↦ h) fun _ h ↦ h.elim id id) hpc hrsp hj hS hfr hfrN hal hE' hw hFp hbx hbW hcB hbb
      hbAl hbG hbufG (fun i hi ↦ hFl.kept_at (hbM i hi) (hbx _ (.inl (inRange_add (by decide) hi))).1 id) (fun i hi ↦ hFl.kept_at (hbufM i hi) (hbx _ (.inr (inRange_add (by decide) hi))).1 id) hr13 hr12
      hr14 hrdi (by omega) (by omega) (hrows t (by omega)) hfc hstop hs hmask htot hdf hCm hCb hCt hCr hCG).bindR
      fun s' h ↦ ?_
    obtain ⟨hpc', hrsp', hrdi', hr12', hr13', hr14', hrbp', hdf', hF', htot', hfc',
      hstop', hs', hmask'⟩ := h
    have hne : BitVec.ofNat 64 (t + 1) ≠ BitVec.ofNat 64 stopN := fun h ↦ by
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt hstop64] at this
      omega
    refine (ih (t + 1) s' (skipTask Wt step blocks gs mst t) (by omega)
      (by rw [(skipTask_eq Wt step blocks gs mst t).1, run_weights, hmw])
      (by rw [hpc']; simp [hne]) hrsp' hrdi' hr12' hr13' hr14' (hrbp'.trans hrbp) hdf'
      ((hFl.trans hF').mono (fun p h ↦ h.elim id id) (fun _ h ↦ h.elim id id))
      (fun i hi ↦ by rw [(skipTask_eq Wt step blocks gs mst t).2 i hi]; exact htot' i hi)
      hfc' hstop' hs' hmask').monoR fun s'' h ↦ ?_
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    rw [show List.range' t (n + 1 + 1) = t :: List.range' (t + 1) (n + 1) from rfl, List.foldl_cons]
    exact ⟨h1, h2, h3, h4, h5, h6⟩

omit [Host] in
/-- Two bytes `b0`, `b1` in memory, as a word. -/
theorem wordOf_two {d : DataMem} {a : BitVec 64} {b0 b1 : UInt8} (h : BytesAt d a [b0, b1]) :
    wordOf d a 2 = b0.toNat + b1.toNat * 256 := by
  unfold wordOf
  rw [show List.range 2 = [0, 1] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [h 0 (by simp), h 1 (by simp)]
  simp

omit [Host] in
/-- `b43`'s masks: the bytes of the broadcast words. -/
theorem mask_bytes : ∀ i (h : i < 64), Sym.byteOf (if i < 32 then 0xff00ff00ff00ff00#64
    else 0x00ff00ff00ff00ff#64) (i % 8) = maskBytes[i]'(show i < 64 from h) := by decide

omit [Host] in
theorem frame_alignAt [Kraken.Labels] {env : Env} {F : BitVec 64} {o : Nat}
    (hb : env.base 0 = F - 8#64) (hF8 : (F - 8#64).toNat + 8 = F.toNat) (hal : F.toNat % 32 = 0)
    (hN : (F - 8#64).toNat + 33896 ≤ 2 ^ 64) (ho : o < 33896) (ho32 : o % 32 = 8) :
    ((alignFactAt 0 o 32).1.eval env).toNat < 1 := by
  simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64, hb]
  rw [BitVec.ofInt_natCast, BitVec.toNat_and,
    show (BitVec.ofNat 64 (32 - 1)).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    toNat_add_ofNat _ _ (by omega)]
  omega

/-- **The claim's start** (`b43`): the masks at `F + 3680` from `.LCPI236_10` and `.LCPI236_5`,
the slot (R12) at `F + 464`, the task closure (R13) at `F + 240`, R14 `F + 3816`; on to `b44`, the
other registers and the direction flag kept, memory kept but for those words. -/
theorem claim_start (hp : Placed code k) {F : BitVec 64} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b43Offset)) (hrsp : rspOf st.data = F)
    (hfrM : Mapped st.data.dmem (F - 8#64) 33896) (hfrN : (F - 8#64).toNat + 33896 ≤ 2 ^ 64)
    (hal : F.toNat % 32 = 0)
    (h5 : BytesAt st.data.dmem (addrOf (lcpi 5)) [255, 0]) (hN5 : NoWrap (addrOf (lcpi 5)) 2)
    (h10 : BytesAt st.data.dmem (addrOf (lcpi 10)) [0, 255]) (hN10 : NoWrap (addrOf (lcpi 10)) 2)
    (hap5 : Apart (F - 8#64) 33896 (addrOf (lcpi 5)) 2)
    (hap10 : Apart (F - 8#64) 33896 (addrOf (lcpi 10)) 2)
    (hCF : ∀ p, InRange (F - 8#64) 33896 p → C.Rd p ∧ C.Wr p) (hC5 : ∀ p, InRange (addrOf (lcpi 5)) 2 p → C.Rd p)
    (hC10 : ∀ p, InRange (addrOf (lcpi 10)) 2 p → C.Rd p) :
    Eventually C.tr (fun st' ↦ st'.pc = Host.addrOf (k + b44Offset) ∧
      rspOf st'.data = F ∧ reg st'.data .r14 = F + 3816#64 ∧
      (∀ r, r ≠ .r14 → r ≠ .rsp → reg st'.data r = reg st.data r) ∧ st'.data.df = st.data.df ∧
      Kept st.data.dmem st'.data.dmem ∧
      (∀ p, ¬ InRange (F + 240#64) 8 p → ¬ InRange (F + 464#64) 8 p →
        ¬ InRange (F + 3680#64) 64 p → st'.data.dmem.get? p = st.data.dmem.get? p) ∧
      WordAt st'.data.dmem (F + 240#64) 8 (reg st.data .r13).toNat ∧
      WordAt st'.data.dmem (F + 464#64) 8 (reg st.data .r12).toNat ∧
      BytesAt st'.data.dmem (F + 3680#64) maskBytes) st := by
  have hz : ∀ n : Nat, BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := fun n ↦ BitVec.ofInt_natCast 64 n
  have hF8 : (F - 8#64).toNat + 8 = F.toNat := by bv_omega
  let env : Env := { Env.ofMachine st.data [(F - 8#64, 33896), (addrOf (lcpi 5), 2),
    (addrOf (lcpi 10), 2)] with roRegions := [1, 2] }
  have hmB : ∀ {a : BitVec 64} {b0 b1 : UInt8}, BytesAt st.data.dmem a [b0, b1] →
      Mapped st.data.dmem a 2 := fun h i hi ↦ by rw [h i hi]; rfl
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨hfrM, show NoWrap (F - 8#64) 33896 from hfrN⟩, ⟨hmB h5, hN5⟩,
      ⟨hmB h10, hN10⟩, trivial⟩ ?_
    intro r r' b b' n n' hro hne h1 h2
    have hr : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr0 : r = 0 := by simp only [env, List.mem_cons, List.not_mem_nil] at hro; omega
    subst hr0
    simp only [env, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;>
      simp only [env, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at h2 <;> obtain ⟨rfl, rfl⟩ := h2
    · exact hap5
    · exact hap10
  have hb0 : env.base 0 = F - 8#64 := rfl
  have hm : Match env t43S st.data := by
    have hm0 := match_ofMachine_ro (m := st.data)
      (regions := [(F - 8#64, 33896), (addrOf (lcpi 5), 2), (addrOf (lcpi 10), 2)])
      (vars := fun _ ↦ 0) (ret := 0) (ro := [1, 2]) (sregions := [33896, 2, 2])
      (known := [(.rsp, .ptr 0 8)]) (labels := [(".LCPI236_5", 1), (".LCPI236_10", 2)])
      (bounds := []) (aliases := []) ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, rfl, trivial⟩
      trivial trivial
    · exact (hm0.withBound (frame_alignAt hb0 hF8 hal hfrN (by decide) (by decide))).withBound
        (frame_alignAt hb0 hF8 hal hfrN (by decide) (by decide))
    show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
    rw [show BitVec.ofInt 64 8 = 8#64 from hz 8, BitVec.sub_add_cancel]
    exact hrsp
  obtain ⟨hx, hmem, hr1312, hmask, hr14, hrsp43, hk⟩ := t43_out
  refine exec_atC (b43_in_code.trans hp.1 (by decide)) t43.run hwf
    (fun _ h ↦ by rw [hx] at h; cases h) (envIn_regs ⟨⟨wr_all (fun p h ↦ (hCF p h).1) (Nat.le_refl _) (by decide), .inr (wr_all (fun p h ↦ (hCF p h).2) (Nat.le_refl _) (by decide))⟩,
      ⟨wr_all hC5 (Nat.le_refl _) (by decide), .inl (by simp [env])⟩, ⟨wr_all hC10 (Nat.le_refl _) (by decide), .inl (by simp [env])⟩, trivial⟩) hpc hm fun s1 hm1 hpc1 ↦ .done _ ?_
  rw [hx] at hpc1
  have hreg : ∀ {r : Reg64} {v : Sym}, t43.out.reg r = some v → reg s1.data r = v.eval env :=
    fun h ↦ hm1.regs _ _ h
  have hW : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 33896 →
      (∀ i < 8, findWrite 0 (o + i) t43.out.mem = some (v, i)) →
      WordAt s1.data.dmem (F - 8#64 + BitVec.ofNat 64 o) 8 (v.eval env).toNat :=
    fun ho h ↦ ProverX64V3Clmul.Pool.GPowers.wordAt_of_bytesAt
      (hm1.bytesAt_write (r := 0) (o := _) (n := 8) rfl ho h)
  have hl5 : env.load 1 0 2 = 255#64 := by
    rw [load_eq_wordOf, show env.base 1 + BitVec.ofNat 64 0 = addrOf (lcpi 5) by
      rw [BitVec.add_zero]; rfl, wordOf_two (show BytesAt env.mem0 _ _ from h5)]; rfl
  have hl10 : env.load 2 0 2 = 65280#64 := by
    rw [load_eq_wordOf, show env.base 2 + BitVec.ofNat 64 0 = addrOf (lcpi 10) by
      rw [BitVec.add_zero]; rfl, wordOf_two (show BytesAt env.mem0 _ _ from h10)]; rfl
  have hbc1 : (bcS 1).eval env = 0x00ff00ff00ff00ff#64 := by
    simp only [bcS, Sym.eval, hl5]; decide
  have hbc2 : (bcS 2).eval env = 0xff00ff00ff00ff00#64 := by
    simp only [bcS, Sym.eval, hl10]; decide
  have e240 : F + 240#64 = F - 8#64 + BitVec.ofNat 64 248 := by bv_omega
  have e464 : F + 464#64 = F - 8#64 + BitVec.ofNat 64 472 := by bv_omega
  have e3680 : F + 3680#64 = F - 8#64 + BitVec.ofNat 64 3688 := by bv_omega
  refine ⟨hpc1.trans (by rw [Nat.add_assoc, b43_next]), ?_, ?_, fun r h1 h2 ↦ ?_, hm1.df,
    hm1.kept_ro hwf, fun p h1 h2 h3 ↦ ?_, ?_, ?_, fun i hi ↦ ?_⟩
  · show reg s1.data .rsp = F
    rw [hreg hrsp43]
    show F - 8#64 + BitVec.ofInt 64 8 = F
    rw [show BitVec.ofInt 64 8 = 8#64 from hz 8, BitVec.sub_add_cancel]
  · rw [hreg hr14]
    show F - 8#64 + BitVec.ofInt 64 3824 = F + 3816#64
    rw [show BitVec.ofInt 64 3824 = 3824#64 from hz 3824]
    bv_omega
  · rw [hreg (hk r (mem_allRegs r) (by
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨bne_of_ne h1, bne_of_ne h2⟩))]
    rfl
  · refine sameOutside_of_match hwf hm1 rfl rfl (fun w hw ↦ (hmem w hw).1) p fun ⟨w, hw, hw1, hw2⟩ ↦ ?_
    rw [e240, inRange_win (by omega) (by decide)] at h1
    rw [e464, inRange_win (by omega) (by decide)] at h2
    rw [e3680, inRange_win (by omega) (by decide)] at h3
    rcases (hmem w hw).2 with ⟨ho, hn⟩ | ⟨ho, hn⟩ | ⟨ho, hn⟩ <;> omega
  · rw [e240]
    exact hW (by decide) fun i hi ↦ (hr1312 i hi).1
  · rw [e464]
    exact hW (by decide) fun i hi ↦ (hr1312 i hi).2
  · have hl : maskBytes.length = 64 := rfl
    have hi' : i < 64 := by rw [← hl]; exact hi
    by_cases h32 : i < 32
    · have hw := hm1.bytesAt_write (r := 0) (o := 3688 + 8 * (i / 8)) (n := 8) rfl (by omega)
        fun b hb ↦ (hmask (i / 8) (by omega) b hb).1
      have := hw (i % 8) (by simp; omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 3688 + 8 * (i / 8) + i % 8 = 3688 + i by omega,
        BitVec.ofNat_add, ← BitVec.add_assoc, ← e3680] at this
      rw [this, List.getElem_map, List.getElem_range, hbc2]
      have := mask_bytes i hi'
      simp only [h32, ↓reduceIte] at this
      rw [this]
      rfl
    · have hw := hm1.bytesAt_write (r := 0) (o := 3720 + 8 * (i / 8 - 4)) (n := 8) rfl (by omega)
        fun b hb ↦ (hmask (i / 8 - 4) (by omega) b hb).2
      have := hw (i % 8) (by simp; omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add,
        show 3720 + 8 * (i / 8 - 4) + i % 8 = 3688 + i by omega,
        BitVec.ofNat_add, ← BitVec.add_assoc, ← e3680] at this
      rw [this, List.getElem_map, List.getElem_range, hbc1]
      have := mask_bytes i hi'
      simp only [h32, ↓reduceIte] at this
      rw [this]
      rfl

end

end ProverX64V3Clmul.KeccakGkr.Skip
