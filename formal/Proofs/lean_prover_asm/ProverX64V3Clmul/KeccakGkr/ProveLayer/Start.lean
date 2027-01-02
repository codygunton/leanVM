module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Setup
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.SkipInline
import ProverAsm.Heavy

/-!
# `prove_layer` at the start of `skip_sums`' dispatch (x86-64)

`SkipStart` is all that the caller holds at directive `2425`, for the inline path: the dispatch's
context (`HeadInv`), the caller's bytes `X`, the words of the frame that the phase reads, and the
model's inputs in memory.

- `HeadInv.move`: the dispatch's context after a stretch that keeps the caller's bytes.
- `start_run`: from `SkipStart` to the dispatch's head, with what the dispatch asks there
  (`AtHeadK`, `SkipSite`), or a stop.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Skip

@[expose] public section

/-- **Closure1's environment** in `prove_layer`'s frame: the slots at `p`, the weights `W`, the rounds
`R`, the witness `q`, the groups `G`. -/
def skipE [Kraken.Labels] (c : DispCtx) (p W R q G : BitVec 64) : SkipEnv where
  env := c.base + BitVec.ofNat 64 1152
  view := c.base + BitVec.ofNat 64 11472
  run := c.base + BitVec.ofNat 64 3024
  initS := c.base + BitVec.ofNat 64 1264
  fold := c.base + BitVec.ofNat 64 49872
  slots := p
  weights := W
  writtenP := c.base + BitVec.ofNat 64 1800
  nbP := c.base + BitVec.ofNat 64 1024
  layer := c.base + BitVec.ofNat 64 1104
  rounds := R
  wit := q
  groupsV := c.base + BitVec.ofNat 64 2448
  groups := G
  tlsIndex := addrOf workerIdTlsIndexLabel
  cell := c.X.cell

/-- **The job's bytes outside the frame and the slots**: the weights, the rounds, the groups,
`WORKER_ID` and its `tls_index`, Closure1's constants, the witness's bytes. -/
def SkipX [Kraken.Labels] (c : DispCtx) (M : SkipModel) (WitFp : BitVec 64 → Prop) (W R G : BitVec 64)
    (p : BitVec 64) : Prop :=
  InRange (addrOf workerIdTlsIndexLabel) 16 p ∨ InRange c.X.cell 8 p ∨ InRange W (24 * M.ws.size) p ∨
    InRange R (8 * (M.W.rounds M.step).length) p ∨ InRange G (24 * M.nGroups) p ∨ SkipConstFp p ∨ WitFp p

/-- **What the caller holds at `2425`** (`prove_layer` before the job's closures are built). -/
structure SkipStart [Kraken.Labels] (c : DispCtx) (X : BitVec 64 → Prop) (M : SkipModel)
    (WitInv : DataMem → Prop) (WitFp : BitVec 64 → Prop) (W R q G : BitVec 64) (lg : Nat) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop where
  /-- The dispatch's context: the frame and the stack below it, the runtime, `TOPOLOGY`, `IN_TASK`
  clear, `WORKER_ID`, the pool between two dispatches, the workers' scratches, the job's vtable. -/
  head : HeadInv skipK c σ lines m
  rsp : rspOf m = c.base + 16#64
  df : m.df = false
  /-- The caller's bytes: off the stack, data memory, none the runtime's. -/
  xOff : ∀ p, X p → ¬ skipK.Stk c p ∧ (m.dmem.get? p).isSome ∧ ¬ σ.own p
  /-- They hold the dispatch's shared bytes, the scratches' cells, the threads' words, the vtable's slot. -/
  shX : ∀ p, c.X.Shared lines m.dmem p → X p
  cellX : ∀ i < c.X.T, ∀ p, InRange (scratchCell (c.X.tbs i) c.X.off) scratchCellBytes p → X p
  wordX : ∀ i < c.X.T, ∀ p, ThreadWord c.X.tbs i p → X p
  /-- A scratch's cell is not `IN_TASK` and none of the pool's memory. -/
  cellOff : ∀ i < c.X.T, ∀ p, InRange (scratchCell (c.X.tbs i) c.X.off) scratchCellBytes p →
    p ≠ c.X.it ∧ ¬ PoolMem c.X.p c.X.wp c.X.T m.dmem p
  /-- A worker's `WORKER_ID` is not `IN_TASK` and none of the pool's memory. -/
  idOff : ∀ p, IdMem c.X.T c.X.tbs p → p ≠ c.X.it ∧ ¬ PoolMem c.X.p c.X.wp c.X.T m.dmem p
  vtX : ∀ i < 8, X (addrOf skipK.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)
  /-- `IN_TASK`'s address, in the frame's word at `24(%rsp)`. -/
  itW : WordAt m.dmem (c.base + BitVec.ofNat 64 40) 8 c.X.it.toNat
  /-- The frame's words that the closures are built from. -/
  pre : SetupPre c X q W lg M.W.written (M.W.rounds M.step).length M.ws.size c.X.T m
  roundsW : WordAt m.dmem (c.base + BitVec.ofNat 64 1112) 8 R.toNat
  groupsW : WordAt m.dmem (c.base + BitVec.ofNat 64 2456) 8 G.toNat ∧
    WordAt m.dmem (c.base + BitVec.ofNat 64 2464) 8 (BitVec.ofNat 64 M.nGroups).toNat
  /-- The job's bytes are the caller's, off what the dispatch writes, the scratches and the GOT. -/
  jobX : ∀ p, SkipX c M WitFp W R G p → X p ∧ p ≠ c.X.it ∧
    ¬ PoolMem c.X.p c.X.wp c.X.T m.dmem p ∧ GotApart p 1 ∧
      ∀ i < c.X.T, ¬ InScratch (scratchCell (c.X.tbs i) c.X.off) (lines i) p
  tls : WordAt m.dmem (addrOf workerIdTlsIndexLabel + 8#64) 8 0
  weights : ∀ j < M.ws.size, WordsAt m.dmem (W + BitVec.ofNat 64 (24 * j)) 3 (M.ws.getD j fun _ ↦ 0)
  rounds : WordsAt m.dmem R (M.W.rounds M.step).length fun s ↦ BitVec.ofNat 64 ((M.W.rounds M.step).getD s 0)
  groups : ∀ n < M.nGroups, WordsAt m.dmem (G + BitVec.ofNat 64 (24 * n)) 3 (M.gs n)
  wit : WitInv m.dmem
  consts : SkipConstsAt m.dmem
  noWrap : NoWrap (addrOf workerIdTlsIndexLabel) 16 ∧ NoWrap W (24 * M.ws.size) ∧
    NoWrap R (8 * (M.W.rounds M.step).length) ∧ NoWrap G (24 * M.nGroups) ∧ NoWrap c.X.cell 8
  /-- The model's numbers. -/
  threads : M.T = c.X.T
  nBlocks : M.W.shape.nBlocks = 2 ^ lg / 512
  tasks : M.tasks < 2 ^ 64 ∧ M.W.written < 2 ^ 64
  enough : 1600 ≤ M.ws.size
  writtenLe : M.W.written ≤ M.W.shape.nBlocks
  rowsIn : 2 * (M.W.shape.nBlocks * (M.W.rounds M.step).length) ≤ M.nGroups

end

public section

section
variable [Kraken.Labels] {c : DispCtx} {r : Nat} {X : BitVec 64 → Prop} {dr : List (Nat × Nat)}
  {m0 m : MachineData} {σ σ' : RtState} {lines : Nat → BitVec 64 × Nat}

/-- The dispatch's shared bytes are the same where the caller's bytes are kept. -/
theorem shared_iff (hX : ∀ p, c.X.Shared lines m0.dmem p → X p)
    (hk : ∀ p, X p → m.dmem.get? p = m0.dmem.get? p) (p : BitVec 64) :
    c.X.Shared lines m.dmem p ↔ c.X.Shared lines m0.dmem p := by
  have hpm : ∀ p, PoolMem c.X.p c.X.wp c.X.T m.dmem p ↔ PoolMem c.X.p c.X.wp c.X.T m0.dmem p :=
    poolMem_congr_of fun hT q hq ↦ hk q (hX q (.inl (.inl ⟨hT, hT, .inr (.inl hq)⟩)))
  unfold DispPool.Shared DispPool.W
  rw [hpm]

/-- **The dispatch's context after a stretch** that keeps the caller's bytes `X`, on a runtime whose new live
blocks are off them. -/
theorem headInv_move (hI : HeadInv skipK c σ lines m0) (L : LSt c r X dr m0 σ' m)
    (hX : ∀ p, c.X.Shared lines m0.dmem p → X p)
    (hcell : ∀ i < c.X.T, ∀ p, InRange (scratchCell (c.X.tbs i) c.X.off) scratchCellBytes p → X p)
    (hword : ∀ i < c.X.T, ∀ p, ThreadWord c.X.tbs i p → X p)
    (hvt : ∀ i < 8, X (addrOf skipK.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i))
    (hth : SameThreads σ σ') (hlive : ∀ i < c.X.T, lineBlock (lines i) ∈ σ.live → lineBlock (lines i) ∈ σ'.live)
    (hnew : ∀ b ∈ σ'.live, b ∈ σ.live ∨ ∀ p, InRange b.1 b.2 p → ¬ X p) :
    HeadInv skipK c σ' lines m := by
  have hsh := shared_iff hX fun p hp ↦ (L.keep p hp).1
  have hfix : ∀ p, c.X.Fixed m.dmem p → c.X.Fixed m0.dmem p := fun p hp ↦ by
    have hpm : ∀ p, PoolMem c.X.p c.X.wp c.X.T m.dmem p ↔ PoolMem c.X.p c.X.wp c.X.T m0.dmem p :=
      poolMem_congr_of fun hT q hq ↦ (L.keep q (hX q (.inl (.inl ⟨hT, hT, .inr (.inl hq)⟩)))).1
    unfold DispPool.Fixed at hp ⊢
    rwa [hpm] at hp
  refine ⟨L.fr, fun q hq ↦ (L.stk q hq).1, fun q hq hs ↦ L.off q (hX q ((hsh q).mp hs)) hq,
    fun q hq ↦ (L.stk q hq).2.1, fun l hl i hi hs ↦ gotApart_ne (L.stk _ hs).2.2 hl hi rfl, L.rt,
    hI.pub.of_agree (fun q hq ↦ (L.keep q (hX q (.inr hq))).1) (L.keep _ (hX _ (shared_it rfl))).2.2,
    fun hT ↦ (hI.pool hT).of_agree hT (fun q hq ↦ (L.keep q (hX q (hq.elim (fun h ↦ .inl (.inl ⟨hT, h⟩))
      fun h ↦ .inr (.inl h)))).1) fun q hq ↦ (L.keep q (hX q (.inl (.inl ⟨hT, hq⟩)))).2.2,
    fun i hi ↦ ?_, fun q hq ↦ ⟨(L.keep q (hX q ((hsh q).mp hq))).2.2, (hI.own q ((hsh q).mp hq)).2⟩,
    fun q hq ↦ (L.keep q (hX q ((hsh q).mp hq))).2.1, fun i hi q hq hf ↦ hI.linesApart i hi q hq (hfix q hf),
    ⟨L.wordX hvt hI.vt.1.1, hI.vt.1.2⟩, fun i hi ↦ ⟨(hI.vt.2 i hi).1, fun hs ↦ (hI.vt.2 i hi).2 ((hsh _).mp hs)⟩⟩
  obtain ⟨hsa, hl, hd, hc, ht, hw, hL⟩ := hI.tls i hi
  refine ⟨ScratchAt.congr hsa (fun j hj ↦ ?_) (fun p hp ↦ (L.keep p (hcell i hi p hp)).1),
    fun h0 ↦ hlive i hi (hl h0), hd, fun p hp ↦ ⟨(L.keep p (hcell i hi p hp)).2.2, (hc p hp).2⟩, by rw [hth.1]; exact ht,
    fun p hp ↦ ⟨(L.keep p (hword i hi p hp)).2.1, (L.keep p (hword i hi p hp)).2.2, (hw p hp).2.2⟩,
    fun p hp b hb hin ↦ ?_⟩
  · refine (L.keep _ (hX _ (.inl (.inr (.inr ⟨i, hi, ?_⟩))))).2.1
    exact inRange_of_lt _ hj
  · rcases hnew b hb with h | h
    · exact hL p hp b h hin
    · exact h p hin (hp.elim (hcell i hi p) (hword i hi p))

/-- Closure1's constants where their bytes are kept. -/
theorem skipConsts_congr {d d' : DataMem} (h : SkipConstsAt d) (hag : ∀ p, SkipConstFp p → d'.get? p = d.get? p) :
    SkipConstsAt d' := by
  obtain ⟨hl, hj, hjN⟩ := h
  refine ⟨fun n hn ↦ ⟨fun i hi ↦ ?_, (hl n hn).2⟩, fun t ht j hj4 ↦ ?_, hjN⟩
  · have hNn := (hl n hn).2.1
    unfold NoWrap at hNn
    rw [hag _ (.inl ⟨n, hn, inRange_of_lt _ hi⟩)]
    exact (hl n hn).1 i hi
  · obtain ⟨v, hv, hv'⟩ := hj t ht j hj4
    refine ⟨v, hv.of_agree fun i hi ↦ hag _ (.inr ⟨t, ht, ?_⟩), hv'⟩
    rw [add_add_ofNat]
    exact inRange_of_lt _ (by omega)

/-- Words of the caller's bytes. -/
theorem LSt.wordsX (L : LSt c r X dr m0 σ m) {a : BitVec 64} {n : Nat} {f : ℕ → BitVec 64}
    (hX : ∀ p, InRange a (8 * n) p → X p) (hw : WordsAt m0.dmem a n f) : WordsAt m.dmem a n f := fun j hj ↦
  L.wordX (fun i hi ↦ hX _ (by rw [add_add_ofNat]; exact inRange_of_lt _ (by omega))) (hw j hj)

/-- **The job's bytes** are in the frame's offsets from `1024` to `49904`, or outside the frame. -/
theorem skipRd_cases {M : SkipModel} {WitFp : BitVec 64 → Prop} {W R q G p x : BitVec 64}
    (h : SkipRd (skipE c p W R q G) M WitFp (fun _ ↦ False) x) :
    (∃ j, 1024 ≤ j ∧ j < 49904 ∧ x = c.base + BitVec.ofNat 64 j) ∨ SkipX c M WitFp W R G x := by
  have hf : ∀ {o n : Nat}, 1024 ≤ o → o + n ≤ 49904 → InRange (c.base + BitVec.ofNat 64 o) n x →
      ∃ j, 1024 ≤ j ∧ j < 49904 ∧ x = c.base + BitVec.ofNat 64 j := fun h1 h2 hx ↦ by
    obtain ⟨i, hi, rfl⟩ := Skip.eq_add_of_inRange hx
    exact ⟨_, by omega, by omega, add_add_ofNat ..⟩
  unfold SkipRd at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact .inl (hf (by decide) (by decide) h)
  · exact .inl (hf (by decide) (by decide) h)
  · exact .inl (hf (by decide) (by decide) h)
  · exact .inl (hf (by decide) (by decide) h)
  · exact .inl (hf (by decide) (by decide) h)
  · exact .inl (hf (by decide) (by decide) h)
  · exact .inl (hf (by decide) (by decide) h)
  · exact .inl (hf (by decide) (by decide) h)
  · exact .inl (hf (by decide) (by decide) h)
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))
  · exact h.elim

/-- What the dispatch writes is `IN_TASK`, the call's stack or the pool's memory. -/
theorem dispW_cases (hf : FrameOk skipK c) {d0 : MachineData} {p : BitVec 64} (h : DispW skipK c d0 p) :
    p = c.X.it ∨ (skipK.Stk c p ∧ ∀ j, 1024 ≤ j → j < 74480 → p ≠ c.base + BitVec.ofNat 64 j) ∨
      PoolMem c.X.p c.X.wp c.X.T d0.dmem p := by
  have hN := hf.frame_nw
  have hfr : ∀ {o n : Nat}, o + n ≤ 1024 → InRange (c.base + BitVec.ofNat 64 o) n p →
      skipK.Stk c p ∧ ∀ j, 1024 ≤ j → j < 74480 → p ≠ c.base + BitVec.ofNat 64 j := fun h1 hx ↦ by
    obtain ⟨i, hi, rfl⟩ := Skip.eq_add_of_inRange hx
    rw [add_add_ofNat]
    refine ⟨hf.frame_stack (show _ < 74480 by omega), fun j h2 h3 he ↦ ?_⟩
    have := congrArg BitVec.toNat he
    rw [hf.base_add (show _ < 74480 by omega), hf.base_add (o := j) h3] at this
    omega
  rcases h with h | h | ⟨s, hs, h⟩ | h | h
  · exact .inl h
  · exact .inr (.inl (hfr (o := 0) (n := 16) (by decide) (by rw [BitVec.add_zero]; exact h)))
  · simp only [skipK, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact .inr (.inl (hfr (o := 80) (n := 8) (by decide) h))
    · exact .inr (.inl (hfr (o := 48) (n := 4) (by decide) h))
  · exact .inr (.inr h.2)
  · obtain ⟨h1, h2⟩ := hf.out_stack h
    refine .inr (.inl ⟨h1, fun j _ h3 he ↦ ?_⟩)
    rw [he, hf.base_add (o := j) h3] at h2
    omega

end

section
variable [Host] {k : Nat} {c : DispCtx} {X : BitVec 64 → Prop} {M : SkipModel} {WitInv : DataMem → Prop}
  {WitFp : BitVec 64 → Prop} {W R q G : BitVec 64} {lg : Nat} {σ : RtState} {lines : Nat → BitVec 64 × Nat}

/-- The frame's ranges written from `2425` to the dispatch's head. -/
abbrev stDirty : List (Nat × Nat) := suDirty ++ [(0, 16), (1152, 1168), (5328, 5352), (11472, 11496)]

/-- **At the dispatch's head**, from the caller's `m0`: the caller's bytes kept, the slots a live block of the
runtime's at `p`, and what the dispatch asks. -/
structure AtStart (k : Nat) (c : DispCtx) (X : BitVec 64 → Prop) (M : SkipModel) (WitInv : DataMem → Prop)
    (WitFp : BitVec 64 → Prop) (W R q G : BitVec 64) (σ : RtState) (lines : Nat → BitVec 64 × Nat)
    (m0 : MachineData) (p : BitVec 64) (σ' : RtState) (st : MachineState) : Prop where
  ls : LSt c 16 X stDirty m0 σ' st.data
  head : AtHeadK skipK k c σ' lines M.tasks st
  site : SkipSite skipK c (skipE c p W R q G) M WitInv WitFp (fun _ ↦ False) σ' lines M.tasks st.data
  live : σ'.live = (p, 128 * c.X.T) :: σ.live
  threads : SameThreads σ σ'
  off : ∀ x, InRange p (128 * c.X.T) x → ¬ X x ∧ ¬ skipK.Stk c x ∧ ((m0.dmem.get? x).isSome → σ.own x)
  bytes : WordAt st.data.dmem (c.base + BitVec.ofNat 64 176) 8 (128 * c.X.T)
  cap : WordAt st.data.dmem (c.base + BitVec.ofNat 64 112) 8 c.X.T
  ptr : WordAt st.data.dmem (c.base + BitVec.ofNat 64 208) 8 p.toNat
  r12 : reg st.data .r12 = BitVec.ofNat 64 c.X.T

/-- **From the caller's state at `2425` to the dispatch's head**, or the slots' allocation is refused. -/
theorem start_run (hp : Placed ProverProveLayer.code k) {Si : Nat} (hSi : Si + 8 ≤ c.S)
    (hpm : PosixMemalignSpec c.rt Si) (hwf : WitFrame WitInv WitFp) {st : MachineState}
    (H : SkipStart c X M WitInv WitFp W R q G lg σ lines st.data) (hpc : st.pc = Host.addrOf (k + 2425)) :
    Eventually (step1 Host.exe) (fun st' ↦ StageStop (layerStage k) st st' ∨
      ∃ p σ', AtStart k c X M WitInv WitFp W R q G σ lines st.data p σ' st') st := by
  have hI := H.head
  have hf := hI.fr
  have L0 : LSt c 16 X [(0, 16)] st.data σ st.data :=
    ⟨hf, fun p hp ↦ (H.xOff p hp).1, H.rsp, H.df, rfl, fun p hp ↦ ⟨hI.stkMapped p hp, hI.stkOwn p hp,
      fun l hl i hi hin ↦ hI.stkGot l hl i hi (by
        have : gotAddr l + BitVec.ofNat 64 i = p := by unfold InRange at hin; bv_omega
        exact this ▸ hp)⟩, hI.rt, fun p hp ↦ ⟨rfl, (H.xOff p hp).2⟩, by simp, fun _ _ _ ↦ rfl, HoleKept.refl _⟩
  refine Eventually.bind (setup_run hp hSi hpm L0 H.pre hpc) fun s1 h1 ↦ ?_
  rcases h1 with h1 | ⟨hpc1, p, σ', O⟩
  · exact .done _ (.inl h1)
  refine (slot_init hp O.slots hpc1).mono fun s2 ⟨hpc2, E⟩ ↦ .inr ⟨p, σ', ?_⟩
  have hfN := hf.frame_nw
  have hpl : (p, 128 * c.X.T) ∈ σ'.live := by rw [O.live]; exact List.mem_cons_self
  obtain ⟨hpM, hpN, hp0, hpO⟩ := O.st.live hpl
  have hb : ∀ {j : Nat}, j < 74480 → (c.base + BitVec.ofNat 64 j).toNat = c.base.toNat + j := fun h ↦
    hf.base_add h
  -- the slots' emptying keeps the caller's bytes and the frame off its words
  have L1 : LSt c 16 X [(0, 16), (1152, 1168), (5328, 5352), (11472, 11496)] s1.data σ' s2.data := by
    refine O.st.rebase.writesD (D := InRange p (128 * c.X.T)) (by simp) E.up.1 (E.up.2.2.2.2.trans O.st.df) E.rbp E.kept
      (fun x hx ↦ E.same x (fun h ↦ hx (.inr h)) fun ab hab j he hj ↦ hx (.inl ?_)) (fun x hx ↦ ?_)
      fun j hj ho ↦ E.same _ (fun h ↦ (O.off _ h).2.1 (hf.frame_stack hj)) fun ab hab j' he hj' ↦ ?_
    · rw [he]
      refine inRange_of_lt _ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
      rcases hab with rfl | rfl | rfl <;> simp only at hj <;> omega
    · obtain ⟨i, hi, rfl⟩ := Skip.eq_add_of_inRange hx
      refine ⟨(O.off _ hx).1, (O.off _ hx).2.1, hpO i hi, fun l hl i' hi' hin ↦ ?_, hpM i hi⟩
      obtain ⟨i'', hi'', he⟩ := Skip.eq_add_of_inRange hin
      obtain rfl : i'' = 0 := by omega
      exact O.st.rt.2.2.2.1 _ hpl l hl i' hi' (by rw [he, BitVec.add_zero]; exact hx)
    · refine ho ab (List.mem_cons_of_mem _ hab) ?_
      have hj'' : j' < 74480 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
        rcases hab with rfl | rfl | rfl <;> simp only at hj' <;> omega
      have := congrArg BitVec.toNat he
      rw [hb hj, hb hj''] at this
      obtain rfl : j = j' := by omega
      exact hj'
  have L : LSt c 16 X stDirty st.data σ' s2.data := O.st.trans L1
  have up1 : ∀ {o v : Nat}, o + 8 ≤ 74480 → 16 ≤ o → (o + 8 ≤ 1152 ∨ 1168 ≤ o) → (o + 8 ≤ 5328 ∨ 5352 ≤ o) →
      (o + 8 ≤ 11472 ∨ 11496 ≤ o) → WordAt s1.data.dmem (c.base + BitVec.ofNat 64 o) 8 v →
      WordAt s2.data.dmem (c.base + BitVec.ofNat 64 o) 8 v := fun ho h1 h2 h3 h4 hw ↦ by
    refine L1.word ho (fun i hi ab hab ↦ ?_) hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with rfl | rfl | rfl | rfl <;> simp only <;> omega
  have up0 : ∀ {o v : Nat}, o ∈ [40, 1112, 1120, 1128, 2456, 2464] →
      WordAt st.data.dmem (c.base + BitVec.ofNat 64 o) 8 v →
      WordAt s2.data.dmem (c.base + BitVec.ofNat 64 o) 8 v := fun {o v} ho hw ↦ by
    have h1 : ∀ o ∈ [40, 1112, 1120, 1128, 2456, 2464], o + 8 ≤ 74480 ∧
        ∀ ab ∈ stDirty, o + 8 ≤ ab.1 ∨ ab.2 ≤ o := by decide
    refine L.word (h1 o ho).1 (fun i hi ab hab ↦ ?_) hw
    have := (h1 o ho).2 ab hab
    omega
  have hsub : ∀ b ∈ σ'.live, b ∈ σ.live ∨ ∀ x, InRange b.1 b.2 x → ¬ X x := fun b hb' ↦ by
    rw [O.live] at hb'
    rcases List.mem_cons.mp hb' with rfl | h
    · exact .inr fun x hx ↦ (O.off x hx).1
    · exact .inl h
  have hI2 : HeadInv skipK c σ' lines s2.data :=
    headInv_move hI L H.shX H.cellX H.wordX H.vtX O.threads
      (fun _ _ hb' ↦ by rw [O.live]; exact List.mem_cons_of_mem _ hb') hsub
  have hpool : ∀ x, PoolMem c.X.p c.X.wp c.X.T s2.data.dmem x ↔ PoolMem c.X.p c.X.wp c.X.T st.data.dmem x :=
    poolMem_congr_of fun hT x hx ↦ (L.keep x (H.shX x (.inl (.inl ⟨hT, hT, .inr (.inl hx)⟩)))).1
  have hpoolX : ∀ x, PoolMem c.X.p c.X.wp c.X.T s2.data.dmem x → X x := fun x hx ↦
    H.shX x (.inl (.inl ⟨((hpool x).mp hx).1, (hpool x).mp hx⟩))
  have hitX : X c.X.it := H.shX _ (shared_it rfl)
  have hscX : ∀ i < c.X.T, ∀ x, InScratch (scratchCell (c.X.tbs i) c.X.off) (lines i) x → X x := fun i hi x hx ↦
    hx.elim (H.cellX i hi x) fun h ↦ H.shX x (.inl (.inr (.inr ⟨i, hi, h⟩)))
  -- the job's bytes, by where they are
  have hslotE : ∀ x, InRange (skipE c p W R q G).slots (128 * M.T) x → InRange p (128 * c.X.T) x := fun x hx ↦ by
    rw [H.threads] at hx; exact hx
  have hslotOff : ∀ x, InRange p (128 * c.X.T) x → OffRt σ' c.X.T c.X.tbs c.X.off lines x := fun x hx ↦ by
    refine ⟨?_, ?_, fun i hi hs ↦ (O.off x hx).1 (hscX i hi x hs)⟩
    · obtain ⟨i, hi, rfl⟩ := Skip.eq_add_of_inRange hx
      exact hpO i hi
    · intro l hl i' hi' hin
      obtain ⟨i'', hi'', he⟩ := Skip.eq_add_of_inRange hin
      obtain rfl : i'' = 0 := by omega
      exact O.st.rt.2.2.2.1 _ hpl l hl i' hi' (by rw [he, BitVec.add_zero]; exact hx)
  have hrdMapped : ∀ x, SkipRd (skipE c p W R q G) M WitFp (fun _ ↦ False) x → (s2.data.dmem.get? x).isSome :=
    fun x hx ↦ by
      rcases skipRd_cases hx with ⟨j, h1, h2, rfl⟩ | h
      · exact (L.frameAt (by omega)).1
      · exact (L.keep x (H.jobX x h).1).2.1
  have hrdSlot : ∀ x, InRange p (128 * c.X.T) x → ¬ SkipRd (skipE c p W R q G) M WitFp (fun _ ↦ False) x :=
    fun x hx hr ↦ by
      rcases skipRd_cases hr with ⟨j, h1, h2, rfl⟩ | h
      · exact (O.off _ hx).2.1 (hf.frame_stack (show j < 74480 by omega))
      · exact (O.off _ hx).1 (H.jobX x h).1
  have hemp : SlotsEmpty (skipE c p W R q G) M s2.data.dmem := E.slotsEmpty rfl H.threads
  have hlen : (M.W.rounds M.step).length < 2 ^ 64 := by
    have := H.noWrap.2.2.1
    unfold NoWrap at this
    omega
  have hws : M.ws.size < 2 ^ 64 := by
    have := H.noWrap.2.1
    unfold NoWrap at this
    omega
  have hNf : ∀ {o n : Nat}, o + n ≤ 49904 → NoWrap (c.base + BitVec.ofNat 64 o) n := fun {o n} h ↦ by
    unfold NoWrap at hfN ⊢
    rw [hb (by omega)]
    have : c.base.toNat + 74480 ≤ 2 ^ 64 := hfN
    omega
  have hinv : SkipInv (skipE c p W R q G) M WitInv WitFp (fun _ ↦ False) s2.data.dmem := by
    refine
      { env := E.env
        view := by rw [H.threads]; exact E.view
        run := ⟨up1 (by decide) (by decide) (by decide) (by decide) (by decide) O.run.1, ?_⟩
        initS := fun j hj ↦ ?_
        fold := fun j hj ↦ ?_
        written := ?_
        nb := ?_
        layer := fun j hj ↦ ?_
        groupsV := fun j hj ↦ ?_
        tls := ⟨fun i hi ↦ hrdMapped _ (SkipRd.tls (inRange_of_lt _ hi)), L.wordX (fun i hi ↦ (H.jobX _ (.inl (by
          rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
          exact inRange_of_lt _ (by omega)))).1) H.tls⟩
        weights := fun j hj ↦ L.wordsX (fun x hx ↦ (H.jobX x (.inr (.inr (.inl ?_)))).1) (H.weights j hj)
        rounds := L.wordsX (fun x hx ↦ (H.jobX x (.inr (.inr (.inr (.inl hx))))).1) H.rounds
        groups := fun j hj ↦ L.wordsX (fun x hx ↦ (H.jobX x (.inr (.inr (.inr (.inr (.inl ?_)))))).1) (H.groups j hj)
        wit := hwf _ _ H.wit fun x hx ↦ (L.keep x (H.jobX x (.inr (.inr (.inr (.inr (.inr (.inr hx))))))).1).1
        consts := skipConsts_congr H.consts fun x hx ↦
          (L.keep x (H.jobX x (.inr (.inr (.inr (.inr (.inr (.inl hx))))))).1).1
        enough := H.enough
        writtenLe := H.writtenLe
        rowsIn := H.rowsIn
        mapped := hrdMapped
        noWrap := ⟨hNf (by decide), hNf (by decide), hNf (by decide), hNf (by decide), hNf (by decide), hNf (by decide),
          hNf (by decide), hNf (by decide), hNf (by decide), H.noWrap.1, H.noWrap.2.1, H.noWrap.2.2.1, H.noWrap.2.2.2.1,
          by rw [H.threads]; exact hpN, H.noWrap.2.2.2.2⟩
        slotsMapped := by rw [H.threads]; exact fun i hi ↦ E.kept _ (hpM i hi)
        slotsApart := fun x hx ↦ hrdSlot x (hslotE x hx)
        slotsWf := fun i hi hf' ↦ (hemp i hi hf').elim
        slotsApartEach := fun i hi _ _ _ hf' ↦ (hemp i hi hf').elim }
    · show WordAt _ (c.base + BitVec.ofNat 64 3024 + BitVec.ofNat 64 16) 8 _
      rw [add_add_ofNat]
      exact up1 (by decide) (by decide) (by decide) (by decide) (by decide) O.run.2
    · show WordAt _ (c.base + BitVec.ofNat 64 1264 + BitVec.ofNat 64 (8 * j)) 8 _
      rw [add_add_ofNat]
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · exact up1 (by decide) (by decide) (by decide) (by decide) (by decide) O.init.1
      · refine up1 (by decide) (by decide) (by decide) (by decide) (by decide) ?_
        show WordAt _ _ _ (BitVec.ofNat 64 M.ws.size).toNat
        rw [BitVec.toNat_ofNat]
        exact O.init.2
    · show WordAt _ (c.base + BitVec.ofNat 64 49872 + BitVec.ofNat 64 (8 * j)) 8 _
      rw [add_add_ofNat]
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      · exact up1 (by decide) (by decide) (by decide) (by decide) (by decide) (O.fold (49872, 1800) (by simp))
      · exact up1 (by decide) (by decide) (by decide) (by decide) (by decide) (O.fold (49880, 1024) (by simp))
      · exact up1 (by decide) (by decide) (by decide) (by decide) (by decide) (O.fold (49888, 1104) (by simp))
      · exact up1 (by decide) (by decide) (by decide) (by decide) (by decide) (O.fold (49896, 2448) (by simp))
    · have := up1 (by decide) (by decide) (by decide) (by decide) (by decide) O.wr
      rwa [Nat.mod_eq_of_lt H.tasks.2] at this
    · rw [H.nBlocks]
      exact up1 (by decide) (by decide) (by decide) (by decide) (by decide) O.nb
    · show WordAt _ (c.base + BitVec.ofNat 64 1104 + BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 * j)) 8 _
      rw [add_add_ofNat, add_add_ofNat]
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · exact up0 (by decide) H.roundsW
      · refine up0 (by decide) ?_
        show WordAt _ _ _ (BitVec.ofNat 64 (M.W.rounds M.step).length).toNat
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]
        exact H.pre.nrW
      · exact up0 (by decide) H.pre.qW
    · show WordAt _ (c.base + BitVec.ofNat 64 2448 + BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 * j)) 8 _
      rw [add_add_ofNat, add_add_ofNat]
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · exact up0 (by decide) H.groupsW.1
      · exact up0 (by decide) H.groupsW.2
    · obtain ⟨i, hi, rfl⟩ := Skip.eq_add_of_inRange hx
      rw [add_add_ofNat]
      exact inRange_of_lt _ (by omega)
    · obtain ⟨i, hi, rfl⟩ := Skip.eq_add_of_inRange hx
      rw [add_add_ofNat]
      exact inRange_of_lt _ (by omega)
  refine ⟨L, ?_, ⟨rfl, rfl, H.threads, rfl, hinv, hemp, fun x hx hd ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun i hi x hx hd ↦ ?_⟩, O.live, O.threads, O.off,
    up1 (by decide) (by decide) (by decide) (by decide) (by decide) O.bytes,
    up1 (by decide) (by decide) (by decide) (by decide) (by decide) O.cap,
    up1 (by decide) (by decide) (by decide) (by decide) (by decide) O.slots.ptr, E.up.2.2.1⟩
  · have hptr := up1 (by decide) (by decide) (by decide) (by decide) (by decide) O.slots.ptr
    refine
      { pc := hpc2, rsp := E.up.1, it := ?_, cnt := ?_, nLt := H.tasks.1, inv := hI2
        df := E.up.2.2.2.2.trans O.st.df, regs := fun r hr ↦ ?_
        itW := .inr (.inr (.inl (up0 (by decide) H.itW))), zt := .inl rfl }
    · refine (E.r14 _ (?_ : WordAt s1.data.dmem _ 8 c.X.it.toNat)).trans ?_
      · refine O.st.word (by decide) (fun i hi ab hab ↦ ?_) H.itW
        have := (by decide : ∀ ab ∈ suDirty, 40 + 8 ≤ ab.1 ∨ ab.2 ≤ 40) ab hab
        omega
      · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · refine (E.up.2.1.trans O.rbx).trans ?_
      rw [Nat.mul_comm]
      rfl
    · simp only [skipK, List.mem_singleton] at hr
      subst hr
      refine E.up.2.2.2.1.trans ?_
      show p = BitVec.ofNat 64 (wordOf s2.data.dmem (c.base + BitVec.ofNat 64 208) 8)
      rw [hptr.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · -- the job's bytes are off the dispatch's writes
    rcases hx with hx | hx
    · rcases skipRd_cases hx with ⟨j, h1, h2, rfl⟩ | h
      · have hs := hf.frame_stack (o := j) (show j < 74480 by omega)
        rcases dispW_cases hf hd with h | ⟨-, h⟩ | h
        · exact L.off _ hitX (h ▸ hs)
        · exact h j h1 (by omega) rfl
        · exact L.off _ (hpoolX _ h) hs
      · obtain ⟨hX, hit, hpo, -, -⟩ := H.jobX x h
        rcases dispW_cases hf hd with h | ⟨h, -⟩ | h
        · exact hit h
        · exact L.off _ hX h
        · exact hpo ((hpool x).mp h)
    · obtain ⟨h1, h2, -⟩ := O.off x (hslotE x hx)
      rcases dispW_cases hf hd with h | ⟨h, -⟩ | h
      · exact h1 (h ▸ hitX)
      · exact h2 h
      · exact h1 (hpoolX _ h)
  · rcases hx with hx | hx
    · rcases skipRd_cases hx with ⟨j, h1, h2, rfl⟩ | h
      · have hs := hf.frame_stack (o := j) (show j < 74480 by omega)
        exact ⟨(L.stk _ hs).2.1, (L.stk _ hs).2.2, fun i hi h ↦ L.off _ (hscX i hi _ h) hs⟩
      · obtain ⟨hX, -, -, hg, hs⟩ := H.jobX x h
        exact ⟨(L.keep x hX).2.2, hg, hs⟩
    · exact hslotOff x (hslotE x hx)
  · obtain ⟨h1, h2, -⟩ := O.off x (hslotE x hx)
    exact ⟨h2, fun hs ↦ h1 (H.shX x ((shared_iff H.shX (fun y hy ↦ (L.keep y hy).1) x).mp hs))⟩
  · obtain ⟨h1, h2⟩ := H.cellOff i hi x hx
    rcases dispW_cases hf hd with h | ⟨h, -⟩ | h
    · exact h1 h
    · exact L.off _ (H.cellX i hi x hx) h
    · exact h2 ((hpool x).mp h)

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.start_run
