module

public import ProverX64V3Clmul.Trace.Append.RowsStep
public import ProverX64V3Clmul.Trace.Append.InlineAll
public import ProverX64V3Clmul.Trace.Append.PublishDrain
public import ProverX64V3Clmul.Trace.Append.AfterDrain

/-!
# From a table's dispatch's end to its join's end, linked (x86-64)

`HJoin` (`Link.lean`) asks, from a table's dispatch's end (`DEnd`), for the join's end with
`between_spec`'s hypotheses and the link after the table (`BJoin`). This module states what the
dispatch's end must hold for that (`DLink`), and proves the join's end from it: `drain`'s run
(`table_drain_rt`) and the join (`tbl_after_drain`), or the inline path (`tbl_inline`), carry it
across (`bjoin_post`).

`DLink` is `DEnd`'s cases with, at the dispatch's end memory `d` and runtime `σd`, `JPre`: the step's
hypotheses at `d` (`BHyp` of some machine state with memory `d`), the link after the table but its
pool (`LinkNP`: the pool is mid-dispatch, `PoolAt` holds at the publication's entry memory instead),
the clauses `BJoin` adds, and what `drain`, the join and the carrying need: the table's rows apart and
off what is kept (`JKeep`), the workers' scratches off the job's bytes and what is kept, the job's
bytes off the runtime, the GOT and `drain`'s stack, the pool's bytes off the runtime and the frame.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- The frame's words `between_spec` reads at a join's end: `IN_TASK`'s address, `end`, the tasks'
`Vec`, the `RowSet`, the parts, `dst`'s `Vec`. -/
def bSlots : List Nat := [8, 16, 56, 64, 80, 88, 104, 112]

/-- The bytes `between_spec` reads at a join's end: the frame's words (`bSlots`), the table's chunks'
`Vec` and length words, `IN_TASK` and the chunks' `Vec`s. -/
def BCtx.R (X : BCtx) (q : BitVec 64) : Prop :=
  (∃ o ∈ bSlots, InRange (slot X.F o) 8 q) ∨ InRange X.r1 24 q ∨ InRange X.lenA 8 q ∨
    InRange X.tls 1 q ∨ InRange X.cp (24 * X.C) q

/-- The table's rows `[pos 0, pos n)`. -/
def _root_.ProverAsm.Runtime.AppendLayout.Rows (k : RowKind) (L : AppendLayout) (q : BitVec 64) : Prop :=
  ∃ i, L.pos 0 ≤ i ∧ i < L.pos L.n ∧ rowReg k L.chunkPtr i q

section
variable [Kraken.Labels]

/-- **The bytes a table's join's end keeps**, after `n` tables, for the step's context `X`: what
the step reads, the later tables' footprints, the saved registers' words, the frame's words of the
parts' end and count, with two threads the workers' array, and the statics. -/
def JKeep (n : Nat) (A : AGhost) (X : BCtx) (q : BitVec 64) : Prop :=
  X.R q ∨ (∃ t, n ≤ t.idx ∧ (A.g t).FP q) ∨ upper A.F q ∨ InRange (slot A.F 128) 8 q ∨
    InRange (slot A.F 152) 8 q ∨ (2 ≤ A.T ∧ InRange A.wp (workerBytes * A.T) q) ∨ Statics q

/-- **`Link` but its pool**: what `Link` holds mid-dispatch, the pool taken. -/
structure LinkNP (rt : Runtime) (S n : Nat) (A : AGhost) (m0 : MachineData) (σ : RtState) (d : DataMem) :
    Prop where
  kept : Kept m0.dmem d
  fp : ∀ tb, n ≤ tb.idx → ∀ q, (A.g tb).FP q → d.get? q = m0.dmem.get? q
  own : ∀ tb, n ≤ tb.idx → ∀ q, (A.g tb).K q → ¬ σ.own q
  zLive : ∀ tb, n ≤ tb.idx → ∀ q, (A.g tb).Z q → ¬ InLive σ q
  bLive : ∀ tb, n ≤ tb.idx → ∀ b ∈ (A.g tb).B, b ∈ σ.live
  frame : ∀ q, low A.F S q ∨ upper A.F q → ¬ σ.own q ∧ ¬ InLive σ q
  poolArr : 2 ≤ A.T → ∀ q, InRange A.wp (workerBytes * A.T) q → d.get? q = m0.dmem.get? q
  saved : PSaved A.F m0 d
  wpp : n ≤ Tbl.kec.idx → WordAt d (slot A.F 88) 8 A.Q0.pp.toNat
  wlast : n ≤ Tbl.kec.idx → WordAt d (slot A.F 128) 8 (A.Q0.ent A.Q0.P).toNat
  wP : WordAt d (slot A.F 152) 8 A.Q0.P
  scratch : Scratches S n A m0 σ d
  same : SameOutside m0.dmem d (AppMay S A m0)
  ownSub : ∀ q, σ.own q → A.FreshN n m0 q
  liveKeep : ∀ b ∈ A.σ0.live, A.KeepBlk b → b ∈ σ.live
  liveNew : ∀ b ∈ σ.live, b ∉ A.σ0.live → ∀ q, InRange b.1 b.2 q → A.FreshN n m0 q

/-- `LinkNP` and the pool: `Link`. -/
theorem LinkNP.link {rt : Runtime} {S n : Nat} {A : AGhost} {m0 : MachineData} {σ : RtState} {d : DataMem}
    (h : LinkNP rt S n A m0 σ d) (hp : 2 ≤ A.T → PoolAt A.p A.wp A.T d) : Link rt S n A m0 σ d :=
  ⟨h.kept, h.fp, h.own, h.zLive, h.bLive, h.frame, hp, h.poolArr, h.saved, h.wpp, h.wlast, h.wP, h.scratch,
    h.same, h.ownSub, h.liveKeep, h.liveNew⟩

/-- **What table `tb`'s dispatch leaves for its join**, memory `d`, the runtime at `σd`, the step's
context `X`, the job's layout `L`:
- `bhyp`, `hX`: the step's hypotheses at `d` for the table's `Rows`, the frame `A.F`, the `RowSet`
  `A.sf`, `IN_TASK` at `A.it`; `link`: the link after the table but its pool;
- `kcl`, `wMay`, `freedMay`: `BJoin`'s clauses on the bytes the step writes and frees: off the saved
  registers' words, none of the later tables' footprints nor the pool's memory;
- `hc`, `apart`, `rows`: the job's tasks consecutive, its rows apart, off what is kept (`JKeep`),
  the pool's memory, the frame and the stack below it, and `IN_TASK`, ones the run may write;
- `lines`: with two threads, the workers' scratches in place at `d` off the job's bytes, what is kept,
  the blocks the step frees, the frame, the pool's memory and `IN_TASK`, ones the run may write, their
  lines' bytes
  ones the runtime may have handed out (`AGhost.FreshN`); their lines no block a later table keeps
  live, nor one live at the entry that the run keeps;
- `lineSrc`: the bytes the runtime may hand out as a new line (its own, the unmapped) `LineOff`;
- `keepRt`: what is kept off the runtime and data memory; `got`: what the job, the step, the frame and
  the pool read off the GOT; `jOwn`, `jStack`, `jSpill`: the job's bytes off the runtime, `drain`'s
  stack and the inline path's spill bytes (`F + 32` to `F + 56`);
- `sd`, `lowMay`, `lowKeep`, `frameMapped`, `fn`: `drain`'s stack within the frame's, the frame and the
  stack below it ones the run may write, `drain`'s stack and the spill slot off what is kept, the frame,
  the stack below it and the saved registers' words data memory, not wrapping;
- `poolOff` to `poolS`: the `Pool`, the workers' array, the statics off the runtime, data memory, off
  the frame and what is kept, and apart as `DrainOffT` states. -/
structure JPre (rt : Runtime) (S Sd : Nat) (tb : Tbl) (A : AGhost) (m0 : MachineData) (σd : RtState)
    (X : BCtx) (L : AppendLayout) (d : DataMem) : Prop where
  bhyp : ∃ m : MachineData, m.dmem = d ∧ BHyp rt S σd X m
  hX : X.H = tb.H ∧ X.F = A.F ∧ X.sf = A.sf ∧ X.tls = A.it
  link : LinkNP rt S (tb.idx + 1) A m0 σd d
  kcl : ∀ q, (X.W q ∧ ¬ InRange A.it 1 q) ∨ X.Freed q → ¬ upper A.F q ∧
    ((∀ t, tb.idx < t.idx → ¬ (A.g t).FP q) ∧ (2 ≤ A.T → ¬ PoolMem A.p A.wp A.T m0.dmem q))
  wMay : ∀ q, X.W q → AppMay S A m0 q
  freedMay : ∀ q, X.Freed q → A.FreshN (tb.idx + 1) m0 q
  hc : Consecutive L.pos L.len
  apart : RowsApart tb.kind L.chunkPtr (L.pos L.n) A.cell
  rows : ∀ q, L.Rows tb.kind q → ¬ JKeep (tb.idx + 1) A X q ∧ (2 ≤ A.T → ¬ PoolMem A.p A.wp A.T m0.dmem q) ∧
    ¬ low A.F S q ∧ ¬ InRange A.it 1 q ∧ AppMay S A m0 q
  lines : 2 ≤ A.T → ∀ lines, TlsScratch σd A.T A.tbs A.off lines d → ∀ i < A.T,
    (∀ q, InScratch (scratchCell (A.tbs i) A.off) (lines i) q → ¬ L.J tb.kind q ∧
      ¬ JKeep (tb.idx + 1) A X q ∧ ¬ X.Freed q ∧ ¬ low A.F S q ∧ ¬ PoolMem A.p A.wp A.T m0.dmem q ∧
      ¬ InRange A.it 1 q ∧ AppMay S A m0 q) ∧
    (∀ q, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q → A.FreshN (tb.idx + 1) m0 q) ∧
    (∀ t, tb.idx < t.idx → lineBlock (lines i) ∉ (A.g t).B) ∧
    (lineBlock (lines i) ∈ A.σ0.live → ¬ A.KeepBlk (lineBlock (lines i))) ∧
    (∀ q, InScratch (scratchCell (A.tbs i) A.off) (lines i) q → ∀ t, tb.idx < t.idx → ¬ (A.g t).K q)
  lineSrc : 2 ≤ A.T → ∀ q, σd.own q ∨ (d.get? q).isNone → LineOff S (tb.idx + 1) A m0 q
  keepRt : ∀ q, JKeep (tb.idx + 1) A X q → ¬ σd.own q ∧ (d.get? q).isSome
  keepK : ∀ t, tb.idx < t.idx → ∀ q, (A.g t).K q → ¬ σd.own q ∧ (d.get? q).isSome
  got : ∀ q, X.R q ∨ L.J tb.kind q ∨ low A.F S q ∨ (2 ≤ A.T ∧ PoolMem A.p A.wp A.T m0.dmem q) ∨ Statics q →
    GotApart q 1
  jOwn : ∀ q, L.J tb.kind q → ¬ σd.own q
  jStack : ∀ q, wakeSt A.F (Sd + drainFrame) q → ¬ L.J tb.kind q
  jSpill : ∀ q, InRange (slot A.F 32) 24 q → ¬ L.J tb.kind q
  sd : Sd + drainFrame ≤ S
  lowMay : ∀ q, low A.F S q → AppMay S A m0 q
  lowKeep : ∀ q, wakeSt A.F (Sd + drainFrame) q ∨ tb.spill A.F q → ¬ JKeep (tb.idx + 1) A X q
  frameMapped : ∀ q, low A.F S q ∨ upper A.F q → (d.get? q).isSome
  fn : A.F.toNat + 224 ≤ 2 ^ 64
  poolOff : 2 ≤ A.T → ∀ q, InRange A.p poolBytes q ∨ InRange A.wp (workerBytes * A.T) q ∨ Statics q →
    ¬ σd.own q ∧ (d.get? q).isSome ∧ ¬ low A.F S q
  poolKeep : 2 ≤ A.T → ∀ q, InRange A.p poolBytes q → ¬ JKeep (tb.idx + 1) A X q
  frameG : Apart (A.F - 8#64) 176 (addrOf globalPanicCountLabel) 8
  frameP : 2 ≤ A.T → Apart (A.F - 8#64) 176 A.p poolBytes
  poolG : 2 ≤ A.T → Apart A.p poolBytes (addrOf globalPanicCountLabel) 8
  poolW : 2 ≤ A.T → Apart A.p poolBytes A.wp (workerBytes * A.T)
  poolS : 2 ≤ A.T → ∀ q, InRange A.p poolBytes q → ¬ Statics q

/-- **What table `tb`'s dispatch has made of the table** at its end (memory `d`, the runtime at `σd`),
from its start (memory `dS`, the runtime at `σL`): its chunks' `Vec` and chunks (`TabSt`), what it kept
(`TabStep`, the step's context `X`), and the job's layout `L` its rows `start` to `E` with their bytes. -/
def JNew (S : Nat) (tb : Tbl) (A : AGhost) (m0 : MachineData) (σL : RtState) (dS : DataMem) (σd : RtState)
    (X : BCtx) (L : AppendLayout) (d : DataMem) : Prop :=
  ∃ hc cp, TabSt S tb A m0 hc cp σd d ∧ TabStep S tb A m0 σL dS X hc cp σd d ∧ L.chunkPtr = cp ∧
    L.bytes = (A.g tb).bytes ∧ L.pos 0 = (A.g tb).start ∧ L.pos L.n = (A.g tb).E

/-- An appended row's byte is off what the run writes for the others (`AOff`). -/
theorem JNew.row_off {S : Nat} {tb : Tbl} {A : AGhost} {m0 : MachineData} {σL : RtState} {dS : DataMem}
    {σd : RtState} {X : BCtx} {L : AppendLayout} {d : DataMem} (h : JNew S tb A m0 σL dS σd X L d) {i b : Nat}
    (hi : i < L.pos L.n) (hb : b < tb.kind.size) :
    AOff S A m0 σd d (rowAddr tb.kind L.chunkPtr i + BitVec.ofNat 64 b) := by
  obtain ⟨hc, cp, hs, -, e1, -, -, e4⟩ := h
  rw [e4] at hi
  rw [e1]
  obtain ⟨h1, h2⟩ := row_chunk tb cp hi hb
  exact hs.off _ (.inr (.inr ⟨_, h1, h2⟩))

end

section
variable [Host]

/-- **Table `tb`'s dispatch's end, linked**: `drain`'s call (`PCall`, with two threads at least,
`CLOSED` in R13 for `KECCAK`, the pool between two dispatches at the publication's entry memory
`dC`), or the inline path (`PInline`, the pool between two dispatches with two threads), each with
the job's invariant for its layout `L` (its environment at `F + 96`, its `N` tasks), `JPre` at the
dispatch's end and what the dispatch, from its start (the runtime at `σL`, memory `dS`), has made of the
table (`JNew`); or a stop. -/
def DLink (tb : Tbl) (K0 : Nat) (rt : Runtime) (S Sw Sd : Nat) (A : AGhost) (m0 : MachineData)
    (σL : RtState) (dS : DataMem) (st : MachineState) : Prop :=
  (∃ σd X L N C dp dC, L.data = slot A.F 96 ∧ L.n = N ∧ 2 ≤ A.T ∧
    PCall tb (K0 + tb.pOff) Sd rt σd A.F A.it A.cell N C dp A.p A.wp A.T A.w0 Sw dC st ∧
    (tb.isKec = true → reg st.data .r13 = BitVec.ofNat 64 closedBit) ∧
    PoolAt A.p A.wp A.T dC ∧ AppendInv tb.kind L st.data.dmem ∧
    JPre rt S Sd tb A m0 σd X L st.data.dmem ∧ JNew S tb A m0 σL dS σd X L st.data.dmem) ∨
  (∃ σd X L N C dp d0, L.data = slot A.F 96 ∧ L.n = N ∧ PInline tb A.F A.it N C dp A.T d0 st ∧
    (2 ≤ A.T → PoolAt A.p A.wp A.T st.data.dmem) ∧ AppendInv tb.kind L st.data.dmem ∧
    JPre rt S Sd tb A m0 σd X L st.data.dmem ∧ JNew S tb A m0 σL dS σd X L st.data.dmem) ∨
  AtStop st

end

/-! ## The runtime across `drain` and the join -/

/-- **The runtime from `σ` to `σ'`**, memory `d` at `σ`: it owns only what it owned, the unmapped and
the bytes `Lq` (the workers' old lines); every live block but the blocks `Lb` (the old lines) still
live; a block newly live from what it owned, the unmapped or `Lq`. -/
structure RtMove (σ σ' : RtState) (Lb : BitVec 64 × Nat → Prop) (Lq : BitVec 64 → Prop) (d : DataMem) :
    Prop where
  own : ∀ q, σ'.own q → σ.own q ∨ (d.get? q).isNone ∨ Lq q
  live : ∀ b ∈ σ.live, ¬ Lb b → b ∈ σ'.live
  new : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q → σ.own q ∨ (d.get? q).isNone ∨ Lq q

namespace RtMove

variable {σ σ' : RtState} {Lb : BitVec 64 × Nat → Prop} {Lq : BitVec 64 → Prop} {d : DataMem}

theorem refl : RtMove σ σ (fun _ ↦ False) (fun _ ↦ False) d :=
  ⟨fun _ h ↦ .inl h, fun _ hb _ ↦ hb, fun _ hb hn ↦ absurd hb hn⟩

/-- A byte off the runtime, data memory and none of `Lq` stays off it. -/
theorem notOwn (h : RtMove σ σ' Lb Lq d) {q : BitVec 64} (ho : ¬ σ.own q) (hm : (d.get? q).isSome)
    (hl : ¬ Lq q) : ¬ σ'.own q := fun h' ↦ by
  rcases h.own q h' with h1 | h1 | h1
  · exact ho h1
  · rw [Option.isNone_iff_eq_none] at h1; rw [h1] at hm; cases hm
  · exact hl h1

/-- A byte off the runtime, in no live block, data memory and none of `Lq` stays in none. -/
theorem notLive (h : RtMove σ σ' Lb Lq d) {q : BitVec 64} (ho : ¬ σ.own q) (hl0 : ¬ InLive σ q)
    (hm : (d.get? q).isSome) (hl : ¬ Lq q) : ¬ InLive σ' q := by
  rintro ⟨b, hb, hq⟩
  by_cases hb0 : b ∈ σ.live
  · exact hl0 ⟨b, hb0, hq⟩
  · rcases h.new b hb hb0 q hq with h1 | h1 | h1
    · exact ho h1
    · rw [Option.isNone_iff_eq_none] at h1; rw [h1] at hm; cases hm
    · exact hl h1

/-- `drain`'s runtime step (`RtStep`), as a move: the old lines the bytes and blocks it may take. -/
theorem of_rtStep [Kraken.Labels] {rt : Runtime} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {lines lines' : Nat → BitVec 64 × Nat} {m m' : MachineData}
    (h : RtStep rt T tbs off σ lines σ' lines' m m') :
    RtMove σ σ' (fun b ↦ ∃ i < T, b = lineBlock (lines i))
      (fun q ↦ ∃ i < T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q) m.dmem :=
  ⟨h.2.2.2.2.1, fun b hb hn ↦ h.2.2.2.1 b hb fun i hi he ↦ hn ⟨i, hi, he⟩, h.2.2.2.2.2⟩

end RtMove

theorem scratchRet_congr {m m' : MachineData} (h : rspOf m' = rspOf m) {S : Nat} {q : BitVec 64} :
    scratchRet m' S q ↔ scratchRet m S q := by
  unfold scratchRet; rw [h]

theorem scratch_congr {m m' : MachineData} (h : rspOf m' = rspOf m) {S : Nat} {q : BitVec 64} :
    scratch m' S q ↔ scratch m S q := by
  unfold scratch; rw [h]

section
variable [Kraken.Labels]

/-- **The step's hypotheses survive a runtime move and a change of memory**: RSP still the frame,
the direction flag clear, the runtime at `σ'` in the new memory, data memory kept, the step's words
as before (`BCtx.R`), the bytes the step keeps none the runtime may take (`Lq`), and the blocks the
step frees none of `Lb`. -/
theorem BHyp.step {rt : Runtime} {S : Nat} {σ σ' : RtState} {X : BCtx} {m m' : MachineData}
    {Lb : BitVec 64 × Nat → Prop} {Lq : BitVec 64 → Prop} (h : BHyp rt S σ X m)
    (hmv : RtMove σ σ' Lb Lq m.dmem) (hrt : RtAt rt σ' m'.dmem) (hrsp : reg m' .rsp = X.F)
    (hdf : m'.df = false) (hk : Kept m.dmem m'.dmem)
    (hR : ∀ q, X.R q → m'.dmem.get? q = m.dmem.get? q)
    (hL : ∀ q, Lq q → ¬ X.W q ∧ ¬ InRange X.F 168 q ∧ ¬ scratchRet m (S + 8) q)
    (hLb : ∀ b, Lb b → (X.dcap ≠ 0 → b ≠ (X.dptr, 8 * X.dcap)) ∧ (X.tcap ≠ 0 → b ≠ (X.tptr, 32 * X.tcap))) :
    BHyp rt S σ' X m' := by
  have hr : rspOf m' = rspOf m := hrsp.trans h.rsp.symm
  have hw : ∀ {a : BitVec 64} {v : Nat}, (∀ i < 8, X.R (a + BitVec.ofNat 64 i)) → WordAt m.dmem a 8 v →
      WordAt m'.dmem a 8 v := fun ha hw ↦ hw.of_agree fun i hi ↦ hR _ (ha i hi)
  have hin : ∀ {a : BitVec 64} {n i : Nat}, i < n → n ≤ 24 → InRange a n (a + BitVec.ofNat 64 i) :=
    fun hi hn ↦ inRange_off0 hi (by omega)
  have hslot : ∀ o ∈ [8, 16, 56, 64, 80, 88, 104, 112], ∀ i < 8, X.R (slot X.F o + BitVec.ofNat 64 i) :=
    fun o ho i hi ↦ .inl ⟨o, ho, hin hi (by omega)⟩
  have hkeep : ∀ q, BKeep σ X S m q → ¬ Lq q → BKeep σ' X S m' q := fun q ⟨h1, h2, h3, h4⟩ hl ↦
    ⟨hmv.notOwn h1 h4 hl, h2, fun hs ↦ h3 ((scratch_congr hr).mp hs), hk q h4⟩
  obtain ⟨hstk, -, -, hso, -, hgo⟩ := h.pre
  refine ⟨hrsp, hdf, hw (hslot 8 (by simp)) h.wtls, hw (hslot 80 (by simp)) h.wsf,
    hw (hslot 88 (by simp)) h.wpp, hw (hslot 16 (by simp)) h.wend, hw (hslot 104 (by simp)) h.wdcap,
    hw (hslot 112 (by simp)) h.wdptr, hw (hslot 56 (by simp)) h.wtcap, hw (hslot 64 (by simp)) h.wtptr,
    hw (fun i hi ↦ .inr (.inl (hin (by omega) le_rfl))) h.wcp,
    hw (fun i hi ↦ .inr (.inl (by rw [add_off]; exact hin (by omega) le_rfl))) h.wC,
    hw (fun i hi ↦ .inr (.inr (.inl (hin hi (by omega))))) h.wstart, h.hC, h.hstart, h.hE, h.frame,
    fun i hi ↦ hk _ (h.frameMapped i hi), h.hdrNw, fun i hi ↦ hk _ (h.hdrMapped i hi), hk _ h.tlsMapped,
    h.tlsNw, h.cpNw, fun i hi ↦ hk _ (h.cpMapped i hi), h.apR1, h.apTls, h.apCp, h.r1Tls, h.r1Cp, h.tlsCp,
    h.gotF, ⟨?_, hrt.1, hrt.2.1, fun q hq ↦ ?_, hrt.2.2, fun l hl i hi hs ↦ hgo l hl i hi
      ((scratchRet_congr hr).mp hs)⟩,
    fun q hq ↦ hkeep q (h.wKeep q hq) fun hl ↦ (hL q hl).1 hq, h.gotW,
    fun q hq ↦ hkeep q (h.frameKeep q hq) fun hl ↦ (hL q hl).2.1 hq,
    fun q hq ↦ h.stackFree q ((scratchRet_congr hr).mp hq),
    fun hd ↦ hmv.live _ (h.dLive hd) fun hb ↦ (hLb _ hb).1 hd rfl,
    fun ht ↦ hmv.live _ (h.tLive ht) fun hb ↦ (hLb _ hb).2 ht rfl, h.dt⟩
  · obtain ⟨s1, s2, s3⟩ := hstk
    exact ⟨by rw [hr]; exact s1, by rw [hr]; exact s2, fun i hi ↦ hk _ (by rw [hr]; exact s3 i hi)⟩
  · have hq' := (scratchRet_congr hr).mp hq
    refine hmv.notOwn (hso q hq') ?_ fun hl ↦ (hL q hl).2.2 hq'
    obtain ⟨-, -, s3⟩ := hstk
    exact mapped_of_inRange s3 hq'

end

/-! ## The join's end, from the dispatch's end -/

theorem TlsScratch.keep {σ : RtState} {T : Nat} {tbs : Nat → BitVec 64}
    {off : Nat} {lines : Nat → BitVec 64 × Nat} {d d' : DataMem} {W : BitVec 64 → Prop}
    (h : TlsScratch σ T tbs off lines d) (hk : Kept d d') (hs : SameOutside d d' W)
    (hw : ∀ i < T, ∀ q, InRange (scratchCell (tbs i) off) scratchCellBytes q → ¬ W q) :
    TlsScratch σ T tbs off lines d' := fun i hi ↦
  ⟨(h i hi).1.of_sameOutside hk hs fun j hj _ ↦ hw i hi _ (inRange_off0 hj (by simp only [scratchCellBytes]; omega)),
    (h i hi).2.1, (h i hi).2.2.1, (h i hi).2.2.2⟩

/-- The workers' lines are their cells' words. -/
theorem TlsScratch.unique {σ σ' : RtState} {T : Nat} {tbs : Nat → BitVec 64}
    {off : Nat} {l1 l2 : Nat → BitVec 64 × Nat} {d : DataMem} (h1 : TlsScratch σ T tbs off l1 d)
    (h2 : TlsScratch σ' T tbs off l2 d) {i : Nat} (hi : i < T) : l1 i = l2 i := by
  obtain ⟨-, a8, a16, -⟩ := (h1 i hi).1
  obtain ⟨-, b8, b16, -⟩ := (h2 i hi).1
  exact Prod.ext (BitVec.eq_of_toNat_eq (a16.2.symm.trans b16.2)) (a8.2.symm.trans b8.2)

theorem inRange_self {a : BitVec 64} {n : Nat} (h : 0 < n) : InRange a n a := by
  simp [InRange, h]

/-- A byte of a range is the range's base plus its offset. -/
theorem eq_off_of_inRange {a q : BitVec 64} {n : Nat} (h : InRange a n q) :
    ∃ j < n, q = a + BitVec.ofNat 64 j :=
  ⟨(q - a).toNat, h, (addr_of_sub' a q).symm⟩

/-- The bytes the step writes are bytes it reads. -/
theorem BCtx.W_R {X : BCtx} (hnw : X.cp.toNat + 24 * X.C ≤ 2 ^ 64) {q : BitVec 64} (h : X.W q) : X.R q := by
  rcases h with h | h | ⟨c, -, hc, h⟩
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inl h))
  · refine .inr (.inr (.inr (.inr (inRange_shift (o := 24 * c + 16) (n := 8) ?_ (by omega) (by omega)))))
    unfold BCtx.lenW centry at h
    rwa [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_ofNat] at h

theorem PSaved.of_agree {F : BitVec 64} {m : MachineData} {d d' : DataMem} (h : PSaved F m d)
    (he : ∀ q, upper F q → d'.get? q = d.get? q) : PSaved F m d' := by
  have hw : ∀ {o v : Nat}, 168 ≤ o → o + 8 ≤ 224 → WordAt d (slot F o) 8 v → WordAt d' (slot F o) 8 v :=
    fun h1 h2 hw ↦ hw.of_agree fun i hi ↦ he _ (upper_slot h1 (by omega))
  exact ⟨hw (by omega) (by omega) h.rbx, hw (by omega) (by omega) h.r12, hw (by omega) (by omega) h.r13,
    hw (by omega) (by omega) h.r14, hw (by omega) (by omega) h.r15, hw (by omega) (by omega) h.rbp,
    fun i hi ↦ (he _ (upper_slot (by omega) (by omega))).trans (h.ret i hi)⟩

section
variable [Host]

/-- **A table's join's end, from its dispatch's end** (`JPre` at memory `d`, the runtime at `σd`, the
workers' lines `lines`): to `m'`, the runtime moved to `σ'` (`RtMove`, the old lines' bytes and blocks
`Lq`, `Lb` the ones it may take), RSP the frame, the direction flag clear, data memory kept, memory
changed only in the table's rows, `drain`'s stack, the spill slot, the `Pool`, the runtime's memory,
the unmapped and `Lq`; the job's rows with their bytes; the pool between two dispatches and the
workers' scratches in place, their lines from the runtime's memory, the unmapped or `Lq`: at
`Tbl.jOff`, `BJoin` from the dispatch's start (`JNew`). -/
theorem bjoin_post {K0 : Nat} {rt : Runtime} {S Sd : Nat} {tb : Tbl} {A : AGhost} {m0 : MachineData}
    {σd : RtState} {X : BCtx} {L : AppendLayout} {d : DataMem} (hj : JPre rt S Sd tb A m0 σd X L d)
    (hzK : ∀ t q, (A.g t).Z q → ∃ t', t.idx ≤ t'.idx ∧ (A.g t').K q)
    {σL : RtState} {dS : DataMem} (hn : JNew S tb A m0 σL dS σd X L d)
    (h0 : (A.g tb).c0 ≤ chunksOf (A.g tb).E)
    {lines : Nat → BitVec 64 × Nat} (hl : 2 ≤ A.T → TlsScratch σd A.T A.tbs A.off lines d)
    {σ' : RtState} {Lb : BitVec 64 × Nat → Prop} {Lq : BitVec 64 → Prop} (hmv : RtMove σd σ' Lb Lq d)
    (hLq : ∀ q, Lq q → 2 ≤ A.T ∧ ∃ i < A.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q)
    (hLb : ∀ b, Lb b → 2 ≤ A.T ∧ ∃ i < A.T, b = lineBlock (lines i))
    {m' : MachineData} (hrt : RtAt rt σ' m'.dmem) (hrsp : reg m' .rsp = A.F) (hdf : m'.df = false)
    (hk : Kept d m'.dmem)
    (hW : SameOutside d m'.dmem (fun q ↦ L.Rows tb.kind q ∨ wakeSt A.F (Sd + drainFrame) q ∨
      tb.spill A.F q ∨ (2 ≤ A.T ∧ InRange A.p poolBytes q) ∨ σd.own q ∨ (d.get? q).isNone ∨ Lq q))
    (hrows : ∀ i, L.pos 0 ≤ i → i < L.pos L.n → ∀ b < tb.kind.size,
      m'.dmem.get? (rowAddr tb.kind L.chunkPtr i + BitVec.ofNat 64 b) = some (L.bytes i b))
    (hpool : 2 ≤ A.T → PoolAt A.p A.wp A.T m'.dmem)
    (hscr : 2 ≤ A.T → ∃ lines', TlsScratch σ' A.T A.tbs A.off lines' m'.dmem ∧ ∀ i < A.T, ∀ q,
      InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q → σd.own q ∨ (d.get? q).isNone ∨ Lq q)
    {st : MachineState} (hst : st.data = m') (hpc : st.pc = Host.addrOf (K0 + tb.jOff)) :
    BJoin tb K0 rt S A m0 σL dS st := by
  rcases st with ⟨d0, pc0⟩
  simp only at hst hpc
  subst d0
  obtain ⟨m, hmd, hb⟩ := hj.bhyp
  subst hmd
  obtain ⟨hH, hXF, hXsf, hXt⟩ := hj.hX
  have hF : FrameFit S A.F := hXF ▸ hb.frame
  have hlk := hj.link
  -- The old lines' bytes, as `JPre.lines` gives them.
  have hLine : ∀ q, Lq q → ¬ L.J tb.kind q ∧ ¬ JKeep (tb.idx + 1) A X q ∧ ¬ X.Freed q ∧ ¬ low A.F S q ∧
      ¬ PoolMem A.p A.wp A.T m0.dmem q ∧ ¬ InRange A.it 1 q ∧ AppMay S A m0 q ∧
        A.FreshN (tb.idx + 1) m0 q :=
    fun q h ↦ by
      obtain ⟨h2, i, hi, hq⟩ := hLq q h
      have hli := hj.lines h2 lines (hl h2) i hi
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hli.1 q (.inr hq)
      exact ⟨a1, a2, a3, a4, a5, a6, a7, hli.2.1 q hq⟩
  have hunm : ∀ {q : BitVec 64}, (m.dmem.get? q).isNone → (m0.dmem.get? q).isNone := fun {q} h ↦ by
    cases h0 : m0.dmem.get? q with
    | none => rfl
    | some v =>
      have := hlk.kept q (by rw [h0]; rfl)
      rw [Option.isNone_iff_eq_none] at h
      rw [h] at this; cases this
  have hnone : ∀ {q : BitVec 64}, (m.dmem.get? q).isSome → (m.dmem.get? q).isNone → False := fun h1 h2 ↦ by
    rw [Option.isNone_iff_eq_none] at h2; rw [h2] at h1; cases h1
  -- What is kept is unchanged.
  have hJK : ∀ q, JKeep (tb.idx + 1) A X q → m'.dmem.get? q = m.dmem.get? q := fun q hq ↦ hW q (by
    rintro (h | h | h | h | h | h | h)
    · exact (hj.rows q h).1 hq
    · exact hj.lowKeep q (.inl h) hq
    · exact hj.lowKeep q (.inr h) hq
    · exact hj.poolKeep h.1 q h.2 hq
    · exact (hj.keepRt q hq).1 h
    · exact hnone (hj.keepRt q hq).2 h
    · exact (hLine q h).2.1 hq)
  have hR : ∀ q, X.R q → m'.dmem.get? q = m.dmem.get? q := fun q hq ↦ hJK q (.inl hq)
  -- The old lines' bytes are none a later table keeps.
  have hLineK : ∀ q, Lq q → ∀ t, tb.idx < t.idx → ¬ (A.g t).K q := fun q h ↦ by
    obtain ⟨h2, i, hi, hq⟩ := hLq q h
    exact (hj.lines h2 lines (hl h2) i hi).2.2.2.2 q (.inr hq)
  have hown : ∀ q, ¬ σd.own q → (m.dmem.get? q).isSome → ¬ Lq q → ¬ σ'.own q := fun q h1 h2 h3 ↦
    hmv.notOwn h1 h2 h3
  -- The old lines.
  have hLbB : ∀ b, Lb b → ∃ i < A.T, b = lineBlock (lines i) ∧ 2 ≤ A.T := fun b h ↦ by
    obtain ⟨h2, i, hi, e⟩ := hLb b h
    exact ⟨i, hi, e, h2⟩
  -- The step's hypotheses at `m'`.
  have hb' : BHyp rt S σ' X m' := by
    refine hb.step hmv hrt (hrsp.trans hXF.symm) hdf hk hR (fun q hq ↦ ?_) (fun b hbl ↦ ?_)
    · have hl := hLine q hq
      refine ⟨fun hw ↦ hl.2.1 (.inl (BCtx.W_R hb.cpNw hw)), fun hf ↦ hl.2.2.2.1 ?_, fun hs ↦ hl.2.2.2.1 ?_⟩
      · rw [hXF] at hf; exact hF.low_of_frame (frame_of_inRange hF hf)
      · have hs' : InRange (X.F - BitVec.ofNat 64 (S + 8)) (S + 16) q := by
          unfold scratchRet rspOf at hs; rwa [show m.regs.get64 .rsp = X.F from hb.rsp] at hs
        rw [← hXF]; unfold low
        exact Nat.lt_of_lt_of_le hs' (by omega)
    · obtain ⟨i, hi, rfl, h2⟩ := hLbB b hbl
      have hfr : ∀ q, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q → ¬ X.Freed q := fun q hq ↦
        ((hj.lines h2 lines (hl h2) i hi).1 q (.inr hq)).2.2.1
      refine ⟨fun hd e ↦ hfr X.dptr (by rw [e]; exact inRange_self (by omega))
        (.inl ⟨hd, inRange_self (by omega)⟩), fun ht e ↦ hfr X.tptr (by rw [e]; exact inRange_self (by omega))
        (.inr ⟨ht, inRange_self (by omega)⟩)⟩
  -- The link after the table.
  have hlink : Link rt S (tb.idx + 1) A m0 σ' m'.dmem := by
    refine LinkNP.link ⟨fun q hq ↦ hk q (hlk.kept q hq), fun t ht q hq ↦ ?_, fun t ht q hq ↦ ?_,
      fun t ht q hq ↦ ?_, fun t ht b hbm ↦ ?_, fun q hq ↦ ?_, fun h2 q hq ↦ ?_,
      hlk.saved.of_agree fun q hq ↦ hJK q (.inr (.inr (.inl hq))),
      fun hn ↦ (hlk.wpp hn).of_agree fun i hi ↦ hR _ (.inl ⟨88, by simp [bSlots], by
        rw [hXF]; exact inRange_off0 hi (by omega)⟩),
      fun hn ↦ (hlk.wlast hn).of_agree fun i hi ↦ hJK _ (.inr (.inr (.inr (.inl (inRange_off0 hi (by omega)))))),
      hlk.wP.of_agree fun i hi ↦ hJK _ (.inr (.inr (.inr (.inr (.inl (inRange_off0 hi (by omega))))))),
      fun h2 ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_, fun b hb0 hkb ↦ ?_, fun b hbn hb0 q hq ↦ ?_⟩ hpool
    · -- fp
      exact (hJK q (.inr (.inl ⟨t, ht, hq⟩))).trans (hlk.fp t ht q hq)
    · -- own
      exact hown q (hlk.own t ht q hq) (hj.keepK t (by omega) q hq).2 fun h ↦ hLineK q h t (by omega) hq
    · -- zLive
      obtain ⟨t', ht', hk'⟩ := hzK t q hq
      exact hmv.notLive (hlk.own t' (by omega) q hk') (hlk.zLive t ht q hq) (hj.keepK t' (by omega) q hk').2
        fun h ↦ hLineK q h t' (by omega) hk'
    · -- bLive
      refine hmv.live b (hlk.bLive t ht b hbm) fun hbl ↦ ?_
      obtain ⟨i, hi, rfl, h2⟩ := hLbB b hbl
      exact (hj.lines h2 lines (hl h2) i hi).2.2.1 t (by omega) hbm
    · -- frame
      have hm := hj.frameMapped q hq
      have hnl : ¬ Lq q := fun h ↦ by
        rcases hq with hq | hq
        · exact (hLine q h).2.2.2.1 hq
        · exact (hLine q h).2.1 (.inr (.inr (.inl hq)))
      exact ⟨hown q (hlk.frame q hq).1 hm hnl, hmv.notLive (hlk.frame q hq).1 (hlk.frame q hq).2 hm hnl⟩
    · -- poolArr
      exact (hJK q (.inr (.inr (.inr (.inr (.inr (.inl ⟨h2, hq⟩))))))).trans (hlk.poolArr h2 q hq)
    · -- scratch
      obtain ⟨l', hts', hl'⟩ := hscr h2
      obtain ⟨l0, hts0, hl0, -⟩ := hlk.scratch h2
      refine ⟨l', hts', fun i hi q hq ↦ ?_, fun i hi q hq ↦ ?_⟩
      · rcases hq with hq | hq
        · exact hl0 i hi q (.inl hq)
        · rcases hl' i hi q hq with h | h | h
          · exact hj.lineSrc h2 q (.inl h)
          · exact hj.lineSrc h2 q (.inr h)
          · obtain ⟨-, j, hjT, hqj⟩ := hLq q h
            exact hl0 j hjT q (.inr (by rw [← TlsScratch.unique (hl h2) hts0 hjT]; exact hqj))
      · rcases hl' i hi q hq with h | h | h
        · exact hlk.ownSub q h
        · exact .inl (.inr (.inl (hunm h)))
        · exact (hLine q h).2.2.2.2.2.2.2
    · -- same
      refine (hW q fun h ↦ hq ?_).trans (hlk.same q hq)
      rcases h with h | h | h | h | h | h | h
      · exact (hj.rows q h).2.2.2.2
      · exact hj.lowMay q (wakeSt_low hF hj.sd h)
      · obtain ⟨-, h⟩ := h
        obtain ⟨j, hjl, rfl⟩ := eq_off_of_inRange h
        exact hj.lowMay _ (hF.slot_low (by omega))
      · exact .inr (.inr (.inr (.inl (.inr (.inl ⟨h.1, h.1, .inl h.2⟩)))))
      · rcases hlk.ownSub q h with (h | h | h) | ⟨t, -, h⟩
        · exact .inl h
        · exact .inr (.inl h)
        · obtain ⟨h2, i, hi, hq'⟩ := h
          exact .inr (.inr (.inr (.inl (.inr (.inr ⟨h2, i, hi, .inr hq'⟩)))))
        · exact .inr (.inr (.inr (.inl (.inl ⟨t, .inr (.inl h)⟩))))
      · exact .inr (.inl (hunm h))
      · exact (hLine q h).2.2.2.2.2.2.1
    · -- ownSub
      rcases hmv.own q hq with h | h | h
      · exact hlk.ownSub q h
      · exact .inl (.inr (.inl (hunm h)))
      · exact (hLine q h).2.2.2.2.2.2.2
    · -- liveKeep
      refine hmv.live b (hlk.liveKeep b hb0 hkb) fun hbl ↦ ?_
      obtain ⟨i, hi, rfl, h2⟩ := hLbB b hbl
      exact (hj.lines h2 lines (hl h2) i hi).2.2.2.1 hb0 hkb
    · -- liveNew
      by_cases hbd : b ∈ σd.live
      · exact hlk.liveNew b hbd hb0 q hq
      · rcases hmv.new b hbn hbd q hq with h | h | h
        · exact hlk.ownSub q h
        · exact .inl (.inr (.inl (hunm h)))
        · exact (hLine q h).2.2.2.2.2.2.2
  -- The step's writes and frees: off the runtime, data memory.
  have hWF : ∀ q, (X.W q ∧ ¬ InRange A.it 1 q) ∨ X.Freed q → ¬ σd.own q ∧ (m.dmem.get? q).isSome := by
    rintro q (⟨hw, -⟩ | hf)
    · exact ⟨(hb.wKeep q hw).1, (hb.wKeep q hw).2.2.2⟩
    · have hla := hb.pre.2.2.1
      have hblk : ∃ b ∈ σd.live, InRange b.1 b.2 q := by
        rcases hf with ⟨hd, hq⟩ | ⟨ht, hq⟩
        · exact ⟨_, hb.dLive hd, hq⟩
        · exact ⟨_, hb.tLive ht, hq⟩
      obtain ⟨b, hbl, hq⟩ := hblk
      obtain ⟨j, hj', rfl⟩ := eq_off_of_inRange hq
      exact ⟨hla.1 b hbl j hj', (hla.2.2 b hbl).1 j hj'⟩
  -- The table, its rows appended.
  have hnew : ∃ hc cp, TabSt S tb A m0 hc cp σ' m'.dmem ∧ TabRows tb (A.g tb) cp m'.dmem ∧
      TabStep S tb A m0 σL dS X hc cp σ' m'.dmem := by
    obtain ⟨hcT, cpT, hs, ht, e1, e2, e3, e4⟩ := hn
    have hnLq : ∀ q, AOff S A m0 σd m.dmem q → ¬ Lq q := fun q a h ↦ by
      obtain ⟨h2, i, hi, hq⟩ := hLq q h
      exact a.lines h2 lines (hl h2) i hi hq
    obtain ⟨hs', ht'⟩ := tabSt_move (σ' := σ') (d' := m'.dmem) h0 hs ht
      (fun q a hno ↦ hW q (by
        rintro (h | h | h | h | h | h | h)
        · obtain ⟨i, hi0, hi, hr⟩ := h
          rw [e1] at hr
          exact hno i (by omega) (by omega) hr
        · exact a.low (wakeSt_low hF hj.sd h)
        · obtain ⟨-, h⟩ := h
          obtain ⟨j, hjl, rfl⟩ := eq_off_of_inRange h
          exact a.low (hF.slot_low (by omega))
        · exact a.pool h.1 ⟨h.1, .inl h.2⟩
        · exact a.own h
        · exact hnone a.mapped h
        · exact hnLq q a h))
      (fun q a ↦ ⟨hmv.notOwn a.own a.mapped (hnLq q a), hk q a.mapped, a.low, a.it, a.pool,
        fun h2 l1 hts1 i hi hin ↦ by
          obtain ⟨l2, hts2, hb2⟩ := hscr h2
          rw [TlsScratch.unique hts1 hts2 hi] at hin
          rcases hb2 i hi q hin with h | h | h
          · exact a.own h
          · exact hnone a.mapped h
          · exact hnLq q a h⟩)
      (fun b hbl q hq a ↦ hmv.live b hbl fun hb1 ↦ by
        obtain ⟨h2, i, hi, e⟩ := hLb b hb1
        rw [e] at hq
        exact a.lines h2 lines (hl h2) i hi hq)
      (fun q a hnl ↦ hmv.notLive a.own hnl a.mapped (hnLq q a))
    refine ⟨hcT, cpT, hs', fun i h1 h2 b hb2 ↦ ?_, ht'⟩
    have := hrows i (by omega) (by omega) b hb2
    rwa [e1, e2] at this
  refine ⟨hpc, σ', X, hH, hXF, hXsf, hXt, hb', hlink, fun q hq ↦ ⟨(hj.kcl q hq).1, (hj.kcl q hq).2,
    fun h2 l'' hts'' i hi hin ↦ ?_⟩, hj.wMay, hj.freedMay, hnew⟩
  obtain ⟨l', hts', hl'⟩ := hscr h2
  rw [TlsScratch.unique hts'' hts' hi] at hin
  have hnot : ¬ InScratch (scratchCell (A.tbs i) A.off) (lines i) q := fun h ↦ by
    have := (hj.lines h2 lines (hl h2) i hi).1 q h
    rcases hq with ⟨hw, -⟩ | hf
    · exact this.2.1 (.inl (BCtx.W_R hb.cpNw hw))
    · exact this.2.2.1 hf
  rcases hin with hin | hin
  · exact hnot (.inl hin)
  · rcases hl' i hi q hin with h | h | h
    · exact (hWF q hq).1 h
    · exact hnone (hWF q hq).2 h
    · obtain ⟨-, j, hjT, hqj⟩ := hLq q h
      have := (hj.lines h2 lines (hl h2) j hjT).1 q (.inr hqj)
      rcases hq with ⟨hw, -⟩ | hf
      · exact this.2.1 (.inl (BCtx.W_R hb.cpNw hw))
      · exact this.2.2.1 hf

end

/-! ## `drain`'s path -/

section
variable [Host]

/-- **The table's trampoline's contract** for every layout of its job (`trampoline_spec` of
`Trace/Drow.lean`, `Trace/Srow.lean`, `Trace/Krow.lean`). -/
def TblJob (rt : Runtime) (Sd : Nat) (A : AGhost) (tb : Tbl) : Prop :=
  ∀ L : AppendLayout, Consecutive L.pos L.len →
    JobSpec rt Sd A.T A.tbs A.off (appendJob tb.kind L.data tb.vt L.n) A.cell (AppendInv tb.kind L)
      (L.J tb.kind) (fun _ _ ↦ True) (appendEff tb.kind L.chunkPtr L.bytes L.pos L.len L.n) Eq (fun _ ↦ [])

theorem lbl0 {K0 o : Nat} (hcode : Placed code K0) {b : List Directive} (hb : b.IsInfixAt code o)
    (hne : b ≠ []) {l : Label} (hl : b[0]? = some (.label l)) : Kraken.label! l = Host.addrOf (K0 + o) := by
  have := (Placed.infix hcode hb hne).label hl
  rwa [Nat.add_zero] at this

/-- The join's end is the step's start. -/
theorem Tbl.lJ_addr {K0 : Nat} (hcode : Placed code K0) :
    ∀ tb : Tbl, Kraken.label! tb.lJ = Host.addrOf (K0 + tb.jOff)
  | .xor => lbl0 hcode b119_in_code (ne_nil_of_length b119_length (by decide)) rfl
  | .mul => lbl0 hcode b250_in_code (ne_nil_of_length b250_length (by decide)) rfl
  | .set => lbl0 hcode b381_in_code (ne_nil_of_length b381_length (by decide)) rfl
  | .deref => lbl0 hcode b511_in_code (ne_nil_of_length b511_length (by decide)) rfl
  | .jump => lbl0 hcode b641_in_code (ne_nil_of_length b641_length (by decide)) rfl
  | .kec => lbl0 hcode b773_in_code (ne_nil_of_length b773_length (by decide)) rfl

omit [Host] in
/-- The lock's frame word is the frame's. -/
theorem lockW_low {tb : Tbl} {S : Nat} {F q : BitVec 64} (hF : FrameFit S F) (h : lockW tb F q) : low F S q := by
  obtain ⟨-, h⟩ := h
  obtain ⟨j, hj, rfl⟩ := eq_off_of_inRange h
  have := tb.lockSlot_le
  exact hF.slot_low (by omega)

/-- **`drain`'s path to the join's end**: from `drain`'s call (`DLink`'s first case), under `drain`'s
contract and the table's trampoline's, `drain`'s run (`table_drain_rt`) and the join
(`tbl_after_drain`) reach the join's end, `BJoin` (`bjoin_post`); or a stop. -/
theorem hjoin_drain (tb : Tbl) {K0 : Nat} (hcode : Placed code K0) {rt : Runtime} {S Sw Sd : Nat}
    {A : AGhost} {m0 : MachineData} (hdr : DrainSpecRaceFree rt Sd A.cell A.off) (hjob : TblJob rt Sd A tb)
    (hzK : ∀ t q, (A.g t).Z q → ∃ t', t.idx ≤ t'.idx ∧ (A.g t').K q)
    {σd : RtState} {X : BCtx} {L : AppendLayout} {N C : Nat} {dp : BitVec 64} {dC : DataMem}
    {st : MachineState} (hL : L.data = slot A.F 96) (hLn : L.n = N) (h2 : 2 ≤ A.T)
    (hc : PCall tb (K0 + tb.pOff) Sd rt σd A.F A.it A.cell N C dp A.p A.wp A.T A.w0 Sw dC st)
    (h13 : tb.isKec = true → reg st.data .r13 = BitVec.ofNat 64 closedBit)
    (hpool : PoolAt A.p A.wp A.T dC) (hinv : AppendInv tb.kind L st.data.dmem)
    (hj : JPre rt S Sd tb A m0 σd X L st.data.dmem)
    {σL : RtState} {dS : DataMem} (hn : JNew S tb A m0 σL dS σd X L st.data.dmem)
    (h0 : (A.g tb).c0 ≤ chunksOf (A.g tb).E)
    (hcg : CellsGot A.T A.tbs A.off) :
    Eventually (step1 Host.exe) (fun st' ↦ BJoin tb K0 rt S A m0 σL dS st' ∨ AtStop st') st := by
  obtain ⟨m, hmd, hb⟩ := hj.bhyp
  obtain ⟨-, hXF, -, -⟩ := hj.hX
  have hF : FrameFit S A.F := hXF ▸ hb.frame
  obtain ⟨lines, htls, -⟩ := hj.link.scratch h2
  have hli := hj.lines h2 lines htls
  have hrsp0 : rspOf st.data = A.F - 8#64 := hc.2.2.1
  have hst : ∀ q, scratchRet st.data (Sd + drainFrame) q ↔ wakeSt A.F (Sd + drainFrame) q := fun q ↦ by
    unfold scratchRet wakeSt; rw [hrsp0]
  have hlowW : ∀ q, wakeSt A.F (Sd + drainFrame) q → low A.F S q := fun q h ↦ wakeSt_low hF hj.sd h
  have hnLq : ∀ q, PoolMem A.p A.wp A.T m0.dmem q →
      ¬ ∃ i < A.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q := fun q hq ⟨i, hi, hl⟩ ↦
    ((hli i hi).1 q (.inr hl)).2.2.2.2.1 hq
  refine Eventually.bind (table_drain_rt tb hdr (lines := lines) hj.hc hj.apart (hjob L hj.hc) hL hLn hc hinv
    htls (fun q hq ↦ ?_) (fun q hq ↦ hj.jStack q ((hst q).mp hq)) hcg) fun st1 h1 ↦ ?_
  · rcases hq with hq | hq
    · exact ⟨hj.jOwn q hq, hj.got q (.inr (.inl hq)), fun i hi hs ↦ ((hli i hi).1 q hs).1 hq⟩
    · have hl := hlowW q ((hst q).mp hq)
      exact ⟨(hj.link.frame q (.inl hl)).1, hj.got q (.inr (.inr (.inl hl))),
        fun i hi hs ↦ ((hli i hi).1 q hs).2.2.2.1 hl⟩
  rcases h1 with ⟨hpc1, hrsp1, hpost, σ', lines', hstep⟩ | hstop
  swap
  · exact .done _ (.inr hstop)
  rcases st1 with ⟨m', pc1⟩
  simp only at hpc1 hrsp1 hpost hstep
  subst hpc1
  -- What the join reads, off `drain`'s footprint.
  have hoffP : ∀ q, (InRange A.p poolBytes q ∨ InRange A.wp (workerBytes * A.T) q ∨ Statics q ∨
      lockW tb A.F q) → OffRt σd A.T A.tbs A.off lines q ∧ (st.data.dmem.get? q).isSome ∧
      ∀ i, L.pos 0 ≤ i → i < L.pos L.n → ¬ rowReg tb.kind L.chunkPtr i q := by
    intro q hq
    have hrw : ∀ i, L.pos 0 ≤ i → i < L.pos L.n → rowReg tb.kind L.chunkPtr i q →
        ¬ JKeep (tb.idx + 1) A X q ∧ ¬ PoolMem A.p A.wp A.T m0.dmem q ∧ ¬ low A.F S q :=
      fun i h0 hi hr ↦ by
        obtain ⟨a1, a2, a3, -⟩ := hj.rows q ⟨i, h0, hi, hr⟩
        exact ⟨a1, a2 h2, a3⟩
    rcases hq with hq | hq | hq | hq
    · exact ⟨⟨(hj.poolOff h2 q (.inl hq)).1, hj.got q (.inr (.inr (.inr (.inl ⟨h2, h2, .inl hq⟩)))),
        fun i hi hs ↦ ((hli i hi).1 q hs).2.2.2.2.1 ⟨h2, .inl hq⟩⟩, (hj.poolOff h2 q (.inl hq)).2.1,
        fun i h0 hi hr ↦ (hrw i h0 hi hr).2.1 ⟨h2, .inl hq⟩⟩
    · exact ⟨⟨(hj.poolOff h2 q (.inr (.inl hq))).1, hj.got q (.inr (.inr (.inr (.inl ⟨h2, h2, .inr (.inl hq)⟩)))),
        fun i hi hs ↦ ((hli i hi).1 q hs).2.2.2.2.1 ⟨h2, .inr (.inl hq)⟩⟩, (hj.poolOff h2 q (.inr (.inl hq))).2.1,
        fun i h0 hi hr ↦ (hrw i h0 hi hr).2.1 ⟨h2, .inr (.inl hq)⟩⟩
    · have hk : JKeep (tb.idx + 1) A X q := .inr (.inr (.inr (.inr (.inr (.inr hq)))))
      exact ⟨⟨(hj.poolOff h2 q (.inr (.inr hq))).1, hj.got q (.inr (.inr (.inr (.inr hq)))),
        fun i hi hs ↦ ((hli i hi).1 q hs).2.1 hk⟩, (hj.poolOff h2 q (.inr (.inr hq))).2.1,
        fun i h0 hi hr ↦ (hrw i h0 hi hr).1 hk⟩
    · have hl := lockW_low hF hq
      exact ⟨⟨(hj.link.frame q (.inl hl)).1, hj.got q (.inr (.inr (.inl hl))),
        fun i hi hs ↦ ((hli i hi).1 q hs).2.2.2.1 hl⟩, hj.frameMapped q (.inl hl),
        fun i h0 hi hr ↦ (hrw i h0 hi hr).2.2 hl⟩
  have hfm : Mapped st.data.dmem (A.F - 8#64) 176 := by rw [← hmd, ← hXF]; exact hb.frameMapped
  refine Eventually.mono (tbl_after_drain tb hcode (K0 := K0) hF hj.sd hpool hc h13
    ⟨hoffP, fun q hq ↦ (hj.poolOff h2 q hq).2.2, hj.frameP h2, hj.frameG, hj.poolG h2, hj.poolW h2,
      hj.poolS h2, hfm⟩ hpost hrsp1 hpost.2.2) fun st2 hj2 ↦ .inl ?_
  obtain ⟨hpc2, hrsp2, hdf2, hk2, hs2, hpool2⟩ := hj2
  have hmv := RtMove.of_rtStep hstep
  have hpoolNo : ∀ q, InRange A.p poolBytes q → ¬ σ'.own q := fun q hq ↦
    hmv.notOwn (hj.poolOff h2 q (.inl hq)).1 (hj.poolOff h2 q (.inl hq)).2.1 (hnLq q ⟨h2, .inl hq⟩)
  have hrt : RtAt rt σ' st2.data.dmem :=
    ⟨rt.inv_frame σ' _ _ hstep.1.1 fun q hq ↦ hs2 q fun hp ↦ hpoolNo q hp hq,
      LiveApart.of_kept hstep.1.2.1 hk2,
      GotSlots.of_sameOutside hstep.1.2.2 hs2 fun l hl i hi hp ↦
        hj.got _ (.inr (.inr (.inr (.inl ⟨h2, h2, .inl hp⟩)))) l hl i hi (inRange_self (by omega))⟩
  have hkd : Kept st.data.dmem st2.data.dmem := fun q hq ↦ hk2 q (hpost.2.1.2 q hq)
  -- The appended rows: `drain`'s, off its frame and the pool.
  have hrows : ∀ i, L.pos 0 ≤ i → i < L.pos L.n → ∀ b < tb.kind.size,
      st2.data.dmem.get? (rowAddr tb.kind L.chunkPtr i + BitVec.ofNat 64 b) = some (L.bytes i b) :=
    fun i hi0 hi b hb' ↦ by
      have a := hn.row_off hi hb'
      have hnp : ¬ InRange A.p poolBytes (rowAddr tb.kind L.chunkPtr i + BitVec.ofNat 64 b) := fun h ↦
        a.pool h2 ⟨h2, .inl h⟩
      rw [hs2 _ hnp]
      refine AppendBytes.row hpost.1 hi0 hi hb' fun hd ↦ ?_
      rcases hd with hd | hd | hd | hd | ⟨j, hjT, hd⟩
      · refine a.low (hlowW _ ((hst _).mp ?_))
        unfold scratch at hd; unfold scratchRet
        exact Nat.lt_of_lt_of_le hd (by omega)
      · rw [hc.2.2.2.1] at hd
        exact hnp (inRange_shift hd (by decide) (by decide))
      · exact a.own hd
      · exact isSome_not_isNone a.mapped hd
      · exact a.lines h2 lines htls j hjT hd
  refine bjoin_post hj hzK hn h0 (lines := lines) (fun _ ↦ htls) hmv (fun q h ↦ ⟨h2, h⟩)
    (fun b h ↦ ⟨h2, h⟩) hrt hrsp2 hdf2 hkd (fun q hq ↦ ?_) hrows (fun _ ↦ hpool2) (fun _ ↦ ?_) rfl
    (hpc2.trans (Tbl.lJ_addr hcode tb))
  · have hnp : ¬ InRange A.p poolBytes q := fun h ↦ hq (.inr (.inr (.inr (.inl ⟨h2, h⟩))))
    rw [hs2 q hnp]
    refine (hpost.1 q fun hd ↦ ?_).2 fun i h0 hi hr ↦ hq (.inl ⟨i, h0, hi, hr⟩)
    rcases hd with hd | hd | hd
    · refine hq (.inr (.inl ((hst q).mp ?_)))
      unfold scratch at hd; unfold scratchRet
      exact Nat.lt_of_lt_of_le hd (by omega)
    · rw [hc.2.2.2.1] at hd
      exact hnp (inRange_shift hd (by decide) (by decide))
    · rcases hd with hd | hd | hd
      · exact hq (.inr (.inr (.inr (.inr (.inl hd)))))
      · exact hq (.inr (.inr (.inr (.inr (.inr (.inl hd))))))
      · exact hq (.inr (.inr (.inr (.inr (.inr (.inr hd))))))
  · refine ⟨lines', TlsScratch.keep hstep.2.1 hk2 hs2 fun i hi q hq hp ↦ ?_, fun i hi q hq ↦ hstep.2.2.1 i hi q hq⟩
    exact ((hli i hi).1 q (.inl hq)).2.2.2.2.1 ⟨h2, .inl hp⟩

end

/-! ## The inline path, and both -/

section
variable [Host]

/-- **The inline path to the join's end**: from `DLink`'s second case, the row-copy loops
(`tbl_inline`) reach the join's end, `BJoin` (`bjoin_post`, the runtime unchanged). -/
theorem hjoin_inline (tb : Tbl) {K0 : Nat} (hcode : Placed code K0) {rt : Runtime} {S Sd : Nat}
    {A : AGhost} {m0 : MachineData} (halign : A.F.toNat % 16 = 0)
    (hzK : ∀ t q, (A.g t).Z q → ∃ t', t.idx ≤ t'.idx ∧ (A.g t').K q)
    {σd : RtState} {X : BCtx} {L : AppendLayout} {N C : Nat} {dp : BitVec 64} {d0 : DataMem}
    {st : MachineState} (hL : L.data = slot A.F 96) (hLn : L.n = N)
    (hin : PInline tb A.F A.it N C dp A.T d0 st) (hpool : 2 ≤ A.T → PoolAt A.p A.wp A.T st.data.dmem)
    (hinv : AppendInv tb.kind L st.data.dmem) (hj : JPre rt S Sd tb A m0 σd X L st.data.dmem)
    {σL : RtState} {dS : DataMem} (hn : JNew S tb A m0 σL dS σd X L st.data.dmem)
    (h0 : (A.g tb).c0 ≤ chunksOf (A.g tb).E) :
    Eventually (step1 Host.exe) (fun st' ↦ BJoin tb K0 rt S A m0 σL dS st' ∨ AtStop st') st := by
  obtain ⟨m, hmd, hb⟩ := hj.bhyp
  obtain ⟨-, hXF, -, -⟩ := hj.hX
  have hF : FrameFit S A.F := hXF ▸ hb.frame
  have hfm : Mapped st.data.dmem (A.F - 8#64) 176 := by rw [← hmd, ← hXF]; exact hb.frameMapped
  obtain ⟨lines, hl⟩ : ∃ lines, 2 ≤ A.T → TlsScratch σd A.T A.tbs A.off lines st.data.dmem := by
    by_cases h2 : 2 ≤ A.T
    · obtain ⟨lines, h, -⟩ := hj.link.scratch h2
      exact ⟨lines, fun _ ↦ h⟩
    · exact ⟨fun _ ↦ (0#64, 0), fun h ↦ absurd h h2⟩
  have hspillLow : ∀ q, tb.spill A.F q → low A.F S q := fun q hq ↦ by
    obtain ⟨-, h⟩ := hq
    obtain ⟨j, hjl, rfl⟩ := eq_off_of_inRange h
    exact hF.slot_low (by omega)
  have hrowJ : ∀ q, L.Rows tb.kind q → L.J tb.kind q := fun q h ↦ .inr h
  refine Eventually.mono (tbl_inline tb hcode hj.hc hj.apart hL hLn hin hinv hfm hF halign
    (fun q hq i h0 hi hr ↦ (hj.rows q ⟨i, h0, hi, hr⟩).2.2.1 (hF.low_of_frame hq)) hj.jSpill)
    fun st' ⟨hpc', hrsp', hdf', hab, hk⟩ ↦ .inl ?_
  -- Memory changed only in the rows and the spill slot.
  have hW : SameOutside st.data.dmem st'.data.dmem (fun q ↦ L.Rows tb.kind q ∨ tb.spill A.F q) :=
    fun q hq ↦ (hab q fun h ↦ hq (.inr h)).2 fun i h0 hi hr ↦ hq (.inl ⟨i, h0, hi, hr⟩)
  have hWo : ∀ q, L.Rows tb.kind q ∨ tb.spill A.F q → ¬ σd.own q ∧ GotApart q 1 := by
    rintro q (h | h)
    · exact ⟨hj.jOwn q (hrowJ q h), hj.got q (.inr (.inl (hrowJ q h)))⟩
    · have hl := hspillLow q h
      exact ⟨(hj.link.frame q (.inl hl)).1, hj.got q (.inr (.inr (.inl hl)))⟩
  have hin1 : ∀ x : BitVec 64, InRange x 1 x := fun x ↦ inRange_self (by omega)
  have hrt0 : RtAt rt σd st.data.dmem := by
    have hpre := hb.pre
    rw [← hmd]
    exact ⟨hpre.2.1, hpre.2.2.1, hpre.2.2.2.2.1⟩
  have hrt : RtAt rt σd st'.data.dmem :=
    ⟨rt.inv_frame σd _ _ hrt0.1 fun q hq ↦ hW q fun h ↦ (hWo q h).1 hq, LiveApart.of_kept hrt0.2.1 hk,
      GotSlots.of_sameOutside hrt0.2.2 hW fun l hl i hi h ↦ (hWo _ h).2 l hl i hi (hin1 _)⟩
  have hmv : RtMove σd σd (fun _ ↦ False)
      (fun q ↦ 2 ≤ A.T ∧ ∃ i < A.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q)
      st.data.dmem := ⟨fun _ h ↦ .inl h, fun _ hb _ ↦ hb, fun _ hb hn ↦ absurd hb hn⟩
  -- The pool's memory is neither a row nor the spill slot.
  have hPW : 2 ≤ A.T → ∀ q, InRange A.p poolBytes q ∨ InRange A.wp (workerBytes * A.T) q ∨ Statics q →
      ¬ (L.Rows tb.kind q ∨ tb.spill A.F q) := fun h2 q hq h ↦ by
    rcases h with h | h
    · obtain ⟨a1, a2, -⟩ := hj.rows q h
      rcases hq with hq | hq | hq
      · exact a2 h2 ⟨h2, .inl hq⟩
      · exact a2 h2 ⟨h2, .inr (.inl hq)⟩
      · exact a1 (.inr (.inr (.inr (.inr (.inr (.inr hq))))))
    · exact (hj.poolOff h2 q hq).2.2 (hspillLow q h)
  refine bjoin_post hj hzK hn h0 hl hmv (fun q h ↦ h) (fun b h ↦ h.elim) hrt hrsp'
    hdf' hk (fun q hq ↦ hW q fun h ↦ hq (h.elim .inl fun h ↦ .inr (.inr (.inl h))))
    (fun i hi0 hi b hb' ↦ AppendBytes.row hab hi0 hi hb' fun h ↦ (hn.row_off hi hb').low (hspillLow _ h))
    (fun h2 ↦ PoolAt.of_agree (hpool h2) hk (fun q hq ↦ hW q (hPW h2 q (.inl hq)))
      (fun q hq ↦ hW q (hPW h2 q (.inr (.inl hq)))) (fun q hq ↦ hW q (hPW h2 q (.inr (.inr hq)))))
    (fun h2 ↦ ⟨lines, TlsScratch.keep (hl h2) hk hW fun i hi q hq hw ↦ ?_, fun i hi q hq ↦
      .inr (.inr ⟨h2, i, hi, hq⟩)⟩) rfl (hpc'.trans (Tbl.lJ_addr hcode tb))
  have hc := (hj.lines h2 lines (hl h2) i hi).1 q (.inl hq)
  rcases hw with hw | hw
  · exact hc.1 (hrowJ q hw)
  · exact hc.2.2.2.1 (hspillLow q hw)

/-- **From a table's dispatch's end to its join's end** (`DLink`): `drain`'s path (`hjoin_drain`) or
the inline path (`hjoin_inline`), or a stop. -/
theorem hjoin_of (tb : Tbl) {K0 : Nat} (hcode : Placed code K0) {rt : Runtime} {S Sw Sd : Nat}
    {A : AGhost} {m0 : MachineData} (hdr : DrainSpecRaceFree rt Sd A.cell A.off) (hjob : TblJob rt Sd A tb)
    (halign : A.F.toNat % 16 = 0)
    (hzK : ∀ t q, (A.g t).Z q → ∃ t', t.idx ≤ t'.idx ∧ (A.g t').K q) {st : MachineState}
    (hcg : 2 ≤ A.T → CellsGot A.T A.tbs A.off) (h0 : (A.g tb).c0 ≤ chunksOf (A.g tb).E)
    {σL : RtState} {dS : DataMem} (h : DLink tb K0 rt S Sw Sd A m0 σL dS st) :
    Eventually (step1 Host.exe) (fun st' ↦ BJoin tb K0 rt S A m0 σL dS st' ∨ AtStop st') st := by
  rcases h with ⟨σd, X, L, N, C, dp, dC, hL, hLn, h2, hc, h13, hp, hinv, hj, hn⟩ |
    ⟨σd, X, L, N, C, dp, d0, hL, hLn, hin, hp, hinv, hj, hn⟩ | hs
  · exact hjoin_drain tb hcode hdr hjob hzK hL hLn h2 hc h13 hp hinv hj hn h0 (hcg h2)
  · exact hjoin_inline tb hcode halign hzK hL hLn hin hp hinv hj hn h0
  · exact .done _ (.inr hs)

end

end

end ProverX64V3Clmul.Trace.Append
