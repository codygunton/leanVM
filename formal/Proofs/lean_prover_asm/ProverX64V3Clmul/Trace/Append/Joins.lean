module

public import ProverX64V3Clmul.Trace.Append.Link
public import ProverX64V3Clmul.Trace.Append.InlineAll

/-!
# From a table's dispatch's end to its join's end, linked (x86-64)

`HJoin` (`Link.lean`) asks, from a table's dispatch's end (`DEnd`), for the join's end with
`between_spec`'s hypotheses and the link after the table (`BJoin`). This module states what the
dispatch's end must hold for that (`DLink`), and proves `HJoin` from it (`hjoin_of`): `drain`'s run
(`table_drain_rt`) and the join (`tbl_after_drain`), or the inline path (`tbl_inline`), carry it to
the join's end.

`DLink` is `DEnd`'s cases with, at the dispatch's end memory `d` and runtime `σd`, `JPre`: the step's
hypotheses at `d` (`BHyp` of some machine state with memory `d`), the link's facts but the pool's
(the pool is mid-dispatch: `PoolAt` holds at the publication's entry memory instead), and what
`drain` and the join need: the table's rows apart and in none of the bytes the step or the link
read (`BCtx.R`, `LinkR`), the workers' scratches off the job's bytes and the step's, the job's bytes
off the runtime and the GOT and off `drain`'s stack.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- The bytes `between_spec` reads at a join's end: the frame's words (`IN_TASK`'s address, `end`,
the tasks' `Vec`, the `RowSet`, the parts, `dst`'s `Vec`), the table's chunks' `Vec` and length
words, `IN_TASK` and the chunks' `Vec`s. -/
def BCtx.R (X : BCtx) (q : BitVec 64) : Prop :=
  (∃ o ∈ [8, 16, 56, 64, 80, 88, 104, 112], InRange (slot X.F o) 8 q) ∨ InRange X.r1 24 q ∨
    InRange X.lenA 8 q ∨ InRange X.tls 1 q ∨ InRange X.cp (24 * X.C) q

section
variable [Kraken.Labels]

/-- The bytes the link after `n` tables reads: the frame and the stack below it, the saved
registers' words, the later tables' kept bytes, the pool's memory and the statics. -/
def LinkR (S n : Nat) (A : AGhost) (m0 : MachineData) (q : BitVec 64) : Prop :=
  low A.F S q ∨ upper A.F q ∨ (∃ t, n ≤ t.idx ∧ (A.g t).K q) ∨ PoolMem A.p A.wp A.T m0.dmem q ∨
    Statics q

/-- **What table `tb`'s dispatch leaves for its join**, memory `d`, the runtime at `σd`, the step's
context `X`, the job's layout `L`:
- `bhyp`, `hX`: the step's hypotheses at `d` for the table's `Rows`, the frame `A.F`, the `RowSet`
  `A.sf`, `IN_TASK` at `A.it`;
- `kept` to `wP`: `Link`'s facts after the table but the pool's;
- `kcl`: the bytes the step writes or frees none a later table keeps;
- `hc`, `apart`, `rows`: the job's tasks consecutive, its rows apart and in none of the bytes the
  step, the link or `IN_TASK` read;
- `scratch`: the workers' scratches in place, off what the link after the table reads (`LineOff` at
  the table) and off the job's bytes, the step's and the blocks it frees;
- `lineSrc`: the bytes the runtime may hand out as a new line (its own, the unmapped) off what the
  link after the table reads;
- `got`, `jOwn`, `jStack`: the bytes the job, the step and the link read off the GOT, the job's off
  the runtime's memory and off `drain`'s stack (`Sd + drainFrame` bytes below the return slot);
- `poolOff` to `poolS`: what the join reads (the `Pool`, the workers' array, the statics) off the
  runtime's memory, data memory, off the frame, and apart as `DrainOffT` states. -/
structure JPre (rt : Runtime) (S Sd : Nat) (tb : Tbl) (A : AGhost) (m0 : MachineData) (σd : RtState)
    (X : BCtx) (L : AppendLayout) (d : DataMem) : Prop where
  bhyp : ∃ m : MachineData, m.dmem = d ∧ BHyp rt S σd X m
  hX : X.H = tb.H ∧ X.F = A.F ∧ X.sf = A.sf ∧ X.tls = A.it
  kept : Kept m0.dmem d
  fp : ∀ t, tb.idx < t.idx → ∀ q, (A.g t).FP q → d.get? q = m0.dmem.get? q
  own : ∀ t, tb.idx < t.idx → ∀ q, (A.g t).K q → ¬ σd.own q
  zLive : ∀ t, tb.idx < t.idx → ∀ q, (A.g t).Z q → ¬ InLive σd q
  bLive : ∀ t, tb.idx < t.idx → ∀ b ∈ (A.g t).B, b ∈ σd.live
  frame : ∀ q, low A.F S q ∨ upper A.F q → ¬ σd.own q ∧ ¬ InLive σd q
  saved : PSaved A.F m0 d
  wpp : tb.idx + 1 ≤ Tbl.kec.idx → WordAt d (slot A.F 88) 8 A.Q0.pp.toNat
  wlast : WordAt d (slot A.F 128) 8 (A.Q0.ent A.Q0.P).toNat
  wP : WordAt d (slot A.F 152) 8 A.Q0.P
  kcl : ∀ q, X.W q ∨ X.Freed q → ∀ t, tb.idx < t.idx → ¬ (A.g t).K q
  hc : Consecutive L.pos L.len
  apart : RowsApart tb.kind L.chunkPtr (L.pos L.n) A.cell
  rows : ∀ i, L.pos 0 ≤ i → i < L.pos L.n → ∀ q, rowReg tb.kind L.chunkPtr i q →
    ¬ X.R q ∧ ¬ LinkR S (tb.idx + 1) A m0 q ∧ ¬ InRange A.it 1 q
  scratch : 2 ≤ A.T → ∃ lines, TlsScratch σd A.T A.tbs A.off lines d ∧
    ∀ i < A.T, ∀ q, InScratch (scratchCell (A.tbs i) A.off) (lines i) q →
      LineOff S tb.idx A m0 q ∧ ¬ L.J tb.kind q ∧ ¬ X.R q ∧ ¬ X.Freed q ∧ ¬ Statics q
  lineSrc : ∀ q, σd.own q ∨ (d.get? q).isNone → LineOff S (tb.idx + 1) A m0 q
  got : ∀ q, X.R q ∨ L.J tb.kind q ∨ LinkR S (tb.idx + 1) A m0 q → GotApart q 1
  jOwn : ∀ q, L.J tb.kind q → ¬ σd.own q
  jStack : ∀ q, wakeSt A.F (Sd + drainFrame) q → ¬ L.J tb.kind q
  poolOff : ∀ q, InRange A.p poolBytes q ∨ InRange A.wp (workerBytes * A.T) q ∨ Statics q →
    ¬ σd.own q ∧ (d.get? q).isSome ∧ ¬ low A.F S q
  frameP : 2 ≤ A.T → Apart (A.F - 8#64) 176 A.p poolBytes
  frameG : Apart (A.F - 8#64) 176 (addrOf globalPanicCountLabel) 8
  poolG : 2 ≤ A.T → Apart A.p poolBytes (addrOf globalPanicCountLabel) 8
  poolW : 2 ≤ A.T → Apart A.p poolBytes A.wp (workerBytes * A.T)
  poolS : 2 ≤ A.T → ∀ q, InRange A.p poolBytes q → ¬ Statics q

end

section
variable [Host]

/-- **Table `tb`'s dispatch's end, linked**: `drain`'s call (`PCall`, with two threads at least,
`CLOSED` in R13 for `KECCAK`, the pool between two dispatches at the publication's entry memory
`dC`), or the inline path (`PInline`, the pool between two dispatches in memory with two threads),
each with the job's invariant for its layout `L` (its environment at `F + 96`, its `N` tasks) and
`JPre` at the dispatch's end; or a stop. -/
def DLink (tb : Tbl) (K0 : Nat) (rt : Runtime) (S Sw Sd : Nat) (A : AGhost) (m0 : MachineData)
    (st : MachineState) : Prop :=
  (∃ σd X L N C dp dC, L.data = slot A.F 96 ∧ L.n = N ∧ 2 ≤ A.T ∧
    PCall tb (K0 + tb.pOff) Sd rt σd A.F A.it A.cell N C dp A.p A.wp A.T A.w0 Sw dC st ∧
    (tb.isKec = true → reg st.data .r13 = BitVec.ofNat 64 closedBit) ∧
    PoolAt A.p A.wp A.T dC ∧ AppendInv tb.kind L st.data.dmem ∧
    JPre rt S Sd tb A m0 σd X L st.data.dmem) ∨
  (∃ σd X L N C dp d0, L.data = slot A.F 96 ∧ L.n = N ∧ PInline tb A.F A.it N C dp A.T d0 st ∧
    (2 ≤ A.T → PoolAt A.p A.wp A.T st.data.dmem) ∧ AppendInv tb.kind L st.data.dmem ∧
    JPre rt S Sd tb A m0 σd X L st.data.dmem) ∨
  AtStop st

end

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

end ProverX64V3Clmul.Trace.Append
