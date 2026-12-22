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

end ProverX64V3Clmul.Trace.Append
