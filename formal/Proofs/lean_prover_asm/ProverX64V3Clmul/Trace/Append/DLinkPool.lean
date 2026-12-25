module

public import ProverX64V3Clmul.Trace.Append.Joins

/-!
# The pool's clauses of `JPre` at a dispatch's end (x86-64)

`DLink` states `drain`'s call (`PCall`) with the run's pool `A.p`, its workers at `A.wp`, while a
dispatch's end (`DEnd`, `XEnd`) gives some `p`, `wp` with `PoolAt p wp T` at the publication's
entry memory. `AppendPre.pub_pool_eq` shows they are the run's: the publication reads `p` from
`POOL`'s word (a static, a byte the resize keeps, `Krd`) and `wp` from the `Pool`, both as at the
dispatch's entry, where the incoming link holds `PoolAt A.p A.wp`.

`AppendPre.dpool` gives `JPre`'s pool clauses (`DPool`) at the dispatch's end memory `d` and runtime
`σd`, from the `Pool`, the workers' array and the statics being off `σd` and data memory there.
`AppendPre.frameG` is the one pool clause that holds with fewer than two threads.

The pool's memory lies in the pool's own heap blocks, live at every link and in no block a table
keeps (`AppendPre.pool_live`, `notB_of_pool`). A dispatch, which writes only its tables' blocks, fresh
blocks, the frame and `IN_TASK`, leaves the pool's memory as its tasks' end found it
(`AppendPre.pool_ds`).
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

section
variable [Kraken.Labels]

/-- **The pool's clauses of `JPre`** with two threads at least, memory `d`, the runtime at `σd`: the
`Pool`, the workers' array and the statics off the runtime, data memory and off the frame and the
stack below it; the `Pool` apart from the frame, `GLOBAL_PANIC_COUNT`, the workers' array and the
statics. -/
structure DPool (S : Nat) (A : AGhost) (σd : RtState) (d : DataMem) : Prop where
  poolOff : ∀ q, InRange A.p poolBytes q ∨ InRange A.wp (workerBytes * A.T) q ∨ Statics q →
    ¬ σd.own q ∧ (d.get? q).isSome ∧ ¬ low A.F S q
  frameP : Apart (A.F - 8#64) 176 A.p poolBytes
  poolG : Apart A.p poolBytes (addrOf globalPanicCountLabel) 8
  poolW : Apart A.p poolBytes A.wp (workerBytes * A.T)
  poolS : ∀ q, InRange A.p poolBytes q → ¬ Statics q

namespace AppendPre

variable {rt : Runtime} {S Sw Sd : Nat} {A : AGhost} {m0 : MachineData}
  (hpre : AppendPre rt S Sw Sd A m0)
include hpre

/-- The statics are bytes table `tb`'s resize keeps. -/
theorem stat_krd (tb : Tbl) {q : BitVec 64} (hq : Statics q) : A.Krd tb q :=
  (hpre.pub tb).pubK q (.inl hq)

/-- A byte table `tb`'s resize keeps is off the frame and the stack below it. -/
theorem krd_not_low (tb : Tbl) {q : BitVec 64} (hq : A.Krd tb q) : ¬ low A.F S q :=
  (hpre.thyp tb).keepLow q (hpre.kd_of_krd hq)

/-- The pool's memory is off the frame and the stack below it. -/
theorem pool_not_low (hT : 2 ≤ A.T) {q : BitVec 64} (hq : PoolMem A.p A.wp A.T m0.dmem q) :
    ¬ low A.F S q :=
  (hpre.thyp .xor).keepLow q (hpre.pool_kd hT .xor hq)

/-- **`GLOBAL_PANIC_COUNT` is apart from the frame**: the statics are bytes the resize keeps. -/
theorem frameG : Apart (A.F - 8#64) 176 (addrOf globalPanicCountLabel) 8 :=
  (hpre.thyp .xor).frame.apart (by decide) fun i hi hl ↦
    hpre.krd_not_low .xor ((hpre.pub .xor).pubK _ (.inl (.inr (.inr (inRange_off0 hi (by decide)))))) hl

/-- **The publication's pool is the run's**: at table `tb`'s publication's entry memory `d1`, where
the bytes the resize keeps and the `Pool`'s are as at the dispatch's entry `dE` (`PoolAt A.p A.wp`),
`POOL`'s word is `A.p` and the `Pool`'s workers' word `A.wp`. -/
theorem pub_pool_eq (tb : Tbl) {dE d1 : DataMem} (hE : PoolAt A.p A.wp A.T dE)
    (hK : ∀ q, A.Krd tb q → d1.get? q = dE.get? q)
    (hP : ∀ q, InRange A.p poolBytes q → d1.get? q = dE.get? q) {p wp : BitVec 64}
    (hp : PoolAt p wp A.T d1) : p = A.p ∧ wp = A.wp := by
  -- `POOL`'s word: a static.
  have hst : ∀ i < 8, d1.get? (addrOf poolLabel + BitVec.ofNat 64 i) =
      dE.get? (addrOf poolLabel + BitVec.ofNat 64 i) := fun i hi ↦
    hK _ ((hpre.pub tb).pubK _ (.inl (.inr (.inl (inRange_off0 (by unfold poolStaticBytes; omega) (by decide))))))
  have hpe : p.toNat = A.p.toNat :=
    (PoolAt.static hp).1.2.symm.trans ((PoolAt.static hE).1.of_agree hst).2
  -- The workers' word: in the `Pool`.
  have hwk : ∀ i < 8, d1.get? (A.p + BitVec.ofNat 64 poolWorkers + BitVec.ofNat 64 i) =
      dE.get? (A.p + BitVec.ofNat 64 poolWorkers + BitVec.ofNat 64 i) := fun i hi ↦ by
    refine hP _ ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_off0 (by unfold poolWorkers poolBytes; omega) (by decide)
  have e : p = A.p := BitVec.eq_of_toNat_eq hpe
  subst e
  exact ⟨rfl, BitVec.eq_of_toNat_eq ((PoolAt.workers hp).1.2.symm.trans ((PoolAt.workers hE).1.of_agree hwk).2)⟩

/-- **`JPre`'s pool clauses at a dispatch's end**, two threads at least, memory `d`, the runtime at
`σd`: from the `Pool`, the workers' array and the statics off `σd` and data memory in `d`. -/
theorem dpool (hT : 2 ≤ A.T) {σd : RtState} {d : DataMem}
    (hoff : ∀ q, InRange A.p poolBytes q ∨ InRange A.wp (workerBytes * A.T) q ∨ Statics q →
      ¬ σd.own q ∧ (d.get? q).isSome) : DPool S A σd d := by
  have hpool := hpre.pool hT
  have hnl : ∀ q, InRange A.p poolBytes q ∨ InRange A.wp (workerBytes * A.T) q ∨ Statics q →
      ¬ low A.F S q := by
    rintro q (h | h | h)
    · exact hpre.pool_not_low hT ⟨hT, .inl h⟩
    · exact hpre.pool_not_low hT ⟨hT, .inr (.inl h)⟩
    · exact hpre.krd_not_low .xor (hpre.stat_krd .xor h)
  refine ⟨fun q hq ↦ ⟨(hoff q hq).1, (hoff q hq).2, hnl q hq⟩, ?_, ?_, hpool.workers,
    fun q hq ↦ hpool.not_statics ⟨hT, .inl hq⟩⟩
  · exact (hpre.thyp .xor).frame.apart (by decide) fun i hi hl ↦
      hnl _ (.inl (inRange_off0 hi (by decide))) hl
  · exact apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
      hpool.not_statics ⟨hT, .inl hin⟩ (.inr (.inr (inRange_off0 hi (by decide))))

/-- **A `Pool` byte is none of the bytes a join's end keeps**, two threads at least, for table
`tb`'s step context `X` (the frame `A.F`, the `RowSet` `A.sf`, the table's header, `IN_TASK` at `A.it`)
whose chunks' `Vec`s hold no byte of the pool's memory: not a word the step reads (`BCtx.R`), no
table's footprint, not the saved registers' words, the parts' end or count, the workers' array or the
statics. -/
theorem pool_off_keep (tb : Tbl) (hT : 2 ≤ A.T) {X : BCtx} (hXF : X.F = A.F) (hXsf : X.sf = A.sf)
    (hXH : X.H = tb.H) (hXt : X.tls = A.it)
    (hcpN : ∀ q, InRange X.cp (24 * X.C) q → ¬ PoolMem A.p A.wp A.T m0.dmem q)
    {q : BitVec 64} (hq : InRange A.p poolBytes q) :
    ¬ X.R q ∧ (∀ t, ¬ (A.g t).FP q) ∧ ¬ upper A.F q ∧ ¬ InRange (slot A.F 128) 8 q ∧
      ¬ InRange (slot A.F 152) 8 q ∧ ¬ InRange A.wp (workerBytes * A.T) q ∧ ¬ Statics q := by
  have hpool := hpre.pool hT
  have hnl := hpre.pool_not_low hT ⟨hT, .inl hq⟩
  have hF := (hpre.thyp tb).frame
  -- A frame word below `F + 168` is off the `Pool`: it is low.
  have hslot : ∀ o, o + 8 ≤ 168 → ¬ InRange (slot A.F o) 8 q := fun o ho h ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_off_of_inRange h
    exact hnl (hF.slot_low (by omega))
  -- A byte of the table's header is a footprint byte, off the pool's memory.
  have hhdr : ∀ o n, o + n ≤ 32 → ¬ InRange (A.sf + BitVec.ofNat 64 (tb.H + o)) n q := fun o n hon h ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_off_of_inRange h
    refine hpre.fpPool hT tb _ (hpre.fpHdr tb _ ?_) ⟨hT, .inl hq⟩
    rw [add_ofNat_add_ofNat, show tb.H + o + j = tb.H + (o + j) by omega, ← add_ofNat_add_ofNat]
    exact inRange_off0 (by omega) (by decide)
  refine ⟨?_, fun t ht ↦ hpre.fpPool hT t q ht ⟨hT, .inl hq⟩, fun hu ↦ ?_, hslot 128 (by omega),
    hslot 152 (by omega), fun hw ↦ not_inRange_of_apart hpool.workers (PoolAt.bytes hpool.pool).2
      (PoolAt.array hpool.pool).2 hw hq, hpool.not_statics ⟨hT, .inl hq⟩⟩
  · intro h
    unfold BCtx.R at h
    rcases h with ⟨o, ho, h⟩ | h | h | h | h
    · rw [hXF] at h
      simp only [bSlots, List.mem_cons, List.not_mem_nil, or_false] at ho
      exact hslot o (by omega) h
    · rw [BCtx.r1, hXsf, hXH] at h; exact hhdr 8 24 (by omega) h
    · rw [BCtx.lenA, hXsf, hXH] at h; exact hhdr 24 8 (by omega) h
    · have e : q = A.it := hXt ▸ eq_of_inRange_one h
      subst e
      exact hpool.itApart ⟨hT, .inl hq⟩
    · exact hcpN q h ⟨hT, .inl hq⟩
  · obtain ⟨eF, hFn, -, -⟩ := hpre.pro.nums
    have := upper_nums hFn hu
    exact (hpre.k_off (hpre.pool_kd hT tb ⟨hT, .inl hq⟩)).1 ((Runtime.inRange_iff (by omega)).mpr (by omega))

end AppendPre

end

section
variable [Host]

open ProverAsm.Statement.TranscriptTier (VecHdr InRegions)

namespace AppendPre

variable {rt : Runtime} {S Sw Sd : Nat} {A : AGhost} {m0 : MachineData}
  (hpre : AppendPre rt S Sw Sd A m0)
include hpre

/-- **Table `tb`'s dispatch keeps the pool's memory**: from the link before the table (`σL`, memory
`dS`) and what the dispatch leaves (`DState`, from its entry `mE`), a byte of the pool's memory at the
run's entry is live at `σL`, none of the table's old buffer's, as at `mE` at the tasks' end (`dT`; a
byte the dispatch keeps), and at the copy's end live at `σ`, none of the new buffer's and as at the
tasks' end (the resize and the copy keep the live blocks but the old buffer, `AState.fixed`). -/
theorem pool_ds (tb : Tbl) (hT : 2 ≤ A.T) {mE : MachineData} {σL : RtState} {dS : DataMem}
    (hl : Link rt S tb.idx A m0 σL dS) {tls : BitVec 64} {σT : RtState} {hv : VecHdr} {dT : DataMem}
    {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {dC d : DataMem}
    (hds : DState tb rt S mE σL dS A.F (A.Kd tb) (A.Zd tb) (A.Krd tb) (A.Bd tb) (A.g tb).Q
      (A.g tb).start tls A.sf (A.g tb).c0 (A.g tb).cp0 (A.g tb).hc0 σT hv dT σ hc cp dp dC d)
    {q : BitVec 64} (hq : PoolMem A.p A.wp A.T m0.dmem q) :
    InLive σL q ∧ ¬ InRegions ((A.g tb).hc0.block 24) q ∧ dT.get? q = mE.dmem.get? q ∧
      InLive σ q ∧ ¬ InRegions (hc.block 24) q ∧ dC.get? q = dT.get? q := by
  obtain ⟨b, hb, hin, hn⟩ := hpre.pool_live hT hl hq
  have hlp := hds.loop
  have hbT : b ∈ σT.live := hlp.liveL b hb
  have hold : ¬ InRegions ((A.g tb).hc0.block 24) q := fun ⟨b', hb', hin'⟩ ↦
    notB_of_pool hlp.rt.2.1 hbT hin hn ((hpre.rtab tb).bBuf b' hb') (hlp.bLive b' ((hpre.rtab tb).bBuf b' hb'))
      hin'
  obtain ⟨h1, h2, h3⟩ := hds.ast.fixed q ⟨b, hbT, hin⟩ hold
  exact ⟨⟨b, hb, hin⟩, hold, (hlp.keep q (hpre.pool_kd hT tb hq)).1, h1, h2, h3⟩

end AppendPre

end

end

end ProverX64V3Clmul.Trace.Append
