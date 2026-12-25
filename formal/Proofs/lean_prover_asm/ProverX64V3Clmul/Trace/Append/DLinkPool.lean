module

public import ProverX64V3Clmul.Trace.Append.Joins

/-!
# The pool's clauses of `JPre` at a dispatch's end (x86-64)

`DLink` states `drain`'s call (`PCall`) with the run's pool `A.p`, its workers at `A.wp`, while a
dispatch's end (`DEnd`, `XEnd`) gives some `p`, `wp` with `PoolAt p wp T` at the publication's
entry memory. `AppendPre.pub_pool_eq` shows they are the run's: the publication reads `p` from
`POOL`'s word and `wp` from the `Pool`, bytes the resize keeps (`Krd`) from the dispatch's entry,
where the incoming link holds `PoolAt A.p A.wp`.

`AppendPre.dpool` gives `JPre`'s pool clauses (`DPool`) at the dispatch's end memory `d` and runtime
`σd`, from the bytes the resize keeps being as at the entry, mapped and not `σd`'s at the
publication's entry memory `d1`, which `d` keeps mapped. `AppendPre.frameG` is the one pool clause
that holds with fewer than two threads.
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

/-- The `Pool`, the workers' array and the statics are bytes table `tb`'s resize keeps. -/
theorem pool_krd (tb : Tbl) (hT : 2 ≤ A.T) {q : BitVec 64}
    (hq : InRange A.p poolBytes q ∨ InRange A.wp (workerBytes * A.T) q ∨ Statics q) : A.Krd tb q := by
  rcases hq with h | h | h
  · exact hpre.poolK hT tb q (.inl h)
  · exact hpre.poolK hT tb q (.inr (.inl h))
  · exact (hpre.pub tb).pubK q (.inl h)

/-- A byte table `tb`'s resize keeps is off the frame and the stack below it. -/
theorem krd_not_low (tb : Tbl) {q : BitVec 64} (hq : A.Krd tb q) : ¬ low A.F S q :=
  (hpre.thyp tb).keepLow q (hpre.kd_of_krd hq)

/-- **`GLOBAL_PANIC_COUNT` is apart from the frame**: the statics are bytes the resize keeps. -/
theorem frameG : Apart (A.F - 8#64) 176 (addrOf globalPanicCountLabel) 8 :=
  (hpre.thyp .xor).frame.apart (by decide) fun i hi hl ↦
    hpre.krd_not_low .xor ((hpre.pub .xor).pubK _ (.inl (.inr (.inr (inRange_off0 hi (by decide)))))) hl

/-- **The publication's pool is the run's**: at table `tb`'s publication's entry memory `d1`, where
the bytes the resize keeps are as at the dispatch's entry `dE` (`PoolAt A.p A.wp`), `POOL`'s word
is `A.p` and the `Pool`'s workers' word `A.wp`. -/
theorem pub_pool_eq (tb : Tbl) (hT : 2 ≤ A.T) {dE d1 : DataMem} (hE : PoolAt A.p A.wp A.T dE)
    (hK : ∀ q, A.Krd tb q → d1.get? q = dE.get? q) {p wp : BitVec 64} (hp : PoolAt p wp A.T d1) :
    p = A.p ∧ wp = A.wp := by
  have hw : ∀ {a : BitVec 64} {n v : Nat}, (∀ i < n, A.Krd tb (a + BitVec.ofNat 64 i)) →
      WordAt dE a n v → WordAt d1 a n v := fun hka hw ↦ hw.of_agree fun i hi ↦ hK _ (hka i hi)
  -- `POOL`'s word: a static.
  have hst : ∀ i < 8, A.Krd tb (addrOf poolLabel + BitVec.ofNat 64 i) := fun i hi ↦
    (hpre.pub tb).pubK _ (.inl (.inr (.inl (inRange_off0 (by unfold poolStaticBytes; omega) (by decide)))))
  have hpe : p.toNat = A.p.toNat :=
    (PoolAt.static hp).1.2.symm.trans (hw hst (PoolAt.static hE).1).2
  -- The workers' word: in the `Pool`.
  have hwk : ∀ i < 8, A.Krd tb (A.p + BitVec.ofNat 64 poolWorkers + BitVec.ofNat 64 i) := fun i hi ↦ by
    refine hpre.poolK hT tb _ (.inl ?_)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_off0 (by unfold poolWorkers poolBytes; omega) (by decide)
  have e : p = A.p := BitVec.eq_of_toNat_eq hpe
  subst e
  exact ⟨rfl, BitVec.eq_of_toNat_eq ((PoolAt.workers hp).1.2.symm.trans (hw hwk (PoolAt.workers hE).1).2)⟩

/-- **`JPre`'s pool clauses at table `tb`'s dispatch's end**, two threads at least, memory `d`, the
runtime at `σd`: the bytes the resize keeps are, at the publication's entry memory `d1`, as at the
dispatch's entry `dE`, mapped there and not `σd`'s; `d` keeps `d1`'s data memory. -/
theorem dpool (tb : Tbl) (hT : 2 ≤ A.T) {σd : RtState} {dE d1 d : DataMem}
    (hK : ∀ q, A.Krd tb q → d1.get? q = dE.get? q ∧ (dE.get? q).isSome ∧ ¬ σd.own q)
    (hk : Kept d1 d) : DPool S A σd d := by
  have hpool := hpre.pool hT
  refine ⟨fun q hq ↦ ?_, ?_, ?_, hpool.workers, fun q hq ↦ hpool.not_statics (.inl hq)⟩
  · have hkr := hpre.pool_krd tb hT hq
    obtain ⟨h1, h2, h3⟩ := hK q hkr
    exact ⟨h3, hk q (by rw [h1]; exact h2), hpre.krd_not_low tb hkr⟩
  · exact (hpre.thyp tb).frame.apart (by decide) fun i hi hl ↦
      hpre.krd_not_low tb (hpre.pool_krd tb hT (.inl (inRange_off0 hi (by decide)))) hl
  · exact apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
      hpool.not_statics (.inl hin) (.inr (.inr (inRange_off0 hi (by decide))))

/-- **A `Pool` byte is none of the bytes a join's end keeps**, two threads at least, for table
`tb`'s step context `X` (the frame `A.F`, the `RowSet` `A.sf`, the table's header, `IN_TASK` at `A.it`)
whose chunks' `Vec` is live at `σ`, where the bytes the resize keeps are in no live block: not a word
the step reads (`BCtx.R`), no table's footprint, not the saved registers' words, the parts' end or
count, the workers' array or the statics. -/
theorem pool_off_keep (tb : Tbl) (hT : 2 ≤ A.T) {X : BCtx} (hXF : X.F = A.F) (hXsf : X.sf = A.sf)
    (hXH : X.H = tb.H) (hXt : X.tls = A.it) {σ : RtState}
    (hcp : ∀ q, InRange X.cp (24 * X.C) q → InLive σ q) (hKL : ∀ q, A.Krd tb q → ¬ InLive σ q)
    {q : BitVec 64} (hq : InRange A.p poolBytes q) :
    ¬ X.R q ∧ (∀ t, ¬ (A.g t).FP q) ∧ ¬ upper A.F q ∧ ¬ InRange (slot A.F 128) 8 q ∧
      ¬ InRange (slot A.F 152) 8 q ∧ ¬ InRange A.wp (workerBytes * A.T) q ∧ ¬ Statics q := by
  have hpool := hpre.pool hT
  have hkr : A.Krd tb q := hpre.pool_krd tb hT (.inl hq)
  have hnl := hpre.krd_not_low tb hkr
  have hF := (hpre.thyp tb).frame
  -- A frame word below `F + 168` is off the `Pool`: it is low.
  have hslot : ∀ o, o + 8 ≤ 168 → ¬ InRange (slot A.F o) 8 q := fun o ho h ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_off_of_inRange h
    exact hnl (hF.slot_low (by omega))
  -- A byte of the table's header is a footprint byte, off the pool's memory.
  have hhdr : ∀ o n, o + n ≤ 32 → ¬ InRange (A.sf + BitVec.ofNat 64 (tb.H + o)) n q := fun o n hon h ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_off_of_inRange h
    refine hpre.fpPool hT tb _ (hpre.fpHdr tb _ ?_) (.inl hq)
    rw [add_ofNat_add_ofNat, show tb.H + o + j = tb.H + (o + j) by omega, ← add_ofNat_add_ofNat]
    exact inRange_off0 (by omega) (by decide)
  refine ⟨?_, fun t ht ↦ hpre.fpPool hT t q ht (.inl hq), fun hu ↦ ?_, hslot 128 (by omega),
    hslot 152 (by omega), fun hw ↦ not_inRange_of_apart hpool.workers (PoolAt.bytes hpool.pool).2
      (PoolAt.array hpool.pool).2 hw hq, hpool.not_statics (.inl hq)⟩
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
      exact hpool.itApart (.inl hq)
    · exact hKL q hkr (hcp q h)
  · obtain ⟨eF, hFn, -, -⟩ := hpre.pro.nums
    have := upper_nums hFn hu
    exact (hpre.k_off (hpre.kd_of_krd hkr)).1 ((Runtime.inRange_iff (by omega)).mpr (by omega))

end AppendPre

end

end

end ProverX64V3Clmul.Trace.Append
