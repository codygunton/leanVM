module

public import ProverAsm.Runtime.X64.PoolInit.TurnReady

/-!
# The creation of a worker's thread (x86-64)

`create_at`: `pthread_create`'s call of a turn, from its contract (`PthreadCreateSpec`) and the worker's start
(`WorkerStartSpec`): it returns with the turn as it was and an error number, or with one thread more
(`TailAt`), if the nominal stack size `n` leaves the worker enough (`hstack`; `TurnPool.lean` derives it).

- `StartRun`: what holds of the new thread at the return, whether it has run to its first wait or not at all. Its start block,
  its closure, its name, its stack and its `CURRENT` are the runtime's then; its other thread-locals are nobody's but its own;
- `PoolMade.start`, `StartRun.threads`: the pool and the threads with one more; `ran_tail`: the turn after the creation.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Hrk
open ProverAsm.Runtime.Topo ProverAsm.Runtime.Spawn
open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome inRange_num)

public section

section Pool

variable {σ σa σb : RtState} {m : MachineData} {d d' : DataMem} {p wp t x : BitVec 64} {T i off : Nat}
  {tbs tbs' : Nat → BitVec 64}

/-- The entry of another worker. -/
theorem rows_same (hN : NoWrap wp (workerBytes * T)) (hiT : i < T)
    (hsame : ∀ q, InRange wp (workerBytes * T) q → ¬ InRange (rowAt wp i) 12 q → d'.get? q = d.get? q) {j : Nat}
    (hj : j < T) (hji : j ≠ i) : ∀ o < 24, d'.get? (wp + BitVec.ofNat 64 (workerBytes * j + o)) =
      d.get? (wp + BitVec.ofNat 64 (workerBytes * j + o)) := fun o ho ↦ by
  have hNw : wp.toNat + 24 * T ≤ 2 ^ 64 := hN
  refine hsame _ (inRange_ofNat (by unfold workerBytes; omega) (by unfold workerBytes; omega)) fun hc ↦ ?_
  obtain ⟨u, hu, he⟩ := exists_of_inRange hc
  have e := congrArg BitVec.toNat he
  unfold rowAt workerBytes at e
  rw [addr_add, BitVec.toNat_add, BitVec.toNat_add, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
  omega

/-- What an entry's first 12 bytes say: its `Once` word and its handle. -/
theorem entry_same {j : Nat} (he : ∀ o < 12, d'.get? (wp + BitVec.ofNat 64 (workerBytes * j + o)) =
    d.get? (wp + BitVec.ofNat 64 (workerBytes * j + o))) : (∀ {v : Nat}, WordAt d' (onceAddr wp j) 4 v →
      WordAt d (onceAddr wp j) 4 v) ∧ (∀ {v : Nat}, WordAt d (onceAddr wp j) 4 v → WordAt d' (onceAddr wp j) 4 v) ∧
      threadOf d' wp j = threadOf d wp j := by
  have h1 : ∀ u < 4, d'.get? (onceAddr wp j + BitVec.ofNat 64 u) = d.get? (onceAddr wp j + BitVec.ofNat 64 u) :=
    fun u hu ↦ by
      unfold onceAddr
      rw [addr_add, Nat.add_assoc]
      exact he (workerOnce + u) (by unfold workerOnce; omega)
  refine ⟨fun h ↦ h.of_agree fun u hu ↦ (h1 u hu).symm, fun h ↦ h.of_agree h1, ?_⟩
  exact congrArg (BitVec.ofNat 64) (wordOf_congr fun u hu ↦ by rw [addr_add]; exact he u (by omega))

/-- The first 12 bytes of worker `i`'s entry, by offset. -/
theorem row_bytes (h : ∀ q, InRange (rowAt wp i) 12 q → d'.get? q = d.get? q) : ∀ o < 12,
    d'.get? (wp + BitVec.ofNat 64 (workerBytes * i + o)) = d.get? (wp + BitVec.ofNat 64 (workerBytes * i + o)) :=
  fun o ho ↦ by
    rw [← addr_add]
    exact h _ (inRange_ofNat ho (by omega))

/-- **The pool's bytes with one thread more**, its handle at `t` published or its entry as it was: those from before, and the
new thread's parker. -/
theorem bytes_start (hN : NoWrap wp (workerBytes * T)) (hiT : i < T)
    (hsame : ∀ q, InRange wp (workerBytes * T) q → ¬ InRange (rowAt wp i) 12 q → d'.get? q = d.get? q)
    (ht : WordAt d' (rowAt wp i) 8 t.toNat ∨ ∀ q, InRange (rowAt wp i) 12 q → d'.get? q = d.get? q) {q : BitVec 64}
    (hq : PoolBytes p wp T d' q) : PoolBytes p wp T d q ∨ InRange (t + BitVec.ofNat 64 threadParker) 4 q := by
  rcases hq with hq | hq | ⟨j, hj, hz, hq⟩
  · exact .inl (.inl hq)
  · exact .inl (.inr (.inl hq))
  · have old : (∀ o < 12, d'.get? (wp + BitVec.ofNat 64 (workerBytes * j + o)) =
        d.get? (wp + BitVec.ofNat 64 (workerBytes * j + o))) → PoolBytes p wp T d q := fun he ↦ by
      obtain ⟨g1, -, g3⟩ := entry_same he
      have e : parkerOf d' wp j = parkerOf d wp j := congrArg (· + BitVec.ofNat 64 threadParker) g3
      rw [e] at hq
      exact .inr (.inr ⟨j, hj, g1 hz, hq⟩)
    by_cases hji : j = i
    · rw [hji] at hq old
      rcases ht with ht | ht
      · have e : parkerOf d' wp i = t + BitVec.ofNat 64 threadParker := by
          unfold parkerOf
          rw [show wordOf d' (wp + BitVec.ofNat 64 (workerBytes * i)) 8 = t.toNat from ht.2, ofNat_toNat64]
        rw [e] at hq
        exact .inr hq
      · exact .inl (old (row_bytes ht))
    · exact .inl (old fun o ho ↦ rows_same hN hiT hsame hj hji o (by omega))

/-- **The pool with one thread more**, its `Thread` at `t` and its fresh scratch at `x`; its handle is published in entry `i`
and its `WORKER_ID` holds `i`, or the entry is as it was. The started workers' `WORKER_ID`s are kept (`hid`). -/
theorem PoolMade.start [Kraken.Labels] (h : PoolMade σ m σa d p wp T i tbs off) (hi1 : 1 ≤ i) (hiT : i < T)
    (hpw : ∀ q, InRange p poolBytes q → ¬ InRange wp (workerBytes * T) q)
    (hsame : ∀ q, PoolUses p wp T i tbs off d q → ¬ InRange (rowAt wp i) 12 q → d'.get? q = d.get? q)
    (hnew : ∀ q, PoolUses p wp T i tbs off d q → NewAt σ m σb d' q) (hl : ∀ b ∈ σa.live, b ∈ σb.live)
    (hrow : (WordAt d' (rowAt wp i) 8 t.toNat ∧ WordAt d' (rowAt wp i + 8#64) 4 0 ∧
        WordAt d' (x + addrOf workerIdDtpoffLabel) 8 (BitVec.ofNat 64 i).toNat) ∨
      ∀ q, InRange (rowAt wp i) 12 q → d'.get? q = d.get? q)
    (hx : tbs' i = x) (hxs : ∀ j, j ≠ i → tbs' j = tbs j) (hti : σb.thr i = t)
    (hts : ∀ j, j ≠ i → σb.thr j = σa.thr j) (htl : (t, threadBytes) ∈ σb.live)
    (ht : ∀ q, InRange t 48 q → NewAt σ m σb d' q ∧ ¬ PoolUses p wp T i tbs off d q) (htn : NoWrap t 48)
    (hta : t.toNat % 8 = 0) (hcs : ScratchAt d' (scratchCell x off) scratchEmpty)
    (hc : ∀ q, InRange (scratchCell x off) scratchCellBytes q →
      NewAt σ m σb d' q ∧ ¬ PoolUses p wp T i tbs off d q ∧ ¬ InRange t 48 q)
    (hid : ∀ j, 0 < j → j < i → ∀ q, InRange (tbs j + addrOf workerIdDtpoffLabel) 8 q → d'.get? q = d.get? q) :
    PoolMade σ m σb d' p wp T (i + 1) tbs' off := by
  have uP : ∀ q, InRange p poolBytes q → PoolUses p wp T i tbs off d q := fun _ hq ↦ .inl (.inl hq)
  have uW : ∀ q, InRange wp (workerBytes * T) q → PoolUses p wp T i tbs off d q := fun _ hq ↦ .inl (.inr (.inl hq))
  have rowW : ∀ q, InRange (rowAt wp i) 12 q → InRange wp (workerBytes * T) q := fun _ hq ↦
    worker_in h.wNw hiT (o := 0) (n := 12) (by decide) hq
  have parkT : ∀ q, InRange (t + BitVec.ofNat 64 threadParker) 4 q → InRange t 48 q := fun _ hq ↦
    in_sub (o := 40) (n := 4) htn (by decide) hq
  have hrows : ∀ q, InRange wp (workerBytes * T) q → ¬ InRange (rowAt wp i) 12 q → d'.get? q = d.get? q := fun q hq ↦
    hsame q (uW q hq)
  -- the pool's own words are off the entry
  have hp : ∀ {o n v : Nat}, o + n ≤ poolBytes → WordAt d (p + BitVec.ofNat 64 o) n v →
      WordAt d' (p + BitVec.ofNat 64 o) n v := fun {o n v} ho hw ↦ hw.of_agree fun u hu ↦ by
    have hin := in_sub h.pNw ho (inRange_ofNat hu (by unfold poolBytes at ho; omega))
    exact hsame _ (uP _ hin) fun hc' ↦ hpw _ hin (rowW _ hc')
  have hb : ∀ j < T, j ≠ i → ∀ o < 24, d'.get? (wp + BitVec.ofNat 64 (workerBytes * j + o)) =
      d.get? (wp + BitVec.ofNat 64 (workerBytes * j + o)) := fun j hj hji ↦ rows_same h.wNw hiT hrows hj hji
  have hen : ∀ j < T, j ≠ i → _ := fun j hj hji ↦ entry_same (d := d) (d' := d') (wp := wp) (j := j) fun o ho ↦
    hb j hj hji o (by omega)
  have hne : (t, threadBytes) ≠ (wp, workerBytes * T) := fun hc' ↦ by
    have e : t = wp := congrArg Prod.fst hc'
    exact (ht t (by unfold InRange; rw [BitVec.sub_self]; decide)).2 (uW t (by
      rw [e]; unfold InRange; rw [BitVec.sub_self]; show 0 < workerBytes * T; unfold workerBytes; omega))
  -- the new entry: `3` as before, or the handle
  have hthree : WordAt d (onceAddr wp i) 4 3 := (h.row i hiT).elim id fun h ↦ absurd h.2.1 (Nat.lt_irrefl i)
  have hi64 : i < 2 ^ 64 := Nat.lt_trans hiT (lt_two64 (w := 8) (by decide) (h.len.2 ▸ wordOf_lt_pow _ _ _))
  have hnewrow : WordAt d' (onceAddr wp i) 4 3 ∨ (WordAt d' (onceAddr wp i) 4 0 ∧ threadOf d' wp i = t ∧
      WordAt d' (x + addrOf workerIdDtpoffLabel) 8 i) := by
    rcases hrow with ⟨h1, h2, h3⟩ | h1
    · refine .inr ⟨?_, ?_, by rwa [toNat_ofNat_lt hi64] at h3⟩
      · have e : rowAt wp i + 8#64 = onceAddr wp i := addr_add _ _ _
        rw [← e]; exact h2
      · unfold threadOf
        rw [show wordOf d' (wp + BitVec.ofNat 64 (workerBytes * i)) 8 = t.toNat from h1.2, ofNat_toNat64]
    · exact .inl ((entry_same (row_bytes h1)).2.1 hthree)
  have hhandle : WordAt d' (onceAddr wp i) 4 0 → threadOf d' wp i = t := fun hz ↦
    hnewrow.elim (fun h3 ↦ absurd (h3.2.symm.trans hz.2) (by decide)) fun h ↦ h.2.1
  have hbs := fun {q : BitVec 64} ↦ bytes_start (p := p) (q := q) h.wNw hiT hrows (hrow.imp_left fun h ↦ h.1)
  exact {
    le := hiT
    pNew := fun q hq ↦ hnew q (uP q hq)
    wNew := fun q hq ↦ hnew q (uW q hq)
    pNw := h.pNw
    wNw := h.wNw
    dispatch := hp (by decide) h.dispatch
    panicL := hp (by decide) h.panicL
    payload := hp (by decide) h.payload
    workers := hp (by decide) h.workers
    len := hp (by decide) h.len
    aligned := h.aligned
    entry := hp (by decide) h.entry
    row := fun j hj ↦ by
      by_cases hji : j = i
      · rw [hji]
        refine hnewrow.imp_right fun ⟨h1, h2, h3⟩ ↦ ⟨hi1, Nat.lt_succ_self _, h1, ?_, ?_, ?_, by rw [hx]; exact h3⟩
        · rw [h2]; exact htl
        · rw [h2]; exact hne
        · rw [h2]; exact fun q hq ↦ (ht q (parkT q hq)).1
      · obtain ⟨-, e2, e3⟩ := hen j hj hji
        rcases h.row j hj with h3 | ⟨g1, g2, g3, g4, g5, g6, g7⟩
        · exact .inl (e2 h3)
        · refine .inr ⟨g1, Nat.lt_succ_of_lt g2, e2 g3, ?_, ?_, ?_, ?_⟩
          · rw [e3]; exact hl _ g4
          · rw [e3]; exact g5
          · rw [e3]
            exact fun q hq ↦ hnew q (.inl (.inr (.inr ⟨j, hj, g3, hq⟩)))
          · rw [hxs j hji]
            exact g7.of_agree fun u hu ↦ hid j g1 g2 _ (inRange_ofNat hu (by omega))
    parked := fun j hj hij ↦ (h.parked j hj (by omega)).of_agree fun u hu ↦ by
      rw [addr_add, Nat.add_assoc]
      exact hb j hj (by omega) (workerParked + u) (by unfold workerParked; omega)
    thrs := fun j h0 hj ↦ by
      by_cases hji : j = i
      · rw [hji, hti]
        exact ⟨htl, hne, hhandle, hta, fun q hq ↦ (ht q hq).1.1⟩
      · obtain ⟨g1, g2, g3, ga, g4⟩ := h.thrs j h0 (by omega)
        obtain ⟨e1, -, e3⟩ := hen j (by omega) hji
        rw [hts j hji]
        exact ⟨hl _ g1, g2, fun hz ↦ e3.trans (g3 (e1 hz)), ga, g4⟩
    pLive := hl _ h.pLive
    wLive := hl _ h.wLive
    keeps := fun b hb ↦ hl _ (h.keeps b hb)
    cells := fun j h0 hj ↦ by
      by_cases hji : j = i
      · rw [hji, hx]
        refine ⟨hcs, fun q hq ↦ ⟨(hc q hq).1, fun hm ↦ ?_, fun j' h0' hj' hne' hq' ↦ ?_⟩⟩
        · exact (hbs hm.2).elim (fun h' ↦ (hc q hq).2.1 (.inl h')) fun h' ↦ (hc q hq).2.2 (parkT q h')
        · rw [hxs j' hne'] at hq'
          exact (hc q hq).2.1 (.inr ⟨j', h0', by omega, hq'⟩)
      · obtain ⟨g1, g2⟩ := h.cells j h0 (by omega)
        rw [hxs j hji]
        have uC : ∀ q, InRange (scratchCell (tbs j) off) scratchCellBytes q → PoolUses p wp T i tbs off d q := fun q hq ↦
          .inr ⟨j, h0, by omega, hq⟩
        refine ⟨scratchEmpty_congr g1 fun q hq ↦ hsame q (uC q hq) fun hr ↦ (g2 q hq).2.1 ⟨by omega, .inr (.inl (rowW q hr))⟩,
          fun q hq ↦ ⟨hnew q (uC q hq), fun hm ↦ ?_, fun j' h0' hj' hne' hq' ↦ ?_⟩⟩
        · exact (hbs hm.2).elim (fun h' ↦ (g2 q hq).2.1 ⟨hm.1, h'⟩) fun h' ↦ (ht q (parkT q h')).2 (uC q hq)
        · by_cases he : j' = i
          · rw [he, hx] at hq'
            exact (hc q hq').2.1 (uC q hq)
          · rw [hxs j' he] at hq'
            exact (g2 q hq).2.2 j' h0' (by omega) hne' hq' }

end Pool

section Cells

variable [Kraken.Labels] {tb : BitVec 64} {off : Nat} {d : DataMem} {q : BitVec 64}

/-- The words that a start writes, and `SCRATCH`, are among the thread-locals besides `CURRENT`. -/
theorem word_cell (h : WordOf tb q ∨ InRange (scratchCell tb off) scratchCellBytes q) :
    InWords (tlsCells tb off).tail q := by
  rcases h with (h | ⟨l, hl, h⟩) | h
  · exact ⟨(tb + addrOf workerIdDtpoffLabel, 8), by simp [tlsCells], h⟩
  · simp only [startLocals, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact ⟨(tb + addrOf inTaskDtpoffLabel, 1), by simp [tlsCells], h⟩
    · exact ⟨(tb + addrOf threadIdDtpoffLabel, 8), by simp [tlsCells], h⟩
    · exact ⟨(tb + addrOf dtorsListDtpoffLabel, 32), by simp [tlsCells], h⟩
    · exact ⟨(spawnHooksCell tb, 16), by simp [tlsCells], h⟩
  · exact ⟨(scratchCell tb off, scratchCellBytes), by simp [tlsCells], h⟩

theorem cell_mem (h : InWords (tlsCells tb off).tail q) : InWords (tlsCells tb off) q :=
  h.imp fun _ h ↦ ⟨List.mem_of_mem_tail h.1, h.2⟩

/-- `CURRENT` is apart from the other thread-locals. -/
theorem current_off (h : TlsImageAt tb off d) (hq : InWords (tlsCells tb off).tail q) :
    ¬ InRange (tb + addrOf currentDtpoffLabel) 8 q := by
  obtain ⟨b, hb, hq⟩ := hq
  have h1 : List.Pairwise (fun r r' : BitVec 64 × Nat ↦ Apart r.1 r.2 r'.1 r'.2)
    ((tb + addrOf currentDtpoffLabel, 8) :: (tlsCells tb off).tail) := h.2.1
  exact off_of_apart ((List.pairwise_cons.1 h1).1 b hb) (h.1 (tb + addrOf currentDtpoffLabel, 8) (by simp [tlsCells])).2
    (h.1 b (List.mem_of_mem_tail hb)).2 hq

/-- The words that a start writes are apart from `SCRATCH`, and `WORKER_ID` from the others. -/
theorem cells_off (h : TlsImageAt tb off d) : (WordOf tb q → ¬ InRange (scratchCell tb off) scratchCellBytes q) ∧
    (InRange (tb + addrOf workerIdDtpoffLabel) 8 q → ∀ l ∈ startLocals, ¬ InRange (tb + addrOf l.1) l.2 q) := by
  have hn : ∀ r ∈ tlsCells tb off, NoWrap r.1 r.2 := fun r hr ↦ (h.1 r hr).2
  have h1 := h.2.1
  unfold tlsCells at h1
  have h2 := List.pairwise_cons.1 (List.pairwise_cons.1 h1).2
  have h3 := List.pairwise_cons.1 h2.2
  have h4 := List.pairwise_cons.1 h3.2
  have h5 := List.pairwise_cons.1 h4.2
  have h6 := List.pairwise_cons.1 h5.2
  have nI := hn (tb + addrOf threadIdDtpoffLabel, 8) (by simp [tlsCells])
  have nH := hn (spawnHooksCell tb, 16) (by simp [tlsCells])
  have nW := hn (tb + addrOf workerIdDtpoffLabel, 8) (by simp [tlsCells])
  have nT := hn (tb + addrOf inTaskDtpoffLabel, 1) (by simp [tlsCells])
  have nS := hn (scratchCell tb off, scratchCellBytes) (by simp [tlsCells])
  have nD := hn (tb + addrOf dtorsListDtpoffLabel, 32) (by simp [tlsCells])
  refine ⟨fun hq ↦ ?_, fun hq l hl ↦ ?_⟩
  · rcases hq with hq | ⟨l, hl, hq⟩
    · exact off_of_apart (Or.symm (h4.1 (scratchCell tb off, scratchCellBytes) (by simp))) nS nW hq
    · simp only [startLocals, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl
      · exact off_of_apart (Or.symm (h5.1 (scratchCell tb off, scratchCellBytes) (by simp))) nS nT hq
      · exact off_of_apart (Or.symm (h2.1 (scratchCell tb off, scratchCellBytes) (by simp))) nS nI hq
      · exact off_of_apart (h6.1 (tb + addrOf dtorsListDtpoffLabel, 32) (by simp)) nS nD hq
      · exact off_of_apart (Or.symm (h3.1 (scratchCell tb off, scratchCellBytes) (by simp))) nS nH hq
  · simp only [startLocals, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact off_of_apart (Or.symm (h4.1 (tb + addrOf inTaskDtpoffLabel, 1) (by simp))) nT nW hq
    · exact off_of_apart (h2.1 (tb + addrOf workerIdDtpoffLabel, 8) (by simp)) nI nW hq
    · exact off_of_apart (Or.symm (h4.1 (tb + addrOf dtorsListDtpoffLabel, 32) (by simp))) nD nW hq
    · exact off_of_apart (h3.1 (tb + addrOf workerIdDtpoffLabel, 8) (by simp)) nH nW hq

/-- A thread's memory with less stack. -/
theorem threadMem_sub {sp : BitVec 64} {N u : Nat} (h1 : N ≤ u) (h2 : u ≤ sp.toNat) (h3 : sp.toNat + 8 ≤ 2 ^ 64)
    (h : ThreadMem tb off sp N q) : ThreadMem tb off sp u q := h.imp_right fun hq ↦ by
  have g1 : (sp - BitVec.ofNat 64 N).toNat = sp.toNat - N := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega)
  have g2 : (sp - BitVec.ofNat 64 u).toNat = sp.toNat - u := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le h2
  rw [inRange_num g1 (by omega)] at hq
  rw [inRange_num g2 (by omega)]
  omega

end Cells

section Turn

variable [Host] {k : Nat} {rt : Runtime} {Sc N : Nat} {σ σa σ1 σ2 : RtState}
  {c P tb p wp t s f pk nm e x sp tb' : BitVec 64} {off T i l v : Nat} {tbs : Nat → BitVec 64} {m d dd d' : MachineData}
  {R : List Topo.Blk} {G : BitVec 64 → Prop} {A : Attrs}

/-- A call that takes no block, as an effect. -/
theorem once_eff (h1 : RtPost rt Sc σa σ1 G d d') (h2 : NoGift σa σ1 d) (h3 : σ1.live = σa.live) (h4 : HoleKept d d')
    (h5 : d'.df = false) : Eff rt Sc σa σ1 G [] [] d d' :=
  ⟨rtPost_mono h1 (fun _ h ↦ .inl h) fun _ h ↦ h.elim, fun p hp ↦ (h2 p hp).imp id .inl, fun R hR ↦ ⟨[], by rw [h3]; exact hR⟩,
    fun _ hb ↦ (nomatch hb), h4, h5, fun b hb ↦ .inl (by rw [h3] at hb; exact hb)⟩

/-- **A call of the turn that writes at most the word at `32`** of the frame. -/
theorem AttrAt.call32 (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (a : AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v x σa R d) (hv : StdVals 2 tb d.dmem) (hr : rspOf d = fb m)
    (he : Eff rt Sc σa σ1 (InRange (fb m + BitVec.ofNat 64 32) 8) [] [] d d') :
    ∃ R', AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v x σ1 R' d' ∧ StdVals 2 tb d'.dmem ∧
      (∀ r, calleeSaved r = true → reg d' r = reg d r) ∧
      ∀ j < attrBytes, d'.dmem.get? (fb m + BitVec.ofNat 64 248 + BitVec.ofNat 64 j) =
        d.dmem.get? (fb m + BitVec.ofNat 64 248 + BitVec.ofNat 64 j) := by
  obtain ⟨⟨R', hi'⟩, hb, hf, hst⟩ := turn_call0 h hs a.turn hr he fun q hq ↦
    frame_turnW h (o := 32) (n := 8) (by decide) (by decide) (by decide) hq
  have hsv : ∀ r, calleeSaved r = true → reg d' r = reg d r := he.post.1.1
  have off32 : ∀ o j, o + j < 744 → o + j < 32 ∨ 40 ≤ o + j →
      d'.dmem.get? (fb m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
        d.dmem.get? (fb m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := fun o j h1 h2 ↦ by
    rw [addr_add]
    refine hf _ (inRange_ofNat h1 (by omega)) fun hc ↦ ?_
    have e1 := (fb_in h.rtp (o := 32) (n := 8) (by decide) (by decide)).1 hc
    have e2 := (fb_in h.rtp (o := o + j) (n := 1) (by omega) h1).1 (by
      unfold InRange; rw [BitVec.sub_self]; decide)
    omega
  refine ⟨R', ⟨hi', fun y hy ↦ (a.words y hy).of_agree fun j hj ↦ ?_, a.given.keep hb, (hsv .r12 rfl).trans a.r12,
    (hsv .r13 rfl).trans a.r13, (hsv .r14 rfl).trans a.r14, (hsv .rbx rfl).trans a.rbx⟩,
    hv.keep fun q hq ↦ hst q hq.std fun hc ↦ frame_std h hs (o := 32) (n := 8) (by decide) (by decide) hc hq.std,
    hsv, fun j hj ↦ off32 248 j (by have : j < 56 := hj; omega) (.inr (by omega))⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · exact off32 24 j (by omega) (.inl (by omega))
  · exact off32 168 j (by omega) (.inr (by omega))

/-- The blocks that a creation takes: the start block, the closure and the name. -/
@[expose] def giftBlks (s f nm : BitVec 64) (l : Nat) : List Topo.Blk := [(s, 24), (f, 64), (nm, l)]

/-- **The new thread at the creation's return**, seen from the turn: from the memory `dd` in which it was made, the runtime at
`σ1`, to `d'`, `σ2`. It has run to its first wait, or not at all: its handle is published in its entry and its `WORKER_ID` holds
`i`, or the entry is as it was (`row`). Its memory (`thr`) was the runtime's or unmapped. The runtime has taken the blocks `giftBlks`, the stack and `CURRENT`
(`own`, `cells`), and names the thread (`names`). -/
structure StartRun (rt : Runtime) (σ : RtState) (off T : Nat) (m : MachineData)
    (p wp : BitVec 64) (i : Nat) (tbs : Nat → BitVec 64) (t s f pk nm : BitVec 64) (l N : Nat) (sp tb' : BitVec 64)
    (σ1 σ2 : RtState) (dd d' : DataMem) : Prop where
  thr : ∀ q, ThreadMem tb' off sp N q → (σ.own q ∨ (m.dmem.get? q).isNone) ∧
    ¬ InBlks (heldBlks t s f pk nm l) q ∧ ¬ PoolUses p wp T i tbs off dd q
  img : TlsImageAt tb' off dd
  rt : RtAt rt σ2 d'
  fresh : ∀ q, InWords (tlsCells tb' off) q → ¬ σ1.own q
  kept : KeptOff (fun q ↦ σ1.own q ∨ InRange s 24 q) dd d'
  row : (WordAt d' (rowAt wp i) 8 t.toNat ∧ WordAt d' (rowAt wp i + 8#64) 4 0 ∧
      WordAt d' (tb' + addrOf workerIdDtpoffLabel) 8 (BitVec.ofNat 64 i).toNat) ∨
    ∀ q, InRange (rowAt wp i) 12 q → d'.get? q = dd.get? q
  count : ∃ nt ≥ 2, WordAt d' t 8 nt
  liveSub : ∀ b ∈ σ2.live, b ∈ σ1.live
  liveSup : ∀ b ∈ σ1.live, b ∉ giftBlks s f nm l → b ∈ σ2.live
  own : ∀ q, σ2.own q → σ1.own q ∨ (dd.get? q).isNone ∨ InBlks (giftBlks s f nm l) q ∨ ThreadMem tb' off sp N q
  cells : ∀ q, InWords (tlsCells tb' off).tail q → ¬ σ2.own q
  scratch : ∀ q, InRange (scratchCell tb' off) scratchCellBytes q → d'.get? q = dd.get? q
  same : SameOutside dd d' fun q ↦ σ1.own q ∨ (dd.get? q).isNone ∨ ThreadMem tb' off sp N q ∨ InRange s 24 q ∨
    InRange t 8 q ∨ InRange (rowAt wp i) 12 q ∨ InRange (addrOf dtorsKeyLabel) 8 q
  names : σ2.tls i = tb' ∧ σ2.thr i = t ∧ ∀ j, j ≠ i → σ2.tls j = σ1.tls j ∧ σ2.thr j = σ1.thr j
  nz : tb' ≠ 0

section Start

variable {dd1 : DataMem}

/-- A byte of a block that the turn holds. -/
theorem AttrAt.blk (a : AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v x σ1 R dd) {b : Topo.Blk} {q : BitVec 64}
    (hb : b ∈ heldBlks t s f pk nm l) (hq : InRange b.1 b.2 q) :
    NewAt σ m σ1 dd.dmem q ∧ ¬ PoolUses p wp T i tbs off dd.dmem q := a.turn.blk _ ⟨_, hb, hq⟩

omit [Host] in
/-- The new worker's entry is among what the pool uses. -/
theorem row_uses (hN : NoWrap wp (workerBytes * T)) (hiT : i < T) {q : BitVec 64} (hq : InRange (rowAt wp i) 12 q) :
    PoolUses p wp T i tbs off dd1 q := .inl (.inr (.inl (worker_in hN hiT (o := 0) (n := 12) (by decide) hq)))

theorem dtors_std {q : BitVec 64} (hq : InRange (addrOf dtorsKeyLabel) 8 q) : InStatics (spawnStatics tb) q :=
  ⟨_, std_dtors, Nat.lt_of_lt_of_le hq (show 8 ≤ 16 by decide)⟩

omit [Host] in
/-- The start block, the packet and the `Thread` are held. -/
theorem held_mem : (s, 24) ∈ heldBlks t s f pk nm l ∧ (pk, 48) ∈ heldBlks t s f pk nm l ∧
    (t, 48) ∈ heldBlks t s f pk nm l := by simp [turnBlks]

omit [Host] in
/-- The blocks of the gift are held. -/
theorem gift_held {b : Topo.Blk} (hb : b ∈ giftBlks s f nm l) : b ∈ heldBlks t s f pk nm l := by
  simp only [giftBlks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;> simp [turnBlks]

/-- The start block, the packet and the `Thread`: none wraps around, and they are pairwise apart. -/
theorem AttrAt.three (a : AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v x σ1 R dd) :
    (NoWrap s 24 ∧ NoWrap pk 48 ∧ NoWrap t 48) ∧ Apart s 24 t 48 ∧ Apart s 24 pk 48 ∧ Apart pk 48 t 48 := by
  have p1 := List.pairwise_cons.1 a.turn.apart
  have p3 := List.pairwise_cons.1 (List.pairwise_cons.1 p1.2).2
  exact ⟨⟨(a.turn.sized held_mem.1).2, (a.turn.sized held_mem.2.1).2, (a.turn.sized held_mem.2.2).2⟩,
    p1.1 (t, 48) (by simp), p1.1 (pk, 48) (by simp), p3.1 (t, 48) (by simp)⟩

/-- **A byte of a held block that is not of the gift's** is in none of the gift's blocks. -/
theorem AttrAt.gift_off (a : AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v x σ1 R dd) {b : Topo.Blk}
    {q : BitVec 64} (hb : b ∈ σ1.live) (hq : InRange b.1 b.2 q) (hn : b ∉ giftBlks s f nm l) :
    ¬ InBlks (giftBlks s f nm l) q := fun ⟨b', hb', hq'⟩ ↦ by
  have hd : σ1.live.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := a.turn.fr.2.2.1.2.1
  have hm := a.turn.live.mem_iff.2 (List.mem_append_left _ (gift_held hb'))
  have hs := a.turn.fr.2.2.1.2.2
  exact off_of_apart (pair_apart hd hm hb fun e ↦ hn (e ▸ hb')) (hs _ hm).2.1 (hs _ hb).2.1 hq hq'

/-- The live blocks that the pool keeps, the packet and the `Thread` are none of the gift's. -/
theorem AttrAt.not_gift (a : AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v x σ1 R dd) :
    (∀ b ∈ R, b ∉ giftBlks s f nm l) ∧ (t, 48) ∉ giftBlks s f nm l ∧ (pk, 48) ∉ giftBlks s f nm l := by
  have hd : σ1.live.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := a.turn.fr.2.2.1.2.1
  have hsp := List.pairwise_append.1 ((a.turn.live.pairwise_iff fun h ↦ Or.symm h).1 hd)
  have self : ∀ {b : Topo.Blk}, 0 < b.2 → ¬ Apart b.1 b.2 b.1 b.2 := fun h0 h ↦ by
    unfold Apart at h
    omega
  have hpos : ∀ b ∈ giftBlks s f nm l, 0 < b.2 := fun b hb ↦ by
    have h1 := a.given.len1
    simp only [giftBlks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact (by decide : 0 < 24)
    · exact (by decide : 0 < 64)
    · exact h1
  have p1 := List.pairwise_cons.1 a.turn.apart
  have p2 := List.pairwise_cons.1 p1.2
  have p3 := List.pairwise_cons.1 p2.2
  have p4 := List.pairwise_cons.1 p3.2
  refine ⟨fun b hb hc ↦ self (hpos b hc) (hsp.2.2 b (gift_held hc) b hb), fun hc ↦ ?_, fun hc ↦ ?_⟩
  · have hc0 := hc
    simp only [giftBlks, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with hc | hc | hc
    · exact self (hpos _ hc0) (by have := p1.1 (t, 48) (by simp); rw [← hc] at this; exact this)
    · exact self (hpos _ hc0) (by have := p2.1 (t, 48) (by simp); rw [← hc] at this; exact this)
    · exact self (hpos _ hc0) (by have := p4.1 (nm, l) (by simp); rw [← hc] at this; exact this)
  · have hc0 := hc
    simp only [giftBlks, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with hc | hc | hc
    · exact self (hpos _ hc0) (by have := p1.1 (pk, 48) (by simp); rw [← hc] at this; exact this)
    · exact self (hpos _ hc0) (by have := p2.1 (pk, 48) (by simp); rw [← hc] at this; exact this)
    · exact self (hpos _ hc0) (by have := p3.1 (nm, l) (by simp); rw [← hc] at this; exact this)

/-- A byte that the run got and the start leaves alone. -/
theorem StartRun.keepNew (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (r : StartRun rt σ off T m p wp i tbs t s f pk nm l N sp tb' σ1 σ2 dd.dmem d'.dmem) {q : BitVec 64}
    (hn : NewAt σ m σ1 dd.dmem q) (h1 : ¬ ThreadMem tb' off sp N q) (h2 : ¬ InRange s 24 q) (h3 : ¬ InRange t 8 q)
    (h4 : ¬ InRange (rowAt wp i) 12 q) : d'.dmem.get? q = dd.dmem.get? q := r.same q fun hc ↦ by
  rcases hc with hc | hc | hc | hc | hc | hc | hc
  · exact hn.2.1 hc
  · exact not_isNone_of_isSome hn.2.2 hc
  · exact h1 hc
  · exact h2 hc
  · exact h3 hc
  · exact h4 hc
  · exact (new_off h hs hn.1).2.2 (dtors_std hc)

/-- What the pool uses is neither the new thread's, nor in a block that the turn holds. -/
theorem StartRun.usesOff (a : AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v x σ1 R dd)
    (r : StartRun rt σ off T m p wp i tbs t s f pk nm l N sp tb' σ1 σ2 dd.dmem d'.dmem) {q : BitVec 64}
    (hq : PoolUses p wp T i tbs off dd.dmem q) : ¬ ThreadMem tb' off sp N q ∧ ¬ InBlks (heldBlks t s f pk nm l) q :=
  ⟨fun hc ↦ (r.thr _ hc).2.2 hq, fun hc ↦ (a.turn.blk q hc).2 hq⟩

theorem StartRun.keepUse (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (a : AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v x σ1 R dd)
    (r : StartRun rt σ off T m p wp i tbs t s f pk nm l N sp tb' σ1 σ2 dd.dmem d'.dmem) {q : BitVec 64}
    (hq : PoolUses p wp T i tbs off dd.dmem q) (h4 : ¬ InRange (rowAt wp i) 12 q) : d'.dmem.get? q = dd.dmem.get? q :=
  have ho := r.usesOff a hq
  r.keepNew h hs (a.turn.made.uses hq) ho.1 (fun hc ↦ ho.2 ⟨_, held_mem.1, hc⟩)
    (fun hc ↦ ho.2 ⟨_, held_mem.2.2, Nat.lt_of_lt_of_le hc (show 8 ≤ 48 by decide)⟩) h4

/-- What the run got it still has, but the gift and the new thread's memory. -/
theorem StartRun.newK (r : StartRun rt σ off T m p wp i tbs t s f pk nm l N sp tb' σ1 σ2 dd.dmem d'.dmem)
    {q : BitVec 64} (hn : NewAt σ m σ1 dd.dmem q) (h1 : ¬ InBlks (giftBlks s f nm l) q) (h2 : ¬ ThreadMem tb' off sp N q) :
    NewAt σ m σ2 d'.dmem q :=
  ⟨hn.1, fun ho ↦ by
    rcases r.own q ho with ho | ho | ho | ho
    · exact hn.2.1 ho
    · exact not_isNone_of_isSome hn.2.2 ho
    · exact h1 ho
    · exact h2 ho, r.kept q (fun hc ↦ hc.elim hn.2.1 fun hc ↦ h1 ⟨(s, 24), by simp [giftBlks], hc⟩) hn.2.2⟩

/-- **A block that the turn holds and does not give**: its bytes are still what the run got, off the threads' memory. -/
theorem StartRun.held (a : AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v x σ1 R dd)
    (r : StartRun rt σ off T m p wp i tbs t s f pk nm l N sp tb' σ1 σ2 dd.dmem d'.dmem) {b : Topo.Blk} {q : BitVec 64}
    (hb : b ∈ heldBlks t s f pk nm l) (hq : InRange b.1 b.2 q) (hg : b ∈ [(t, 48), (pk, 48)]) :
    NewAt σ m σ2 d'.dmem q ∧ ¬ ThreadMem tb' off sp N q ∧ OffThreads σ2.tls off (i + 1) q := by
  have hl : b ∈ σ1.live := a.turn.live.mem_iff.2 (List.mem_append_left _ hb)
  have hng : b ∉ giftBlks s f nm l := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact a.not_gift.2.1
    · exact a.not_gift.2.2
  have ht : ¬ ThreadMem tb' off sp N q := fun hc ↦ (r.thr q hc).2.1 ⟨b, hb, hq⟩
  refine ⟨r.newK (a.blk hb hq).1 (a.gift_off hl hq hng) ht, ht, fun j h0 hj hc ↦ ?_⟩
  by_cases hji : j = i
  · rw [word_of h0, hji, r.names.1] at hc
    exact ht (.inl (cell_mem (word_cell hc)))
  · have e := (r.names.2.2 j hji).1
    rw [word_of h0, e, ← word_of (tbs := σ1.tls) h0] at hc
    exact (a.turn.threads.mine j h0 (by omega) q hc).2.2.2 ⟨b, hl, hq⟩

/-- **A byte that was data memory at the closure's entry**, none of the runtime's: the start changes only `DTORS` of them. -/
theorem StartRun.keepOld (a : AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v x σ1 R dd) (hiT : i < T)
    (r : StartRun rt σ off T m p wp i tbs t s f pk nm l N sp tb' σ1 σ2 dd.dmem d'.dmem) {q : BitVec 64}
    (h1 : (m.dmem.get? q).isSome) (h2 : ¬ σ.own q) (h3 : ¬ InRange (addrOf dtorsKeyLabel) 8 q) :
    d'.dmem.get? q = dd.dmem.get? q := r.same q fun hc ↦ by
  have hno : ¬ (σ.own q ∨ (m.dmem.get? q).isNone) := fun hc ↦ hc.elim h2 (not_isNone_of_isSome h1)
  rcases hc with hc | hc | hc | hc | hc | hc | hc
  · exact frame_own a.turn.fr h1 h2 hc
  · exact not_isNone_of_isSome (a.turn.fr.off q h2 h1) hc
  · exact hno (r.thr q hc).1
  · exact hno (a.blk held_mem.1 hc).1.1
  · exact hno (a.blk held_mem.2.2 (Nat.lt_of_lt_of_le hc (show 8 ≤ 48 by decide))).1.1
  · exact hno (a.turn.made.uses (row_uses a.turn.made.wNw hiT hc)).1
  · exact h3 hc

/-- The closure's frame stays. -/
theorem StartRun.keepFb (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (a : AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v x σ1 R dd) (hiT : i < T)
    (r : StartRun rt σ off T m p wp i tbs t s f pk nm l N sp tb' σ1 σ2 dd.dmem d'.dmem) (o j : Nat)
    (hj : o + j < 744) : d'.dmem.get? (fb m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
      dd.dmem.get? (fb m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  rw [addr_add]
  have hsr := fb_sr0 h.rtp (inRange_ofNat hj (by omega))
  have hmi := stack_mine h.rtp hsr
  exact r.keepOld a hiT hmi.1 hmi.2 fun hc ↦ (hs.stdOff _ (dtors_std hc)).2 hsr

theorem StartRun.word (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (a : AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v x σ1 R dd) (hiT : i < T)
    (r : StartRun rt σ off T m p wp i tbs t s f pk nm l N sp tb' σ1 σ2 dd.dmem d'.dmem) {o y : Nat}
    (ho : o + 8 ≤ 744) (hw : WordAt dd.dmem (fb m + BitVec.ofNat 64 o) 8 y) :
    WordAt d'.dmem (fb m + BitVec.ofNat 64 o) 8 y := hw.of_agree fun j hj ↦ r.keepFb h hs a hiT o j (by omega)

/-- The scratch's cell is among the new thread's memory. -/
theorem scratch_thr {q : BitVec 64} (hq : InRange (scratchCell tb' off) scratchCellBytes q) : ThreadMem tb' off sp N q :=
  .inl (cell_mem (word_cell (.inr hq)))

/-- **The pool with the new thread**, the started workers' `WORKER_ID`s kept (`hid`). -/
theorem StartRun.pool (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (a : AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v x σ1 R dd) (hi1 : 1 ≤ i) (hiT : i < T)
    (r : StartRun rt σ off T m p wp i tbs t s f pk nm l N sp tb' σ1 σ2 dd.dmem d'.dmem)
    (hid : ∀ j, 0 < j → j < i → ∀ q, InRange (tbs j + addrOf workerIdDtpoffLabel) 8 q →
      d'.dmem.get? q = dd.dmem.get? q) :
    PoolMade σ m σ2 d'.dmem p wp T (i + 1) σ2.tls off := by
  have hmade := a.turn.made
  have wt := a.three.1.2.2
  have hd : σ1.live.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := a.turn.fr.2.2.1.2.1
  have lr : ∀ {b}, b ∈ R → b ∈ σ1.live := fun hb ↦ a.turn.live.mem_iff.2 (List.mem_append_right _ hb)
  have hcm : (scratchCell tb' off, scratchCellBytes) ∈ tlsCells tb' off := by simp [tlsCells]
  refine PoolMade.start (σb := σ2) (t := t) (x := tb') hmade hi1 hiT (fun q hq hq' ↦ ?_)
    (fun q hq hq' ↦ r.keepUse h hs a hq hq')
    (fun q hq ↦ r.newK (hmade.uses hq) (fun ⟨b, hb, hin⟩ ↦ (r.usesOff a hq).2 ⟨b, gift_held hb, hin⟩) (r.usesOff a hq).1)
    (fun b hb ↦ r.liveSup b (lr hb) (a.not_gift.1 b hb)) r.row r.names.1
    (fun j hj ↦ (r.names.2.2 j hj).1.trans (congrFun a.turn.tls j)) r.names.2.1 (fun j hj ↦ (r.names.2.2 j hj).2)
    (r.liveSup _ (a.turn.live.mem_iff.2 (List.mem_append_left _ held_mem.2.2)) a.not_gift.2.1)
    (fun q hq ↦ ⟨(r.held a held_mem.2.2 hq (by simp)).1, (a.blk held_mem.2.2 hq).2⟩) wt a.given.align
    (scratchEmpty_congr r.img.2.2.2.2.2.2.2.2 r.scratch) (fun q hq ↦ ?_) hid
  · have hpw := pair_apart (b := (p, poolBytes)) (b' := (wp, workerBytes * T)) hd (lr hmade.pLive) (lr hmade.wLive)
      fun hc ↦ by
        have hc' : 640 = 24 * T := congrArg Prod.snd hc
        omega
    exact off_of_apart hpw hmade.pNw hmade.wNw hq' hq
  · have ht := r.thr q (scratch_thr hq)
    exact ⟨⟨ht.1, r.cells q (word_cell (.inr hq)), r.kept q (fun hc ↦ hc.elim (r.fresh q ⟨_, hcm, hq⟩) fun hc ↦ ht.2.1 ⟨_, held_mem.1, hc⟩)
        (mapped_inRange (r.img.1 _ hcm).1 hq)⟩, ht.2.2,
      fun hc ↦ ht.2.1 ⟨_, held_mem.2.2, hc⟩⟩

/-- **The run's frame** after the start. -/
theorem StartRun.frame (a : AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v x σ1 R dd) (hiT : i < T)
    (r : StartRun rt σ off T m p wp i tbs t s f pk nm l N sp tb' σ1 σ2 dd.dmem d'.dmem) :
    Fr rt σ σ2 (VT Sc σ c P tb m) m d' := by
  have hf := a.turn.fr
  refine ⟨fun q hq hm ↦ r.kept q (fun hc ↦ hc.elim (frame_own hf hm fun h ↦ hq (.inl h)) fun hc ↦
      (a.blk held_mem.1 hc).1.1.elim (fun h ↦ hq (.inl h)) (not_isNone_of_isSome hm)) (hf.1 q hq hm), r.rt.1, r.rt.2.1,
    fun q hq ↦ ?_, fun q hq ↦ ?_, r.rt.2.2, rfl, rfl⟩
  · have hno : ¬ (σ.own q ∨ (m.dmem.get? q).isNone) := fun hc ↦ hq (hc.imp_right fun h ↦ .inr (.inr h))
    refine (r.same q fun hc ↦ ?_).trans (hf.2.2.2.1 q hq)
    rcases hc with hc | hc | hc | hc | hc | hc | hc
    · exact hno (frame_new hf hc)
    · exact hno (Fr.none hf hc)
    · exact hno (r.thr q hc).1
    · exact hno (a.blk held_mem.1 hc).1.1
    · exact hno (a.blk held_mem.2.2 (Nat.lt_of_lt_of_le hc (show 8 ≤ 48 by decide))).1.1
    · exact hno (a.turn.made.uses (row_uses a.turn.made.wNw hiT hc)).1
    · exact hq (.inr (.inl (.inr (dtors_std hc))))
  · have hn : σ.own q ∨ (m.dmem.get? q).isNone := by
      rcases r.own q hq with hq | hq | ⟨b, hb, hin⟩ | hq
      · exact frame_new hf hq
      · exact Fr.none hf hq
      · exact (a.blk (gift_held hb) hin).1.1
      · exact (r.thr q hq).1
    exact hn.imp_right .inl

/-- The kept statics after the start. -/
theorem StartRun.vals (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (a : AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v x σ1 R dd) (hiT : i < T)
    (r : StartRun rt σ off T m p wp i tbs t s f pk nm l N sp tb' σ1 σ2 dd.dmem d'.dmem) (hv : StdVals 2 tb dd.dmem) :
    StdVals 2 tb d'.dmem := by
  obtain ⟨⟨-, -, -, -, hmd⟩, ⟨-, -, -, hdd⟩, ⟨-, -, hld⟩, -, hdh⟩ := std_apart hs.apart
  have d8 : ∀ {q}, InRange (addrOf dtorsKeyLabel) 8 q → InRange (addrOf dtorsKeyLabel) 16 q := fun h ↦
    Nat.lt_of_lt_of_le h (by decide)
  have hN : ∀ r ∈ spawnStatics tb, NoWrap r.1 r.2 := fun r hr ↦ (hs.std r hr).2.1
  have hdN := hN _ std_dtors
  refine hv.keep fun q hq ↦ ?_
  obtain ⟨-, h1, h2⟩ := turnW_mine h hs (.inr hq.std)
  refine r.keepOld a hiT h1 h2 ?_
  rcases hq with hq | hq | hq | hq
  · exact fun hc ↦ off_of_apart (Or.symm hld) hdN (hN (addrOf envLockLabel, 12) (by simp [spawnStatics])) hq (d8 hc)
  · exact fun hc ↦ off_of_apart (Or.symm hdh) hdN (hN (spawnHooksCell tb, 16) (by simp [spawnStatics])) hq (d8 hc)
  · exact fun hc ↦ off_of_apart (Or.symm hdd) hdN (hN (addrOf minStackDlsymLabel, 8) (by simp [spawnStatics])) hq (d8 hc)
  · exact fun hc ↦ off_of_apart (Or.symm hmd) hdN (hN (addrOf spawnMinLabel, 8) (by simp [spawnStatics])) hq (d8 hc)

/-- **What the pool uses with the new thread** has no byte of a block that the turn holds, but the `Thread`'s parker. -/
theorem StartRun.usesNew (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (a : AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v x σ1 R dd) (hiT : i < T)
    (r : StartRun rt σ off T m p wp i tbs t s f pk nm l N sp tb' σ1 σ2 dd.dmem d'.dmem) {q : BitVec 64}
    (hb : InBlks (heldBlks t s f pk nm l) q) (hq : PoolUses p wp T (i + 1) σ2.tls off d'.dmem q) :
    InRange (t + BitVec.ofNat 64 threadParker) 4 q := by
  rcases hq with hq | ⟨j, h0, hj, hq⟩
  · exact (bytes_start a.turn.made.wNw hiT (fun _ hq hq' ↦ r.keepUse h hs a (.inl (.inr (.inl hq))) hq')
      (r.row.imp_left fun h ↦ h.1) hq).elim (fun hq ↦ absurd (.inl hq) (a.turn.blk q hb).2) id
  · by_cases hji : j = i
    · rw [hji, r.names.1] at hq
      exact absurd hb (r.thr q (scratch_thr hq)).2.1
    · rw [(r.names.2.2 j hji).1, congrFun a.turn.tls j] at hq
      exact absurd (.inr ⟨j, h0, by omega, hq⟩) (a.turn.blk q hb).2

/-- **The `Thread`'s count after the start**: `2` or more. -/
theorem StartRun.thread (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (a : AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v x σ1 R dd) (hiT : i < T)
    (r : StartRun rt σ off T m p wp i tbs t s f pk nm l N sp tb' σ1 σ2 dd.dmem d'.dmem) :
    ∃ nt ≥ 2, CountAt σ m σ2 d'.dmem p wp T (i + 1) σ2.tls off t nt := by
  obtain ⟨nt, hnt, hw⟩ := r.count
  refine ⟨nt, hnt, noWrap8 a.three.1.2.2, hw, fun q hq ↦ ?_⟩
  have hq48 : InRange t 48 q := Nat.lt_of_lt_of_le hq (by decide)
  obtain ⟨h1, -, h3⟩ := r.held a held_mem.2.2 hq48 (by simp)
  exact ⟨h1, fun hc ↦ later_off (o := 40) (n := 4) (by decide) (by decide) hq
    (r.usesNew h hs a hiT ⟨_, held_mem.2.2, hq48⟩ hc), h3⟩

/-- **The packet's count after the start**: `2`. -/
theorem StartRun.packet (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (a : AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v x σ1 R dd) (hiT : i < T)
    (r : StartRun rt σ off T m p wp i tbs t s f pk nm l N sp tb' σ1 σ2 dd.dmem d'.dmem) :
    CountAt σ m σ2 d'.dmem p wp T (i + 1) σ2.tls off pk 2 := by
  obtain ⟨⟨ws, wk, wt⟩, -, ask, akt⟩ := a.three
  have k8 : ∀ {q}, InRange pk 8 q → InRange pk 48 q := fun hq ↦ Nat.lt_of_lt_of_le hq (by decide)
  refine ⟨noWrap8 wk, a.given.pack.1.of_agree fun j hj ↦ ?_, fun q hq ↦ ?_⟩
  · have hq : InRange pk 8 (pk + BitVec.ofNat 64 j) := inRange_ofNat hj (by omega)
    have hn := a.blk held_mem.2.1 (k8 hq)
    exact r.keepNew h hs hn.1 (r.held a held_mem.2.1 (k8 hq) (by simp)).2.1
      (fun hc ↦ off_of_apart ask ws wk (k8 hq) hc)
      (fun hc ↦ off_of_apart akt wk wt (Nat.lt_of_lt_of_le hc (show 8 ≤ 48 by decide)) (k8 hq))
      fun hc ↦ hn.2 (row_uses a.turn.made.wNw hiT hc)
  · obtain ⟨h1, -, h3⟩ := r.held a held_mem.2.1 (k8 hq) (by simp)
    exact ⟨h1, fun hc ↦ off_of_apart akt wk wt (in_sub (o := 40) (n := 4) wt (by decide)
      (r.usesNew h hs a hiT ⟨_, held_mem.2.1, k8 hq⟩ hc)) (k8 hq), h3⟩

/-- **What the run got outside the live blocks at the call's entry `d`, `σa`, the creation leaves alone**, where it left each
byte alone that the run got (`hold`). -/
theorem StartRun.mineKept (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (a : AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v x σa R d) (hiT : i < T)
    (r : StartRun rt σ off T m p wp i tbs t s f pk nm l N sp tb' σ1 σ2 dd.dmem d'.dmem)
    (hold : ∀ q, NewAt σ m σa d.dmem q → dd.dmem.get? q = d.dmem.get? q ∧ (dd.dmem.get? q).isSome ∧ ¬ σ1.own q ∧
      ¬ ThreadMem tb' off sp N q) {q : BitVec 64} (g1 : σ.own q ∨ (m.dmem.get? q).isNone)
    (g2 : (d.dmem.get? q).isSome) (g3 : ¬ σa.own q) (g4 : ¬ InLive σa q) :
    d'.dmem.get? q = d.dmem.get? q ∧ ¬ σ2.own q := by
  have inl : ∀ {b : Topo.Blk} {q}, b ∈ heldBlks t s f pk nm l → InRange b.1 b.2 q → InLive σa q := fun hb hq ↦
    ⟨_, a.turn.live.mem_iff.2 (List.mem_append_left _ hb), hq⟩
  obtain ⟨e1, e2, e3, e4⟩ := hold q ⟨g1, g3, g2⟩
  refine ⟨(r.same q fun hc ↦ ?_).trans e1, fun ho ↦ ?_⟩
  · rcases hc with hc | hc | hc | hc | hc | hc | hc
    · exact e3 hc
    · exact not_isNone_of_isSome e2 hc
    · exact e4 hc
    · exact g4 (inl held_mem.1 hc)
    · exact g4 (inl held_mem.2.2 (Nat.lt_of_lt_of_le hc (show 8 ≤ 48 by decide)))
    · exact g4 ⟨_, a.turn.live.mem_iff.2 (List.mem_append_right _ a.turn.made.wLive),
        worker_in a.turn.made.wNw hiT (o := 0) (n := 12) (by decide) hc⟩
    · exact (new_off h hs g1).2.2 (dtors_std hc)
  · rcases r.own q ho with ho | ho | ⟨b, hb, hin⟩ | ho
    · exact e3 ho
    · exact not_isNone_of_isSome e2 ho
    · exact g4 (inl (gift_held hb) hin)
    · exact e4 ho

/-- **The threads with the new one**, from the call's entry `d`, `σa`: the creation left each byte alone that the run got (`hold`),
and the new thread's memory was the runtime's or unmapped then (`hpre`). -/
theorem StartRun.threads (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (a : AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v x σa R d) (hi1 : 1 ≤ i) (hiT : i < T)
    (r : StartRun rt σ off T m p wp i tbs t s f pk nm l N sp tb' σ1 σ2 dd.dmem d'.dmem)
    (hlive : σ1.live = σa.live) (htls : σ1.tls = σa.tls)
    (hold : ∀ q, NewAt σ m σa d.dmem q → dd.dmem.get? q = d.dmem.get? q ∧ (dd.dmem.get? q).isSome ∧ ¬ σ1.own q ∧
      ¬ ThreadMem tb' off sp N q)
    (hpre : ∀ q, ThreadMem tb' off sp N q → σa.own q ∨ (d.dmem.get? q).isNone) :
    ThreadsAt σ m σ2 d'.dmem off (i + 1) := by
  have hla := a.turn.fr.2.2.1
  refine a.turn.threads.start hi1 r.nz r.names.1 (fun j hj ↦ (r.names.2.2 j hj).1.trans (congrFun htls j))
    (fun q g1 g2 g3 g4 ↦ r.mineKept h hs a hiT hold g1 g2 g3 g4) (fun b hb ↦ hlive ▸ r.liveSub b hb) (fun q hq ↦ ?_)
    (fun q ↦ (cells_off r.img).1) (fun q ↦ (cells_off r.img).2)
    (r.img.1 (tb' + addrOf workerIdDtpoffLabel, 8) (by simp [tlsCells])).2
  · have hc := word_cell hq
    have ht : ThreadMem tb' off sp N q := .inl (cell_mem hc)
    obtain ⟨b, hb, hin⟩ := cell_mem hc
    refine ⟨hpre q ht, (r.thr q ht).1, r.kept q (fun hc ↦ hc.elim (r.fresh q ⟨b, hb, hin⟩) fun hc ↦ (r.thr q ht).2.1 ⟨_, held_mem.1, hc⟩)
        (mapped_inRange (r.img.1 b hb).1 hin), r.cells q hc,
      fun ⟨b', hb', hin'⟩ ↦ ?_⟩
    have hb2 : b' ∈ σa.live := hlive ▸ r.liveSub b' hb'
    obtain ⟨j, hj, rfl⟩ := exists_of_inRange hin'
    exact (hpre _ ht).elim (hla.1 b' hb2 j hj) (not_isNone_of_isSome ((hla.2.2 b' hb2).1 j hj))

/-- **The turn after the creation.** -/
theorem ran_tail (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (a : AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v x σ1 R dd) (hv : StdVals 2 tb dd.dmem)
    (hx : x = BitVec.ofNat 64 (i + 1)) (hi1 : 1 ≤ i) (hiT : i < T)
    (r : StartRun rt σ off T m p wp i tbs t s f pk nm l N sp tb' σ1 σ2 dd.dmem d'.dmem)
    (hth : ThreadsAt σ m σ2 d'.dmem off (i + 1))
    (hid : ∀ j, 0 < j → j < i → ∀ q, InRange (tbs j + addrOf workerIdDtpoffLabel) 8 q →
      d'.dmem.get? q = dd.dmem.get? q)
    (hdf : d'.df = false) (hreg : d'.regs = dd.regs) (hhole : HoleKept dd d') :
    ∃ nt ≥ 2, TailAt rt Sc σ c P tb off T m p wp (i + 1) σ2.tls t pk nt σ2 σ2.live d' := by
  have hreg' : ∀ r, reg d' r = reg dd r := fun r ↦ congrArg (·.get64 r) hreg
  have hw := fun {o y : Nat} (ho : o + 8 ≤ 744) ↦ r.word (y := y) h hs a hiT ho
  have akt := a.three.2.2.2
  obtain ⟨nt, hnt, hcount⟩ := r.thread h hs a hiT
  refine ⟨nt, hnt, ⟨hdf, r.frame a hiT, a.turn.hole.trans hhole, hw (by decide) a.turn.w40, hw (by decide) a.turn.w136,
    hw (by decide) a.turn.w152, hw (by decide) a.turn.w160,
    fun y hy ↦ hw (by have := keepOffs_le _ (saves_keep y hy); omega) (a.turn.sv y hy), .refl _, r.pool h hs a hi1 hiT hid,
    rfl, hth, fun q hq ↦ absurd hq not_inBlks_nil⟩, r.vals h hs a hiT hv, fun y hy ↦ ?_, hcount, r.packet h hs a hiT,
    ?_, by rw [hreg', a.r13, hx], by rw [hreg', a.rbx]⟩
  · rw [List.mem_singleton] at hy
    subst hy
    exact hw (o := 24) (by decide) (a.words (24, t.toNat) (by simp))
  · unfold Apart at akt ⊢
    omega

/-- **The new thread, from the contract's words**: made in `dd` with `u` usable bytes of stack (`hm`), run to its first wait or
not at all (`hran`), its private memory given to the runtime (`htk`). -/
theorem StartRun.of {u : Nat} {σ' : RtState} (hNu : N ≤ u) (hm : ThreadMade u off σa σ1 d dd.dmem tb' sp)
    (hthr : ∀ q, ThreadMem tb' off sp u q → (σ.own q ∨ (m.dmem.get? q).isNone) ∧
      ¬ InBlks (heldBlks t s f pk nm l) q ∧ ¬ PoolUses p wp T i tbs off dd.dmem q)
    (hran : Worker.RanAt rt 1 t (BitVec.ofNat 64 i) (rowAt wp i) N off tb' sp s σ1 dd.dmem σ2 d'.dmem ∨
      (σ2 = σ1 ∧ d'.dmem = dd.dmem)) (hc : WordAt dd.dmem t 8 2)
    (htk : TakesThread i tb' t (giftBlks s f nm l) u sp σ2 σ') (hrt : RtAt rt σ' d'.dmem) (hnz : tb' ≠ 0) :
    StartRun rt σ off T m p wp i tbs t s f pk nm l u sp tb' σ1 σ' dd.dmem d'.dmem := by
  obtain ⟨img, hcell, -, hu, hsp, hstk⟩ := hm
  obtain ⟨t1, t2, ⟨t3, t4⟩, t5⟩ := htk
  have hs24 : ∀ {q}, InRange s 24 q → InBlks (giftBlks s f nm l) q := fun hq ↦ ⟨(s, 24), by simp [giftBlks], hq⟩
  have own2 : ∀ q, σ2.own q → σ1.own q ∨ (dd.dmem.get? q).isNone ∨ InBlks (giftBlks s f nm l) q := fun q hq ↦ by
    rcases hran with r | ⟨r, -⟩
    · exact (r.own q hq).imp_right fun h ↦ h.imp_right hs24
    · rw [r] at hq; exact .inl hq
  have priv : ∀ q, ThreadPrivate (giftBlks s f nm l) u sp tb' q → InBlks (giftBlks s f nm l) q ∨
      ThreadMem tb' off sp u q := fun q hq ↦ by
    rcases hq with hq | hq | hq
    · exact .inl hq
    · exact .inr (.inr hq)
    · exact .inr (.inl ⟨(tb' + addrOf currentDtpoffLabel, 8), by simp [tlsCells], hq⟩)
  refine ⟨hthr, img, hrt, fun q hq ↦ (hcell q hq).2, ?_, ?_, ?_, fun b hb ↦ ?_, fun b hb hng ↦ ?_, fun q hq ↦ ?_, fun q hq ho ↦ ?_, fun q hq ↦ ?_,
    fun q hq ↦ ?_, ⟨t3, t4, fun j hj ↦ ?_⟩, hnz⟩
  · rcases hran with r | ⟨-, r⟩
    · exact r.kept
    · rw [r]; exact fun _ _ h ↦ h
  · rcases hran with r | ⟨-, r⟩
    · exact .inl ⟨r.published.1, r.published.2, r.worker.1⟩
    · exact .inr fun q _ ↦ by rw [r]
  · rcases hran with r | ⟨-, r⟩
    · exact ⟨3, by decide, r.count⟩
    · exact ⟨2, by decide, by rw [r]; exact hc⟩
  · rw [t2] at hb
    have hb := (List.mem_filter.1 hb).1
    rcases hran with r | ⟨r, -⟩
    · rw [r.live] at hb; exact List.mem_of_mem_erase hb
    · rw [r] at hb; exact hb
  · rw [t2]
    refine List.mem_filter.2 ⟨?_, by simpa using hng⟩
    rcases hran with r | ⟨r, -⟩
    · rw [r.live]
      exact (List.mem_erase_of_ne fun e ↦ hng (by rw [e]; simp [giftBlks])).2 hb
    · rw [r]; exact hb
  · rcases (t1 q).1 hq with hq | hq
    · exact (own2 q hq).imp_right fun h ↦ h.imp_right .inl
    · exact .inr (.inr (priv q hq))
  · have hq' := cell_mem hq
    have hgift : ¬ InBlks (giftBlks s f nm l) q := fun ⟨b, hb, hin⟩ ↦ (hthr q (.inl hq')).2.1 ⟨b, gift_held hb, hin⟩
    rcases (t1 q).1 ho with ho | ho | ho | ho
    · rcases own2 q ho with ho | ho | ho
      · exact (hcell q hq').2 ho
      · obtain ⟨b, hb, hin⟩ := hq'
        exact not_isNone_of_isSome (mapped_inRange (img.1 b hb).1 hin) ho
      · exact hgift ho
    · exact hgift ho
    · exact (hstk q ho).2.2.2 hq'
    · exact current_off img hq ho
  · rcases hran with r | ⟨-, r⟩
    · exact (r.scratch q hq).1
    · rw [r]
  · rcases hran with r | ⟨-, r⟩
    · refine r.same q fun hc ↦ hq ?_
      rcases hc with hc | hc | ⟨b, hb, hc⟩ | hc | hc | hc | hc | hc
      · exact .inl hc
      · exact .inr (.inl hc)
      · refine .inr (.inr (.inl (.inl ⟨b, ?_, hc⟩)))
        simp only [Worker.started, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl <;> simp [tlsCells]
      · exact .inr (.inr (.inl (threadMem_sub hNu hu hsp (.inr hc))))
      · exact .inr (.inr (.inr (.inl hc)))
      · exact .inr (.inr (.inr (.inr (.inl hc))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl hc)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr hc)))))
    · rw [r]
  · have e : SameThreads σ1 σ2 := by
      rcases hran with r | ⟨r, -⟩
      · exact r.threads
      · rw [r]; exact ⟨rfl, rfl⟩
    exact ⟨(t5 j hj).1.trans (congrFun e.1 j), (t5 j hj).2.trans (congrFun e.2 j)⟩

end Start

/-- A call of a function that may end in `E`. -/
theorem call_or_end {E : MachineState → Prop} {entry : Int64} {P' : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (h : SpecOrEnd E entry P' Q) {s : MachineState} (hpc : s.pc = entry)
    (hP : P' s.data) : Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf s.data ∧
      rspOf st.data = rspOf s.data + 8#64 ∧ Q s.data st.data) ∨ E st) s := by
  obtain ⟨m, pc⟩ := s
  subst hpc
  exact h m hP

/-- **`pthread_create`'s call of a turn**, for a nominal size `n` that leaves the worker enough stack. -/
theorem create_at {E : MachineState → Prop} {K : PthreadKeys} {Sw lib n : Nat}
    (hcreate : PthreadCreateSpec E rt K A Sc Sw lib off (Kraken.label! threadStartLabel))
    (hmeet : WorkerStartSpec E rt K Sc Sw off) (hB : startStack rt ≤ threadStack Sc Sw)
    (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m) (F : WorkerFacts Sc σ c P tb m) (hi1 : 1 ≤ i)
    (hiT : i < T) (hstack : threadStack Sc Sw ≤ usableStack lib n) {st : MachineState}
    (a : AtCreate k rt Sc σ c P tb off T m p wp i tbs A t s f pk nm e l v n σa R st) :
    Eventually (step1 Host.exe) (fun st' ↦ E st' ∨ (st'.pc = Host.addrOf (k + 491) ∧
      rspOf st'.data = fb m + 8#64 ∧ reg st'.data .r15 = fb m + BitVec.ofNat 64 248 ∧
      A.Init st'.data.dmem (fb m + BitVec.ofNat 64 248) ∧
      (((reg st'.data .rax).setWidth 32 = 0#32 ∧
          ∃ nt ≥ 2, ∃ σ2 R' tbs', TailAt rt Sc σ c P tb off T m p wp (i + 1) tbs' t pk nt σ2 R' st'.data ∧
            ∃ x : BitVec 64, WordAt st'.data.dmem (fb m + BitVec.ofNat 64 32) 8 x.toNat ∧ A.Joinable σ2 st'.data.dmem x) ∨
        ((reg st'.data .rax).setWidth 32 ≠ 0#32 ∧ ∃ σ2 R',
          AttrAt rt Sc σ c P tb off T m p wp i tbs t s f pk nm e l v (BitVec.ofNat 64 (i + 1)) σ2 R' st'.data ∧
            StdVals 2 tb st'.data.dmem)))) st := by
  have hturn := a.at_.turn
  have hT : T < 2 ^ 64 := lt_two64 (w := 8) (by decide) (hturn.w40.2 ▸ wordOf_lt_pow _ _ _)
  have hi64 : i < 2 ^ 64 := Nat.lt_trans hiT hT
  have hent := (hturn.entry (take := []) h hs a.rsp).1
  have hfo := hturn.frame_out h a.rsp (o := 32) (n := 8) (by decide) (by decide) (by decide)
  -- what the library reads of the start block
  have hP0 : PlacesAt st.data.dmem s t f p wp nm i l T := .of a.at_.given hi64 hturn.made.workers hturn.made.len
  have hgift : workerGift s st.data.dmem = giftBlks s f nm l := by
    show [(s, 24), (cloOf s st.data.dmem, 64), (nameOf s st.data.dmem, wordOf st.data.dmem (tOf s st.data.dmem + 32#64) 8)] =
      [(s, 24), (f, 64), (nm, l)]
    rw [hP0.clo, hP0.name, hP0.thr, hP0.size]
  have hnum : (numOf s st.data.dmem).toNat = i := by rw [hP0.num, toNat_ofNat_lt hi64]
  -- the new thread's memory was the runtime's or unmapped
  have hthrU : ∀ {σ1 : RtState} {d1 : DataMem} {tb' sp : BitVec 64},
      ThreadMade (usableStack lib n) off σa σ1 st.data d1 tb' sp →
      ∀ q, ThreadMem tb' off sp (usableStack lib n) q → σa.own q ∨ (st.data.dmem.get? q).isNone := fun hm q hq ↦
    hq.elim (fun hq ↦ (hm.2.1 q hq).1) fun hq ↦ (hm.2.2.2.2.2 q hq).2.1
  refine (call_or_end (hcreate _ _ hmeet hB σa n) a.pc ⟨hent.1, hent.2.1, hent.2.2, by rw [a.rdi]; exact hfo.1.1,
    by rw [a.rdi]; exact hfo.1.2.1, by rw [a.rdi]; exact hfo.2,
    by rw [a.rdi]; exact fb_al h (by decide) (by decide), fun q hq ↦ ?_, by rw [a.rsi]; exact a.size, hstack,
    a.rdx, by
      rw [a.rcx, hgift]; exact fun b hb ↦ hturn.live.mem_iff.2 (List.mem_append_left _ (gift_held hb)), by
      rw [a.rcx, hnum]; exact ⟨hi1, hturn.threads.rest i hi1 (Nat.le_refl i), hturn.threads.named⟩,
    fun σ1 d1 tb' sp _ hl _ hso _ hng hm ↦ ?_⟩).mono fun st' h' ↦ ?_
  · rw [a.rdi] at hq
    obtain ⟨j, hj, rfl⟩ := exists_of_inRange hq
    exact hfo.1.2.2 j hj
  · rw [a.rcx]
    rw [a.rdi] at hso
    exact ready_at h hs F a.at_ hiT hT a.rsp hl hso hng fun q hq ↦
      hthrU hm q (threadMem_sub hstack hm.2.2.2.1 hm.2.2.2.2.1 hq)
  rcases h' with ⟨hpc', hr', hdf, hhk, h'⟩ | h'
  swap
  · exact .inl h'
  rw [a.rdi] at h'
  refine .inr ⟨hpc'.trans a.ret, by rw [hr', a.rsp], ?_⟩
  have hinit := A.init_of_size _ _ _ a.size
  rcases h' with ⟨h0, σ2, h1, h2, h3⟩ | ⟨h0, σ1, d1, tb', sp, σ2, σ', hnz, h1, h2, h3, hh1, hm, hran, htk, -, ⟨x, hx, hJ⟩, hrt⟩
  · obtain ⟨R', a', hv', hsv, hat⟩ := a.at_.call32 h hs a.vals a.rsp (once_eff h1 h2 h3 hhk hdf)
    exact ⟨(hsv .r15 rfl).trans a.r15, A.init_frame _ _ _ hinit hat, .inr ⟨h0, σ2, R', a', hv'⟩⟩
  · rw [a.rcx] at hran htk
    rw [hnum, hP0.thr, hgift] at htk
    let dd : MachineData := { st'.data with dmem := d1 }
    obtain ⟨R', a', hv', hsv, hat⟩ := a.at_.call32 h hs a.vals a.rsp (d' := dd) (once_eff h1 h2 h3 hh1 hdf)
    have hold := hthrU hm
    have hso := h1.2.2.2.1
    have old := fun {q : BitVec 64} ↦ old_byte (q := q) h a.rsp (fun q hq ↦ hso q fun hc ↦ hq (by
      rcases hc with hc | hc | hc | hc
      · exact .inl hc
      · exact .inr (.inr (.inl hc))
      · exact .inr (.inr (.inr hc))
      · exact .inr (.inl hc))) h2 hold
    have hP : PlacesAt d1 s t f p wp nm i l T := .of a'.given hi64 a'.turn.made.workers a'.turn.made.len
    have hran' : Worker.RanAt rt 1 t (BitVec.ofNat 64 i) (rowAt wp i) (threadStack Sc Sw) off tb' sp s σ1 dd.dmem σ2
        st'.data.dmem ∨ (σ2 = σ1 ∧ st'.data.dmem = dd.dmem) := hran.imp_left fun r ↦ by
      have r' : Worker.RanAt rt 1 (tOf s d1) (numOf s d1) (entryOf s d1) (threadStack Sc Sw) off tb' sp s σ1 d1 σ2
        st'.data.dmem := r
      rw [hP.thr, hP.num, hP.entry] at r'
      exact r'
    have r : StartRun rt σ off T m p wp i tbs t s f pk nm l (usableStack lib n) sp tb' σ1 σ' dd.dmem st'.data.dmem := by
      refine StartRun.of hstack hm (fun q hq ↦ ⟨?_, fun hc ↦ ?_, fun hc ↦ ?_⟩) hran' a'.given.strong htk hrt hnz
      · rcases hold q hq with ho | ho
        · exact frame_new hturn.fr ho
        · exact Fr.none hturn.fr ho
      · have hn := (hturn.blk q hc).1
        exact (hold q hq).elim hn.2.1 (not_isNone_of_isSome hn.2.2)
      · have hn := hturn.made.uses (hc.imp_left (poolBytes_congr hturn.made.wNw fun q hq ↦ by
          have hn := hturn.made.wNew q hq
          exact (old hn.2.2 hn.2.1 (new_off h hs hn.1).1).1))
        exact (hold q hq).elim hn.2.1 (not_isNone_of_isSome hn.2.2)
    have hth : ThreadsAt σ m σ' st'.data.dmem off (i + 1) := r.threads h hs a.at_ hi1 hiT h3 h1.threads.1
      (fun q hn ↦ old hn.2.2 hn.2.1 (new_off h hs hn.1).1) hold
    -- the started workers' `WORKER_ID`s are off what the creation wrote
    have hid : ∀ j, 0 < j → j < i → ∀ q, InRange (tbs j + addrOf workerIdDtpoffLabel) 8 q →
        st'.data.dmem.get? q = dd.dmem.get? q := fun j h0 hj q hq ↦ by
      rw [← congrFun a.at_.turn.tls j] at hq
      obtain ⟨g1, g2, g3, g4⟩ := a.at_.turn.threads.mine j h0 hj q (.inl ((word_of h0).mpr (.inl hq)))
      exact (r.mineKept h hs a.at_ hiT (fun q hn ↦ old hn.2.2 hn.2.1 (new_off h hs hn.1).1) g1 g2 g3 g4).1.trans
        (old g2 g3 (new_off h hs g1).1).1.symm
    have hhole : HoleKept dd st'.data := fun q hq hn ↦ by
      rcases hran with r | ⟨-, r⟩
      · exact r.hole q hq hn
      · rw [r]; exact hn
    obtain ⟨nt, hnt, htail⟩ := ran_tail h hs a' hv' rfl hi1 hiT r hth hid hdf rfl hhole
    exact ⟨(hsv .r15 rfl).trans a.r15, A.init_frame _ _ _ (A.init_frame _ _ _ hinit hat) fun j hj ↦
      r.keepFb h hs a' hiT 248 j (by have : j < 56 := hj; omega), .inl ⟨h0, nt, hnt, σ', σ'.live, _, htail, x, hx, hJ⟩⟩

end Turn

end

#guard_axioms create_at

end ProverAsm.Runtime.X64.PoolInit
