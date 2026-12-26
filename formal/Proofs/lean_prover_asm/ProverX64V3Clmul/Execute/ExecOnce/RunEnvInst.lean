module

public import ProverX64V3Clmul.Execute.ExecOnce.RunEnv
public import ProverAsm.EntryChain

/-!
# `runEnv`: the pool's state is a `DispatchEnv` (x86-64)

`RunOk.keep`: the pool's state after a step that keeps the threads, the bytes read and the blocks named. `runEnv tb off`
is the instance, for a run that starts with the pool not set up or ready.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime (poolMem_congr)

public section

section
variable [Kraken.Labels] {off T : Nat} {σ σ' : RtState} {d d' : DataMem}

omit [Kraken.Labels] in
/-- A scratch in memory that agrees on its cell, its lines mapped. -/
theorem scratchAt_keep {sc : BitVec 64} {line : BitVec 64 × Nat} (h : ScratchAt d sc line)
    (hag : ∀ q, InRange sc scratchCellBytes q → d'.get? q = d.get? q)
    (hm : Mapped d' line.1 (lineBytes * line.2)) : ScratchAt d' sc line := by
  obtain ⟨h0, h8, h16, ⟨len, h24, hlen⟩, ⟨s, h32, hs⟩, hal, hnw, -, hcm, hcn⟩ := h
  exact ⟨word_in0 (by decide) hag h0, word_in (o := 8) (by decide) hag h8, word_in (o := 16) (by decide) hag h16,
    ⟨len, word_in (o := 24) (by decide) hag h24, hlen⟩, ⟨s, word_in (o := 32) (by decide) hag h32, hs⟩, hal, hnw, hm,
    fun i hi ↦ by rw [hag _ (inR hi)]; exact hcm i hi, hcn⟩

/-- **The scratches of `n` workers after a step** that keeps the threads, their cells and words, their lines live. -/
theorem tls_keep {n : Nat} {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat} (h : TlsScratch σ n tbs off lines d)
    (hthr : SameThreads σ σ') (hla' : LiveApart σ' d')
    (hag : ∀ i < n, ∀ q, InRange (scratchCell (tbs i) off) scratchCellBytes q ∨ ThreadWord tbs i q →
      d'.get? q = d.get? q ∧ ¬ σ'.own q ∧ ∀ b ∈ σ'.live, ¬ InRange b.1 b.2 q)
    (hl : ∀ i < n, 0 < (lines i).2 → lineBlock (lines i) ∈ σ'.live) : TlsScratch σ' n tbs off lines d' := by
  intro i hi
  obtain ⟨hs, -, hdj, hno, ht, hw, -⟩ := h i hi
  refine ⟨scratchAt_keep hs (fun q hq ↦ (hag i hi q (.inl hq)).1) fun j hj ↦ ?_, hl i hi, hdj,
    fun q hq ↦ ⟨(hag i hi q (.inl hq)).2.1, (hno q hq).2⟩, (congrFun hthr.1 i).trans ht, fun q hq ↦
      ⟨by rw [(hag i hi q (.inr hq)).1]; exact (hw q hq).1, (hag i hi q (.inr hq)).2.1, (hw q hq).2.2⟩,
    fun q hq ↦ (hag i hi q hq).2.2⟩
  have hpos : 0 < (lines i).2 := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.mul_zero] at hj
    exact Nat.not_lt_zero _ hj
  exact (hla'.2.2 _ (hl i hi hpos)).1 j hj

/-- `StdUsable` in memory that agrees on std's bytes. -/
theorem stdUsable_keep (h : StdUsable (σ.tls 0) d) (hag : ∀ q, StdBytes σ q → d'.get? q = d.get? q) :
    StdUsable (σ.tls 0) d' := by
  have hr : ∀ r ∈ spawnStatics (σ.tls 0), ∀ q, InRange r.1 r.2 q → d'.get? q = d.get? q := fun r hr q hq ↦
    hag q (.inl ⟨r, hr, hq⟩)
  have hdl : ∀ q, InRange (addrOf minStackDlsymLabel) 8 q → d'.get? q = d.get? q :=
    hr (addrOf minStackDlsymLabel, 8) (List.mem_append_left _ (by simp))
  have hen : ∀ q, InRange (addrOf envLockLabel) 12 q → d'.get? q = d.get? q :=
    hr (addrOf envLockLabel, 12) (List.mem_append_left _ (by simp))
  have hsh : ∀ q, InRange (spawnHooksCell (σ.tls 0)) 16 q → d'.get? q = d.get? q :=
    hr (spawnHooksCell (σ.tls 0), 16) (List.mem_append_left _ (by simp))
  have hmn : ∀ q, InRange (addrOf spawnMinLabel) 8 q → d'.get? q = d.get? q :=
    hr (addrOf spawnMinLabel, 8) (List.mem_append_left _ (by simp))
  obtain ⟨h1, h2, h3, ⟨b, hb, h4⟩, h5⟩ := h
  exact ⟨word_in0 (by decide) hen h1,
    h2.imp (word_in0 (by decide) hdl) fun h ↦ h.imp (word_in0 (by decide) hdl) (word_in0 (by decide) hdl),
    word_in0 (by decide) hsh h3, ⟨b, hb, word_in (o := 8) (by decide) hsh h4⟩,
    h5.imp (word_in0 (by decide) hmn) (word_in0 (by decide) hmn)⟩

omit [Kraken.Labels] in
/-- Bytes inside a region on which the memories agree. -/
theorem bytes_in0 {a : BitVec 64} {N : Nat} {bs : List UInt8} (hN : bs.length ≤ N)
    (hag : ∀ q, InRange a N q → d'.get? q = d.get? q) (h : BytesAt d a bs) : BytesAt d' a bs := fun i hi ↦ by
  rw [hag _ (inR (by omega))]
  exact h i hi

/-- A slot is one of `setupRo`. -/
theorem ro_slot {l : Label} (hl : l ∈ poolLibcSyms ++ workerLibcSyms) : (gotAddr l, 8) ∈ setupRo :=
  List.mem_append_left _ (List.mem_map_of_mem hl)

/-- A constant is one of `setupRo`. -/
theorem ro_const {r : Label × Nat} (hr : r ∈ poolConsts) : (addrOf r.1, r.2) ∈ setupRo :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem (f := fun r ↦ (addrOf r.1, r.2)) hr))

/-- What a worker's start reads is of `setupRo`. -/
theorem ro_worker {r : BitVec 64 × Nat} (hr : r ∈ workerConsts) : r ∈ setupRo :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr))

theorem ro_hooks : (addrOf spawnHooksTlsIndexLabel, 16) ∈ setupRo :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_self ..)))

theorem ro_once : (addrOf poolOnceVtableLabel + 32#64, 8) ∈ setupRo :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))))

/-- The bytes of the constant `r` of `poolConsts` in memory that agrees on the image's regions. -/
theorem const_keep {r : Label × Nat} {bs : List UInt8} (hr : r ∈ poolConsts) (hN : bs.length ≤ r.2)
    (hag : ∀ q, InStatics setupRo q → d'.get? q = d.get? q)
    (h : BytesAt d (addrOf r.1) bs) : BytesAt d' (addrOf r.1) bs :=
  bytes_in0 hN (fun q hq ↦ hag q ⟨_, ro_const hr, hq⟩) h

omit [Kraken.Labels] in
theorem digits_len : topoDigits.length = 200 := by decide +kernel

omit [Kraken.Labels] in
theorem widths_len : topoUtf8Widths.length = 256 := by decide +kernel

/-- A word of a region of `setupRo` in memory that agrees on the image's regions. -/
theorem ro_word {r : BitVec 64 × Nat} (hr : r ∈ setupRo) {o n v : Nat} (hN : o + n ≤ r.2)
    (hag : ∀ q, InStatics setupRo q → d'.get? q = d.get? q) (h : WordAt d (r.1 + BitVec.ofNat 64 o) n v) :
    WordAt d' (r.1 + BitVec.ofNat 64 o) n v :=
  word_in hN (fun q hq ↦ hag q ⟨r, hr, hq⟩) h

/-- The first word of a region of `setupRo`. -/
theorem ro_word0 {r : BitVec 64 × Nat} (hr : r ∈ setupRo) {n v : Nat} (hN : n ≤ r.2)
    (hag : ∀ q, InStatics setupRo q → d'.get? q = d.get? q) (h : WordAt d r.1 n v) : WordAt d' r.1 n v :=
  word_in0 hN (fun q hq ↦ hag q ⟨r, hr, hq⟩) h

/-- **What a worker's start only reads is of `setupRo`.** -/
theorem threadRo_ro {q : BitVec 64} (h : ThreadRo q) : InStatics setupRo q := by
  rcases h with (⟨l, hl, h⟩ | h | h) | ⟨l, hl, h⟩
  · simp only [threadSyms, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | hl
    · exact ⟨_, ro_worker (r := (gotAddr "__errno_location", 8)) (by simp [workerConsts]), h⟩
    · exact ⟨_, ro_slot (l := l) (List.mem_append_right _ (by simpa [workerLibcSyms] using hl)), h⟩
  · exact ⟨_, ro_worker (r := (addrOf startVtableLabel, 32)) (by simp [workerConsts]), h⟩
  · exact ⟨_, ro_worker (r := (addrOf handleVtableLabel, 40)) (by simp [workerConsts]), h⟩
  · simp only [threadTlsIndexes, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact ⟨_, ro_worker (r := (addrOf currentTlsIndexLabel, 16)) (by simp [workerConsts]), h⟩
    · exact ⟨_, ro_hooks, h⟩
    · exact ⟨_, ro_worker (r := (addrOf workerIdTlsIndexLabel, 16)) (by simp [workerConsts]), h⟩

/-- `SetupImage` in memory that agrees on the image's regions. -/
theorem setupImage_keep (h : SetupImage d) (hag : ∀ q, InStatics setupRo q → d'.get? q = d.get? q) : SetupImage d' where
  slots l hl := ro_word0 (r := (gotAddr l, 8)) (ro_slot hl) (Nat.le_refl 8) hag (h.slots l hl)
  template := const_keep (r := (poolNameTemplateLabel, 12)) (by simp [poolConsts]) (by decide) hag h.template
  minStack := const_keep (r := (minStackNameLabel, 23)) (by simp [poolConsts]) (by decide) hag h.minStack
  digits := const_keep (r := (".Lanon.0f363c1c2085502831f1e7e323c26323.194", 200)) (by simp [poolConsts])
    (Nat.le_of_eq digits_len) hag h.digits
  widths := const_keep (r := (".Lanon.0f363c1c2085502831f1e7e323c26323.199", 256)) (by simp [poolConsts])
    (Nat.le_of_eq widths_len) hag h.widths
  writeStr := ro_word (r := (addrOf topoStrWriteTable, 32))
    (ro_const (r := (topoStrWriteTable, 32)) (by simp [poolConsts]))
    (o := 24) (n := 8) (show 24 + 8 ≤ 32 by decide) hag h.writeStr
  current := ro_word (r := (addrOf currentTlsIndexLabel, 16)) (ro_worker (by simp [workerConsts])) (o := 8) (n := 8)
    (show 8 + 8 ≤ 16 by decide) hag h.current
  workerId := ro_word (r := (addrOf workerIdTlsIndexLabel, 16)) (ro_worker (by simp [workerConsts])) (o := 8) (n := 8)
    (show 8 + 8 ≤ 16 by decide) hag h.workerId
  start := ro_word (r := (addrOf startVtableLabel, 32)) (ro_worker (by simp [workerConsts])) (o := 24) (n := 8)
    (show 24 + 8 ≤ 32 by decide) hag h.start
  handle := ro_word (r := (addrOf handleVtableLabel, 40)) (ro_worker (by simp [workerConsts])) (o := 32) (n := 8)
    (show 32 + 8 ≤ 40 by decide) hag h.handle
  errno := ro_word0 (r := (gotAddr "__errno_location", 8)) (ro_worker (by simp [workerConsts]))
    (Nat.le_refl 8) hag h.errno
  hooks := ro_word (r := (addrOf spawnHooksTlsIndexLabel, 16)) ro_hooks (o := 8) (n := 8)
    (show 8 + 8 ≤ 16 by decide) hag h.hooks
  once := ro_word0 (r := (addrOf poolOnceVtableLabel + 32#64, 8)) ro_once (Nat.le_refl 8) hag h.once

/-- **`PoolPre` from the pool's blocks**: the pool in place, aligned and closed, its blocks live and apart, its memory
none of the runtime's, of the statics', of `IN_TASK`'s, `WORKER_ID`'s and the GOT slots' bytes. -/
theorem poolPre_of_live {p wp it cell : BitVec 64} (hal : p.toNat % 128 = 0)
    (hcl : ∃ v, entryClosed ≤ v ∧ WordAt d (p + BitVec.ofNat 64 poolEntry) 8 v)
    (hpool : PoolAt p wp T d) (hlive : PoolLive σ p wp T d)
    (hla : LiveApart σ d) (hown : ∀ q, PoolMem p wp T d q → ¬ σ.own q)
    (offF : ∀ q, PoolMem p wp T d q → (DispatchStatics cell q ∨ InRange (addrOf globalPanicCountLabel) 8 q ∨ q = it ∨
      (∃ l ∈ runtimeSyms, ∃ i < 8, q = gotAddr l + BitVec.ofNat 64 i)) → False) : PoolPre p wp T it cell σ d := by
  have hpw : ((p, poolBytes) : BitVec 64 × Nat) ≠ (wp, workerBytes * T) := fun e ↦ by
    have := (congrArg Prod.snd e : poolBytes = workerBytes * T)
    unfold poolBytes workerBytes at this
    omega
  refine ⟨hal, hcl, hpool, pairwise_of_mem (fun _ _ h ↦ by unfold Apart at *; omega) hla.2.1 hlive.1
      hlive.2.1 hpw, fun q hq ↦ ⟨fun hs ↦ offF q hq (.inl hs), fun hs ↦ offF q hq (.inr (.inl hs))⟩,
    fun hq ↦ offF it hq (.inr (.inr (.inl rfl))), fun i hi hq ↦ offF _ hq (.inl (.inr (.inr (inR hi)))),
    hown,
    fun l hl i hi hq ↦ offF _ hq (.inr (.inr (.inr ⟨l, hl, i, hi, rfl⟩))), fun i hi ho ↦ ?_⟩
  obtain ⟨hb, hbw⟩ := hlive.2.2.1 i hi ho
  have hbp : ((threadOf d wp i, threadBytes) : BitVec 64 × Nat) ≠ (p, poolBytes) := fun e ↦
    absurd (congrArg Prod.snd e : threadBytes = poolBytes) (show threadBytes ≠ poolBytes by decide)
  have hlt : (threadOf d wp i).toNat + threadBytes < 2 ^ 64 := (hla.2.2 _ hb).2.2.2.2.2
  refine ⟨?_, fun j hj ↦ ?_⟩
  · unfold NoWrap
    rw [show parkerOf d wp i = threadOf d wp i + BitVec.ofNat 64 threadParker from rfl,
      BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show threadParker < 2 ^ 64 by decide),
      Nat.mod_eq_of_lt (by unfold threadParker threadBytes at *; omega)]
    unfold threadParker threadBytes at *
    omega
  · have hqt : InRange (threadOf d wp i) threadBytes (parkerOf d wp i + BitVec.ofNat 64 j) :=
      inRange_parker (inR hj)
    exact ⟨fun hqp ↦ live_not_both hla hb hlive.1 hbp hqt hqp,
      fun hqw ↦ live_not_both hla hb hlive.2.1 hbw hqt hqw⟩

omit [Kraken.Labels] in
/-- `POOL` is 16 bytes. -/
theorem pool_size : ∀ t ∈ ProverAsm.Statement.X64.proverData, t.1 = poolLabel →
    (t.2.map BinaryBridge.RelroItem.size).sum = 16 := by
  decide +kernel

/-- `POOL` as the image holds it, in memory that agrees on its 16 bytes. -/
theorem poolFresh_keep (h : ProverAsm.Statement.X64.Fresh d poolLabel)
    (hag : ∀ q, InRange (addrOf poolLabel) 16 q → d'.get? q = d.get? q) :
    ProverAsm.Statement.X64.Fresh d' poolLabel := fun t ht hl ↦
  ProverAsm.Statement.X64.RelroAt.of_agree (h t ht hl) fun i hi ↦ hag _ (by
    rw [pool_size t ht hl] at hi
    rw [hl]
    exact inR hi)

namespace RunOk

/-- Worker `i`'s thread-local storage is read. -/
theorem tls_reads (h : RunOk off σ d T) {p wp : BitVec 64} {lines : Nat → BitVec 64 × Nat}
    (hu : UpAt off σ d T p wp lines) {i : Nat} (hi : i < T) {q : BitVec 64}
    (hq : TlsByte (scOf σ off lines) i q) : RunReads off σ d q := by
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · rcases hq with hq | hq | ⟨h0, -⟩
    · exact .inl (.inr (.inr (.inr (.inr (.inr hq)))))
    · exact .inl (.inr (.inr (.inr (.inr (.inl hq)))))
    · exact absurd h0 (Nat.lt_irrefl _)
  · have hT : 2 ≤ T := by omega
    exact .inr (.inr ⟨T, h.topo, hT, p, wp, (hu.ready.1.2.1 hT).pool, .inr (.inl ⟨i, hi, hq⟩)⟩)

/-- **The pool's state after a step** that keeps the threads, the bytes read (none the runtime's after it, no new block
on one) and the blocks named. -/
theorem keep (h : RunOk off σ d T) (hthr : SameThreads σ σ') (hla' : LiveApart σ' d')
    (hag : ∀ q, RunReads off σ d q → d'.get? q = d.get? q) (hn : ∀ b, RunNeeds off σ d b → b ∈ σ'.live)
    (hnew : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, RunReads off σ d q → ¬ InRange b.1 b.2 q)
    (hown : ∀ q, RunReads off σ d q → ¬ σ'.own q) : RunOk off σ' d' T := by
  obtain ⟨sR, sW, -, -, sP⟩ := h.same hag
  obtain ⟨eR, eW, eN, -, eP, eI, eC, eS, eF, eL⟩ := of_threads (off := off) hthr
  have hfix : ∀ q, DispFix off σ q → d'.get? q = d.get? q := fun q hq ↦ hag q (.inl hq)
  -- A byte read is in no live block after the step but the pool's.
  have hblk : ∀ q, RunReads off σ d q → ∀ b ∈ σ'.live, InRange b.1 b.2 q →
      b ∈ σ.live ∧ OnPool d fun T p wp ↦ PoolNeeds σ T p wp d b := fun q hq b hb hin ↦ by
    by_cases hl : b ∈ σ.live
    · exact ⟨hl, (h.reads q hq).2.2 b hl hin⟩
    · exact absurd hin (hnew b hb hl q hq)
  refine ⟨topo_congr hfix h.topo, fun q hq ↦ ?_, ?_⟩
  · rw [eR, sR] at hq
    refine ⟨hown q hq, by rw [hag q hq]; exact (h.reads q hq).2.1, fun b hb hin ↦ ?_⟩
    rw [eP]
    exact (sP b).mpr (hblk q hq b hb hin).2
  have hit : ∀ {v}, WordAt d (itOf σ) 1 v → WordAt d' (itOf σ') 1 v := fun hw ↦ by
    rw [eI]
    exact word_in0 (by decide) (fun q hq ↦ hfix q (.inr (.inr (.inr (.inl hq))))) hw
  rcases h.pool with hc | ⟨p, wp, lines, hu⟩
  · refine .inl
      { uninit := word_in (o := 8) (by decide) (fun q hq ↦ hfix q (.inr (.inl hq))) hc.uninit
        fresh := poolFresh_keep hc.fresh fun q hq ↦ hfix q (.inr (.inl hq))
        noPanic := word_in0 (by decide) (fun q hq ↦ hfix q (.inr (.inr (.inl hq)))) hc.noPanic
        inTask := hit hc.inTask
        cell := by
          rw [eC]
          exact word_in0 (by decide) (fun q hq ↦ hfix q (.inr (.inr (.inr (.inr (.inl hq)))))) hc.cell
        alone := fun i h0 ↦ (congrFun hthr.1 i).trans (hc.alone i h0)
        tls := ?_
        std := fun hT ↦ ?_ }
    · obtain ⟨line, htls⟩ := hc.tls
      refine ⟨line, ?_⟩
      rw [hthr.1]
      -- No block of a pool that is not set up.
      refine tls_keep htls hthr hla' (fun i hi q hq ↦ ?_) fun i hi hpos ↦ hn _ (.inl (.inl ?_))
      · obtain rfl : i = 0 := by omega
        have hr : RunReads off σ d q := by
          rcases hq with hq | hq | ⟨h0, -⟩
          · exact .inl (.inr (.inr (.inr (.inr (.inr hq)))))
          · exact .inl (.inr (.inr (.inr (.inr (.inl hq)))))
          · exact absurd h0 (Nat.lt_irrefl _)
        refine ⟨hag q hr, hown q hr, fun b hb hin ↦ ?_⟩
        obtain ⟨-, _, -, -, _, _, hp, -⟩ := hblk q hr b hb hin
        exact no_pool hc.uninit hp
      · obtain rfl : i = 0 := by omega
        obtain ⟨⟨-, g1, g2, -⟩, -⟩ := htls 0 (by decide)
        exact ⟨line, g1, g2, hpos, rfl⟩
    · obtain ⟨h0, h1, h2, h3⟩ := hc.std hT
      rw [eL, hthr.1]
      exact ⟨h0, stdUsable_keep h1 fun q hq ↦ hag q (.inr (.inl ⟨T, h.topo, hT, hq⟩)), h2,
        setupImage_keep h3 fun q hq ↦ hag q (.inr (.inl ⟨T, h.topo, hT, .inr (.inl hq)⟩))⟩
  · have hr := hu.ready
    have hcase : ∀ q, DispatchReads p wp T (cellOf σ) d q → RunReads off σ d q := fun q hq ↦ by
      rcases hq with hq | hq | hq | hq | hq
      · exact .inr (.inr ⟨T, h.topo, hq.1, p, wp, (hr.1.2.1 hq.1).pool, .inl hq⟩)
      · exact .inl (.inl (Nat.lt_of_lt_of_le hq (by decide)))
      · exact .inl (.inr (.inl (Nat.lt_of_lt_of_le hq (by decide))))
      · exact .inl (.inr (.inr (.inr (.inr (.inl hq)))))
      · exact .inl (.inr (.inr (.inl hq)))
    have hT1 : 0 < T := by
      obtain ⟨_, _, -, -, -, -, h1⟩ := h.topo
      exact h1
    have hcore : PoolReadyCore σ' T p wp (cellOf σ) (scOf σ off lines) d' := by
      refine PoolReadyCore.of_agree_lines hr.1 hthr hla' (fun i hi q hq ↦ ?_) (fun q hq _ ↦ ?_)
        (fun i hi hpos _ ↦ hn _ (.inl ?_))
        (fun b hb hx ↦ ?_) (fun q hq ho ↦ ?_) fun b hb ↦ ?_
      · have hq' := h.tls_reads hu hi (.inr hq)
        rw [hag q hq']
        exact (h.reads q hq').2.1
      · rcases hq with hq | ⟨i, hi, hq⟩
        · exact hag q (hcase q hq)
        · exact hag q (h.tls_reads hu hi (.inl hq))
      · obtain ⟨⟨-, g1, g2, -⟩, -⟩ := hr.1.2.2.2.1 i hi
        have hL : LineAt d (scratchCell (σ.tls i) off) (lineBlock (lines i)) := ⟨lines i, g1, g2, hpos, rfl⟩
        rcases Nat.eq_zero_or_pos i with rfl | h0
        · exact .inl hL
        · have hT : 2 ≤ T := by omega
          exact .inr ⟨T, h.topo, hT, p, wp, (hr.1.2.1 hT).pool, i, hi, hL⟩
      · rcases hx with ⟨q, hin, hq⟩ | ⟨i, h0, hi, rfl⟩
        · exact hn b (.inr ((h.reads q (hcase q (.inl hq))).2.2 b hb hin))
        · have hT : 2 ≤ T := by omega
          exact hn _ (.inr ⟨T, h.topo, hT, p, wp, (hr.1.2.1 hT).pool, .inr (.inr (.inr ⟨i, h0, hi, rfl⟩))⟩)
      · rcases hq with hq | ⟨i, hi, hq⟩
        · exact absurd ho (hown q (hcase q (.inl hq)))
        · exact absurd ho (hown q (h.tls_reads hu hi hq))
      · by_cases hl : b ∈ σ.live
        · exact .inl hl
        · exact .inr fun i hi q hq ↦ hnew b hb hl q (h.tls_reads hu hi hq)
    have hready : PoolReady σ' T p wp (cellOf σ) (scOf σ off lines) d' :=
      ⟨hcore, hr.2.1, fun hT q hq ↦ hr.2.2.1 hT q (lateMem_threads hthr hq), fun hT ↦
        ⟨fun hq ↦ (hr.2.2.2 hT).1 (lateMem_threads hthr hq), fun i h0 hi ↦ by
          rw [hthr.1]
          exact (hr.2.2.2 hT).2.1 i h0 hi, fun q hq ↦
          ⟨fun hm ↦ ((hr.2.2.2 hT).2.2 q hq).1 ((poolMem_congr (fun q hq ↦ hag q (.inr (.inr
            ⟨T, h.topo, hT, p, wp, (hr.1.2.1 hT).pool, .inl ⟨hT, .inr (.inl hq)⟩⟩))) q).mp hm),
            fun hl ↦ ((hr.2.2.2 hT).2.2 q hq).2 (lateMem_threads hthr hl)⟩⟩⟩
    refine .inr ⟨p, wp, lines, ?_, hit hu.inTask, fun hT i hi hpos hx ↦ ?_, fun i h0 hi q hq ↦ ?_, fun hT ↦ ?_,
      fun hT q hq b hb hin ↦ ?_, fun hT ↦ ⟨?_, fun q hq hw ↦ ?_⟩⟩
    · rw [eC, eS]
      exact hready
    · have hp' := (hready.1.2.1 hT).pool
      obtain ⟨T1, ht, h2, p1, wp1, hp, hy⟩ := (sP _).mp ⟨T, hready.1.1, hT, p, wp, hp', by rw [eP] at hx; exact hx⟩
      obtain rfl := topo_eq ht h.topo
      obtain ⟨rfl, rfl⟩ := pool_eq hp (hr.1.2.1 h2).pool
      exact hu.linesOff h2 i hi hpos hy
    · rw [eF]
      rw [eS] at hq
      exact hu.apart i h0 hi q hq
    · obtain ⟨h1, h2⟩ := hu.start hT
      rw [hthr.1]
      refine ⟨fun q hq ↦ h1 q ?_, h2⟩
      unfold StartMem at hq ⊢
      rw [hthr.2] at hq
      exact hq
    · rw [eF] at hq
      obtain ⟨T1, ht, h2, p1, wp1, hp, hy⟩ := (sP b).mp ⟨T, hready.1.1, hT, p, wp, (hready.1.2.1 hT).pool, by
        rw [eP] at hb; exact hb⟩
      obtain rfl := topo_eq ht h.topo
      obtain ⟨rfl, rfl⟩ := pool_eq hp (hr.1.2.1 h2).pool
      exact hu.fixOff h2 q hq b hy hin
    · exact word_in0 (by decide) (fun q hq ↦ hag q (env_reads h.topo hT hq)) (hu.env hT).1
    · rw [eW] at hw
      exact (hu.env hT).2 q hq ((sW q).mp hw)

end RunOk

end

end

@[expose] public section

/-- **The pool's environment of a run**, the dispatcher's block of thread-local storage at `tb`, `SCRATCH` at the
`@DTPOFF` `off`: the pool not set up, or ready. -/
def runEnv [Kraken.Labels] (tb : BitVec 64) (off : Nat) : DispatchEnv where
  Ok σ m T := σ.tls 0 = tb ∧ RunOk off σ m.dmem T
  reads σ m := RunReads off σ m.dmem
  writes σ m := RunWrites off σ m.dmem
  needs σ m := RunNeeds off σ m.dmem
  line σ m := RunLine off σ m.dmem
  late σ m := RunLate off σ m.dmem
  one_le := fun _ _ _ ⟨_, h⟩ ↦ by
    obtain ⟨_, _, -, -, -, -, h1⟩ := h.topo
    exact h1
  needs_live := fun _ _ _ _ ⟨_, h⟩ hb ↦ h.needs_live hb
  line_needs := fun _ _ _ hb ↦ .inl hb
  line_writes := fun _ _ b _ hb hq ↦ .inr (.inr (.inl ⟨b, hb, hq⟩))
  writes_reads := fun _ _ _ hq ↦ by
    rcases hq with h | h | h | ⟨T, ht, h2, h | ⟨-, h⟩⟩ |
      ⟨T, ht, h2, p, wp, hp, h | ⟨i, hi, h⟩ | h | ⟨i, -, hi, h⟩⟩
    · exact .inl (.inl (.inr (.inr (.inr (.inl h)))))
    · exact .inl (.inl (.inr (.inr (.inr (.inr (.inr h))))))
    · exact .inr h
    · exact .inl (.inl (.inr (.inl h)))
    · exact .inl (.inr (.inl ⟨T, ht, h2, .inl h⟩))
    · exact .inl (.inr (.inr ⟨T, ht, h2, p, wp, hp, .inl h⟩))
    · exact .inl (.inr (.inr ⟨T, ht, h2, p, wp, hp, .inr (.inl ⟨i, hi, .inl h⟩)⟩))
    · exact .inl (.inr (.inr ⟨T, ht, h2, p, wp, hp, .inr (.inr (.inr ⟨h2, h⟩))⟩))
    · exact .inl (.inr (.inr ⟨T, ht, h2, p, wp, hp, .inr (.inl ⟨i, hi, .inr h⟩)⟩))
  reads_own := fun _ _ _ q ⟨_, h⟩ hq ↦ ⟨(h.reads q hq).1, (h.reads q hq).2.1⟩
  keep := fun _ _ _ _ _ ⟨ht, h⟩ hthr hla' hag hn hnew hown ↦
    ⟨(congrFun hthr.1 0).trans ht, h.keep hthr hla' hag hn hnew hown⟩
  frame := fun _ _ _ _ _ ⟨_, h⟩ hthr hag ↦ by
    obtain ⟨sR, sW, sN, sL, -⟩ := h.same hag
    obtain ⟨eR, eW, eN, eL, -⟩ := of_threads (off := off) hthr
    exact ⟨fun q ↦ ⟨by rw [eR]; exact sR q, by rw [eW]; exact sW q⟩,
      fun b ↦ ⟨by rw [eN]; exact sN b, by rw [eL]; exact sL b⟩⟩
  late_uninit := fun _ _ _ ⟨_, _, _, _, _, hp, _⟩ hu ↦ no_pool hu hp
  late_frame := fun _ _ _ _ _ ⟨_, h⟩ hthr hag q hq ↦ by
    have hs := (of_threads (off := off) hthr).2.2.2.2.2.2.2.1
    refine (onPool_congr h.topo (topo_congr (fun q hq ↦ hag q (.inl hq)) h.topo) (fun hT ↦ h.pool_iff hag hT)
      fun _ _ _ _ ↦ ?_).mp hq
    rw [hs]
  topo := fun _ _ _ h ↦ h.2.topo
  topoReads := fun _ _ _ _ _ hi ↦ .inl (.inl (inR (Nat.lt_of_lt_of_le hi (by decide))))
  poolReads := fun _ _ _ _ i hi ↦ .inl (.inr (.inl (by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inR (by omega))))

end

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.runEnv

end ProverX64V3Clmul.Execute.ExecOnce
