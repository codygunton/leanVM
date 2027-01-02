module

public import ProverAsm.Contract.Prove.ExecuteShared
public import ProverAsm.Contract.Prove.ReadyState
import ProverAsm.Heavy

/-!
# The shared memory of the pinned prover's calls: the ready state, and what the executor writes of it

`readyShared`: `ReadyState` as a state of the shared memory (`Shared`). It holds `M` and the statics (`StatByte`): those
that a call reads (`readyStatics`), those that a pool thread's start writes (`startStatics`) and those that the two
set-ups
write (`topoStatics`, `spawnStatics`). `step` is proved: it survives each call of the library that leaves these bytes
alone. It also says what happened to the threads since a start (`ThreadsStep`), so a pool that was set up stays set up
(`readyShared_warm`).

`ExecWrites`: what `execute_with` changes of this memory, compared at its entry and its return. The lines are those of
the pinned `prover-x86v3clmul.s` (643eaaae3eec). Each part has its condition:

| part | when | why |
| --- | --- | --- |
| `TOPOLOGY`, `topoStatics` | `TOPOLOGY` is not initialized at the entry | `execute_once` 179408 calls the set-up
(182322), on each path but the two early errors |
| `POOL`, `spawnStatics`, `StartStatic`, the caller's scratch | `POOL` is not set up at the entry, and the thread count
is not known to be one | the first dispatch calls the set-up (182395, 199054, 199139, 199176), the new threads start,
and `drain` may write the caller's scratch |
| the pool's memory, `LateMem` | two threads or more, the pool set up | a dispatch counts its epoch and never sets it
back (179448, 196685, 198426, 198661); a worker may start or sleep at any time |
| the scratches | the same | no job of the executor names `SCRATCH`. `drain`'s contract (`RtStep`) lets the lines change
in each dispatch |

Not in it, because the value at the return is that of the entry: the dispatcher's `IN_TASK` (0 at 179403, 1 at 179407, 0
at 179545; `ReadyState.inTask` says 0 at both ends), `ENV_LOCK` with a warm `TOPOLOGY`, and the panic counter.

The blocks that the call may free (`ExecFrees`) are the scratches' lines, for the last reason above only.
`bounded_dlog`'s `TABLE` has its own state (`Contract/Prove/TableShared.lean`).
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement.Commit.X64 (InRegions Scratches PoolReady)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)

@[expose] public section

section
variable [Host]

omit [Host] in
/-- The byte `p` of a static that a call reads, that a pool thread's start writes, or that a set-up writes. -/
def StatByte [Kraken.Labels] (tb p : BitVec 64) : Prop :=
  (∃ l ∈ readyStatics, InRange (addrOf l.1) l.2 p) ∨ StartStatic p ∨ InStatics (topoStatics tb) p ∨
    InStatics (spawnStatics tb) p

omit [Host] in
/-- **The ready state with the memory `H` that it holds**, since the start `ms` with the runtime at `σs`. -/
def ReadySharedAt [Kraken.Labels] (tb cell : BitVec 64) (off : Nat) (σs : RtState) (ms : MachineData) (σ : RtState) (d : DataMem)
    (H : BitVec 64 → Prop) : Prop :=
  (∃ M, ReadyState σ tb cell off M d ∧ ∀ p, H p ↔ M p ∨ StatByte tb p) ∧
    (∀ p, H p → (d.get? p).isSome ∧ ¬ σ.own p ∧ GotApart p 1) ∧ cell = tb + addrOf workerIdDtpoffLabel ∧
    ThreadsStep σs σ ms { ms with dmem := d }

omit [Host] in
/-- **The pool's names `(T, pool, wp, sc)` in `d`**: the pool ready, all that a dispatch writes in `H` and off `Still`. `PoolWarm` is
that there are such names. -/
def PoolNames [Kraken.Labels] (σ : RtState) (tb cell : BitVec 64) (off : Nat) (H : BitVec 64 → Prop) (d : DataMem) (T : Nat)
    (pool wp : BitVec 64) (sc : Scratches) : Prop :=
  sc.tbs 0 = tb ∧ sc.off = off ∧ PoolReady σ T pool wp cell sc d ∧ (2 ≤ T → PoolPlaces σ T pool wp cell sc d) ∧
    ∀ p, PoolMem pool wp T d p ∨ InRegions (sc.regions T) p ∨ (∃ i < T, ThreadWord sc.tbs i p) ∨
      2 ≤ T ∧ LateOwn σ T sc.tbs p → H p ∧ ¬ Still tb d p

omit [Host] in
/-- The caller's own scratch, with its `line`, before the pool is set up. -/
def OwnScratch [Kraken.Labels] (σ : RtState) (tb : BitVec 64) (off : Nat) (H : BitVec 64 → Prop) (d : DataMem)
    (line : BitVec 64 × Nat) : Prop :=
  TlsScratch σ 1 (fun _ ↦ tb) off (fun _ ↦ line) d ∧ ∀ q, InScratch (scratchCell tb off) line q → H q

omit [Host] in
/-- The pool is not set up, and the number of threads is not known to be one: a dispatch may set it up. -/
def PoolToStart [Kraken.Labels] (d : DataMem) : Prop := PoolUninit d ∧ ¬ TopologyAt 1 d

omit [Host] in
/-- **What `execute_with` changes of the shared memory** `H`; each part with its condition (the module's table). -/
def ExecWrites [Kraken.Labels] (tb cell : BitVec 64) (off : Nat) (σ : RtState) (d : DataMem) (H : BitVec 64 → Prop) (p : BitVec 64) :
    Prop :=
  ((¬ ∃ T, TopologyAt T d) ∧ (InRange (addrOf topologyLabel) 24 p ∨ InStatics (topoStatics tb) p)) ∨
  (PoolToStart d ∧ (InRange (addrOf poolLabel) 16 p ∨ InStatics (spawnStatics tb) p ∨ StartStatic p ∨
    ∃ line, OwnScratch σ tb off H d line ∧ InScratch (scratchCell tb off) line p)) ∨
  ∃ T pool wp sc, 2 ≤ T ∧ PoolNames σ tb cell off H d T pool wp sc ∧
    (PoolMem pool wp T d p ∨ LateMem σ T sc.tbs p ∨ InRegions (sc.regions T) p)

omit [Host] in
/-- **The blocks of the shared memory that `execute_with` may free**: the scratches' lines, by `drain`'s contract. -/
def ExecFrees [Kraken.Labels] (tb cell : BitVec 64) (off : Nat) (σ : RtState) (d : DataMem) (H : BitVec 64 → Prop) (b : HeapBlock) :
    Prop :=
  (PoolToStart d ∧ ∃ line, OwnScratch σ tb off H d line ∧ b = lineBlock line) ∨
  ∃ T pool wp sc, 2 ≤ T ∧ PoolNames σ tb cell off H d T pool wp sc ∧ b ∈ sc.blocks T

end

end

public section

section
variable [Host] {σ σ' σs : RtState} {tb cell : BitVec 64} {off : Nat} {M H : BitVec 64 → Prop}
  {d d' : DataMem} {ms : MachineData}

/-! ## The ready state across a call that leaves its memory alone -/

/-- What the step lemmas take: the runtime from `σ` in `d` to `σ'` in `d'`, the held bytes `H` left alone. -/
structure Quiet (σ σ' : RtState) (d d' : DataMem) (H : BitVec 64 → Prop) : Prop where
  threads : SameThreads σ σ'
  live : LiveApart σ' d'
  same : ∀ p, H p → d'.get? p = d.get? p
  own : ∀ p, H p → ¬ σ'.own p
  keep : ∀ b ∈ σ.live, Meets H b → b ∈ σ'.live
  new : ∀ b ∈ σ'.live, b ∈ σ.live ∨ ¬ Meets H b

omit [Host] in
theorem Quiet.word (h : Quiet σ σ' d d' H) {a : BitVec 64} {n v : Nat} (hw : ProverAsm.Runtime.WordAt d a n v)
    (hH : ∀ p, InRange a n p → H p) : ProverAsm.Runtime.WordAt d' a n v :=
  hw.of_agree fun _ hi ↦ h.same _ (hH _ (inRange_add hi))

omit [Host] in
/-- A word at an offset of a held range. -/
theorem Quiet.wordAt (h : Quiet σ σ' d d' H) {a : BitVec 64} {k n N v : Nat}
    (hw : ProverAsm.Runtime.WordAt d (a + BitVec.ofNat 64 k) n v) (hkn : k + n ≤ N) (hH : ∀ p, InRange a N p → H p) :
    ProverAsm.Runtime.WordAt d' (a + BitVec.ofNat 64 k) n v :=
  hw.of_agree fun i hi ↦ by
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact h.same _ (hH _ (inRange_add (by omega)))

theorem stat_ready {tb p : BitVec 64} {l : Label × Nat} (hl : l ∈ readyStatics) (hp : InRange (addrOf l.1) l.2 p) :
    StatByte tb p := .inl ⟨l, hl, hp⟩

/-- Worker `0`'s thread words are the caller's. -/
theorem ownWord_held (hth : ∀ p, OwnThread tb cell off p → H p) (hcw : cell = tb + addrOf workerIdDtpoffLabel)
    {p : BitVec 64}
    (hp : ThreadWord (fun _ ↦ tb) 0 p) : H p := by
  rcases hp with hp | ⟨h0, -⟩
  · exact hth p (.inr (.inl (by rw [hcw]; exact hp)))
  · exact absurd h0 (Nat.lt_irrefl 0)

/-- **The caller's scratch stays.** -/
theorem OwnScratch.step {line : BitVec 64 × Nat} (h : OwnScratch σ tb off H d line) (hq : Quiet σ σ' d d' H)
    (hth0 : ∀ p, ThreadWord (fun _ ↦ tb) 0 p → H p) : OwnScratch σ' tb off H d' line := by
  obtain ⟨ht, hl⟩ := h
  refine ⟨fun i hi ↦ ?_, hl⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ht i hi
  obtain rfl : i = 0 := by omega
  have hcell : ∀ p, InRange (scratchCell tb off) scratchCellBytes p → H p := fun p hp ↦ hl p (.inl hp)
  have hlive : 0 < line.2 → lineBlock line ∈ σ'.live := fun h0 ↦ by
    have hx : InRange (lineBlock line).1 (lineBlock line).2 (lineBlock line).1 := by
      unfold InRange lineBlock lineBytes
      simp only [BitVec.sub_self, BitVec.toNat_ofNat]
      omega
    exact hq.keep _ (h2 h0) ⟨_, hl _ (.inr hx), hx⟩
  refine ⟨h1.of_inScratch (R := fun p ↦ d'.get? p ≠ d.get? p) (fun p hp hm ↦ by rw [hq.same p (hl p hp)]; exact hm)
    (fun _ hp ↦ Classical.not_not.mp hp) fun j hj _ e ↦ e (hq.same _ (hcell _ (inRange_add hj))), hlive, h3,
    fun p hp ↦ ⟨hq.own p (hcell p hp), (h4 p hp).2⟩, by rw [hq.threads.1]; exact h5, fun p hp ↦
      ⟨by rw [hq.same p (hth0 p hp)]; exact (h6 p hp).1, hq.own p (hth0 p hp), (h6 p hp).2.2⟩, fun p hp b hb hin ↦ ?_⟩
  rcases hq.new b hb with hb | hb
  · exact h7 p hp b hb hin
  · exact hb ⟨p, hp.elim (hcell p) (hth0 p), hin⟩

/-- `TABLES`' buffers are the same after such a call. -/
theorem Quiet.gPow (h : Quiet σ σ' d d' H) (hS : ∀ p, StatByte tb p → H p) : gPowBlocks d' = gPowBlocks d :=
  gPowBlocks_same fun _ hi ↦ h.same _ (hS _ (stat_ready (l := (gPowTablesLabel, 56)) (by decide +kernel) (inRange_add hi)))

theorem PoolCold.step (h : PoolCold σ tb cell off M d) (hq : Quiet σ σ' d d' H) (hM : ∀ p, M p → H p)
    (hS : ∀ p, StatByte tb p → H p) (hth : ∀ p, OwnThread tb cell off p → M p)
    (hcw : cell = tb + addrOf workerIdDtpoffLabel) : PoolCold σ' tb cell off M d' where
  once := hq.wordAt (N := 16) h.once (by decide) fun p hp ↦
    hS p (stat_ready (l := (poolLabel, 16)) (by decide +kernel) hp)
  std := by
    obtain ⟨h1, h2, h3, ⟨b, hb, h4⟩, h5⟩ := h.std
    have hhook : ∀ p, InRange (spawnHooksCell tb) 16 p → H p := fun p hp ↦ hM p (hth p (.inr (.inr (.inr hp))))
    have hmin : ∀ p, InRange (addrOf minStackDlsymLabel) 8 p → H p := fun p hp ↦
      hS p (stat_ready (l := (minStackDlsymLabel, 8)) (by decide +kernel) hp)
    have hsp : ∀ p, InRange (addrOf spawnMinLabel) 8 p → H p := fun p hp ↦
      hS p (stat_ready (l := (spawnMinLabel, 8)) (by decide +kernel) hp)
    exact ⟨hq.word h1 fun p hp ↦ hS p (stat_ready (l := (envLockLabel, 12)) (by decide +kernel)
        (Nat.lt_of_lt_of_le hp (by decide))),
      h2.imp (fun h ↦ hq.word h hmin) fun h ↦ h.imp (fun h ↦ hq.word h hmin) fun h ↦ hq.word h hmin,
      hq.word h3 fun p hp ↦ hhook p (Nat.lt_of_lt_of_le hp (by decide)),
      ⟨b, hb, hq.wordAt (N := 16) h4 (by decide) hhook⟩,
      h5.imp (fun h ↦ hq.word h hsp) fun h ↦ hq.word h hsp⟩
  worker := hq.word h.worker fun p hp ↦ hM p (hth p (.inr (.inl hp)))
  threads i hi := by rw [hq.threads.1]; exact h.threads i hi
  scratch := by
    obtain ⟨line, ht, hl⟩ := h.scratch
    have hth0 : ∀ p, ThreadWord (fun _ ↦ tb) 0 p → H p := fun p ↦ ownWord_held (fun p hp ↦ hM p (hth p hp)) hcw
    exact ⟨line, (OwnScratch.step ⟨ht, fun q hq' ↦ hq'.elim (fun hx ↦ hM q (hth q (.inl hx))) fun hx ↦ hM q (hl q hx).1⟩
      hq hth0).1, fun p hp ↦ by rw [hq.gPow hS]; exact hl p hp⟩

/-- **The pool between two dispatches stays**, with its names. -/
theorem PoolNames.step {T : Nat} {pool wp : BitVec 64} {sc : Scratches} (h : PoolNames σ tb cell off M d T pool wp sc)
    (hq : Quiet σ σ' d d' H) (hM : ∀ p, M p → H p) (hS : ∀ p, StatByte tb p → H p)
    (hth : ∀ p, OwnThread tb cell off p → H p) : PoolNames σ' tb cell off M d' T pool wp sc := by
  obtain ⟨htb, hoff, hp, hpl, hin'⟩ := h
  have hin := fun p hp ↦ (hin' p hp).1
  have hs : ∀ {l : Label × Nat}, l ∈ readyStatics → ∀ q, InRange (addrOf l.1) l.2 q → d'.get? q = d.get? q :=
    fun hl q hx ↦ hq.same q (hS q (stat_ready hl hx))
  have hMs : ∀ q, M q → d'.get? q = d.get? q := fun q hx ↦ hq.same q (hM q hx)
  have hreg : ∀ i < T, ∀ q, InScratch (scratchCell (sc.tbs i) sc.off) (sc.lines i) q → M q := fun i hi q hx ↦
    hin q (.inr (.inl (hx.elim (fun hx ↦ ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hx⟩)
      fun hx ↦ ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hx⟩)))
  have hbyte : ∀ i < T, ∀ q, TlsByte sc i q → M q := fun i hi q hx ↦
    hx.elim (fun hx ↦ hreg i hi q (.inl hx)) fun hx ↦ hin q (.inr (.inr (.inl ⟨i, hi, hx⟩)))
  have hin2 := hin'
  unfold Still at hin2
  rw [← hq.gPow hS] at hin2
  have harr : 2 ≤ T → ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q := fun h2 q hx ↦
    hMs q (hin q (.inl ⟨h2, .inr (.inl hx)⟩))
  refine ⟨htb, hoff, PoolReady.of_agree_lines hp hq.threads hq.live (fun i hi q hx ↦ ?_)
    (fun q hx _ ↦ ?_) (fun i hi h0 hb ↦ ?_) (fun b hb hx ↦ ?_) (fun q hx ho ↦ ?_) (fun b hb ↦ ?_)
    (fun q ⟨i, _, hi, hx⟩ ↦ hMs q (hbyte i hi q (.inr (.inl hx)))),
    fun h2 ↦ (hpl h2).of_mem hq.threads fun p ↦ (ProverX64V3Clmul.Runtime.poolMem_congr_of harr p).mp, fun p hx ↦ hin2 p ?_⟩
  · rw [hMs q (hbyte i hi q (.inr hx))]
    exact ((hp.1.2.2.2.1 i hi).2.2.2.2.2.1 q hx).1
  · rcases hx with (h | h | h | h | h) | ⟨i, hi, h⟩
    · exact hMs q (hin q (.inl h))
    · exact hs (l := (topologyLabel, 24)) (by decide +kernel) q (Nat.lt_of_lt_of_le h (by decide))
    · exact hs (l := (poolLabel, 16)) (by decide +kernel) q (Nat.lt_of_lt_of_le h (by decide))
    · exact hq.same q (hth q (.inr (.inl h)))
    · exact hs (l := (globalPanicCountLabel, 8)) (by decide +kernel) q h
    · exact hMs q (hbyte i hi q (.inl h))
  · have hx : InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 (lineBlock (sc.lines i)).1 := by
      unfold InRange lineBlock lineBytes
      simp only [BitVec.sub_self, BitVec.toNat_ofNat]
      omega
    exact hq.keep _ hb ⟨_, hM _ (hreg i hi _ (.inr hx)), hx⟩
  · rcases hx with ⟨q, hqb, hqp⟩ | ⟨i, h0, hi, rfl⟩
    · exact hq.keep b hb ⟨q, hM q (hin q (.inl hqp)), hqb⟩
    · have hx : InRange (σ.thr i) threadBytes (σ.thr i) := inRange_self (by decide)
      exact hq.keep _ hb ⟨_, hM _ (hin _ (.inr (.inr (.inr ⟨by omega, .inl ⟨i, h0, hi, .inl hx⟩⟩)))), hx⟩
  · refine absurd ho (hq.own q (hM q ?_))
    rcases hx with hx | ⟨i, hi, hx⟩
    · exact hin q (.inl hx)
    · exact hbyte i hi q hx
  · exact (hq.new b hb).imp_right fun hn i hi q hx hqb ↦ hn ⟨q, hM q (hbyte i hi q hx), hqb⟩
  · rcases hx with hx | hx | hx | ⟨h2, hx⟩
    · exact .inl ((ProverX64V3Clmul.Runtime.poolMem_congr_of harr p).mp hx)
    · exact .inr (.inl hx)
    · exact .inr (.inr (.inl hx))
    · refine .inr (.inr (.inr ⟨h2, ?_⟩))
      unfold LateOwn at hx ⊢
      rwa [hq.threads.2] at hx

theorem PoolWarm.step (h : PoolWarm σ tb cell off M d) (hq : Quiet σ σ' d d' H) (hM : ∀ p, M p → H p)
    (hS : ∀ p, StatByte tb p → H p) (hth : ∀ p, OwnThread tb cell off p → M p) : PoolWarm σ' tb cell off M d' := by
  obtain ⟨T, pool, wp, sc, h⟩ := h
  exact ⟨T, pool, wp, sc, PoolNames.step h hq hM hS fun p hp ↦ hM p (hth p hp)⟩

/-- **`TABLES` stays.** -/
theorem gPowTables_step (h : GPowTablesAt σ d) (hq : Quiet σ σ' d d' H)
    (hT : ∀ p, InRange (addrOf gPowTablesLabel) 56 p → H p) (hB : ∀ p, InRegions (gPowBlocks d) p → H p) :
    GPowTablesAt σ' d' := by
  obtain ⟨-, hmap, hnw, hal, hst⟩ := h
  have ha : ∀ i < 56, d'.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
      d.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := fun i hi ↦ hq.same _ (hT _ (inRange_add hi))
  have hw : ∀ k, ∀ i < 8, k + 8 ≤ 56 → d'.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 k + BitVec.ofNat 64 i) =
      d.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 k + BitVec.ofNat 64 i) := fun k i hi hk ↦ by
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact ha _ (by omega)
  refine ⟨fun i hi ↦ hq.own _ (hT _ (inRange_add hi)), fun i hi ↦ by rw [ha i hi]; exact hmap i hi, hnw, hal, ?_⟩
  rcases hst with h3 | ⟨h0, hv⟩
  · exact .inl (hq.wordAt h3 (by decide) hT)
  refine .inr ⟨hq.wordAt h0 (by decide) hT, fun k hk2 ↦ ?_⟩
  obtain ⟨buf, cap, hc, hp, hl, hle, hlive, hks⟩ := hv k hk2
  have hbuf : ((buf, 8 * cap) : BitVec 64 × Nat) ∈ gPowBlocks d := by
    have e1 := (ProverAsm.Bus.X64.wordAt_of_usizeAt hp).2
    have e2 := (ProverAsm.Bus.X64.wordAt_of_usizeAt hc).2
    rw [gPowBlocks_built h0.2]
    refine List.mem_map.mpr ⟨k, List.mem_range.mpr hk2, Prod.ext ?_ ?_⟩
    · exact (congrArg (BitVec.ofNat 64) e1).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
    · exact congrArg (8 * ·) e2
  have hin : InRange buf (8 * cap) buf := inRange_self (by omega)
  refine ⟨buf, cap, ProverAsm.Bus.X64.UsizeAt.of_eq hc fun i hi ↦ hw (24 * k) i hi (by omega),
    ProverAsm.Bus.X64.UsizeAt.of_eq hp fun i hi ↦ hw (24 * k + 8) i hi (by omega),
    ProverAsm.Bus.X64.UsizeAt.of_eq hl fun i hi ↦ hw (24 * k + 16) i hi (by omega),
    hle, hq.keep _ hlive ⟨buf, hB _ ⟨_, hbuf, hin⟩, hin⟩, hks.1,
    fun i hi ↦ (hq.same _ (hB _ ⟨_, hbuf, inRange_add ?_⟩)).trans (hks.2 i hi)⟩
  rw [ProverAsm.Contract.Commit.length_flatMap_toBytes, List.length_map, List.length_range] at hi
  show i < 8 * cap
  omega

/-- **The ready state stays across a call that leaves its memory alone.** -/
theorem ReadyState.step (h : ReadyState σ tb cell off M d) (hq : Quiet σ σ' d d' H)
    (hH : ∀ p, H p ↔ M p ∨ StatByte tb p) (hcw : cell = tb + addrOf workerIdDtpoffLabel) :
    ReadyState σ' tb cell off M d' := by
  have hM : ∀ p, M p → H p := fun p hp ↦ (hH p).mpr (.inl hp)
  have hS : ∀ p, StatByte tb p → H p := fun p hp ↦ (hH p).mpr (.inr hp)
  have hs : ∀ {l : Label × Nat}, l ∈ readyStatics → ∀ p, InRange (addrOf l.1) l.2 p → H p :=
    fun hl p hp ↦ hS p (stat_ready hl hp)
  have htop := hs (l := (topologyLabel, 24)) (by decide +kernel)
  have hgp := hs (l := (gPowTablesLabel, 56)) (by decide +kernel)
  have hdev : ∀ p, InRange (addrOf hrkDevice) 4 p → H p := fun p hp ↦
    hs (l := (hrkDevice, 8)) (by decide +kernel) p (Nat.lt_of_lt_of_le hp (by decide))
  exact {
    topology := by
      rcases h.topology with h | ⟨T, hT, h⟩
      · exact .inl (hq.wordAt (N := 24) h (by decide) htop)
      · exact .inr ⟨T, hT, ProverX64V3Clmul.Runtime.TopologyAt.of_agree h fun i hi ↦
          hq.same _ (htop _ (inRange_add (Nat.lt_of_lt_of_le hi (by decide))))⟩
    pool := h.pool.imp (fun hp ↦ hp.step hq hM hS h.thread hcw) fun hp ↦ hp.step hq hM hS h.thread
    starts := by
      have hst : ∀ p, StartStatic p → H p := fun p hp ↦ hS p (.inr (.inl hp))
      refine ⟨fun l hl i hi ↦ ?_, h.starts.noWrap, fun p hp ↦ ⟨hq.own p (hst p hp), fun b hb hin ↦ ?_⟩⟩
      · rw [hq.same _ (hst _ ⟨l, hl, inRange_add hi⟩)]
        exact h.starts.mapped l hl i hi
      · exact (hq.new b hb).elim (fun hb ↦ (h.starts.off p hp).2 b hb hin) fun hn ↦ hn ⟨p, hst p hp, hin⟩
    tables := gPowTables_step h.tables hq hgp fun p hp ↦ hM p (h.tablesMem p hp)
    tablesMem := fun p hp ↦ h.tablesMem p (by
      rwa [gPowBlocks_same fun i hi ↦ hq.same _ (hgp _ (inRange_add hi))] at hp)
    panic := hq.word h.panic (hs (l := (globalPanicCountLabel, 8)) (by decide +kernel))
    env := hq.word h.env fun p hp ↦ hs (l := (envLockLabel, 12)) (by decide +kernel) p
      (Nat.lt_of_lt_of_le hp (by decide))
    random := by
      obtain ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩, h3⟩ := h.random
      exact ⟨⟨a, ha, hq.word h1 (hs (l := (hrkAvail, 1)) (by decide +kernel))⟩,
        ⟨b, hb, hq.word h2 (hs (l := (hrkInsecure, 1)) (by decide +kernel))⟩,
        h3.imp (fun h ↦ hq.word h hdev) fun h ↦ hq.word h hdev⟩
    inTask := hq.word h.inTask fun p hp ↦ hM p (h.thread p (.inr (.inr (.inl hp))))
    thread := h.thread }

end

/-! ## The words of the contracts, for the pinned prover -/

section
variable [Host] {σ σs : RtState} {tb cell : BitVec 64} {off : Nat} {H : BitVec 64 → Prop}
  {d : DataMem} {ms : MachineData}

/-- **The ready state as a state of the shared memory.** -/
@[expose] def readyShared (tb cell : BitVec 64) (off : Nat) (σs : RtState) (ms : MachineData) : Shared where
  At := ReadySharedAt tb cell off σs ms
  off h p hp := h.2.1 p hp
  step := by
    rintro σ σ' d d' H ⟨⟨M, hr, hH⟩, hoff, hcw, ht⟩ hthr hla hsame hown hkeep hnew
    have hq : Quiet σ σ' d d' H := ⟨hthr, hla, hsame, hown, hkeep, hnew⟩
    refine ⟨⟨M, hr.step hq hH hcw, hH⟩, fun p hp ↦ ⟨by rw [hsame p hp]; exact (hoff p hp).1, hown p hp,
      (hoff p hp).2.2⟩, hcw, ht.trans ⟨congrFun hthr.1 0, fun hu ↦ ⟨hthr, fun hu' ↦ hu ?_⟩⟩⟩
    refine WordAt.of_agree hu' fun i hi ↦ ?_
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact (hsame _ ((hH _).mpr (.inr (stat_ready (l := (poolLabel, 16)) (by decide +kernel)
      (inRange_add (by show 8 + i < 16; omega)))))).symm

/-- **A pool that was set up at the start is set up now**, between two dispatches. A cold pool may be set up or not: it
is set up only by a dispatch. -/
theorem readyShared_warm (h : ReadySharedAt tb cell off σs ms σ d H) (hu : ¬ PoolUninit ms.dmem) :
    ∃ M, PoolWarm σ tb cell off M d ∧ SameThreads σs σ := by
  obtain ⟨⟨M, hr, -⟩, -, -, -, ht⟩ := h
  obtain ⟨h1, h2⟩ := ht hu
  exact ⟨M, hr.pool.resolve_left fun hc ↦ h2 hc.once, h1⟩

/-- **`IN_TASK` is clear in the ready state**, so at each return. -/
theorem readyShared_inTask (h : ReadySharedAt tb cell off σs ms σ d H) :
    ProverAsm.Runtime.WordAt d (tb + addrOf inTaskDtpoffLabel) 1 0 := by
  obtain ⟨⟨M, hr, -⟩, -⟩ := h
  exact hr.inTask

/-- What the executor changes of the ready state's memory is held. -/
theorem ExecWrites.held (hS : ∀ p, StatByte tb p → H p) {p : BitVec 64} (hw : ExecWrites tb cell off σ d H p) :
    HeldMem σ H p := by
  rcases hw with ⟨-, hp | hp⟩ | ⟨-, hp | hp | hp | ⟨line, hl, hp⟩⟩ | ⟨T, pool, wp, sc, h2, hn, hp⟩
  · exact .inl (hS p (stat_ready (l := (topologyLabel, 24)) (by decide +kernel) hp))
  · exact .inl (hS p (.inr (.inr (.inl hp))))
  · exact .inl (hS p (stat_ready (l := (poolLabel, 16)) (by decide +kernel) hp))
  · exact .inl (hS p (.inr (.inr (.inr hp))))
  · exact .inl (hS p (.inr (.inl hp)))
  · exact .inl (hl.2 p hp)
  · rcases hp with hp | hp | hp
    · exact .inl (hn.2.2.2.2 p (.inl hp)).1
    · exact (lateMem_iff.mp hp).elim (fun hp ↦ .inl (hn.2.2.2.2 p (.inr (.inr (.inr ⟨h2, hp⟩)))).1)
        fun hp ↦ .inl (hS p (.inr (.inl hp)))
    · exact .inl (hn.2.2.2.2 p (.inr (.inl hp))).1

omit [Host] in
/-- A line that is not empty holds its first byte. -/
theorem line_first {line : BitVec 64 × Nat} (hpos : 0 < (lineBlock line).2) :
    0 < line.2 ∧ InRange (lineBlock line).1 (lineBlock line).2 (lineBlock line).1 :=
  ⟨Nat.pos_of_ne_zero fun h0 ↦ by unfold lineBlock at hpos; simp only [h0, Nat.mul_zero, Nat.lt_irrefl] at hpos,
    inRange_self hpos⟩

/-- What the executor may free of it is held and live. -/
theorem ExecFrees.held {b : HeapBlock} (h : ExecFrees tb cell off σ d H b) (hpos : 0 < b.2) :
    b ∈ σ.live ∧ Meets H b := by
  rcases h with ⟨-, line, hl, rfl⟩ | ⟨T, pool, wp, sc, -, hn, hb⟩
  · obtain ⟨h0, hx⟩ := line_first hpos
    exact ⟨(hl.1 0 (by decide)).2.1 h0, _, hl.2 _ (.inr hx), hx⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    have hi := List.mem_range.mp hi
    obtain ⟨h0, hx⟩ := line_first hpos
    exact ⟨(hn.2.2.1.1.2.2.2.1 i hi).2.1 h0, _, (hn.2.2.2.2 _ (.inr (.inl ⟨_, List.mem_flatMap.mpr
      ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hx⟩))).1, hx⟩

/-- **The two sets read only the held memory**: with the same held bytes, a set of the later memory is one of the
earlier memory. -/
theorem execSets_congr {M : BitVec 64 → Prop} {d' : DataMem} (hr : ReadyState σ tb cell off M d)
    (hcw : cell = tb + addrOf workerIdDtpoffLabel)
    (hH : ∀ p, M p ∨ StatByte tb p → H p) (ho : ∀ p, H p → ¬ σ.own p) (hl : LiveApart σ d)
    (hs : ∀ p, H p → d'.get? p = d.get? p) :
    (∀ p, ExecWrites tb cell off σ d' H p → ExecWrites tb cell off σ d H p) ∧
      ∀ b, ExecFrees tb cell off σ d' H b → ExecFrees tb cell off σ d H b := by
  have hq : Quiet σ σ d' d H := ⟨⟨rfl, rfl⟩, hl, fun p hp ↦ (hs p hp).symm, ho, fun _ hb _ ↦ hb, fun _ hb ↦ .inl hb⟩
  have hS : ∀ p, StatByte tb p → H p := fun p hp ↦ hH p (.inr hp)
  have hth : ∀ p, OwnThread tb cell off p → H p := fun p hp ↦ hH p (.inl (hr.thread p hp))
  have htop : ∀ T, TopologyAt T d → TopologyAt T d' := fun T h ↦
    ProverX64V3Clmul.Runtime.TopologyAt.of_agree h fun i hi ↦ hs _ (hS _ (stat_ready (l := (topologyLabel, 24))
      (by decide +kernel) (inRange_add (Nat.lt_of_lt_of_le hi (by decide)))))
  have hun : PoolToStart d' → PoolToStart d := fun ⟨h1, h2⟩ ↦
    ⟨hq.wordAt (N := 16) h1 (by decide) fun p hp ↦ hS p (stat_ready (l := (poolLabel, 16)) (by decide +kernel) hp),
      fun h ↦ h2 (htop 1 h)⟩
  have hown : ∀ line, OwnScratch σ tb off H d' line → OwnScratch σ tb off H d line := fun line h ↦
    h.step hq fun p hp ↦ ownWord_held hth hcw hp
  have hnam : ∀ T pool wp sc, PoolNames σ tb cell off H d' T pool wp sc → PoolNames σ tb cell off H d T pool wp sc :=
    fun T pool wp sc h ↦ h.step hq (fun _ hp ↦ hp) hS hth
  refine ⟨fun p hw ↦ ?_, fun b hf ↦ ?_⟩
  · rcases hw with ⟨hn, hp⟩ | ⟨hu, hp | hp | hp | ⟨line, hl, hp⟩⟩ | ⟨T, pool, wp, sc, h2, hn, hp⟩
    · exact .inl ⟨fun ⟨T, h⟩ ↦ hn ⟨T, htop T h⟩, hp⟩
    · exact .inr (.inl ⟨hun hu, .inl hp⟩)
    · exact .inr (.inl ⟨hun hu, .inr (.inl hp)⟩)
    · exact .inr (.inl ⟨hun hu, .inr (.inr (.inl hp))⟩)
    · exact .inr (.inl ⟨hun hu, .inr (.inr (.inr ⟨line, hown line hl, hp⟩))⟩)
    · refine .inr (.inr ⟨T, pool, wp, sc, h2, hnam _ _ _ _ hn, hp.imp_left fun hp ↦ ?_⟩)
      exact (ProverX64V3Clmul.Runtime.poolMem_congr_of (fun h2 q hx ↦ hs q (hn.2.2.2.2 q (.inl ⟨h2, .inr (.inl hx)⟩)).1)
          p).mp hp
  · rcases hf with ⟨hu, line, hl, hb⟩ | ⟨T, pool, wp, sc, h2, hn, hb⟩
    · exact .inl ⟨hun hu, line, hown line hl, hb⟩
    · exact .inr ⟨T, pool, wp, sc, h2, hnam _ _ _ _ hn, hb⟩

end

end

#guard_axioms ReadyState.step
#guard_axioms readyShared
#guard_axioms ExecWrites.held
#guard_axioms ExecFrees.held
#guard_axioms execSets_congr
#guard_axioms readyShared_warm

end ProverAsm.Contract.Prove.EntryImage
