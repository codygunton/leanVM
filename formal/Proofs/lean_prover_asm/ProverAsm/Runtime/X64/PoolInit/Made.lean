module

public import ProverAsm.Runtime.X64.PoolInit.Threads

/-!
# The pool that `POOL`'s closure makes

`PoolMade`: the `Pool` at `p` and the array of `T` workers at `wp`, in memory `d`, with threads `1` to `i - 1` started,
all in memory the run got (`NewAt`: the runtime's or not data memory at the entry). It holds after the closure wrote the
`Pool` (`i = 1`) and after each turn of the loop that starts a thread, so `i = T` at the end.

- `PoolMade.step`, `.move`: it survives whatever keeps the bytes the run got and the live blocks;
- `PoolMade.base`: the entry may be an earlier one;
- `PoolMade.mem`, `.live`, `.inLive`: what `PoolInitSpec` says of the pool's memory and its live blocks (`PoolLive`);
- `PoolMade.ids`: each started worker holds its number (`WorkerIdsSet`).
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome isNone_of_kept)

@[expose] public section

/-- **A byte the run got** by `σ'`, `d`, from the entry `σ`, `m`: the runtime's or not data memory at the entry, data
memory now and not the runtime's. -/
def NewAt (σ : RtState) (m : MachineData) (σ' : RtState) (d : DataMem) (q : BitVec 64) : Prop :=
  (σ.own q ∨ (m.dmem.get? q).isNone) ∧ ¬ σ'.own q ∧ (d.get? q).isSome

/-- **The pool with threads `1` to `i - 1` started**, `tbs j` thread `j`'s block of thread-local storage and `off` its
`SCRATCH`'s offset. The `Pool` is at a multiple of `128`, and its word `entry`, at `256`, is `2 ^ 63`: closed. A worker's `Once` word is `3` (its thread has not stored its handle) or, for a started one, `0`, and then its `WORKER_ID` holds its number. -/
structure PoolMade [Kraken.Labels] (σ : RtState) (m : MachineData) (σ' : RtState) (d : DataMem) (p wp : BitVec 64) (T i : Nat)
    (tbs : Nat → BitVec 64) (off : Nat) : Prop where
  le : i ≤ T
  pNew : ∀ q, InRange p poolBytes q → NewAt σ m σ' d q
  wNew : ∀ q, InRange wp (workerBytes * T) q → NewAt σ m σ' d q
  pNw : NoWrap p poolBytes
  wNw : NoWrap wp (workerBytes * T)
  dispatch : WordAt d (p + BitVec.ofNat 64 poolDispatchLock) 5 0
  panicL : WordAt d (p + BitVec.ofNat 64 poolPanicLock) 5 0
  payload : WordAt d (p + BitVec.ofNat 64 poolPanicPayload) 8 0
  workers : WordAt d (p + BitVec.ofNat 64 poolWorkers) 8 wp.toNat
  len : WordAt d (p + BitVec.ofNat 64 poolWorkersLen) 8 T
  aligned : p.toNat % 128 = 0
  entry : WordAt d (p + BitVec.ofNat 64 256) 8 (2 ^ 63)
  row : ∀ j < T, WordAt d (onceAddr wp j) 4 3 ∨ (0 < j ∧ j < i ∧ WordAt d (onceAddr wp j) 4 0 ∧
    (threadOf d wp j, threadBytes) ∈ σ'.live ∧ (threadOf d wp j, threadBytes) ≠ (wp, workerBytes * T) ∧
    (∀ q, InRange (threadOf d wp j + BitVec.ofNat 64 threadParker) 4 q → NewAt σ m σ' d q) ∧
    WordAt d (tbs j + addrOf workerIdDtpoffLabel) 8 j)
  parked : ∀ j < T, i ≤ j → WordAt d (wp + BitVec.ofNat 64 (workerBytes * j + workerParked)) 1 0
  thrs : ∀ j, 0 < j → j < i → (σ'.thr j, threadBytes) ∈ σ'.live ∧ (σ'.thr j, threadBytes) ≠ (wp, workerBytes * T) ∧
    (WordAt d (onceAddr wp j) 4 0 → threadOf d wp j = σ'.thr j) ∧ (σ'.thr j).toNat % 8 = 0 ∧
    ∀ q, InRange (σ'.thr j) threadBytes q → σ.own q ∨ (m.dmem.get? q).isNone
  pLive : (p, poolBytes) ∈ σ'.live
  wLive : (wp, workerBytes * T) ∈ σ'.live
  keeps : KeepsLive σ σ'
  cells : ∀ j, 0 < j → j < i → ScratchAt d (scratchCell (tbs j) off) scratchEmpty ∧
    ∀ q, InRange (scratchCell (tbs j) off) scratchCellBytes q → NewAt σ m σ' d q ∧ ¬ PoolMem p wp T d q ∧
      ∀ j', 0 < j' → j' < i → j' ≠ j → ¬ InRange (scratchCell (tbs j') off) scratchCellBytes q

/-- The stack that std asks for when the variable `RUST_MIN_STACK` is not set: 2 MiB. -/
def spawnDefaultStack : Nat := 2097152

/-- `MIN` holds no size yet, or the default one. -/
def MinDefault [Kraken.Labels] (d : DataMem) : Prop :=
  WordAt d (addrOf spawnMinLabel) 8 0 ∨ WordAt d (addrOf spawnMinLabel) 8 (spawnDefaultStack + 1)

/-- **The closure's return with `T` threads**, from `m` to `m'`: memory changed only in the runtime's, the stack, `c`'s
word, `POOL`'s first word and, with threads started, std's private statics; `POOL` holds `p`, and the pool is made with
every thread started; with threads started, std's private statics hold values that
the setups count on (`StdUsable`): `ENV_LOCK` is free again. -/
def ClosurePostT [Kraken.Labels] (rt : Runtime) (Sc : Nat) (σ : RtState) (c P tb : BitVec 64) (off T : Nat)
    (m m' : MachineData) : Prop :=
  m'.df = false ∧ HoleKept m m' ∧ ∃ σ' p wp,
    RtPost rt (Sc + 736) (likeAt σ σ') σ' (fun q ↦ (InRange c 8 q ∨ InRange P 8 q) ∨ (2 ≤ T ∧ InStatics (spawnStatics tb) q)) m m' ∧
    NoGift σ σ' m ∧ WordAt m'.dmem P 8 p.toNat ∧ PoolMade σ m σ' m'.dmem p wp T T σ'.tls off ∧ ThreadsAt σ m σ' m'.dmem off T ∧
    (2 ≤ T → StdUsable tb m'.dmem)

end

public section

variable {σ σa σb : RtState} {m m0 : MachineData} {d d' : DataMem} {p wp : BitVec 64} {T i off : Nat}
  {tbs : Nat → BitVec 64}

/-- `DLSYM`'s word is one of the three a spawn may find. -/
theorem dlsym_word [Kraken.Labels] {tb : BitVec 64} (h : StdUsable tb d) :
    ∃ f : BitVec 64, (f = 0 ∨ f = 1 ∨ f = addrOf minStackFnLabel) ∧ WordAt d (addrOf minStackDlsymLabel) 8 f.toNat := by
  rcases h.2.1 with h | h | h
  · exact ⟨1, .inr (.inl rfl), h⟩
  · exact ⟨0, .inl rfl, h⟩
  · exact ⟨_, .inr (.inr rfl), h⟩

/-- What the setups count on in std's statics, while a spawn's own keep their bytes. -/
theorem usable_agree [Kraken.Labels] {tb : BitVec 64} (h : StdUsable tb d)
    (he : ∀ q, InStatics (spawnStatics tb) q → d'.get? q = d.get? q) : StdUsable tb d' := by
  have hb : ∀ {a : BitVec 64} {o w n v : Nat}, (a, w) ∈ spawnStatics tb → o + n ≤ w → w ≤ 16 →
      WordAt d (a + BitVec.ofNat 64 o) n v → WordAt d' (a + BitVec.ofNat 64 o) n v := fun hr ho hw h ↦
    h.of_agree fun t ht ↦ he _ ⟨_, hr, by rw [addr_add]; exact inRange_ofNat (by simp only; omega) (by omega)⟩
  have h0 : ∀ {a : BitVec 64} {w n v : Nat}, (a, w) ∈ spawnStatics tb → n ≤ w → w ≤ 16 → WordAt d a n v →
      WordAt d' a n v := fun {a w n v} hr hn hw h ↦ by
    have := hb (o := 0) hr (by omega) hw (wz h)
    rwa [BitVec.add_zero] at this
  obtain ⟨h1, h2, h3, ⟨b, hb1, h4⟩, h5⟩ := h
  have hD : (addrOf minStackDlsymLabel, 8) ∈ spawnStatics tb := by simp [spawnStatics]
  have hM : (addrOf spawnMinLabel, 8) ∈ spawnStatics tb := by simp [spawnStatics]
  have hH : (spawnHooksCell tb, 16) ∈ spawnStatics tb := by simp [spawnStatics]
  have hE : (addrOf envLockLabel, 12) ∈ spawnStatics tb := by simp [spawnStatics]
  exact ⟨h0 hE (by decide) (by decide) h1,
    h2.imp (h0 hD (by decide) (by decide)) fun h ↦ h.imp (h0 hD (by decide) (by decide)) (h0 hD (by decide) (by decide)),
    h0 hH (by decide) (by decide) h3, ⟨b, hb1, hb (o := 8) hH (by decide) (by decide) h4⟩,
    h5.imp (h0 hM (by decide) (by decide)) (h0 hM (by decide) (by decide))⟩

/-- `n` bytes at `o` of a range are in it. -/
theorem in_sub {a q : BitVec 64} {o n N : Nat} (hN : NoWrap a N) (h : o + n ≤ N)
    (hq : InRange (a + BitVec.ofNat 64 o) n q) : InRange a N q := by
  obtain ⟨t, ht, rfl⟩ := exists_of_inRange hq
  rw [addr_add]
  unfold NoWrap at hN
  exact inRange_ofNat (by omega) (by omega)

/-- A fresh scratch, where its cell's bytes agree. -/
theorem scratchEmpty_congr {cell : BitVec 64} (h : ScratchAt d cell scratchEmpty)
    (he : ∀ q, InRange cell scratchCellBytes q → d'.get? q = d.get? q) : ScratchAt d' cell scratchEmpty := by
  obtain ⟨h0, h8, h16, ⟨len, h24, hlen⟩, ⟨s, h32, hs⟩, hal, hnw, -, hmc, hcnw⟩ := h
  have hw : ∀ {o n v : Nat}, o + n ≤ 40 → WordAt d (cell + BitVec.ofNat 64 o) n v →
      WordAt d' (cell + BitVec.ofNat 64 o) n v := fun ho hv ↦ hv.of_agree fun t ht ↦ he _ (by
    rw [addr_add]
    exact inRange_ofNat (show _ < 40 by omega) (by omega))
  refine ⟨?_, hw (o := 8) (by decide) h8, hw (o := 16) (by decide) h16, ⟨len, hw (o := 24) (by decide) h24, hlen⟩,
    ⟨s, hw (o := 32) (by decide) h32, hs⟩, hal, hnw, fun i hi ↦ absurd hi (Nat.not_lt_zero i), fun i hi ↦ ?_, hcnw⟩
  · exact h0.of_agree fun t ht ↦ he _ (inRange_ofNat (show t < 40 by omega) (by omega))
  · have hi' : i < 40 := hi
    rw [he _ (inRange_ofNat hi (by omega))]
    exact hmc i hi

/-- The bytes of `PoolMem`, for every thread count: the setup makes them with one thread too, where `PoolMem` is empty. -/
@[expose] def PoolBytes (p wp : BitVec 64) (T : Nat) (d : DataMem) (q : BitVec 64) : Prop :=
  InRange p poolBytes q ∨ InRange wp (workerBytes * T) q ∨
    ∃ i < T, WordAt d (onceAddr wp i) 4 0 ∧ InRange (parkerOf d wp i) 4 q

/-- **The pool's bytes are memory the run got.** -/
theorem PoolMade.bytes [Kraken.Labels] (h : PoolMade σ m σa d p wp T i tbs off) {q : BitVec 64} (hq : PoolBytes p wp T d q) :
    NewAt σ m σa d q := by
  rcases hq with hq | hq | ⟨j, hj, hz, hq⟩
  · exact h.pNew q hq
  · exact h.wNew q hq
  · rcases h.row j hj with h3 | ⟨-, -, -, -, -, hn, -⟩
    · exact absurd (h3.2.symm.trans hz.2) (by decide)
    · exact hn q hq

/-- **The pool's memory is memory the run got.** -/
theorem PoolMade.mem [Kraken.Labels] (h : PoolMade σ m σa d p wp T i tbs off) {q : BitVec 64} (hq : PoolMem p wp T d q) :
    NewAt σ m σa d q := h.bytes hq.2

/-- **Each started worker holds its number** in its `WORKER_ID`. -/
theorem PoolMade.ids [Kraken.Labels] (h : PoolMade σ m σa d p wp T i tbs off) : WorkerIdsSet T wp tbs d :=
  fun j _ hj hz ↦ (h.row j hj).elim (fun h3 ↦ absurd (h3.2.symm.trans hz.2) (by decide)) fun h' ↦ h'.2.2.2.2.2.2

/-- The pool's live blocks, as a dispatch asks them. -/
theorem PoolMade.live [Kraken.Labels] (h : PoolMade σ m σa d p wp T T tbs off) : PoolLive σa p wp T d :=
  ⟨h.pLive, h.wLive, fun j hj hz ↦ by
    rcases h.row j hj with h3 | ⟨-, -, -, hl, hne, -, -⟩
    · exact absurd (h3.2.symm.trans hz.2) (by decide)
    · exact ⟨hl, hne⟩, fun j h0 hj ↦ ⟨(h.thrs j h0 hj).1, (h.thrs j h0 hj).2.1, (h.thrs j h0 hj).2.2.1, (h.thrs j h0 hj).2.2.2.1⟩⟩

/-- **The pool's memory is in live blocks.** -/
theorem PoolMade.inLive [Kraken.Labels] (h : PoolMade σ m σa d p wp T i tbs off) (hl : LiveMapped σa d) {q : BitVec 64}
    (hq : PoolMem p wp T d q) : InLive σa q := by
  rcases hq.2 with hq | hq | ⟨j, hj, hz, hq⟩
  · exact ⟨_, h.pLive, hq⟩
  · exact ⟨_, h.wLive, hq⟩
  · rcases h.row j hj with h3 | ⟨-, -, -, hb, -, -, -⟩
    · exact absurd (h3.2.symm.trans hz.2) (by decide)
    · exact ⟨_, hb, in_sub (o := threadParker) (n := 4) (hl _ hb).2.1 (show threadParker + 4 ≤ threadBytes by decide) hq⟩

/-- A worker's words are bytes of the array. -/
theorem worker_in (hN : NoWrap wp (workerBytes * T)) {j o n : Nat} (hj : j < T) (ho : o + n ≤ workerBytes)
    {q : BitVec 64} (hq : InRange (wp + BitVec.ofNat 64 (workerBytes * j + o)) n q) :
    InRange wp (workerBytes * T) q := by
  refine in_sub hN ?_ hq
  unfold workerBytes at ho ⊢
  omega

/-- A worker's handle, where the array's bytes agree. -/
theorem handle_congr (hN : NoWrap wp (workerBytes * T))
    (he : ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q) {j : Nat} (hj : j < T) :
    wordOf d' (wp + BitVec.ofNat 64 (workerBytes * j)) 8 = wordOf d (wp + BitVec.ofNat 64 (workerBytes * j)) 8 :=
  wordOf_congr fun _ ht ↦ he _ (worker_in hN hj (o := 0) (n := 8) (by decide) (inRange_ofNat ht (by omega)))

/-- The pool's bytes, where the array's bytes agree. -/
theorem poolBytes_congr (hN : NoWrap wp (workerBytes * T))
    (he : ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q)
    {q : BitVec 64} (hq : PoolBytes p wp T d' q) : PoolBytes p wp T d q := by
  rcases hq with hq | hq | ⟨j, hj, hz, hq⟩
  · exact .inl hq
  · exact .inr (.inl hq)
  · refine .inr (.inr ⟨j, hj, hz.of_agree fun t ht ↦ (he _ ?_).symm, ?_⟩)
    · exact worker_in hN hj (o := workerOnce) (n := 4) (by decide) (inRange_ofNat ht (by omega))
    · unfold parkerOf at hq ⊢
      rwa [handle_congr hN he hj] at hq

/-- The pool's memory, where the array's bytes agree. -/
theorem poolMem_congr (hN : NoWrap wp (workerBytes * T))
    (he : ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q)
    {q : BitVec 64} (hq : PoolMem p wp T d' q) : PoolMem p wp T d q := ⟨hq.1, poolBytes_congr hN he hq.2⟩

/-- The bytes the pool counts on: its own (`PoolBytes`) and the started threads' scratches. -/
@[expose] def PoolUses (p wp : BitVec 64) (T i : Nat) (tbs : Nat → BitVec 64) (off : Nat) (d : DataMem)
    (q : BitVec 64) : Prop :=
  PoolBytes p wp T d q ∨ ∃ j, 0 < j ∧ j < i ∧ InRange (scratchCell (tbs j) off) scratchCellBytes q

/-- The bytes the pool counts on are bytes the run got. -/
theorem PoolMade.uses [Kraken.Labels] (h : PoolMade σ m σa d p wp T i tbs off) {q : BitVec 64} (hq : PoolUses p wp T i tbs off d q) :
    NewAt σ m σa d q := hq.elim h.bytes fun ⟨j, h0, hj, hq⟩ ↦ ((h.cells j h0 hj).2 q hq).1

/-- **The pool survives a step** that keeps each byte it counts on, the started workers' `WORKER_ID`s, and the live
blocks. -/
theorem PoolMade.step [Kraken.Labels] (h : PoolMade σ m σa d p wp T i tbs off)
    (hn : ∀ q, PoolUses p wp T i tbs off d q → d'.get? q = d.get? q ∧ ¬ σb.own q) (hl : KeepsLive σa σb)
    (ht : σb.thr = σa.thr)
    (hid : ∀ j, 0 < j → j < i → ∀ q, InRange (tbs j + addrOf workerIdDtpoffLabel) 8 q → d'.get? q = d.get? q) :
    PoolMade σ m σb d' p wp T i tbs off := by
  have hP : ∀ q, InRange p poolBytes q → PoolUses p wp T i tbs off d q := fun _ hq ↦ .inl (.inl hq)
  have hW : ∀ q, InRange wp (workerBytes * T) q → PoolUses p wp T i tbs off d q := fun _ hq ↦ .inl (.inr (.inl hq))
  have hN : ∀ q, PoolUses p wp T i tbs off d q → NewAt σ m σb d' q := fun q hq ↦
    ⟨(h.uses hq).1, (hn q hq).2, by rw [(hn q hq).1]; exact (h.uses hq).2.2⟩
  have hp : ∀ {o n v : Nat}, o + n ≤ poolBytes → WordAt d (p + BitVec.ofNat 64 o) n v →
      WordAt d' (p + BitVec.ofNat 64 o) n v := fun {o n v} ho hw ↦ hw.of_agree fun t ht ↦
    (hn _ (hP _ (in_sub h.pNw ho (inRange_ofNat ht (by unfold poolBytes at ho; omega))))).1
  have hw : ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q := fun q hq ↦ (hn q (hW q hq)).1
  have hto : ∀ j < T, threadOf d' wp j = threadOf d wp j := fun j hj ↦ by
    unfold threadOf
    rw [handle_congr h.wNw hw hj]
  refine ⟨h.le, fun q hq ↦ hN q (hP q hq), fun q hq ↦ hN q (hW q hq), h.pNw, h.wNw, hp (by decide) h.dispatch,
    hp (by decide) h.panicL, hp (by decide) h.payload, hp (by decide) h.workers, hp (by decide) h.len, h.aligned,
    hp (by decide) h.entry, fun j hj ↦ ?_,
    fun j hj hij ↦ (h.parked j hj hij).of_agree fun t ht ↦ hw _ (worker_in h.wNw hj (o := workerParked) (n := 1)
      (by decide) (inRange_ofNat ht (by omega))),
    fun j h0 hj ↦ ?_, hl _ h.pLive, hl _ h.wLive, fun b hb ↦ hl b (h.keeps b hb), fun j h0 hj ↦ ⟨?_, fun q hq ↦ ?_⟩⟩
  · have ho : ∀ {v : Nat}, WordAt d (onceAddr wp j) 4 v → WordAt d' (onceAddr wp j) 4 v := fun hv ↦
      hv.of_agree fun t ht ↦ hw _ (worker_in h.wNw hj (o := workerOnce) (n := 4) (by decide)
        (inRange_ofNat ht (by omega)))
    rcases h.row j hj with h3 | ⟨h0, hi, hz, hlv, hne, -, hw0⟩
    · exact .inl (ho h3)
    · refine .inr ⟨h0, hi, ho hz, ?_, ?_, fun q hq ↦ ?_,
        hw0.of_agree fun t ht ↦ hid j h0 hi _ (inRange_ofNat ht (by omega))⟩
      · rw [hto j hj]; exact hl _ hlv
      · rw [hto j hj]; exact hne
      · rw [hto j hj] at hq; exact hN q (.inl (.inr (.inr ⟨j, hj, hz, hq⟩)))
  · obtain ⟨g1, g2, g3, ga, g4⟩ := h.thrs j h0 hj
    rw [ht]
    refine ⟨hl _ g1, g2, fun hz ↦ ?_, ga, g4⟩
    by_cases hjT : j < T
    · rw [hto j hjT]
      refine g3 (hz.of_agree fun t ht ↦ (hw _ (worker_in h.wNw hjT (o := workerOnce) (n := 4) (by decide)
        (inRange_ofNat ht (by omega)))).symm)
    · exact absurd hj (by have := h.le; omega)
  · exact scratchEmpty_congr (h.cells j h0 hj).1 fun q hq ↦ (hn q (.inr ⟨j, h0, hj, hq⟩)).1
  · obtain ⟨-, hq2, hq3⟩ := (h.cells j h0 hj).2 q hq
    exact ⟨hN q (.inr ⟨j, h0, hj, hq⟩), fun hm ↦ hq2 (poolMem_congr h.wNw hw hm), hq3⟩

/-- **The pool survives a step** that keeps each byte the run got, the started workers' `WORKER_ID`s, and the live blocks. -/
theorem PoolMade.move [Kraken.Labels] (h : PoolMade σ m σa d p wp T i tbs off)
    (hn : ∀ q, NewAt σ m σa d q → d'.get? q = d.get? q ∧ ¬ σb.own q) (hl : KeepsLive σa σb)
    (ht : σb.thr = σa.thr)
    (hid : ∀ j, 0 < j → j < i → ∀ q, InRange (tbs j + addrOf workerIdDtpoffLabel) 8 q → d'.get? q = d.get? q) :
    PoolMade σ m σb d' p wp T i tbs off := h.step (fun q hq ↦ hn q (h.uses hq)) hl ht hid

/-- Before the first creation, the threads' blocks of thread-local storage do not matter. -/
theorem PoolMade.first [Kraken.Labels] (h : PoolMade σ m σa d p wp T 1 tbs off) (tbs' : Nat → BitVec 64) :
    PoolMade σ m σa d p wp T 1 tbs' off :=
  { h with
    row := fun j hj ↦ (h.row j hj).elim .inl fun h' ↦ absurd h'.2.1 (by have := h'.1; omega)
    cells := fun j h0 h1 ↦ by omega }

/-- **The entry may be an earlier one**, with the runtime as it was and less data memory. -/
theorem PoolMade.base [Kraken.Labels] (h : PoolMade σ m σa d p wp T i tbs off) (hk : Kept m0.dmem m.dmem) :
    PoolMade σ m0 σa d p wp T i tbs off := by
  have hN : ∀ q, NewAt σ m σa d q → NewAt σ m0 σa d q := fun q hq ↦
    ⟨hq.1.imp_right (isNone_of_kept hk), hq.2⟩
  exact ⟨h.le, fun q hq ↦ hN q (h.pNew q hq), fun q hq ↦ hN q (h.wNew q hq), h.pNw, h.wNw, h.dispatch, h.panicL, h.payload,
    h.workers, h.len, h.aligned, h.entry,
    fun j hj ↦ (h.row j hj).imp_right fun ⟨a, b, c, e, f, g, k⟩ ↦ ⟨a, b, c, e, f, fun q hq ↦ hN q (g q hq), k⟩,
    h.parked, fun j h0 hj ↦ ⟨(h.thrs j h0 hj).1, (h.thrs j h0 hj).2.1, (h.thrs j h0 hj).2.2.1, (h.thrs j h0 hj).2.2.2.1, fun q hq ↦
      ((h.thrs j h0 hj).2.2.2.2 q hq).imp_right (isNone_of_kept hk)⟩, h.pLive, h.wLive, h.keeps, fun j h0 hj ↦ ⟨(h.cells j h0 hj).1, fun q hq ↦
      ⟨hN q ((h.cells j h0 hj).2 q hq).1, ((h.cells j h0 hj).2 q hq).2⟩⟩⟩

end

end ProverAsm.Runtime.X64.PoolInit
