module

public import ProverAsm.Witness.WarmProve
public import ProverAsm.Witness.Commit
public import ProverAsm.Runtime.LibcWitness.HeapAlloc
public import ProverX64V3Clmul.Runtime.Publish
import ProverAsm.Heavy

/-!
# Two threads, a live heap block, and room for a call's data

A state for the preconditions of the commitment's functions, on each host with the facts of `HostFacts` and
`ThreadFacts`. The pool has two threads, and the image is loaded: the state is `WarmProve`'s, with two changes.

- The heap has one more block, 64 bytes at `qT` (`HeapInv.alloc`): the runtime's state is `sT`.
- The bytes from `0x20000000` to `0x28000000` (`Area`) are free: no other part of the state is there. A call puts its
  data and its stack there, as a list `es` of regions (`Data`). The memory is `dT G C es`.

A byte of the state is of one of these kinds, and the kinds are apart:

- `Area`: the call's;
- in the window of a label of the image (`Win`): two labels have no common byte (`win_one`);
- `Busy`: what a dispatch reads and what the pool's threads write (`busy_at`);
- the runtime's own (`own_at`), and the block `qT`.
-/

namespace ProverAsm.Witness.TwoState

open NativeRustcX64 ProverAsm.Runtime XmssAsm.Witness
open ProverAsm.Runtime.LibcWitness (wrt HeapInv grant bumpW rgN rgN' AllocOk)
open ProverAsm.Runtime.LibcWitness.Two (End σ2 tbE pE wE own2 live2 tb0 tb1 poolMem2)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.Commit (Ent storeAll LayOk w holdsAt_storeAll get?_storeAll_out get?_storeBytes_out)
open ProverAsm.Statement.Commit.X64 (InRegions Scratches PoolReady)

@[expose] public section

/-! ## The memory -/

/-- The free bytes, for a call's data. -/
def Area (q : BitVec 64) : Prop := 0x20000000 ≤ q.toNat ∧ q.toNat < 0x28000000

/-- The heap block. -/
abbrev qT : BitVec 64 := 0x100004D0#64

/-- The runtime's state: the setup's end, and one allocation of 64 bytes. -/
def sT : RtState := grant σ2 qT 64

/-- What that allocation writes: the bump word and the block's header. -/
def heapEnts : List Ent := [(0x10000000#64, 8, w 0x10000510), (0x100004C8#64, 8, w 64)]

/-- **A call's data**: regions in `Area`, apart from each other, with their bytes. -/
structure Data (es : List Ent) : Prop where
  len : ∀ e ∈ es, e.2.2.length = e.2.1
  lay : LayOk (es.map fun e ↦ (e.1, e.2.1))
  area : ∀ e ∈ es, 0x20000000 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x28000000

/-- The byte `q` is in the window of the image's label `l`. -/
def Win (l : Label) (q : BitVec 64) : Prop :=
  l ∈ proveLabels ∧ idxAddr proveLabels l ≤ q.toNat ∧ q.toNat < idxAddr proveLabels l + 0x4000

/-- The statics that a dispatch reads or that a worker's start writes. -/
def busyStatics : List (Label × Nat) := dispatchStatics ++ startStatics

/-- What a dispatch reads, and what the pool's threads write. -/
def Busy (q : BitVec 64) : Prop :=
  ((0x10000080 ≤ q.toNat ∧ q.toNat < 0x10000300) ∨ (0x10000310 ≤ q.toNat ∧ q.toNat < 0x10000340) ∨
    (0x10000350 ≤ q.toNat ∧ q.toNat < 0x10000380) ∨ (0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428)) ∨
    (0x30000000 ≤ q.toNat ∧ q.toNat < 0x30000098) ∨ ∃ s ∈ busyStatics, Win s.1 q

section
variable [Kraken.Labels] [End]

/-- The memory with the allocation. -/
def dH (G C : Label → Nat) : DataMem := storeAll (dW G C) heapEnts

/-- **The memory** with the call's data `es`. -/
def dT (G C : Label → Nat) (es : List Ent) : DataMem := storeAll (dH G C) es

end

end

public section

/-! ## Writing regions -/

theorem storeBytes_kept {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : bs.length ≤ 2 ^ 64) :
    Kept d (storeBytes d a bs) := fun p hp => by
  by_cases hi : ∃ i < bs.length, a + BitVec.ofNat 64 i = p
  · obtain ⟨i, hi, rfl⟩ := hi
    rw [holdsAt_storeBytes _ _ _ h i hi]
    rfl
  · rw [get?_storeBytes_out fun i h1 h2 => hi ⟨i, h1, h2⟩]
    exact hp

theorem storeAll_kept : ∀ (l : List Ent) (d : DataMem), (∀ e ∈ l, e.2.2.length ≤ 2 ^ 64) → Kept d (storeAll d l)
  | [], _, _ => fun _ h => h
  | e :: l, _, h => fun p hp => storeAll_kept l _ (fun e' he' => h e' (List.mem_cons_of_mem _ he')) p
      (storeBytes_kept (h e List.mem_cons_self) p hp)

/-- Off the regions the memory is as before. -/
theorem storeAll_off {l : List Ent} {d : DataMem} {q : BitVec 64}
    (h : ∀ e ∈ l, e.2.2.length = e.2.1 ∧ e.1.toNat + e.2.1 ≤ 2 ^ 64 ∧
      (q.toNat < e.1.toNat ∨ e.1.toNat + e.2.1 ≤ q.toNat)) : (storeAll d l).get? q = d.get? q :=
  get?_storeAll_out q l d fun e he i hi heq => by
    obtain ⟨h1, h2, h3⟩ := h e he
    have e1 : (e.1 + BitVec.ofNat 64 i).toNat = e.1.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [heq] at e1
    omega

theorem heap_ents : ∀ e ∈ heapEnts, e.2.2.length = e.2.1 ∧ e.1.toNat + e.2.1 ≤ 2 ^ 64 := by
  unfold heapEnts
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, NativeRustc.length_wordBytes]
  decide

theorem heap_lay : LayOk (heapEnts.map fun e ↦ (e.1, e.2.1)) := by
  unfold heapEnts
  simp only [List.map_cons, List.map_nil]
  decide

section
variable [Kraken.Labels] [End] {G C : Label → Nat} {es : List Ent}

theorem dH_off {q : BitVec 64} (h1 : q.toNat < 0x10000000 ∨ 0x10000008 ≤ q.toNat)
    (h2 : q.toNat < 0x100004C8 ∨ 0x100004D0 ≤ q.toNat) : (dH G C).get? q = (dW G C).get? q :=
  storeAll_off fun e he => by
    refine ⟨(heap_ents e he).1, (heap_ents e he).2, ?_⟩
    simp only [heapEnts, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact h1
    · exact h2

theorem dT_heap (hD : Data es) {q : BitVec 64} (h : ¬ Area q) : (dT G C es).get? q = (dH G C).get? q :=
  storeAll_off fun e he => by
    obtain ⟨h1, h2⟩ := hD.area e he
    refine ⟨hD.len e he, by omega, ?_⟩
    unfold Area at h
    omega

/-- **Off the data, the bump word and the header, the memory is `WarmProve`'s.** -/
theorem dT_off (hD : Data es) {q : BitVec 64} (h : ¬ Area q) (h1 : q.toNat < 0x10000000 ∨ 0x10000008 ≤ q.toNat)
    (h2 : q.toNat < 0x100004C8 ∨ 0x100004D0 ≤ q.toNat) : (dT G C es).get? q = (dW G C).get? q :=
  (dT_heap hD h).trans (dH_off h1 h2)

theorem dH_kept : Kept (dW G C) (dH G C) :=
  storeAll_kept _ _ fun e he => by
    have := heap_ents e he
    omega

/-- Each byte below `0x40001000` is data memory. -/
theorem dT_some (hD : Data es) {q : BitVec 64} (h : q.toNat < 0x40001000) : ((dT G C es).get? q).isSome :=
  storeAll_kept _ _ (fun e he => by
    have := hD.len e he
    have := hD.area e he
    omega) q (dH_kept q (dW_some h))

theorem dT_mapped (hD : Data es) {A n : Nat} (h : A + n ≤ 0x40001000) : Mapped (dT G C es) (BitVec.ofNat 64 A) n :=
  fun i hi => dT_some hD (by rw [nat_add (by omega)]; omega)

theorem dT_none (hD : Data es) {q : BitVec 64} (h : 0x40001000 ≤ q.toNat) : (dT G C es).get? q = none := by
  rw [dT_off hD (by unfold Area; omega) (by omega) (by omega), dW_get, ite_eq_right (by omega)]

/-- **The call's data is there.** -/
theorem dT_holds (hD : Data es) : ∀ e ∈ es, HoldsAt (dT G C es) e.1 e.2.2 := holdsAt_storeAll es _ hD.len hD.lay

theorem hole_unmapped (hD : Data es) : HoleUnmapped (dT G C es) := fun p hp => by
  have hp : 2 ^ 62 ≤ p.toNat := hp.1
  show ((dT G C es).get? p).isNone = true
  rw [dT_none hD (by omega)]
  rfl

/-! ## The runtime -/

omit [Kraken.Labels] [End] in
/-- The runtime owns heap bytes, none of a block that it gave up. -/
theorem own_at {q : BitVec 64} (h : sT.own q) : (0x10000000 ≤ q.toNat ∧ q.toNat < 0x20000000) ∧
    ¬ (0x10000080 ≤ q.toNat ∧ q.toNat < 0x10000300) ∧ ¬ (0x10000310 ≤ q.toNat ∧ q.toNat < 0x10000340) ∧
      ¬ (0x10000350 ≤ q.toNat ∧ q.toNat < 0x10000380) ∧ ¬ (0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428) ∧
        ¬ (0x100004D0 ≤ q.toNat ∧ q.toNat < 0x10000510) := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := own2 h.1
  exact ⟨h1, h2, h3, h4, h5, fun h' => h.2.1 (rgN' (A := 0x100004D0) (n := 64) h' (by decide))⟩

omit [Kraken.Labels] [End] in
/-- The live blocks. -/
theorem live_at {b : BitVec 64 × Nat} (hb : b ∈ sT.live) {q : BitVec 64} (h : InRange b.1 b.2 q) :
    (0x10000350 ≤ q.toNat ∧ q.toNat < 0x10000380) ∨ (0x10000310 ≤ q.toNat ∧ q.toNat < 0x10000340) ∨
      (0x10000080 ≤ q.toNat ∧ q.toNat < 0x10000300) ∨ (0x100004D0 ≤ q.toNat ∧ q.toNat < 0x10000510) := by
  rcases List.mem_cons.mp hb with rfl | hb
  · exact .inr (.inr (.inr (rgN (A := 0x100004D0) (n := 64) h (by decide))))
  · have := live2 hb h
    omega

omit [Kraken.Labels] [End] in
theorem block_live : (qT, 64) ∈ sT.live := List.mem_cons_self

theorem bump_word : ProverAsm.Runtime.WordAt (dW G C) bumpW 8 0x100004C0 := by
  have h := End.st.bu
  rw [show bumpW + BitVec.ofNat 64 0 = BitVec.ofNat 64 0x10000000 by decide,
    show (BitVec.ofNat 64 0x10000070 + 1104#64).toNat = 0x100004C0 by decide] at h
  exact heap_word (A := 0x10000000) h (by decide)

theorem heap_inv (hF : HostFacts G C) : HeapInv σ2 (dW G C) 0x100004C0 := by
  obtain ⟨⟨h, hi⟩, -⟩ := rt_at hF
  have e : h = 0x100004C0 := hi.bump.2.symm.trans (bump_word (G := G) (C := C)).2
  subst e
  exact hi

theorem alloc_ok (hF : HostFacts G C) :
    AllocOk σ2 (mW G C) (dH G C) qT 64 ∧ HeapInv sT (dH G C) 0x10000510 := by
  have hh := holdsAt_storeAll heapEnts (dW G C) (fun e he => (heap_ents e he).1) heap_lay
  have h1 := ProverAsm.Witness.TranscriptTier.wordAt8 (hh _ List.mem_cons_self)
  have h2 := ProverAsm.Witness.TranscriptTier.wordAt8 (hh _ (List.mem_cons_of_mem _ List.mem_cons_self))
  exact HeapInv.alloc (m := mW G C) (h := 0x100004C0) (n := 64) (heap_inv hF) (rt_at hF).2.1 (rt_at hF).2.2 (by decide)
    (by decide) h1 h2 (fun p h1 h2 => dH_off (by omega) (by omega)) dH_kept

/-- **The runtime is at `sT`** in the memory with the call's data. -/
theorem rtAt (hF : HostFacts G C) (hD : Data es) : RtAt (wrt 64) sT (dT G C es) := by
  obtain ⟨hA, hI⟩ := alloc_ok hF
  have hs : ∀ {q : BitVec 64}, ¬ Area q → (dT G C es).get? q = (dH G C).get? q := dT_heap hD
  refine ⟨(wrt 64).inv_frame _ _ _ ⟨_, hI⟩ fun p hp => hs fun ha => ?_, ⟨hA.apart.1, hA.apart.2.1, fun b hb =>
    ⟨fun i hi => dT_some hD ?_, (hA.apart.2.2 b hb).2⟩⟩, ⟨fun l hl => ⟨(hA.got.1 l hl).1.of_agree fun i hi =>
      hs fun ha => ?_, (hA.got.1 l hl).2⟩, hA.got.2⟩⟩
  · have := own_at hp
    unfold Area at ha
    omega
  · have := live_at hb (ProverAsm.Runtime.inRange_add hi)
    omega
  · obtain ⟨e, h1, h2⟩ := hF.slot l (List.mem_append_right _ hl)
    unfold Area at ha
    rw [e, nat_add (by omega)] at ha
    omega

/-! ## The image -/

omit [Kraken.Labels] [End] in
/-- **Two labels' windows are apart.** -/
theorem win_one {a b : Label} {q : BitVec 64} (ha : Win a q) (hb : Win b q) : a = b :=
  Classical.byContradiction fun hab => by
    have h1 := ha.2
    have h2 := hb.2
    rcases idxAddr_apart ha.1 hb.1 hab with h | h <;> omega

omit [End] in
theorem win_low (hF : HostFacts G C) {l : Label} {q : BitVec 64} (h : Win l q) :
    0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000 := by
  obtain ⟨hl, h1, h2⟩ := h
  have hx : proveLabels.idxOf l < proveLabels.length := List.idxOf_lt_length_of_mem hl
  have hn := hF.few
  unfold idxAddr at h1 h2
  omega

omit [End] in
/-- A part of a label's object is in the window. -/
theorem win_of (hF : HostFacts G C) {l : Label} (hl : l ∈ proveLabels) {o n : Nat} (hn : o + n ≤ 0x4000)
    {q : BitVec 64} (h : InRange (addrOf l + BitVec.ofNat 64 o) n q) : Win l q := by
  have hx : proveLabels.idxOf l < proveLabels.length := List.idxOf_lt_length_of_mem hl
  have hf := hF.few
  have hb : idxAddr proveLabels l + 0x4000 < 2 ^ 64 := by unfold idxAddr; omega
  rw [hF.data l hl, ← BitVec.ofNat_add] at h
  have := rgN h (by omega)
  exact ⟨hl, by omega, by omega⟩

omit [End] in
theorem win_of0 (hF : HostFacts G C) {l : Label} (hl : l ∈ proveLabels) {n : Nat} (hn : n ≤ 0x4000)
    {q : BitVec 64} (h : InRange (addrOf l) n q) : Win l q :=
  win_of hF hl (o := 0) (n := n) (by omega) (by rwa [BitVec.add_zero])

omit [Kraken.Labels] [End] in
theorem fixed_label {l : Label} (h : l ∈ fixedLabels proveImageAll) : l ∈ proveLabels := fixed_labels h

omit [Kraken.Labels] [End] in
theorem busy_labels : ∀ s ∈ busyStatics, s ∈ proveImageAll.statics := fun s hs =>
  (List.mem_append.mp hs).elim (dispatch_statics s) (start_statics s)

/-- What the program only reads is as at the first entry. -/
theorem dT_fixed (hF : HostFacts G C) (hD : Data es) {r : BitVec 64 × Nat} (hr : r ∈ proveImageAll.fixed)
    {q : BitVec 64} (hq : InRange r.1 r.2 q) : (dT G C es).get? q = (dP G C).get? q := by
  have h := (fixed_off hF hr hq).1
  rw [dT_off hD (by unfold Area; omega) (by omega) (by omega)]
  exact dW_fixed hF hr hq

/-- **The image is loaded.** -/
theorem file_at (hF : HostFacts G C) (hD : Data es) : FileAt proveImageAll (dT G C es) :=
  (loaded hF).file.of_same fun _ hr _ hq => dT_fixed hF hD hr hq

theorem loader_at (hF : HostFacts G C) (hD : Data es) {m : MachineData} (hm : m.dmem = dT G C es) :
    LoaderAt proveImageAll (C scratchDtpoffLabel) m :=
  (loaded hF).loader.of_same fun _ hr _ hq => by
    rw [hm]
    exact dT_fixed hF hD hr hq

/-! ## The pool -/

theorem once_kept (hD : Data es) {i : Nat} (hi : i < 2) :
    ¬ ProverAsm.Runtime.WordAt (dT G C es) (onceAddr wE i) 4 0 := fun h => by
  have h3 : ProverAsm.Runtime.WordAt (dT G C es) (onceAddr wE i) 4 3 := (once_new hi).of_agree fun j hj => by
    have e : (onceAddr wE i + BitVec.ofNat 64 j).toNat = 0x10000310 + (workerBytes * i + workerOnce) + j := by
      have : workerBytes * i + workerOnce ≤ 48 := by
        have h1 : workerBytes = 24 := rfl
        have h2 : workerOnce ≤ 24 := by decide
        rw [h1]
        omega
      show (0x10000310#64 + BitVec.ofNat 64 (workerBytes * i + workerOnce) + BitVec.ofNat 64 j).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    have h1 : workerBytes = 24 := rfl
    have h2 : workerOnce ≤ 24 := by decide
    rw [h1] at e
    exact dT_off hD (by unfold Area; omega) (by omega) (by omega)
  exact absurd (h.2.symm.trans h3.2) (by decide)

theorem pool_at (hD : Data es) {q : BitVec 64} (h : PoolMem pE wE 2 (dT G C es) q) :
    (0x10000080 ≤ q.toNat ∧ q.toNat < 0x10000300) ∨ (0x10000310 ≤ q.toNat ∧ q.toNat < 0x10000340) :=
  (poolMem2 (once_kept hD (by decide)) (fun h => absurd h (once_kept hD (by decide))) h).imp_right fun h =>
    h.resolve_right fun h => once_kept hD (by decide) h.1

omit [End] in
theorem static_win (hF : HostFacts G C) {s : Label × Nat} (hs : s ∈ busyStatics) {q : BitVec 64}
    (h : InRange (addrOf s.1) s.2 q) : ∃ s ∈ busyStatics, Win s.1 q :=
  have m := busy_labels s hs
  ⟨s, hs, win_of0 hF (static_labels m) (static_at hF m).2.2.2 h⟩

omit [Kraken.Labels] [End] in
theorem dispatch_mem : ((topologyLabel, 24) : Label × Nat) ∈ busyStatics ∧
    ((poolLabel, 16) : Label × Nat) ∈ busyStatics ∧ ((globalPanicCountLabel, 8) : Label × Nat) ∈ busyStatics :=
  ⟨List.mem_append_left _ List.mem_cons_self, List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self),
    List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩

omit [End] in
/-- What the threads write. -/
theorem late_busy (hF : HostFacts G C) (hT : ThreadFacts C) {q : BitVec 64} (h : LateMem sT 2 tbE q) : Busy q := by
  rcases late_at hT (show LateMem σ2 2 tbE q from h) with h | ⟨l, hl, h⟩
  · exact .inl (by omega)
  · exact .inr (.inr (static_win hF (List.mem_append_right _ hl) h))

omit [End] in
theorem word_busy (hT : ThreadFacts C) {i : Nat} (hi : i < 2) {l : Label × Nat} (hl : l ∈ warmLocals) {q : BitVec 64}
    (h : InRange (tbE i + addrOf l.1) l.2 q) : Busy q := by
  have := local_block hT hi hl h
  unfold Busy
  omega

/-- **What a dispatch reads.** -/
theorem reads_busy (hF : HostFacts G C) (hT : ThreadFacts C) (hD : Data es) {q : BitVec 64}
    (h : DispatchReads pE wE 2 cellW (dT G C es) q) : Busy q := by
  obtain ⟨m1, m2, m3⟩ := dispatch_mem
  rcases h with h | h | h | h | h
  · have := pool_at hD h
    unfold Busy
    omega
  · exact .inr (.inr (static_win hF m1 (Nat.lt_of_lt_of_le h (by decide))))
  · exact .inr (.inr (static_win hF m2 (Nat.lt_of_lt_of_le h (by decide))))
  · rw [show cellW = tbE 0 + addrOf workerIdDtpoffLabel from congrArg (· + addrOf workerIdDtpoffLabel) tb_eq] at h
    exact word_busy hT (by decide) worker_mem h
  · exact .inr (.inr (static_win hF m3 h))

/-- **What the pool's threads write.** -/
theorem worker_busy (hF : HostFacts G C) (hT : ThreadFacts C) (hD : Data es) {q : BitVec 64}
    (h : WorkerMem sT wE 2 tbE (dT G C es) q) : Busy q := by
  rcases h with ⟨i, hi, ⟨-, -, h, -⟩ | h⟩ | ⟨-, h⟩
  · exact absurd h (once_kept hD hi)
  · exact word_busy hT hi worker_mem h
  · exact late_busy hF hT (.inl h)

omit [End] in
theorem scratch_busy (hT : ThreadFacts C) {q : BitVec 64} (h : InRegions ((scW C).regions 2) q) : Busy q := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
  have hi : i < 2 := List.mem_range.mp hi
  rcases List.mem_cons.mp hr with rfl | hr
  · have h : InRange (scratchCell (tbE i) (C scratchDtpoffLabel)) scratchCellBytes q := h
    rw [cell_eq hT i] at h
    exact word_busy hT hi scratch_mem h
  · obtain rfl := List.mem_singleton.mp hr
    exact absurd h (no_line (i := i))

omit [Kraken.Labels] [End] in
theorem busy_own {q : BitVec 64} (h : Busy q) (hs : ∀ l, Win l q → q.toNat < 0x5000000) : ¬ sT.own q := fun ho => by
  have := own_at ho
  rcases h with h | h | ⟨s, -, h⟩
  · omega
  · omega
  · have := hs _ h
    omega

/-- **The pool is ready for a dispatch**, with two threads. -/
theorem pool_readyT (hF : HostFacts G C) (hT : ThreadFacts C) (hD : Data es) :
    PoolReady sT 2 pE wE cellW (scW C) (dT G C es) := by
  have cell : ∀ {i : Nat} {q : BitVec 64}, i < 2 →
      InRange (scratchCell (tbE i) (C scratchDtpoffLabel)) scratchCellBytes q →
      (0x30000000 ≤ q.toNat ∧ q.toNat < 0x30000098) ∨ (0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428) := fun hi h => by
    rw [cell_eq hT] at h
    exact local_block hT hi scratch_mem h
  have byte : ∀ i < 2, ∀ q, TlsByte (scW C) i q →
      (0x30000000 ≤ q.toNat ∧ q.toNat < 0x30000098) ∨
        (0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428) := fun i hi q h => by
    rcases h with h | h
    · exact cell hi h
    · obtain ⟨l, hl, -, h⟩ := word_local h
      exact local_block hT hi hl h
  refine ProverAsm.Runtime.PoolReady.of_agree_lines (pool_ready hF hT) ⟨rfl, rfl⟩ (rtAt hF hD).2.1
    (fun i hi q hq => dT_some hD ?_)
    (fun q hq _ => ?_) (fun _ _ h => absurd h (Nat.lt_irrefl 0)) (fun b hb _ => List.mem_cons_of_mem _ hb)
    (fun _ _ h => .inl h.1) (fun b hb => ?_) fun q ⟨i, _, hi, hx⟩ => by
      have := byte i hi q (.inr (.inl hx))
      exact dT_off hD (by unfold Area; omega) (by omega) (by omega)
  · have := byte i hi q (.inr hq)
    omega
  · have : q.toNat < 0x5000000 ∨ (0x10000080 ≤ q.toNat ∧ q.toNat < 0x10000428) ∨
        (0x30000000 ≤ q.toNat ∧ q.toNat < 0x30000098) := by
      rcases hq with (h | h | h | h | h) | ⟨i, hi, h⟩
      · have := pool_mem h
        omega
      · have := statics_at hF hT (.inl h)
        omega
      · have := statics_at hF hT (.inr (.inl h))
        omega
      · have := statics_at hF hT (.inr (.inr h))
        omega
      · have := panic_at hF h
        omega
      · have := cell hi h
        omega
    exact dT_off hD (by unfold Area; omega) (by omega) (by omega)
  · rcases List.mem_cons.mp hb with rfl | hb
    · refine .inr fun i hi q hq h => ?_
      have h1 := byte i hi q hq
      have h2 := rgN (A := 0x100004D0) (n := 64) h (by decide)
      omega
    · exact .inl hb

omit [Kraken.Labels] [End] in
theorem start_slots : ((startVtableLabel, 24, startCallLabel) : Label × Nat × Label) ∈ proveImageAll.slots ∧
    ((handleVtableLabel, 32, handleClosureLabel) : Label × Nat × Label) ∈ proveImageAll.slots := by decide +kernel

omit [End] in
/-- A static that a worker's start writes is in the windows. -/
theorem start_low (hF : HostFacts G C) {l : Label × Nat} (hm : l ∈ startStatics) {q : BitVec 64}
    (h : InRange (addrOf l.1) l.2 q) : 0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000 := by
  have h1 := static_rg hF (start_statics l hm) h
  have h2 := static_at hF (start_statics l hm)
  omega

omit [End] in
/-- What a worker's start writes is off the `WORKER_ID` words. -/
theorem start_apart (hF : HostFacts G C) (hT : ThreadFacts C) : StartApart sT 2 tbE := by
  refine ⟨fun q hq i hi h => ?_, fun i h0 hi => ?_⟩
  · have h1 := local_block hT hi worker_mem h
    have hq : StartMem σ2 2 tbE q := hq
    rcases hq with ⟨j, h0, hj, h2 | ⟨l, hm, h2⟩⟩ | ⟨l, hm, h2⟩
    · obtain rfl : j = 1 := by omega
      have h2 := rgN (A := 0x10000350) (n := 48) h2 (by decide)
      omega
    · exact local_ne hT hj hi (start_mem hm) worker_mem (locals_diff l hm).2 h2 h
    · have := start_low hF hm h2
      omega
  · obtain rfl : i = 1 := by omega
    obtain ⟨e, h1⟩ := hT.addr _ worker_mem
    dsimp only at e h1
    unfold NoWrap
    rw [tb1, e, nat_add (by omega)]
    omega

/-- The words that a worker's start only reads. -/
theorem thread_image (hF : HostFacts G C) (hD : Data es) : ThreadImage (dT G C es) := by
  have hl := loader_at (m := { mW G C with dmem := dT G C es }) hF hD rfl
  have h1 := (file_at hF hD).slot _ start_slots.1
  have h2 := (file_at hF hD).slot _ start_slots.2
  exact ⟨fun l hm => hl.got l (got_syms l hm), h1, h2, fun l hm => hl.tls l (thread_tls l hm)⟩

/-- **The threads can start.** -/
theorem start_ready (hF : HostFacts G C) (hT : ThreadFacts C) (hD : Data es) : StartReady sT 2 tbE (dT G C es) := by
  refine fun _ => ⟨fun q hq => dT_some hD ?_, start_apart hF hT, thread_image hF hD⟩
  rcases hq with hq | hq
  · have hq : LateMem σ2 2 tbE q := .inl hq
    rcases late_at hT hq with h | ⟨l, hm, h⟩
    · omega
    · have := start_low hF hm h
      omega
  · obtain ⟨r, hr, h⟩ := ro_fixed hq
    have := (fixed_off hF hr h).1
    omega

/-! ## The kinds are apart -/

omit [Kraken.Labels] [End] in
theorem busy_area {q : BitVec 64} (hw : ∀ l, Win l q → q.toNat < 0x5000000) (h : Busy q) : ¬ Area q := fun ha => by
  unfold Area at ha
  rcases h with h | h | ⟨s, -, h⟩
  · omega
  · omega
  · have := hw _ h
    omega

omit [Kraken.Labels] [End] in
/-- A label that is no such static has no busy byte. -/
theorem busy_win {l : Label} (hl : ∀ s ∈ busyStatics, s.1 ≠ l) {q : BitVec 64} (hq : Win l q)
    (hw : q.toNat < 0x5000000) (h : Busy q) : False := by
  rcases h with h | h | ⟨s, hs, h⟩
  · omega
  · omega
  · exact hl s hs (win_one h hq)

omit [End] in
/-- A byte from `4744` on is off the GOT slots. -/
theorem got_free (hF : HostFacts G C) {a : BitVec 64} {n : Nat} (h : ∀ q, InRange a n q → 4744 ≤ q.toNat) :
    GotApart a n := got_off hF h

end

end

#guard_axioms rtAt
#guard_axioms pool_readyT
#guard_axioms start_ready

end ProverAsm.Witness.TwoState
