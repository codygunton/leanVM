module

public import ProverAsm.Commit.X64.Keep.SegClaimRep
public import ProverAsm.Commit.X64.Keep.SegFillSeg
public import ProverAsm.Contract.Commit.MerkleStepFoot
public import ProverAsm.Runtime.DispatchRt

/-!
# The Merkle sink's access sets and atomic words

The sets of a call of the Merkle sink on task `t` at each boundary `b` of its cut (`Keep/BlockSegs.lean`), entered at
`m0` with `S` bytes of stack, the claim's place `pc` of the task (`s.2 c t`). They depend on the entry only through RSP
and the rows' address, and on the model's state only through `pc`, which another claim's step keeps:

- `merkleWr`: the call's stack and return slot; before the swap (`b = 0`) the words that the
  `OnceLock`'s initializer writes (`HdrW`); the nodes that the
  task's place writes next (`heldWr`): the claimed block's first level and its group's climb, or the group's climb;
- `merkleRd`: these, the nodes the group climbs from, the builder's header, its levels' slices, the tables `tabs` (the
  closure's slot and the environment's word among them), the rows, and the GOT slots of `memcpy`, `memset` and `calloc`.

Neither holds a flag, a counter or a byte of the runtime. The flags and the counters are the atomic words `merkleL`: the
counters at each level (`InUnits`), and, once the `Once` is complete, each byte of the flags' block. The `OnceLock`'s
words are `merkleO`.

The clauses of `SinkCodeStepsIn` they give: `merkleWr_in` (`wrIn'`), `merkleRd_in` (`rdIn`), `merkleSets_at` (`setsAt`),
`merkleSets_loc` (`keep`), `merkleL_job` (the words are the job's bytes), `merkleL_aligned`, `merkleO_aligned` and
`merkle_atomicOnly` (`atomicOnly`); `merkle_placed` is `placed` for the model's steps.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
  ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle
  ProverAsm.Contract.Commit.Merkle
open ProverAsm.Commit.X64.Complete (climbBand)

@[expose] public section

/-! ## The sets -/

/-- A byte of one of the builder's nodes. -/
def InNodes (np : BitVec 64) (N cut : Nat) (q : BitVec 64) : Prop :=
  ∃ j i, InTree N cut j i ∧ InRange (nodeAddr np N cut j i) 32 q

/-- A byte of the band that `complete` climbs from the group of `n` nodes of level `L` from `F`, on nodes at `np`
(`climbBand`, which reads only the nodes, the leaves' count and the cut of a call). -/
def InClimb (np : BitVec 64) (N cut L F n : Nat) (q : BitVec 64) : Prop :=
  ∃ C : Complete.Call, C.np = np ∧ C.N = N ∧ C.cut = cut ∧ climbBand C L F n q

/-- A byte of the nodes that `complete` climbs from. -/
def InClimbed (np : BitVec 64) (N cut L F n : Nat) (q : BitVec 64) : Prop :=
  ∃ C : Complete.Call, C.np = np ∧ C.N = N ∧ C.cut = cut ∧ InRange (C.nodeAddr L (C.climbOf L F n).1) (32 * n) q

/-- **The nodes a task writes in its next segment**, at its place: a claimed block, its nodes of the cut's level and its
group's climb; a group, its climb. -/
def heldWr (np : BitVec 64) (N cut : Nat) : Option AbsorbPc → BitVec 64 → Prop
  | some (.claimed f rows), q =>
    InRange (np + BitVec.ofNat 64 (32 * (f >>> cut))) (32 * (rows.length >>> cut)) q ∨
      InClimb np N cut cut (f >>> cut) (rows.length >>> cut) q
  | some (.node _ L F n), q => InClimb np N cut L F n q
  | _, _ => False

/-- **The nodes a task reads in its next segment** besides those it writes: the group it climbs from. -/
def heldRd (np : BitVec 64) (N cut : Nat) : Option AbsorbPc → BitVec 64 → Prop
  | some (.claimed f rows), q => InClimbed np N cut cut (f >>> cut) (rows.length >>> cut) q
  | some (.node _ L F n), q => InClimbed np N cut L F n q
  | _, _ => False

/-- **What a call of the Merkle sink writes** in the segment from boundary `b`, its task at `pc`. -/
def merkleWr (S : Nat) (p np : BitVec 64) (N cut : Nat) (m0 : MachineData) (b : Nat) (pc : Option AbsorbPc)
    (q : BitVec 64) : Prop :=
  scratchRet m0 S q ∨ (b = 0 ∧ HdrW p q) ∨ (heldWr np N cut pc q ∧ InNodes np N cut q)

/-- The GOT slots that `absorb` and its callees read. -/
abbrev sinkGot : List Label := ["memcpy", "memset", "calloc"]

/-- **What a call of the Merkle sink reads** in the segment from boundary `b`, its task at `pc`, on `words` words of
rows. -/
def merkleRd [Kraken.Labels] (S : Nat) (p np units : BitVec 64) (N cut : Nat) (tabs : List (BitVec 64 × List UInt8))
    (words : Nat) (m0 : MachineData) (b : Nat) (pc : Option AbsorbPc) (q : BitVec 64) : Prop :=
  merkleWr S p np N cut m0 b pc q ∨ (heldRd np N cut pc q ∧ InNodes np N cut q) ∨ InRange p mbBytes q ∨
    (∃ j ≤ Nat.log2 N, InRange (units + BitVec.ofNat 64 (16 * j)) 16 q) ∨ (∃ t ∈ tabs, InRange t.1 t.2.length q) ∨
    InRange (reg m0 .rdx) (8 * words) q ∨ ∃ l ∈ sinkGot, InRange (gotAddr l) 8 q

/-! ## The atomic words -/

/-- **The atomic words of the Merkle sink** in memory `d`: each level's counters, and the flags once allocated. -/
def merkleL (p : BitVec 64) (uptr : Nat → BitVec 64) (N : Nat) (d : DataMem) : List (BitVec 64 × Nat) :=
  ((List.range (Nat.log2 N + 1)).flatMap fun j ↦
      (List.range ((N >>> j + unitSize - 1) / unitSize)).map fun u ↦ (unitAddr uptr j u, 8)) ++
    if wordOf d (p + BitVec.ofNat 64 mbOnce) 4 = 0 then
      (List.range (flagsLen p d)).map fun k ↦ (flagsPtr p d + BitVec.ofNat 64 k, 1)
    else []

/-- **The `OnceLock`'s words**: the flags' pointer and count, which the initializer writes, the `Once` word and the four
bytes after it. -/
def merkleO (p : BitVec 64) : List (BitVec 64 × Nat) :=
  [(p + BitVec.ofNat 64 mbFlagsPtr, 8), (p + BitVec.ofNat 64 mbFlagsLen, 8), (p + BitVec.ofNat 64 mbOnce, 4),
    (p + BitVec.ofNat 64 (mbOnce + 4), 4)]

section
variable {p np units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {d : DataMem}

/-- The atomic words are the counters, and the flags once allocated. -/
theorem mem_merkleL {a : BitVec 64 × Nat} : a ∈ merkleL p uptr N d ↔
    (∃ j u, InUnits N j u ∧ a = (unitAddr uptr j u, 8)) ∨
      (OnceDone p d ∧ ∃ k < flagsLen p d, a = (flagsPtr p d + BitVec.ofNat 64 k, 1)) := by
  unfold merkleL OnceDone InUnits
  rw [List.mem_append]
  refine or_congr ⟨fun h ↦ ?_, fun ⟨j, u, ⟨hj, hu⟩, e⟩ ↦ ?_⟩ ?_
  · obtain ⟨j, hj, h⟩ := List.mem_flatMap.mp h
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
    exact ⟨j, u, ⟨Nat.lt_succ_iff.mp (List.mem_range.mp hj), List.mem_range.mp hu⟩, rfl⟩
  · exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (Nat.lt_succ_of_le hj),
      List.mem_map.mpr ⟨u, List.mem_range.mpr hu, e.symm⟩⟩
  · split
    · rename_i h
      simp only [List.mem_map, List.mem_range, h, true_and]
      exact ⟨fun ⟨k, hk, e⟩ ↦ ⟨k, hk, e.symm⟩, fun ⟨k, hk, e⟩ ↦ ⟨k, hk, e.symm⟩⟩
    · rename_i h
      simp [h]

/-- Each counter is an atomic word (`fill_seg`'s `hLw`). -/
theorem unit_merkleL {j u : Nat} (h : InUnits N j u) : (unitAddr uptr j u, 8) ∈ merkleL p uptr N d :=
  mem_merkleL.mpr (.inl ⟨j, u, h, rfl⟩)

/-- Each flag is an atomic word once allocated. -/
theorem flag_merkleL (ho : OnceDone p d) {k : Nat} (hk : k < flagsLen p d) :
    (flagsPtr p d + BitVec.ofNat 64 k, 1) ∈ merkleL p uptr N d :=
  mem_merkleL.mpr (.inr ⟨ho, k, hk, rfl⟩)

/-- **The atomic words are the job's bytes** (F6): the counters are the builder's, the flags its heap's. -/
theorem merkleL_job {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)}
    (hJ : ∀ q, InBuilder np uptr N cut q → J q) (hH : ∀ d, OnceDone p d → (flagsPtr p d, flagsLen p d) ∈ H d)
    {q : BitVec 64} (h : InWords (merkleL p uptr N d) q) : JobByte J H d q := by
  obtain ⟨a, ha, hq⟩ := h
  rcases mem_merkleL.mp ha with ⟨j, u, hu, rfl⟩ | ⟨ho, k, hk, rfl⟩
  · exact .inl (hJ q (.inr ⟨j, u, hu, hq⟩))
  · refine .inr ⟨_, hH d ho, ?_⟩
    rw [eq_of_sub_lt_one hq]
    exact Runtime.inRange_add hk

/-- **The atomic words' bytes are the counters' or the heap's**, so none of the job's other bytes (its tables). -/
theorem merkleL_in {q : BitVec 64} (h : InWords (merkleL p uptr N d) q) :
    InBuilder np uptr N cut q ∨ HeapAt (merkleHeap p) d q := by
  obtain ⟨a, ha, hq⟩ := h
  rcases mem_merkleL.mp ha with ⟨j, u, hu, rfl⟩ | ⟨ho, k, hk, rfl⟩
  · exact .inl (.inr ⟨j, u, hu, hq⟩)
  · refine .inr (heapAt_merkleHeap.mpr ⟨ho, ?_⟩)
    rw [eq_of_sub_lt_one hq]
    exact Runtime.inRange_add hk

/-- **The atomic words are aligned**, the counters' boxes at multiples of `8`. -/
theorem merkleL_aligned (hu : ∀ j ≤ Nat.log2 N, (uptr j).toNat % 8 = 0) (d : DataMem) :
    AlignedWords (merkleL p uptr N d) := by
  intro a ha
  rcases mem_merkleL.mp ha with ⟨j, u, h, rfl⟩ | ⟨-, k, -, rfl⟩
  · refine ⟨.inr (.inr (.inr rfl)), ?_⟩
    have := hu j h.1
    simp only [unitAddr, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · exact ⟨.inl rfl, Nat.mod_one _⟩

/-- **The `OnceLock`'s words are aligned**, the builder at a multiple of `8`. -/
theorem merkleO_aligned (hp : p.toNat % 8 = 0) : AlignedWords (merkleO p) := by
  intro a ha
  simp only [merkleO, List.mem_cons, List.not_mem_nil, or_false] at ha
  have h : ∀ o n, n ∣ 8 → n ∣ o → (p + BitVec.ofNat 64 o).toNat % n = 0 := fun o n hn ho ↦ by
    have hn64 : n ∣ 2 ^ 64 := Nat.dvd_trans hn (by decide)
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ hn64, Nat.add_mod, Nat.mod_mod_of_dvd _ hn64,
      Nat.mod_eq_zero_of_dvd ho, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hn (Nat.dvd_of_mod_eq_zero hp))]
    exact Nat.zero_mod n
  rcases ha with rfl | rfl | rfl | rfl
  · exact ⟨.inr (.inr (.inr rfl)), h mbFlagsPtr 8 (by decide) (by decide)⟩
  · exact ⟨.inr (.inr (.inr rfl)), h mbFlagsLen 8 (by decide) (by decide)⟩
  · exact ⟨.inr (.inr (.inl rfl)), h mbOnce 4 (by decide) (by decide)⟩
  · exact ⟨.inr (.inr (.inl rfl)), h (mbOnce + 4) 4 (by decide) (by decide)⟩

/-- The `OnceLock`'s 24 bytes are its words'. -/
theorem merkleO_once {q : BitVec 64} (h : InRange (p + BitVec.ofNat 64 mbFlagsPtr) 24 q) : InWords (merkleO p) q := by
  have e := eq_add_of_inRange h
  have hk : (q - (p + BitVec.ofNat 64 mbFlagsPtr)).toNat < 24 := h
  generalize (q - (p + BitVec.ofNat 64 mbFlagsPtr)).toNat = k at e hk
  have key : ∀ o n, mbFlagsPtr ≤ o → o ≤ mbFlagsPtr + k → mbFlagsPtr + k < o + n →
      InRange (p + BitVec.ofNat 64 o) n q := fun o n h1 h2 h3 ↦ by
    have e' : q = p + BitVec.ofNat 64 o + BitVec.ofNat 64 (mbFlagsPtr + k - o) := by
      rw [e, add_ofNat_add, add_ofNat_add]
      congr 2
      omega
    rw [e']
    exact Runtime.inRange_add (by omega)
  unfold mbFlagsPtr at key
  by_cases h1 : k < 8
  · exact ⟨(p + BitVec.ofNat 64 mbFlagsPtr, 8), by simp [merkleO], key 288 8 (by omega) (by omega) (by omega)⟩
  by_cases h2 : k < 16
  · exact ⟨(p + BitVec.ofNat 64 mbFlagsLen, 8), by simp [merkleO], key 296 8 (by omega) (by omega) (by omega)⟩
  by_cases h3 : k < 20
  · exact ⟨(p + BitVec.ofNat 64 mbOnce, 4), by simp [merkleO], key 304 4 (by omega) (by omega) (by omega)⟩
  · exact ⟨(p + BitVec.ofNat 64 (mbOnce + 4), 4), by simp [merkleO], key 308 4 (by omega) (by omega) (by omega)⟩

end

/-! ## The sets' bounds -/

section
variable [Kraken.Labels] {S : Nat} {p np units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
  {tabs : List (BitVec 64 × List UInt8)} {words b : Nat} {m0 : MachineData} {pc : Option AbsorbPc}
  {J : BitVec 64 → Prop} {q : BitVec 64}

omit [Kraken.Labels] in
/-- The words that the initializer writes are among the `OnceLock`'s 24 bytes. -/
theorem hdrW_once (h : HdrW p q) : InRange (p + BitVec.ofNat 64 mbFlagsPtr) 24 q := by
  rcases h with h | h
  · exact Nat.lt_of_lt_of_le h (by decide)
  · have hk : (q - (p + BitVec.ofNat 64 mbFlagsLen)).toNat < 12 := h
    have e := eq_add_of_inRange (show InRange _ 12 q from h)
    generalize (q - (p + BitVec.ofNat 64 mbFlagsLen)).toNat = k at e hk
    rw [e, show p + BitVec.ofNat 64 mbFlagsLen = p + BitVec.ofNat 64 mbFlagsPtr + BitVec.ofNat 64 8 by
      rw [add_ofNat_add]; rfl, add_ofNat_add]
    exact Runtime.inRange_add (by omega)

omit [Kraken.Labels] in
/-- The words that the initializer writes are in the builder's header. -/
theorem once_hdr (h : HdrW p q) : InRange p mbBytes q := by
  replace h := hdrW_once h
  have hk : (q - (p + BitVec.ofNat 64 mbFlagsPtr)).toNat < 24 := h
  rw [eq_add_of_inRange h, add_ofNat_add]
  generalize (q - (p + BitVec.ofNat 64 mbFlagsPtr)).toNat = k at hk
  exact Runtime.inRange_add (by unfold mbFlagsPtr mbBytes; omega)

omit [Kraken.Labels] in
/-- **`wrIn'`**: a call writes only the `OnceLock`'s words, the builder's nodes and counters, and its stack. -/
theorem merkleWr_in (h : merkleWr S p np N cut m0 b pc q) :
    (HdrW p q ∨ InBuilder np uptr N cut q) ∨ scratchRet m0 S q := by
  rcases h with h | ⟨-, h⟩ | ⟨-, h⟩
  · exact .inr h
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))

/-- **`rdIn`**: a call reads besides only its rows and the runtime's GOT slots. -/
theorem merkleRd_in (hJ : ∀ q, InRange p mbBytes q ∨ MerkleOwn p np units uptr N cut tabs q → J q)
    (h : merkleRd S p np units N cut tabs words m0 b pc q) : J q ∨ scratchRet m0 S q ∨
      InRange (reg m0 .rdx) (8 * words) q ∨ ∃ l ∈ runtimeSyms, InRange (gotAddr l) 8 q := by
  rcases h with h | ⟨-, h⟩ | h | h | h | h | ⟨l, hl, h⟩
  · refine (merkleWr_in (uptr := uptr) h).imp (fun h ↦ hJ q ?_) .inl
    exact h.elim (fun h ↦ .inl (once_hdr h)) fun h ↦ .inr (.inr (.inr (.inr (.inl h))))
  · exact .inl (hJ q (.inr (.inr (.inr (.inr (.inl (.inl h)))))))
  · exact .inl (hJ q (.inl h))
  · exact .inl (hJ q (.inr (.inr (.inl h))))
  · exact .inl (hJ q (.inr (.inr (.inr (.inr (.inr h))))))
  · exact .inr (.inr (.inl h))
  · refine .inr (.inr (.inr ⟨l, ?_, h⟩))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> decide

/-- **`setsAt`**: the sets read the entry only through RSP and the rows' address. -/
theorem merkleSets_at {m0' : MachineData} (h1 : rspOf m0 = rspOf m0') (h2 : reg m0 .rdx = reg m0' .rdx) :
    (merkleRd S p np units N cut tabs words m0 b pc q → merkleRd S p np units N cut tabs words m0' b pc q) ∧
      (merkleWr S p np N cut m0 b pc q → merkleWr S p np N cut m0' b pc q) := by
  have hs : scratchRet m0 S = scratchRet m0' S := by unfold scratchRet; rw [h1]
  unfold merkleRd merkleWr
  rw [hs, h2]
  exact ⟨id, id⟩

/-- **`keep`**: another claim's step keeps the claim's own places (`otherStep_loc`), so the sets. -/
theorem merkleSets_loc {T n t : Nat} {steps : Claim → List (DataMem × MLoc → DataMem × MLoc)} {c : Claim}
    {s s' : DataMem × (Claim → MLoc)} (h : OtherStep T n steps c s s') :
    (merkleRd S p np units N cut tabs words m0 b (s.2 c t) q →
        merkleRd S p np units N cut tabs words m0 b (s'.2 c t) q) ∧
      (merkleWr S p np N cut m0 b (s.2 c t) q → merkleWr S p np N cut m0 b (s'.2 c t) q) := by
  rw [otherStep_loc h]
  exact ⟨id, id⟩

end

/-! ## `atomicOnly` -/

section
variable {p np units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {d : DataMem} {q : BitVec 64}

/-- **A counter's byte is in no table and no level's slice**, by the sink's invariant (the builder's regions apart). -/
theorem unit_not_ro (hI : MerkleInv p np units uptr N cut lh tabs Arena Free d) {j u : Nat} (hu : InUnits N j u)
    (hq : InRange (unitAddr uptr j u) 8 q) :
    ¬ (∃ j' ≤ Nat.log2 N, InRange (units + BitVec.ofNat 64 (16 * j')) 16 q) ∧
      ¬ ∃ t ∈ tabs, InRange t.1 t.2.length q := by
  obtain ⟨-, -, -, -, hnw, hpw, hT⟩ := hI
  -- the counter's byte is in its level's box
  have hbox : InRange (uptr j) (8 * unitsOf N j) q := by
    have hk : (q - unitAddr uptr j u).toNat < 8 := hq
    have h2 : u < unitsOf N j := hu.2
    rw [eq_add_of_inRange hq]
    generalize (q - unitAddr uptr j u).toNat = k at hk
    rw [unitAddr, add_ofNat_add]
    exact Runtime.inRange_add (by omega)
  have hmem : (uptr j, 8 * unitsOf N j) ∈ (List.range (Nat.log2 N + 1)).map fun j ↦ (uptr j, 8 * unitsOf N j) :=
    List.mem_map.mpr ⟨j, List.mem_range.mpr (Nat.lt_succ_of_le hu.1), rfl⟩
  have hr : (uptr j, 8 * unitsOf N j) ∈ merkleRegions p np units uptr N cut [] := by
    simp only [merkleRegions, List.map_nil, List.append_nil, List.mem_cons]
    exact .inr (.inr (.inr hmem))
  have hr' : (uptr j, 8 * unitsOf N j) ∈ merkleRegions p np units uptr N cut tabs := by
    simp only [merkleRegions, List.cons_append, List.mem_cons, List.mem_append]
    exact .inr (.inr (.inr (.inl hmem)))
  refine ⟨fun ⟨j', hj', h⟩ ↦ ?_, fun ⟨t, ht, h⟩ ↦ ?_⟩
  · have hin : InRange units (16 * (Nat.log2 N + 1)) q := by
      have hk : (q - (units + BitVec.ofNat 64 (16 * j'))).toNat < 16 := h
      rw [eq_add_of_inRange h, add_ofNat_add]
      generalize (q - (units + BitVec.ofNat 64 (16 * j'))).toNat = k at hk
      exact Runtime.inRange_add (by omega)
    simp only [merkleRegions, List.map_nil, List.append_nil] at hpw
    have h3 := ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).1 _ hmem)
    exact not_both_of_apart h3 (hnw (units, 16 * (Nat.log2 N + 1)) (by simp [merkleRegions])) (hnw _ hr') hin hbox
  · refine not_both_of_apart (hT _ hr t ht) (hnw _ hr') (hnw (t.1, t.2.length) ?_) hbox h
    simp only [merkleRegions, List.cons_append, List.mem_cons, List.mem_append]
    exact .inr (.inr (.inr (.inr (List.mem_map.mpr ⟨t, ht, rfl⟩))))

end

section
variable [Host] {rt : Runtime} {S : Nat} {sink : Sink} {j : SinkJob} {J : BitVec 64 → Prop}
  {H : DataMem → List (BitVec 64 × Nat)} {cx : Ctx} {p np units : BitVec 64} {uptr : Nat → BitVec 64}
  {N cut : Nat} {lh : LeafHasher} {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop}
  {first0 wt : Nat} {f : Nat} {xs : List K}

/-- **`atomicOnly`**: at a boundary of the call, where its precondition holds at the memory `M` (`CallF`) and `M`
represents the model (`sinkRep`), the sets hold no byte of an atomic word: no counter's (the header, the nodes, the
slices and the tables are apart from them, and the stack, the rows and the GOT slots from the job's bytes), and no
flag's (the flags' block is `Arena`'s, off the job's bytes `J`, and it is a live block of the heap, off the stack, the
rows and the GOT slots). -/
theorem merkle_atomicOnly (hL : Layout p np uptr N cut Arena Free) (hFb : ∀ q, InBuilder np uptr N cut q → ¬ Free q)
    (hJ : ∀ q, InRange p mbBytes q ∨ MerkleOwn p np units uptr N cut tabs q → J q) (hJA : ∀ q, J q → ¬ Arena q)
    (hJr : ∀ q, Hdr p q ∨ InBuilder np uptr N cut q ∨ MerkleRead p units N tabs q → J q)
    (hH : ∀ d, OnceDone p d → (flagsPtr p d, flagsLen p d) ∈ H d)
    (hHr : ∀ d d', (∀ q, Hdr p q → d'.get? q = d.get? q) → H d' = H d) {m0 : MachineData} {M : DataMem}
    {s : DataMem × (Claim → MLoc)} (hc : CallF rt S sink J H j f xs m0 M)
    (hrep : sinkRep cx p np units uptr N cut lh tabs Arena Free first0 wt J H M s) {b : Nat} {pc : Option AbsorbPc}
    {q : BitVec 64}
    (hq : merkleRd S p np units N cut tabs xs.length m0 b pc q ∨ merkleWr S p np N cut m0 b pc q) :
    ¬ InWords (merkleL p uptr N M) q := by
  obtain ⟨σ₀, hc, -⟩ := hc
  obtain ⟨⟨-, -, -, -, hgs, -⟩, -, -, -, -, -, -, hsJ, hJo, hHl, -, -, -, hrJ, hrH, hHS⟩ := hc
  obtain ⟨hI, x, hR, -, -⟩ := sinkRep_merkle hL hFb hJr hH hHr hrep
  have hq : merkleRd S p np units N cut tabs xs.length m0 b pc q := hq.elim id .inl
  -- the rows' and the GOT slots' bytes
  have hrows : InRange (reg m0 .rdx) (8 * xs.length) q → ¬ J q ∧ ¬ HeapAt H M q := fun h ↦ by
    have hk : (q - reg m0 .rdx).toNat < 8 * xs.length := h
    have e := eq_add_of_inRange h
    exact ⟨fun hj ↦ hrJ _ hk (by rw [e] at hj; exact hj),
      fun ⟨r, hr, hin⟩ ↦ hrH _ hk r hr (by rw [e] at hin; exact hin)⟩
  have hgot : (∃ l ∈ runtimeSyms, InRange (gotAddr l) 8 q) → ¬ J q ∧ ¬ HeapAt H M q := fun ⟨l, hl, h⟩ ↦ by
    have hk : (q - gotAddr l).toNat < 8 := h
    have e := eq_add_of_inRange h
    exact ⟨fun hj ↦ (hJo q hj).2 l hl _ hk (by rw [← e]; simp [InRange]),
      fun ⟨r, hr, hin⟩ ↦ hgs.2.1 r (hHl r hr) l hl _ hk (by rw [← e]; exact hin)⟩
  rintro ⟨a, ha, hin⟩
  rcases mem_merkleL.mp ha with ⟨j', u, hu, rfl⟩ | ⟨ho, k, hk, rfl⟩
  · -- a counter
    have hb : InBuilder np uptr N cut q := .inr ⟨j', u, hu, hin⟩
    have hj : J q := hJr q (.inr (.inl hb))
    have hnode : ¬ InNodes np N cut q := fun ⟨l, i, ht, h⟩ ↦ by
      have hk : (q - unitAddr uptr j' u).toNat < 8 := hin
      exact hL.unit_node l i j' u ht hu _ hk (by rw [← eq_add_of_inRange hin]; exact h)
    have hhdr : ¬ InRange p mbBytes q := fun h ↦
      (hL.hdr (q - p).toNat h).1 (by rw [← eq_add_of_inRange h]; exact hb)
    obtain ⟨h1, h2⟩ := unit_not_ro hI hu hin
    rcases hq with (h | ⟨-, h⟩ | ⟨-, h⟩) | ⟨-, h⟩ | h | h | h | h | ⟨l, hl, h⟩
    · exact hsJ q h hj
    · exact hhdr (once_hdr h)
    · exact hnode h
    · exact hnode h
    · exact hhdr h
    · exact h1 h
    · exact h2 h
    · exact (hrows h).1 hj
    · refine (hgot ⟨l, ?_, h⟩).1 hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> decide
  · -- a flag
    have e : q = flagsPtr p M + BitVec.ofNat 64 k := eq_of_sub_lt_one hin
    have hA : Arena q := by
      rw [e]
      exact (hR.2.2.2.1 ho).2.1 k hk
    have hheap : HeapAt H M q := ⟨_, hH M ho, by rw [e]; exact Runtime.inRange_add hk⟩
    rcases merkleRd_in hJ hq with h | h | h | h
    · exact hJA q h hA
    · obtain ⟨r, hr, hr'⟩ := hheap
      exact hHS r hr q hr' h
    · exact (hrows h).2 hheap
    · exact (hgot h).2 hheap

end

/-! ## The model's steps -/

section
variable {cx : Ctx} {p np : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {Arena Free : BitVec 64 → Prop}
  {a : BitVec 64} {J : BitVec 64 → Prop}

/-- **`placed`**: a step of the Merkle model writes only the job's bytes and its result's flags' block, keeps the
flags' block once allocated, and allocates it at `a`, only while there is none. -/
theorem merkle_placed (hL : Layout p np uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i))
    (hJ : ∀ q, HdrW p q ∨ InBuilder np uptr N cut q → J q) (c : Claim) (t : Nat) (s : DataMem × MLoc) :
    SameOutside s.1 (cstep cx p np uptr N cut Arena (fun _ ↦ a) c t s).1 (fun q ↦ J q ∨
        HeapAt (merkleHeap p) (cstep cx p np uptr N cut Arena (fun _ ↦ a) c t s).1 q) ∧
      (∀ q, HeapAt (merkleHeap p) s.1 q →
        HeapAt (merkleHeap p) (cstep cx p np uptr N cut Arena (fun _ ↦ a) c t s).1 q) ∧
      ∀ q, HeapAt (merkleHeap p) (cstep cx p np uptr N cut Arena (fun _ ↦ a) c t s).1 q →
        HeapAt (merkleHeap p) s.1 q ∨ (InRange a cx.G0 q ∧ ∀ q', ¬ HeapAt (merkleHeap p) s.1 q') := by
  have hfoot := cstep_footB hL hfa.2 c t s
  refine ⟨fun q hq ↦ hfoot q fun h ↦ h.elim (fun h ↦ hq (.inl (hJ q h))) fun h ↦
    hq (.inr (heapAt_merkleHeap.mpr h.1)), ?_⟩
  -- the step keeps the flags' block, or allocates it at `a`
  have key : FlagsBlk p (cstep cx p np uptr N cut Arena (fun _ ↦ a) c t s).1 = FlagsBlk p s.1 ∨
      (¬ OnceDone p s.1 ∧
        ∀ q, FlagsBlk p (cstep cx p np uptr N cut Arena (fun _ ↦ a) c t s).1 q → InRange a cx.G0 q) := by
    unfold cstep
    split
    · exact .inl (flagsBlk_congr (memStep_hdr hL _ _))
    · split
      · exact .inl rfl
      · rename_i hs
        have ht : t < cx.G0 := Nat.lt_of_not_le fun h ↦ hs (.inl h)
        dsimp only
        rw [flagsBlk_congr (memStep_hdr hL _ _)]
        by_cases ho : OnceDone p s.1
        · have h2 : FlagsIn p Arena s.1 ∧ flagsLen p s.1 = cx.G0 :=
            Classical.byContradiction fun h ↦ hs (.inr ⟨ho, .inr h⟩)
          refine .inl (flagsBlk_congr fun i hi ↦ ?_)
          rw [claimMem_eq, setFlag_hdr hL (by rw [preClaim_done ho]; exact h2.1.2 t (by rw [h2.2]; exact ht)) hi,
            preClaim_done ho]
        · refine .inr ⟨ho, fun q hq ↦ ?_⟩
          rw [claimMem_eq, flagsBlk_congr fun i hi ↦ setFlag_hdr hL
            (by rw [preClaim_new ho, initFlags_ptr]; exact hfa.2 t ht) hi, preClaim_new ho] at hq
          have := hq.2
          rwa [initFlags_ptr, initFlags_len] at this
  constructor
  · intro q hq
    rw [heapAt_merkleHeap] at hq ⊢
    rcases key with h | ⟨h, -⟩
    · rw [h]; exact hq
    · exact absurd hq.1 h
  · intro q hq
    rw [heapAt_merkleHeap] at hq ⊢
    rcases key with h | ⟨h, h'⟩
    · rw [h] at hq; exact .inl hq
    · exact .inr ⟨h' q hq, fun q' hq' ↦ h (heapAt_merkleHeap.mp hq').1⟩

end

end

#guard_axioms merkleL_job
#guard_axioms merkleL_in
#guard_axioms merkleL_aligned
#guard_axioms merkleO_aligned
#guard_axioms merkleO_once
#guard_axioms merkleWr_in
#guard_axioms merkleRd_in
#guard_axioms merkleSets_at
#guard_axioms merkleSets_loc
#guard_axioms merkle_atomicOnly
#guard_axioms merkle_placed

end ProverAsm.Commit.X64.Keep
