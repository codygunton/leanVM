module

public import ProverAsm.Runtime.X64.Worker.Meets

/-!
# A worker's entry can hold

`entry_ready`: one state meets `ThreadEntry` and `Ready` together, so the premises of `ThreadMeets` that `worker_meets`
uses are not contradictory: a named worker, number `1` of `2`, whose start block, closure and `Thread` are live blocks.
Every label has its place in one memory of `0x2000` bytes. The functions' places in the program (`Code`) are not part of
it: they need a host whose program is the pinned one.
-/

namespace ProverAsm.Runtime.Worker.Witness

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Worker ProverAsm.Runtime.Hrk

@[expose] public section

/-- The GOT slots that the runtime's do not cover. -/
def slotLabels : List Label :=
  ["pthread_key_create", "pthread_key_delete", "pthread_setspecific", "pthread_self", "pthread_setname_np",
    "__errno_location"].map gotLabel

/-- The image's tables, and the offsets of the thread-locals in their block. -/
def places : List (Label × Nat) :=
  [(dtorsKeyLabel, 0x900), (currentTlsIndexLabel, 0x920), (spawnHooksTlsIndexLabel, 0x930),
    (workerIdTlsIndexLabel, 0x940), (startVtableLabel, 0x960), (handleVtableLabel, 0x980), (currentDtpoffLabel, 0),
    (threadIdDtpoffLabel, 8), (spawnHooksDtpoffLabel, 0x10), (workerIdDtpoffLabel, 0x20), (inTaskDtpoffLabel, 0x28),
    (dtorsListDtpoffLabel, 0x58)]

/-- The labels' addresses: the runtime's GOT slots from `0`, the others from `0x800`, the functions at `0x3000`. -/
def place (l : Label) : Nat :=
  if l ∈ gotLabels then 8 * gotLabels.idxOf l
  else if l ∈ slotLabels then 0x800 + 8 * slotLabels.idxOf l
  else (places.lookup l).getD 0x3000

/-- The labels. -/
local instance (priority := high) labels : Kraken.Labels where
  label? l := some (Int64.ofNat (place l))

/-- The words that are not `0`, each an address, a size and a value: the vtables' calls; `SPAWN_HOOKS`' state and
`SCRATCH`'s pointer in the block at `0xA00`; the start block at `0xC00`; the `Thread` at `0xC40`, its name at `0xCE0`;
the closure at `0xC80`; the pool at `0xD00`, its array at `0xF60`. -/
def words : List (Nat × Nat × Nat) :=
  [(0x978, 8, 0x3000), (0x9A0, 8, 0x3000), (0xA18, 1, 1), (0xA40, 8, 0x40), (0xC00, 8, 0xC40), (0xC08, 8, 0xC80),
    (0xC10, 8, 0x960), (0xC40, 8, 2), (0xC58, 8, 0xCE0), (0xC60, 8, 2), (0xCA0, 8, 0xD00), (0xCA8, 8, 1),
    (0xCE0, 1, 0x70), (0xF40, 8, 0xF60), (0xF48, 8, 2), (0xF80, 4, 3)]

def byteAt (k : Nat) : UInt8 :=
  if k < 104 ∨ (0x800 ≤ k ∧ k < 0x830) then (if k % 8 = 1 then 0x30 else 0)
  else match words.find? fun w ↦ decide (w.1 ≤ k) && decide (k < w.1 + w.2.1) with
    | some w => UInt8.ofNat (w.2.2 / 256 ^ (k - w.1))
    | none => 0

/-- The memory: `0x2000` bytes from `0`. -/
def mem : DataMem := writeBytes ∅ 0#64 byteAt 0x2000

/-- The new thread's state: its first RSP `0x1508`, the start block in RDI. -/
def m : MachineData where
  regs := { rsp := 0x1508, rdi := 0xC00 }
  dmem := mem

/-- The runtime's memory: every byte from `0x10000`; the start block, the `Thread` and the closure are live. -/
def σ : RtState := ⟨fun p ↦ 0x10000 ≤ p.toNat, [(0xC00#64, 24), (0xC40#64, 48), (0xC80#64, 64)],
  fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩

/-- The runtime whose invariant says only that the state names no thread: in its own view a thread is not named. -/
def rt : Runtime where
  budget := 0
  current := 0
  pre _ := True
  Inv σ _ := σ.tls = fun _ ↦ 0
  inv_frame _ _ _ h _ := h
  inv_rec _ _ h i _ hi := absurd (congrFun h i) hi
  inv_tls _ _ _ h _ i hi := absurd (congrFun h i) hi

/-- The hand's own bytes, its read-only ones, its shared ones, and the new thread's memory, by address. -/
def ownL : List (BitVec 64 × Nat) := [(0xC00#64, 24), (0xF78#64, 12)]
def tabL : List (BitVec 64 × Nat) :=
  [(BitVec.ofNat 64 (place dtorsKeyLabel) + 8#64, 8), (BitVec.ofNat 64 (place currentTlsIndexLabel), 16),
    (BitVec.ofNat 64 (place spawnHooksTlsIndexLabel), 16), (BitVec.ofNat 64 (place workerIdTlsIndexLabel), 16),
    (BitVec.ofNat 64 (place startVtableLabel), 32), (BitVec.ofNat 64 (place handleVtableLabel), 40)] ++
  ["pthread_key_create", "pthread_key_delete", "pthread_setspecific", "pthread_self", "pthread_setname_np", "memcpy",
    "free", "__cxa_thread_atexit_impl", "syscall", "__errno_location"].map
      fun l ↦ (BitVec.ofNat 64 (place (gotLabel l)), 8)
def roL : List (BitVec 64 × Nat) := [(0xC80#64, 64), (0xC50#64, 24), (0xCE0#64, 2), (0xF40#64, 16)] ++ tabL
def atomL : List (BitVec 64 × Nat) := [(0xC40#64, 8), (0x900#64, 8)]
def cellL : List (BitVec 64 × Nat) :=
  [(0xA00#64, 8), (0xA08#64, 8), (0xA10#64, 16), (0xA20#64, 8), (0xA28#64, 1), (0xA30#64, 40),
    (0xA58#64, 32)]
def thrL : List (BitVec 64 × Nat) := cellL ++ [(0x12E0#64, 560)]

/-- No range of `A` meets one of `B`. -/
def offAll (A B : List (BitVec 64 × Nat)) : Bool :=
  A.all fun a ↦ B.all fun b ↦ decide (a.1.toNat + a.2 ≤ b.1.toNat) || decide (b.1.toNat + b.2 ≤ a.1.toNat)

/-- The ranges lie in `[lo, hi)`. -/
def within (lo hi : Nat) (A : List (BitVec 64 × Nat)) : Bool :=
  A.all fun a ↦ decide (lo ≤ a.1.toNat) && decide (a.1.toNat + a.2 ≤ hi)

theorem label_at (l : Label) : (Kraken.label! l).toBitVec = BitVec.ofNat 64 (place l) := by
  rw [Kraken.Labels.label!_of_label? (a := Int64.ofNat (place l)) rfl]
  rfl

theorem addr_at (l : Label) : addrOf l = BitVec.ofNat 64 (place l) := label_at l

theorem got_at (l : Label) : gotAddr l = BitVec.ofNat 64 (place (gotLabel l)) := label_at _

theorem within_nat {lo hi : Nat} {A : List (BitVec 64 × Nat)} (h : within lo hi A = true) (hh : hi ≤ 2 ^ 64)
    {q : BitVec 64} (hq : InWords A q) : ∃ a ∈ A, a.1.toNat ≤ q.toNat ∧ q.toNat < a.1.toNat + a.2 ∧
      lo ≤ q.toNat ∧ q.toNat < hi := by
  obtain ⟨a, ha, hq⟩ := hq
  have h1 := List.all_eq_true.mp h a ha
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  rw [Sym.inRange_iff (by omega)] at hq
  exact ⟨a, ha, hq.1, hq.2, by omega, by omega⟩

theorem off {A B : List (BitVec 64 × Nat)} (h : offAll A B = true) (hA : within 0 0x2000 A = true)
    (hB : within 0 0x2000 B = true) {q : BitVec 64} (h1 : InWords A q) (h2 : InWords B q) : False := by
  obtain ⟨a, ha, h3, h4, -⟩ := within_nat hA (by decide) h1
  obtain ⟨b, hb, h5, h6, -⟩ := within_nat hB (by decide) h2
  have := List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  omega

theorem mem_get {p : BitVec 64} (h : p.toNat < 0x2000) : mem.get? p = some (byteAt p.toNat) := by
  have e : (p - 0#64).toNat = p.toNat := by rw [BitVec.sub_zero]
  rw [mem, get?_writeBytes _ _ _ _ _ (by decide), e, ite_eq_left h]

theorem mapped {a : BitVec 64} {n : Nat} (h : a.toNat + n ≤ 0x2000) : Mapped mem a n := fun i hi ↦ by
  rw [mem_get (by rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega)]
  rfl

theorem word {a : BitVec 64} {n v : Nat} (ha : a.toNat + n ≤ 0x2000) (hv : v < 256 ^ n)
    (h : ∀ i < n, byteAt (a.toNat + i) = UInt8.ofNat (v / 256 ^ i)) : WordAt mem a n v :=
  wordAt_of_digits hv fun i hi ↦ by
    have e : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := Sym.toNat_add_ofNat _ _ (by omega)
    rw [mem_get (by omega), e, h i hi]

theorem addr_word {a : BitVec 64} {v : Nat} (h : WordAt mem a 8 v) : wordAddr mem a = BitVec.ofNat 64 v := by
  rw [wordAddr, h.2]

/-! ## The places -/

theorem t_eq : tOf 0xC00#64 mem = 0xC40#64 := addr_word (word (by decide) (by decide) (by decide +kernel))
theorem clo_eq : cloOf 0xC00#64 mem = 0xC80#64 :=
  addr_word (a := 0xC00#64 + 8#64) (word (by decide) (by decide) (by decide +kernel))
theorem pool_eq : poolOf 0xC00#64 mem = 0xD00#64 := by
  rw [poolOf, clo_eq]
  exact addr_word (a := 0xC80#64 + 32#64) (word (by decide) (by decide) (by decide +kernel))
theorem num_eq : numOf 0xC00#64 mem = 1#64 := by
  rw [numOf, clo_eq]
  exact addr_word (a := 0xC80#64 + 40#64) (word (by decide) (by decide) (by decide +kernel))
theorem arr_eq : arrOf 0xC00#64 mem = 0xF60#64 := by
  rw [arrOf, pool_eq]
  exact addr_word (a := 0xD00#64 + BitVec.ofNat 64 poolWorkers) (word (by decide) (by decide) (by decide +kernel))
theorem entry_eq : entryOf 0xC00#64 mem = 0xF78#64 := by
  rw [entryOf, arr_eq, num_eq]
  decide
theorem name_eq : nameOf 0xC00#64 mem = 0xCE0#64 := by
  rw [nameOf, t_eq]
  exact addr_word (a := 0xC40#64 + 24#64) (word (by decide) (by decide) (by decide +kernel))
theorem size_eq : wordOf mem (0xC40#64 + 32#64) 8 = 2 :=
  (word (a := 0xC40#64 + 32#64) (n := 8) (by decide) (by decide) (by decide +kernel)).2
theorem len_eq : wordOf mem (0xD00#64 + 584#64) 8 = 2 :=
  (word (a := 0xD00#64 + 584#64) (n := 8) (by decide) (by decide) (by decide +kernel)).2

theorem tab_eq : startTables = tabL := by
  unfold startTables tabL
  simp only [addr_at, got_at]

theorem own_eq : (workerHand 1 0xC00#64 mem).own = InWords ownL := by
  show InWords [(0xC00#64, 24), (entryOf 0xC00#64 mem, 12)] = _
  rw [entry_eq]
  rfl

theorem ro_eq : (workerHand 1 0xC00#64 mem).ro = InWords roL := by
  show InWords ([(cloOf 0xC00#64 mem, 64), (tOf 0xC00#64 mem + 16#64, 24),
    (nameOf 0xC00#64 mem, wordOf mem (tOf 0xC00#64 mem + 32#64) 8),
    (poolOf 0xC00#64 mem + BitVec.ofNat 64 poolWorkers, 16)] ++ startTables) = _
  rw [clo_eq, t_eq, name_eq, pool_eq, size_eq, tab_eq]
  rfl

theorem key_eq : addrOf dtorsKeyLabel = 0x900#64 := by
  rw [addr_at, show place dtorsKeyLabel = 0x900 by decide +kernel]

theorem atom_eq : (workerHand 1 0xC00#64 mem).atom = InWords atomL := by
  show InWords [(tOf 0xC00#64 mem, 8), (addrOf dtorsKeyLabel, 8)] = _
  rw [t_eq, key_eq]
  rfl

theorem cells_eq : tlsCells 0xA00#64 0x30 = cellL := by
  unfold tlsCells spawnHooksCell
  simp only [addr_at]
  rw [show place currentDtpoffLabel = 0 by decide +kernel, show place threadIdDtpoffLabel = 8 by decide +kernel,
    show place spawnHooksDtpoffLabel = 0x10 by decide +kernel, show place workerIdDtpoffLabel = 0x20 by decide +kernel,
    show place inTaskDtpoffLabel = 0x28 by decide +kernel, show place dtorsListDtpoffLabel = 0x58 by decide +kernel]
  rfl

theorem thr_of {q : BitVec 64} (h : ThreadMem 0xA00#64 0x30 0x1508#64 552 q) : InWords thrL q := by
  unfold ThreadMem at h
  rw [cells_eq] at h
  rcases h with ⟨r, hr, hq⟩ | h
  · exact ⟨r, List.mem_append_left _ hr, hq⟩
  · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), h⟩

/-! ## The runtime -/

theorem got_place : ∀ l ∈ runtimeSyms,
    place (gotLabel l) = 8 * runtimeSyms.idxOf l ∧ runtimeSyms.idxOf l < 13 ∧ place l = 0x3000 := by
  decide +kernel

theorem got_nat {l : Label} (h : l ∈ runtimeSyms) : (gotAddr l).toNat = 8 * runtimeSyms.idxOf l := by
  have hl := got_place l h
  rw [got_at, hl.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem got_byte {l : Label} (h : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    (gotAddr l + BitVec.ofNat 64 i).toNat = 8 * runtimeSyms.idxOf l + i := by
  have hl := got_place l h
  rw [Sym.toNat_add_ofNat _ _ (by rw [got_nat h]; omega), got_nat h]

theorem gotApart_of {a : BitVec 64} {n : Nat} (h1 : 104 ≤ a.toNat) (h2 : a.toNat + n ≤ 2 ^ 64) : GotApart a n :=
  fun l hl i hi hin ↦ by
    have := (got_place l hl).2.1
    rw [Sym.inRange_iff h2, got_byte hl hi] at hin
    omega

theorem rtAt : RtAt rt σ mem := by
  have hl : ∀ b ∈ σ.live, 0xC00 ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ 0xCC0 ∧ 0 < b.2 := by decide +kernel
  refine ⟨rfl, ⟨fun b hb i hi ho ↦ ?_, ?_, fun b hb ↦ ?_⟩, fun l hl ↦ ⟨?_, ?_, fun i hi ho ↦ ?_⟩, fun b hb ↦ ?_,
    gotPairwise_of (base := 0) fun l hl ↦ by rw [got_nat hl, Nat.zero_add]⟩
  · have := hl b hb
    change 0x10000 ≤ (b.1 + BitVec.ofNat 64 i).toNat at ho
    rw [Sym.toNat_add_ofNat _ _ (by omega)] at ho
    omega
  · unfold LiveDisjoint Apart σ
    decide +kernel
  · have := hl b hb
    refine ⟨mapped (by omega), by unfold NoWrap; omega, fun h0 ↦ ?_, by omega, by omega, by omega⟩
    rw [h0] at this
    simp at this
  · have h := (got_place l hl).2.1
    rw [label_at, (got_place l hl).2.2]
    refine word (by rw [got_nat hl]; omega) (by decide) fun i hi ↦ ?_
    rw [got_nat hl]
    have hb : ∀ j < 13, ∀ i < 8, byteAt (8 * j + i) = UInt8.ofNat ((BitVec.ofNat 64 0x3000).toNat / 256 ^ i) := by
      decide +kernel
    exact hb _ h i hi
  · have := (got_place l hl).2.1
    unfold NoWrap
    rw [got_nat hl]
    omega
  · have := (got_place l hl).2.1
    change 0x10000 ≤ (gotAddr l + BitVec.ofNat 64 i).toNat at ho
    rw [got_byte hl hi] at ho
    omega
  · have := hl b hb
    exact gotApart_of (by omega) (by omega)

/-! ## The entry -/

/-- A word of the image's tables, at the label `l`. -/
theorem table {l : Label} {o n v : Nat} (h : place l + o + n ≤ 0x2000) (hv : v < 256 ^ n)
    (hb : ∀ i < n, byteAt (place l + o + i) = UInt8.ofNat (v / 256 ^ i)) :
    WordAt mem (addrOf l + BitVec.ofNat 64 o) n v := by
  have e : (addrOf l + BitVec.ofNat 64 o).toNat = place l + o := by
    rw [addr_at, Sym.toNat_add_ofNat _ _ (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
    omega
  exact word (by omega) hv fun i hi ↦ by rw [e]; exact hb i hi

theorem entry : ThreadEntry rt 552 0x30 0xA00#64 0x1508#64 0xC00#64 σ m := by
  have hc : ∀ r ∈ cellL, 0xA00 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0xA78 := by decide +kernel
  refine ⟨by decide, rfl, rfl, by decide, rfl, by decide, by decide, ⟨fun r hr ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun r hr ↦ ?_, fun q hq ↦ ?_, rtAt⟩
  · have := hc r (cells_eq ▸ hr)
    exact ⟨mapped (by omega), by unfold NoWrap; omega⟩
  · rw [cells_eq]
    unfold Apart
    decide +kernel
  · rw [addr_at, show place currentDtpoffLabel = 0 by decide +kernel]
    exact word (by decide) (by decide) (by decide +kernel)
  · rw [addr_at, show place threadIdDtpoffLabel = 8 by decide +kernel]
    exact word (by decide) (by decide) (by decide +kernel)
  · rw [spawnHooksCell, addr_at, show place spawnHooksDtpoffLabel = 0x10 by decide +kernel]
    exact word (by decide) (by decide) (by decide +kernel)
  · rw [spawnHooksCell, addr_at, show place spawnHooksDtpoffLabel = 0x10 by decide +kernel]
    exact word (by decide) (by decide) (by decide +kernel)
  · rw [addr_at, show place workerIdDtpoffLabel = 0x20 by decide +kernel]
    exact word (by decide) (by decide) (by decide +kernel)
  · rw [addr_at, show place inTaskDtpoffLabel = 0x28 by decide +kernel]
    exact word (by decide) (by decide) (by decide +kernel)
  · exact ⟨word (by decide) (by decide) (by decide +kernel), word (by decide) (by decide) (by decide +kernel),
      word (by decide) (by decide) (by decide +kernel),
      ⟨0, word (by decide) (by decide) (by decide +kernel), Nat.le_refl _⟩,
      ⟨0, word (by decide) (by decide) (by decide +kernel), .inl rfl⟩, by decide, by unfold NoWrap; decide,
      mapped (by decide), mapped (by decide), by unfold NoWrap; decide⟩
  · have := hc r (cells_eq ▸ hr)
    refine .inl ?_
    show _ ≤ (0x1508#64 - BitVec.ofNat 64 552).toNat
    rw [show (0x1508#64 - BitVec.ofNat 64 552).toNat = 0x12E0 by decide]
    omega
  · obtain ⟨-, -, -, -, -, h1⟩ := within_nat (lo := 104) (hi := 0x2000) (by decide +kernel) (by decide) (thr_of hq)
    refine ⟨by show (mem.get? q).isSome = true; rw [mem_get h1]; rfl, fun ho ↦ ?_⟩
    change 0x10000 ≤ q.toNat at ho
    omega

theorem ready : Ready 1 552 0x30 0xA00#64 0x1508#64 0xC00#64 σ mem := by
  have hown : ∀ {q}, InWords ownL q → 104 ≤ q.toNat ∧ q.toNat < 0x2000 := fun hq ↦
    (within_nat (lo := 104) (by decide +kernel) (by decide) hq).elim fun _ h ↦ h.2.2.2
  have hro : ∀ {q}, InWords roL q → 0 ≤ q.toNat ∧ q.toNat < 0x2000 := fun hq ↦
    (within_nat (by decide +kernel) (by decide) hq).elim fun _ h ↦ h.2.2.2
  have hat : ∀ {q}, InWords atomL q → 104 ≤ q.toNat ∧ q.toNat < 0x2000 := fun hq ↦
    (within_nat (lo := 104) (by decide +kernel) (by decide) hq).elim fun _ h ↦ h.2.2.2
  have hthr : ∀ {q}, InWords thrL q → 104 ≤ q.toNat ∧ q.toNat < 0x2000 := fun hq ↦
    (within_nat (lo := 104) (by decide +kernel) (by decide) hq).elim fun _ h ↦ h.2.2.2
  have hmem : ∀ {q : BitVec 64}, q.toNat < 0x2000 → (mem.get? q).isSome ∧ ¬ σ.own q := fun hq ↦
    ⟨by rw [mem_get hq]; rfl, fun ho ↦ by change 0x10000 ≤ _ at ho; omega⟩
  have hnw : ∀ r ∈ tabL, r.1.toNat + r.2 ≤ 2 ^ 64 := by decide +kernel
  refine {
    live := List.mem_cons_self ..
    vt := ?_, clo := ?_, count := ?_, once := ?_, num := ?_, name := ?_, shim := ?_, handle := ?_, slot := ?_, tls := ?_
    mem := fun q hq ↦ ?_, thr := fun q hq ↦ ?_, ro := fun q hq ↦ ?_, atom := fun q hq hq' ↦ ?_, got := fun q hq ↦ ?_
    slotOff := fun q hq hq' ↦ ?_, own_apart := ?_, atom_apart := ?_, align := ?_, t_pos := ?_, wrap := ?_ }
  · rw [addr_at, show place startVtableLabel = 0x960 by decide +kernel]
    exact word (by decide) (by decide) (by decide +kernel)
  · rw [clo_eq]
    exact ⟨word (by decide) (by decide) (by decide +kernel), word (by decide) (by decide) (by decide +kernel),
      word (by decide) (by decide) (by decide +kernel)⟩
  · rw [t_eq]; exact word (by decide) (by decide) (by decide +kernel)
  · rw [entry_eq]; exact word (by decide) (by decide) (by decide +kernel)
  · rw [num_eq, pool_eq, len_eq]; decide
  · rw [t_eq, size_eq]; exact fun _ ↦ by decide
  · rw [label_at, show place startCallLabel = 0x3000 by decide +kernel]
    exact table (o := 24) (by decide +kernel) (by decide) (by decide +kernel)
  · rw [label_at, show place handleClosureLabel = 0x3000 by decide +kernel]
    exact table (o := 32) (by decide +kernel) (by decide) (by decide +kernel)
  · have hp : ∀ l ∈ Start.slots ++ ["pthread_key_create", "pthread_key_delete"], place l = 0x3000 ∧
        place (gotLabel l) + 8 ≤ 0x2000 ∧
        ∀ i < 8, byteAt (place (gotLabel l) + i) = UInt8.ofNat (0x3000 / 256 ^ i) := by
      decide +kernel
    intro l hl
    obtain ⟨h1, h2, h3⟩ := hp l hl
    have e : (gotAddr l).toNat = place (gotLabel l) := by
      rw [got_at, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [label_at, h1]
    exact word (by omega) (by decide) fun i hi ↦ by rw [e]; exact h3 i hi
  · have hp : ∀ l ∈ [currentTlsIndexLabel, spawnHooksTlsIndexLabel, workerIdTlsIndexLabel],
        place l + 8 + 8 ≤ 0x2000 ∧ ∀ i < 8, byteAt (place l + 8 + i) = UInt8.ofNat (0 / 256 ^ i) := by
      decide +kernel
    exact fun l hl ↦ table (o := 8) (hp l hl).1 (by decide) (hp l hl).2
  · rw [own_eq, ro_eq, atom_eq] at hq
    have h1 : q.toNat < 0x2000 := by
      rcases hq with hq | hq | hq
      · exact (hown hq).2
      · exact (hro hq).2
      · exact (hat hq).2
    refine ⟨(hmem h1).1, (hmem h1).2, fun h' ↦ ?_⟩
    have h' := thr_of h'
    rcases hq with hq | hq | hq
    · exact off (by decide +kernel) (by decide +kernel) (by decide +kernel) hq h'
    · exact off (by decide +kernel) (by decide +kernel) (by decide +kernel) hq h'
    · exact off (by decide +kernel) (by decide +kernel) (by decide +kernel) hq h'
  · have := hthr (thr_of hq)
    exact gotApart_of this.1 (by omega)
  · rw [own_eq] at hq
    rw [ro_eq, atom_eq]
    exact ⟨off (by decide +kernel) (by decide +kernel) (by decide +kernel) hq,
      off (by decide +kernel) (by decide +kernel) (by decide +kernel) hq⟩
  · rw [ro_eq] at hq
    rw [atom_eq] at hq'
    exact off (by decide +kernel) (by decide +kernel) (by decide +kernel) hq hq'
  · rw [own_eq, atom_eq] at hq
    have : 104 ≤ q.toNat ∧ q.toNat < 0x2000 := hq.elim hown hat
    exact gotApart_of this.1 (by omega)
  · rw [ro_eq] at hq
    have h1 : InWords [(BitVec.ofNat 64 (place (gotLabel "__tls_get_addr")), 8)] q :=
      ⟨_, List.mem_singleton_self _, got_at _ ▸ hq'⟩
    exact off (by decide +kernel) (by decide +kernel) (by decide +kernel) hq h1
  · rw [entry_eq]; unfold Apart; decide
  · rw [t_eq, key_eq]; unfold Apart; decide
  · rw [t_eq, key_eq]; decide
  · rw [t_eq]; decide
  · rw [entry_eq, clo_eq, pool_eq, name_eq, t_eq, size_eq, tab_eq]
    exact ⟨by unfold NoWrap; decide, by unfold NoWrap; decide, by unfold NoWrap; decide, by unfold NoWrap; decide, hnw⟩

/-- **The premises of a worker's start can hold together.** -/
theorem entry_ready : ThreadEntry rt 552 0x30 0xA00#64 0x1508#64 0xC00#64 σ m ∧
    Ready 1 552 0x30 0xA00#64 0x1508#64 0xC00#64 σ m.dmem := ⟨entry, ready⟩

end

end ProverAsm.Runtime.Worker.Witness
