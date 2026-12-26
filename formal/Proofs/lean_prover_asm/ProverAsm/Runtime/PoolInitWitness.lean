module

public import Bridge.ProverAsm.Statement.Runtime
public import ProverAsm.Runtime.StdStatics
public import Elf.X64.Sym.Run

/-!
# The entry of `POOL`'s setup can hold with workers to spawn

`poolInitPre`: one state meets `PoolInitPre` with three threads, so with std's private statics placed (`StdReady`)
and usable (`StdUsable`), `TOPOLOGY`, `POOL`, `GLOBAL_PANIC_COUNT` and the `Once` vtable apart (`PoolInitSep`). The
labels here are at different addresses, unlike those of `ProverAsm.Runtime.Witness`. The contract itself needs a host
whose code meets it: `ProverAsm.Runtime.LibcWitness` has one.
-/

namespace ProverAsm.Runtime.PoolInitWitness

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

@[expose] public section

/-- The labels of the GOT slots of `PoolSlots`. -/
def slotLabels : List Label := (poolLibcSyms ++ workerLibcSyms).map gotLabel

/-- The places of `poolConsts`, and of the tables of `workerConsts`. -/
def constPlaces : List (Label × Nat) :=
  [(".LCPI593_0", 0x2100), (".LCPI1071_0", 0x2110), (poolNameTemplateLabel, 0x2120), (minStackNameLabel, 0x2140),
    (".Lanon.0f363c1c2085502831f1e7e323c26323.194", 0x2200), (".Lanon.0f363c1c2085502831f1e7e323c26323.199", 0x2300),
    (topoStrWriteTable, 0x2400), (currentTlsIndexLabel, 0x2420), (workerIdTlsIndexLabel, 0x2430),
    (startVtableLabel, 0x2440), (handleVtableLabel, 0x2460)]

/-- The labels' addresses: the `j`-th GOT slot at `8 j`, each static at its own place, `SPAWN_HOOKS`' offset `0x40`,
its `tls_index` at `0x1610`, `__errno_location`'s GOT slot at `0x1600`, the slots of `slotLabels` from `0x1800`,
the constants from `0x2100` (`constPlaces`), every function at `0x3000`. -/
def place (l : Label) : Nat :=
  if l ∈ gotLabels then 8 * gotLabels.idxOf l
  else if l = topologyLabel then 0x1000
  else if l = poolLabel then 0x1100
  else if l = globalPanicCountLabel then 0x1200
  else if l = poolOnceVtableLabel then 0x1300
  else if l = spawnMinLabel then 0x1400
  else if l = threadIdCounterLabel then 0x1408
  else if l = minStackDlsymLabel then 0x1410
  else if l = envLockLabel then 0x1418
  else if l = statxStateLabel then 0x1424
  else if l = dtorsKeyLabel then 0x1428
  else if l = spawnHooksTlsIndexLabel then 0x1610
  else if l = spawnHooksDtpoffLabel then 0x40
  else if l = gotLabel "__errno_location" then 0x1600
  else if l ∈ slotLabels then 0x1800 + 8 * slotLabels.idxOf l
  else (constPlaces.lookup l).getD 0x3000

/-- The labels. -/
local instance (priority := high) labels : Kraken.Labels where
  label? l := some (Int64.ofNat (place l))

/-- The byte at `k`: the GOT's 13 slots and the 14 of `slotLabels` each hold `0x3000`; `TOPOLOGY` has no performance
worker and `3` efficiency workers, complete; `POOL`'s `Once` word is `3`; the vtable's `call_mut` slot holds
`0x3000`; `min_stack_size`'s
`DLSYM` and `SPAWN_HOOKS`' state byte are `1`; the constants hold their bytes, `String`'s table
`0x3000` at `24`, the workers' vtables at `24` and `32`, `__errno_location`'s slot too;
every other byte is `0`. -/
def byteAt (k : Nat) : UInt8 :=
  if k < 104 ∨ (0x1800 ≤ k ∧ k < 0x1870) then (if k % 8 = 1 then 0x30 else 0)
  else if k = 0x1008 ∨ k = 0x1108 then 3
  else if k = 0x1321 then 0x30
  else if k = 0x1410 ∨ k = 0x1548 then 1
  else if 0x2120 ≤ k ∧ k < 0x212c then poolNameTemplate.getD (k - 0x2120) 0
  else if 0x2140 ≤ k ∧ k < 0x2157 then minStackName.getD (k - 0x2140) 0
  else if 0x2200 ≤ k ∧ k < 0x22c8 then topoDigits.getD (k - 0x2200) 0
  else if 0x2300 ≤ k ∧ k < 0x2400 then topoUtf8Widths.getD (k - 0x2300) 0
  else if k = 0x2419 ∨ k = 0x2459 ∨ k = 0x2481 ∨ k = 0x1601 then 0x30
  else 0

/-- The memory: `0x3000` bytes from `0`. -/
def mem : DataMem := writeBytes ∅ 0#64 byteAt 0x3000

/-- The state: RSP at `0x2008`. -/
def m : MachineData where
  regs := { rsp := 0x2008 }
  dmem := mem

/-- The runtime's memory: every byte from `0x10000`; no live block. -/
def σ : RtState := ⟨fun p ↦ 0x10000 ≤ p.toNat, []⟩

/-- The runtime whose invariant always holds. -/
def rt : Runtime := ⟨fun _ _ ↦ True, fun _ _ _ _ _ ↦ trivial⟩

theorem rsp_m : rspOf m = 0x2008#64 := rfl

theorem label_eq {l : Label} {a : Nat} (h : place l = a) : (Kraken.label! l).toBitVec = BitVec.ofNat 64 a := by
  rw [Kraken.Labels.label!_of_label? (a := Int64.ofNat (place l)) rfl, h]
  rfl

theorem topo_at : addrOf topologyLabel = 0x1000#64 := label_eq (by decide +kernel)
theorem pool_at : addrOf poolLabel = 0x1100#64 := label_eq (by decide +kernel)
theorem panic_at : addrOf globalPanicCountLabel = 0x1200#64 := label_eq (by decide +kernel)
theorem vtable_at : addrOf poolOnceVtableLabel = 0x1300#64 := label_eq (by decide +kernel)
theorem closure_at : (Kraken.label! poolOnceClosureLabel).toBitVec = 0x3000#64 := label_eq (by decide +kernel)
theorem dlsym_at : addrOf minStackDlsymLabel = 0x1410#64 := label_eq (by decide +kernel)
theorem env_at : addrOf envLockLabel = 0x1418#64 := label_eq (by decide +kernel)
theorem errno_at : gotAddr "__errno_location" = 0x1600#64 := label_eq (by decide +kernel)
theorem hooks_at : spawnHooksCell 0x1500#64 = 0x1540#64 := by
  rw [spawnHooksCell, label_eq (l := spawnHooksDtpoffLabel) (a := 0x40) (by decide +kernel)]
  rfl

theorem got_place : ∀ l ∈ runtimeSyms,
    place (gotLabel l) = 8 * runtimeSyms.idxOf l ∧ runtimeSyms.idxOf l < 13 ∧ place l = 0x3000 := by
  decide +kernel

theorem got_nat {l : Label} (h : l ∈ runtimeSyms) : (gotAddr l).toNat = 8 * runtimeSyms.idxOf l := by
  have hl := got_place l h
  rw [gotAddr, label_eq hl.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem got_byte_nat {l : Label} (h : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    (gotAddr l + BitVec.ofNat 64 i).toNat = 8 * runtimeSyms.idxOf l + i := by
  have hl := got_place l h
  rw [toNat_add_ofNat _ _ (by rw [got_nat h]; omega), got_nat h]

theorem mem_get {p : BitVec 64} (h : p.toNat < 0x3000) : mem.get? p = some (byteAt p.toNat) := by
  have e : (p - 0#64).toNat = p.toNat := by rw [BitVec.sub_zero]
  rw [mem, get?_writeBytes _ _ _ _ _ (by decide), e, ite_eq_left h]

theorem mapped {a : BitVec 64} {n : Nat} (h : a.toNat + n ≤ 0x3000) : Mapped mem a n := fun i hi ↦ by
  rw [mem_get (by rw [toNat_add_ofNat _ _ (by omega)]; omega)]
  rfl

theorem word {a : BitVec 64} {n v : Nat} (ha : a.toNat + n ≤ 0x3000) (hv : v < 256 ^ n)
    (h : ∀ i < n, byteAt (a.toNat + i) = UInt8.ofNat (v / 256 ^ i)) : WordAt mem a n v :=
  wordAt_of_digits hv fun i hi ↦ by
    have e : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := toNat_add_ofNat _ _ (by omega)
    rw [mem_get (by omega), e, h i hi]

theorem bytes {a : BitVec 64} {bs : List UInt8} (ha : a.toNat + bs.length ≤ 0x3000)
    (h : ∀ i (hi : i < bs.length), byteAt (a.toNat + i) = bs[i]) : BytesAt mem a bs := fun i hi ↦ by
  have e : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := toNat_add_ofNat _ _ (by omega)
  rw [mem_get (by omega), e, h i hi]

/-- The bytes past the GOT are apart from it. -/
theorem gotApart_of {a : BitVec 64} {n : Nat} (h1 : 104 ≤ a.toNat) (h2 : a.toNat + n ≤ 2 ^ 64) : GotApart a n :=
  fun l hl i hi hin ↦ by
    have := (got_place l hl).2.1
    rw [inRange_iff h2, got_byte_nat hl hi] at hin
    omega

/-- The stack: `16` bytes and the return address. -/
theorem stack_iff {p : BitVec 64} : scratchRet m 16 p ↔ 0x1FF8 ≤ p.toNat ∧ p.toNat < 0x2010 := by
  show InRange (0x2008#64 - 16#64) (16 + 8) p ↔ _
  rw [inRange_iff (by decide)]
  exact Iff.rfl

theorem gotSlots : GotSlots σ mem := by
  refine ⟨fun l hl ↦ ⟨?_, ?_, fun i hi ho ↦ ?_⟩, fun _ hb ↦ (nomatch hb),
    gotPairwise_of (base := 0) fun l hl ↦ by rw [got_nat hl, Nat.zero_add]⟩
  · have h := (got_place l hl).2.1
    rw [label_eq (got_place l hl).2.2]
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
    rw [got_byte_nat hl hi] at ho
    omega

theorem rtPre : RtPre rt 16 σ m := by
  refine ⟨⟨by rw [rsp_m]; decide, by rw [rsp_m]; decide, mapped (by rw [rsp_m]; decide)⟩, trivial,
    ⟨fun _ hb ↦ (nomatch hb), List.Pairwise.nil, fun _ hb ↦ (nomatch hb)⟩, fun p hp ho ↦ ?_, gotSlots, fun l hl i hi hp ↦ ?_⟩
  · have := stack_iff.mp hp
    change 0x10000 ≤ p.toNat at ho
    omega
  · have h2 := stack_iff.mp hp
    have := (got_place l hl).2.1
    rw [got_byte_nat hl hi] at h2
    omega

/-- std's private statics, at their places. -/
theorem statics : stdStatics 0x1500#64 = [(0x1400#64, 8), (0x1408#64, 8), (0x1410#64, 8), (0x1418#64, 12),
    (0x1424#64, 1), (0x1428#64, 8), (0x1540#64, 16)] := by
  rw [stdStatics, dlsym_at, env_at, hooks_at,
    show addrOf spawnMinLabel = 0x1400#64 from label_eq (by decide +kernel),
    show addrOf threadIdCounterLabel = 0x1408#64 from label_eq (by decide +kernel),
    show addrOf statxStateLabel = 0x1424#64 from label_eq (by decide +kernel),
    show addrOf dtorsKeyLabel = 0x1428#64 from label_eq (by decide +kernel)]

/-- Each lies between `0x1400` and `0x1550`. -/
theorem statics_in : ∀ r ∈ stdStatics 0x1500#64, 0x1400 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x1550 := by
  rw [statics]
  decide +kernel

theorem stdIdle : StdIdle 0x1500#64 mem := by
  refine ⟨?_, ?_, ?_, 1, Nat.le_refl _, ?_⟩
  · rw [env_at]; exact word (by decide) (by decide) (by decide +kernel)
  · rw [dlsym_at]; exact word (by decide) (by decide) (by decide +kernel)
  · rw [hooks_at]; exact word (by decide) (by decide) (by decide +kernel)
  · rw [hooks_at]; exact word (by decide) (by decide) (by decide +kernel)

theorem stdReady : StdReady 16 σ 0x1500#64 (fun p ↦ InRange (addrOf poolLabel) 16 p ∨
    InRange (addrOf topologyLabel) topoBytes p ∨ InRange (addrOf globalPanicCountLabel) 8 p ∨
    InRange (addrOf poolOnceVtableLabel + 32#64) 8 p) m := by
  refine ⟨fun r hr ↦ ?_, ?_, fun p ⟨r, hr, hin⟩ ↦ ?_⟩
  · have := statics_in r hr
    exact ⟨mapped (by omega), by unfold NoWrap; omega, gotApart_of (by omega) (by omega)⟩
  · rw [statics]
    unfold Apart
    decide +kernel
  · have hr' := statics_in r hr
    rw [inRange_iff (by omega)] at hin
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · have := stack_iff.mp h
      omega
    · change 0x10000 ≤ p.toNat at h
      omega
    · rw [pool_at, topo_at, panic_at, vtable_at] at h
      rcases h with h | h | h | h <;> rw [inRange_iff (by decide)] at h <;> simp [topoBytes] at h <;> omega

theorem spawnHooksIndex : SpawnHooksIndex 16 σ 0x1500#64 m := by
  have hi : addrOf spawnHooksTlsIndexLabel = 0x1610#64 := label_eq (by decide +kernel)
  unfold SpawnHooksIndex
  rw [hi]
  refine ⟨mapped (by decide), by unfold NoWrap; decide, word (by decide) (by decide) (by decide +kernel),
    fun q hq ↦ ⟨fun h ↦ ?_, fun h ↦ ?_, fun ⟨r, hr, hin⟩ ↦ ?_, fun h ↦ ?_⟩⟩ <;> rw [inRange_iff (by decide)] at hq
  · have := stack_iff.mp h
    simp at hq
    omega
  · change 0x10000 ≤ q.toNat at h
    simp at hq
    omega
  · have := statics_in r hr
    rw [inRange_iff (by omega)] at hin
    simp at hq
    omega
  · rw [pool_at, inRange_iff (by decide)] at h
    simp at h hq
    omega

theorem slot_place : ∀ l ∈ poolLibcSyms ++ workerLibcSyms,
    place (gotLabel l) = 0x1800 + 8 * slotLabels.idxOf (gotLabel l) ∧ slotLabels.idxOf (gotLabel l) < 14 ∧
      place l = 0x3000 := by
  decide +kernel

theorem slot_bytes : ∀ j < 14, ∀ i < 8, byteAt (0x1800 + 8 * j + i) = UInt8.ofNat (0x3000 / 256 ^ i) := by
  decide +kernel

theorem poolSlots : PoolSlots 16 σ 0x1500#64 m := fun l hl ↦ by
  obtain ⟨hp, hj, hf⟩ := slot_place l hl
  have ha : gotAddr l = BitVec.ofNat 64 (0x1800 + 8 * slotLabels.idxOf (gotLabel l)) := label_eq hp
  generalize slotLabels.idxOf (gotLabel l) = j at ha hj
  have hn : (gotAddr l).toNat = 0x1800 + 8 * j := by rw [ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, by unfold NoWrap; omega, fun q hq ↦ ?_⟩
  · unfold SlotBound
    rw [label_eq hf]
    exact word (by omega) (by decide) fun i hi ↦ by rw [hn]; exact slot_bytes j hj i hi
  · rw [inRange_iff (by omega), hn] at hq
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun ⟨r, hr, hin⟩ ↦ ?_, fun h ↦ ?_⟩
    · have := stack_iff.mp h
      omega
    · change 0x10000 ≤ q.toNat at h
      omega
    · have := statics_in r hr
      rw [inRange_iff (by omega)] at hin
      omega
    · rw [pool_at, inRange_iff (by decide)] at h
      simp at h
      omega

theorem const_place : ∀ r ∈ poolConsts, 0x2100 ≤ place r.1 ∧ place r.1 + r.2 ≤ 0x2420 := by
  decide +kernel

theorem poolImage : PoolImage 16 σ 0x1500#64 m := by
  refine ⟨fun r hr ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := const_place r hr
    have ha : addrOf r.1 = BitVec.ofNat 64 (place r.1) := label_eq rfl
    have hn : (addrOf r.1).toNat = place r.1 := by rw [ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨mapped (by omega), by unfold NoWrap; omega, fun q hq ↦ ?_⟩
    rw [inRange_iff (by omega), hn] at hq
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun ⟨r, hr, hin⟩ ↦ ?_, fun h ↦ ?_⟩
    · have := stack_iff.mp h
      omega
    · change 0x10000 ≤ q.toNat at h
      omega
    · have := statics_in r hr
      rw [inRange_iff (by omega)] at hin
      omega
    · rw [pool_at, inRange_iff (by decide)] at h
      simp at h
      omega
  · rw [show addrOf poolNameTemplateLabel = 0x2120#64 from label_eq (by decide +kernel)]
    exact bytes (by decide +kernel) (by decide +kernel)
  · rw [show addrOf minStackNameLabel = 0x2140#64 from label_eq (by decide +kernel)]
    exact bytes (by decide +kernel) (by decide +kernel)
  · rw [show addrOf ".Lanon.0f363c1c2085502831f1e7e323c26323.194" = 0x2200#64 from label_eq (by decide +kernel)]
    exact bytes (by decide +kernel) (by decide +kernel)
  · rw [show addrOf ".Lanon.0f363c1c2085502831f1e7e323c26323.199" = 0x2300#64 from label_eq (by decide +kernel)]
    exact bytes (by decide +kernel) (by decide +kernel)
  · rw [show addrOf topoStrWriteTable = 0x2400#64 from label_eq (by decide +kernel),
      show addrOf topoWriteStr = 0x3000#64 from label_eq (by decide +kernel)]
    exact word (by decide) (by decide) (by decide +kernel)
  · rw [show addrOf ".LCPI1071_0" = 0x2110#64 from label_eq (by decide +kernel)]
    decide
  · rw [show addrOf hrkPathError = 0x3000#64 from label_eq (by decide +kernel)]
    decide

theorem worker_at : workerConsts = [(0x1430#64, 8), (0x2420#64, 16), (0x2430#64, 16), (0x2440#64, 32), (0x2460#64, 40),
    (0x1600#64, 8)] := by
  rw [workerConsts, errno_at, show addrOf dtorsKeyLabel = 0x1428#64 from label_eq (by decide +kernel),
    show addrOf currentTlsIndexLabel = 0x2420#64 from label_eq (by decide +kernel),
    show addrOf workerIdTlsIndexLabel = 0x2430#64 from label_eq (by decide +kernel),
    show addrOf startVtableLabel = 0x2440#64 from label_eq (by decide +kernel),
    show addrOf handleVtableLabel = 0x2460#64 from label_eq (by decide +kernel)]
  rfl

theorem worker_off : ∀ r ∈ workerConsts, 0x1200 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x3000 ∧
    (r.1.toNat + r.2 ≤ 0x1FF8 ∨ 0x2010 ≤ r.1.toNat) ∧
    ∀ s ∈ stdStatics 0x1500#64, r.1.toNat + r.2 ≤ s.1.toNat ∨ s.1.toNat + s.2 ≤ r.1.toNat := by
  rw [worker_at, statics]
  decide +kernel

theorem workerImage : WorkerImage 16 σ 0x1500#64 m := by
  refine ⟨fun r hr ↦ ?_, ?_, ?_, ?_, ?_, ?_, fun r hr ↦ ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := worker_off r hr
    refine ⟨mapped h2, by unfold NoWrap; omega, fun q hq ↦ ?_⟩
    rw [inRange_iff (by omega)] at hq
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun ⟨s, hs, hin⟩ ↦ ?_, fun h ↦ ?_⟩
    · have := stack_iff.mp h
      omega
    · change 0x10000 ≤ q.toNat at h
      omega
    · have := statics_in s hs
      have := h4 s hs
      rw [inRange_iff (by omega)] at hin
      omega
    · rw [pool_at, inRange_iff (by decide)] at h
      simp at h
      omega
  · rw [show addrOf currentTlsIndexLabel = 0x2420#64 from label_eq (by decide +kernel)]
    exact word (by decide) (by decide) (by decide +kernel)
  · rw [show addrOf workerIdTlsIndexLabel = 0x2430#64 from label_eq (by decide +kernel)]
    exact word (by decide) (by decide) (by decide +kernel)
  · rw [show addrOf startVtableLabel = 0x2440#64 from label_eq (by decide +kernel),
      show addrOf startCallLabel = 0x3000#64 from label_eq (by decide +kernel)]
    exact word (by decide) (by decide) (by decide +kernel)
  · rw [show addrOf handleVtableLabel = 0x2460#64 from label_eq (by decide +kernel),
      show addrOf handleClosureLabel = 0x3000#64 from label_eq (by decide +kernel)]
    exact word (by decide) (by decide) (by decide +kernel)
  · unfold SlotBound
    rw [errno_at, show (Kraken.label! "__errno_location").toBitVec = 0x3000#64 from label_eq (by decide +kernel)]
    exact word (by decide) (by decide) (by decide +kernel)
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨h1, h2, -⟩ := worker_off r hr
      exact gotApart_of (by omega) (by omega)
    · rcases List.mem_cons.mp hr with rfl | hr
      · rw [show addrOf spawnHooksTlsIndexLabel = 0x1610#64 from label_eq (by decide +kernel)]
        exact gotApart_of (by decide) (by decide)
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
        obtain ⟨hp, hj, -⟩ := slot_place l (List.mem_append_right _ hl)
        have ha : gotAddr l = BitVec.ofNat 64 (0x1800 + 8 * slotLabels.idxOf (gotLabel l)) := label_eq hp
        have hn : (gotAddr l).toNat = 0x1800 + 8 * slotLabels.idxOf (gotLabel l) := by
          rw [ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact gotApart_of (a := gotAddr l) (n := 8) (by omega) (by omega)
  · rw [show addrOf dtorsKeyLabel = 0x1428#64 from label_eq (by decide +kernel)]
    decide

theorem poolFresh : PoolFresh 16 σ m := by
  refine ⟨?_, fun p hp ho ↦ ?_, ?_, ?_, fun p hp ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · rw [pool_at]; exact word (by decide) (by decide) (by decide +kernel)
  · rw [pool_at, inRange_iff (by decide)] at hp
    change 0x10000 ≤ p.toNat at ho
    simp at hp
    omega
  · rw [vtable_at, closure_at]; exact word (by decide) (by decide) (by decide +kernel)
  · rw [vtable_at]; unfold NoWrap; decide
  · have := stack_iff.mp h
    rw [vtable_at, inRange_iff (by decide)] at hp
    simp at hp
    omega
  · rw [pool_at, inRange_iff (by decide)] at h
    rw [vtable_at, inRange_iff (by decide)] at hp
    simp at h hp
    omega

theorem poolInitSep : PoolInitSep 16 σ m := by
  unfold PoolInitSep
  rw [topo_at, pool_at, panic_at]
  refine ⟨by unfold NoWrap; decide, fun q hq ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun q hq h ↦ ?_,
    fun q hq ↦ ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩⟩ <;> rw [inRange_iff (by decide)] at hq
  · have := stack_iff.mp h
    simp [topoBytes] at hq
    omega
  · rw [inRange_iff (by decide)] at h
    simp [topoBytes, poolStaticBytes] at h hq
    omega
  · change 0x10000 ≤ q.toNat at h
    simp [poolStaticBytes] at hq
    omega
  · have := stack_iff.mp h
    simp at hq
    omega
  · change 0x10000 ≤ q.toNat at h
    simp at hq
    omega
  · rw [inRange_iff (by decide)] at h
    simp [poolStaticBytes] at h hq
    omega

/-- **`POOL`'s setup's entry holds** in the state `m`, with three threads and the thread's block at `0x1500`. -/
theorem poolInitPre : PoolInitPre rt 16 σ 3 0x1500#64 m := by
  refine ⟨rtPre, ⟨0, 3, ?_, ?_, ?_, rfl, by decide, by decide⟩, poolFresh, ?_, ?_, ?_, fun p hp h ↦ ?_, ?_,
    poolInitSep, ⟨?_, ?_, fun i hi h ↦ ?_⟩, ?_,
    fun _ ↦ ⟨stdIdle.usable, stdReady, spawnHooksIndex, poolSlots, poolImage, workerImage⟩, rfl,
    by rw [rsp_m]; decide⟩
  · rw [topo_at]; exact word (by decide) (by decide) (by decide +kernel)
  · rw [topo_at]; exact word (by decide) (by decide) (by decide +kernel)
  · rw [topo_at]; exact word (by decide) (by decide) (by decide +kernel)
  · unfold NoPanic
    rw [panic_at]; exact word (by decide) (by decide) (by decide +kernel)
  · rw [pool_at]; exact mapped (by decide)
  · rw [pool_at]; unfold NoWrap; decide
  · have := stack_iff.mp h
    rw [pool_at, inRange_iff (by decide)] at hp
    simp at hp
    omega
  · rw [pool_at]; exact gotApart_of (by decide) (by decide)
  · rw [errno_at]; exact mapped (by decide)
  · rw [errno_at]; unfold NoWrap; decide
  · have := stack_iff.mp h
    rw [errno_at, toNat_add_ofNat _ _ (by rw [show (0x1600#64).toNat = 0x1600 from rfl]; omega),
      show (0x1600#64).toNat = 0x1600 from rfl] at this
    omega
  · rw [pool_at, errno_at]; unfold Apart; decide

end

end ProverAsm.Runtime.PoolInitWitness
