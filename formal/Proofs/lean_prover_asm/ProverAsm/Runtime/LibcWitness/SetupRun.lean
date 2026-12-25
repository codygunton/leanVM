module

public import ProverAsm.Runtime.LibcWitness.Setup
public import ProverAsm.Runtime.LibcWitness.States

/-!
# `POOL`'s setup returns with two threads

`setup_returns`: from the concrete fresh entry `mS` the setup returns, with no stop, in a state that meets its post for `T = 2`. The entry
meets the contract's precondition (`setup_pre`): `POOL` is not initialized, `COUNTER` is `1`, nothing is allocated. After it `COUNTER`
is `2`, the late worker's record is live and its words are fresh, and the runtime owns none of the threads' memory.
-/

@[expose] public section

namespace ProverAsm.Runtime.LibcWitness.SetupRun

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

/-- The words of the entry's memory: `TOPOLOGY` with two workers, `POOL`'s `Once` word `3`, `COUNTER` `1`, `DLSYM` `1`, `DEVICE` `3`, the
bump word at the heap's start and the state byte of the dispatcher's `SPAWN_HOOKS` `1`. -/
def words : List (Nat × Nat) := [(0x8000, 2), (0x8808, 3), (0x9200, 1), (0x9308, 1), (0x9330, 3), (0x10000000, heapStart), (0x300000D0, 1)]

def byt (i : Nat) : UInt8 :=
  if 0xA000 ≤ i ∧ i < 0xA068 then gotByte (i - 0xA000) else
    match words.find? (fun w => w.1 ≤ i && i < w.1 + 8) with
    | some (o, v) => UInt8.ofNat (v / 256 ^ (i - o))
    | none => 0

/-- All bytes from `0` to `0x40001000`: `words`, the GOT, and zeros. -/
def mem : DataMem := writeBytes ∅ 0#64 byt 0x40001000

theorem mem_get (p : BitVec 64) : mem.get? p = if p.toNat < 0x40001000 then some (byt p.toNat) else none := by
  rw [mem, get?_writeBytes _ _ _ _ _ (by decide), BitVec.sub_zero, Std.ExtHashMap.get?_eq_getElem?,
    Std.ExtHashMap.getElem?_empty]

theorem mem_some {p : BitVec 64} (h : p.toNat < 0x40001000) : (mem.get? p).isSome := by
  rw [mem_get, ite_eq_left h]; rfl

theorem mapped (A n : Nat) (h : A + n ≤ 0x40001000) : Mapped mem (BitVec.ofNat 64 A) n := fun i hi ↦
  mem_some (by rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)

theorem word (A n v : Nat) (hv : v < 256 ^ n) (hr : A + n ≤ 0x40001000)
    (h : ∀ i < n, byt (A + i) = UInt8.ofNat (v / 256 ^ i)) : WordAt mem (BitVec.ofNat 64 A) n v :=
  wordAt_of_digits hv fun i hi ↦ by
    have e : (BitVec.ofNat 64 A + BitVec.ofNat 64 i).toNat = A + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    rw [mem_get, e, ite_eq_left (by omega), h i hi]

/-- The setup's entry: RSP at `0x40000008`; its return address is `0`. -/
def mS : MachineData where
  regs := { rsp := 0x40000008 }
  dmem := mem

theorem heapInvS : HeapInv σ0 mem heapStart := by
  refine ⟨word 0x10000000 8 _ (by decide) (by decide) (by decide), Nat.le_refl _, by decide, by decide,
    fun i hi => .inl (inRange_ofNat hi (by decide)), fun p h1 h2 => ?_, (fun _ h => nomatch h), ⟨[], .nil, fun _ => Iff.rfl⟩,
    0, word 0x10000008 8 0 (by decide) (by decide) (by decide), rfl, rfl⟩
  have h2' : p.toNat < 0x20000000 := h2
  exact ⟨.inr (.inl ⟨h1, h2⟩), mem_some (by omega)⟩

theorem scrRet {q : BitVec 64} (h : scratchRet mS 64 q) : 0x3FFFFFC8 ≤ q.toNat ∧ q.toNat < 0x40000010 :=
  rgN (A := 0x3FFFFFC8) (n := 72) h (by decide)

theorem rtPreS : RtPre (wrt 64) 64 σ0 mS := by
  refine ⟨⟨by decide, by decide, mapped 0x3FFFFFC8 72 (by decide)⟩, ⟨_, heapInvS⟩, ⟨(fun _ h => nomatch h), .nil, (fun _ h => nomatch h)⟩,
    fun p hp ho => ?_, ⟨fun l hl => ⟨wordAt_of_digits (BitVec.isLt _) fun i hi => ?_, ?_, fun i hi ho => ?_⟩, (fun _ h => nomatch h),
      gotPairwise_of (base := 0xA000) fun l hl => by simpa using gotAddr_toNat hl (i := 0) (by decide)⟩, fun l hl i hi hs => ?_⟩
  · have := scrRet hp
    have := heapInvS.own_heap ho
    omega
  · obtain ⟨hj, hl'⟩ := runtimeSyms_idx l hl
    have e := gotAddr_toNat hl hi
    show mem.get? _ = _
    rw [mem_get, e, ite_eq_left (by omega), byt, ite_eq_left (by omega), gotByte,
      show 0xA000 + 8 * runtimeSyms.idxOf l + i - 0xA000 = 8 * runtimeSyms.idxOf l + i by omega,
      show (8 * runtimeSyms.idxOf l + i) / 8 = runtimeSyms.idxOf l by omega,
      show (8 * runtimeSyms.idxOf l + i) % 8 = i by omega, hl']
  · have := (runtimeSyms_idx l hl).1
    have e := gotAddr_toNat hl (i := 0) (by decide)
    rw [show gotAddr l + BitVec.ofNat 64 0 = gotAddr l from BitVec.add_zero _] at e
    unfold NoWrap
    omega
  · have := gotAddr_bounds hl hi
    have := heapInvS.own_heap ho
    omega
  · have := gotAddr_bounds hl hi
    have := scrRet hs
    omega

/-- The addresses of the statics that the setup with two threads names. -/
theorem statics_eq : spawnStatics (σ0.tls 0) = [(0x9300#64, 8), (0x9308#64, 8), (0x9310#64, 12), (0x300000C8#64, 16), (0x9200#64, 8),
    (0x9208#64, 16), (0x9218#64, 8), (0x9220#64, 8)] := by
  have h5 : σ0.tls 0 + 0xC8#64 = 0x300000C8#64 := by decide
  rw [spawnStatics, spawnHooksCell, host_starts, host_spawnMin, host_dlsym, host_envLock, host_spawnHooks, h5]
  rfl

/-- A static's byte, by address. -/
theorem static_at {r : BitVec 64 × Nat} (hr : r ∈ spawnStatics (σ0.tls 0)) :
    r.1.toNat + r.2 ≤ 0x300000D8 ∧ ∀ q, InRange r.1 r.2 q →
      (0x9200 ≤ q.toNat ∧ q.toNat < 0x931C) ∨ (0x300000C8 ≤ q.toNat ∧ q.toNat < 0x300000D8) := by
  rw [statics_eq] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, fun q hq => by have := rgN hq (by decide); omega⟩

theorem gotApart_of {a : BitVec 64} {n : Nat} (h : ∀ q, InRange a n q → q.toNat < 0xA000 ∨ 0xA068 ≤ q.toNat) :
    GotApart a n := fun l hl i hi hr => by
  have := gotAddr_bounds hl hi
  have := h _ hr
  omega

/-- **The entry meets the setup's precondition** for two threads. -/
theorem setup_pre : PoolInitPre (wrt 64) 64 σ0 2 mS := by
  obtain ⟨a, ha1, ha2, ha⟩ := host_threadGot "__errno_location" (by decide)
  unfold PoolInitPre PoolUninit TopologyAt NoPanic
  rw [host_pool, host_topo, host_panic]
  refine ⟨rtPreS, ⟨2, 0, word 0x8000 8 2 (by decide) (by decide) (by decide), word 0x8008 8 0 (by decide) (by decide) (by decide),
    word 0x8010 4 0 (by decide) (by decide) (by decide), rfl, by decide⟩, word 0x8808 4 3 (by decide) (by decide) (by decide),
    word 0x9800 8 0 (by decide) (by decide) (by decide), mapped 0x8800 16 (by decide), by unfold NoWrap; decide, fun p hp => ?_,
    gotApart_of fun q hq => ?_, fun _ => ⟨?_, fun r hr => ⟨fun i hi => ?_, ?_, ?_⟩, ?_, fun r hr p hp => ?_⟩, ?_, ?_, rfl, by decide⟩
  · have := rgN (A := 0x8800) (n := 16) hp (by decide)
    exact ⟨fun h => by have := scrRet h; omega, fun h => by have := heapInvS.own_heap h; omega⟩
  · have := rgN (A := 0x8800) (n := 16) hq (by decide); omega
  · unfold StdUsable spawnHooksCell
    rw [host_envLock, host_dlsym, host_spawnHooks, host_device, show σ0.tls 0 + 0xC8#64 = BitVec.ofNat 64 0x300000C8 by decide,
      show BitVec.ofNat 64 0x300000C8 + 8#64 = BitVec.ofNat 64 0x300000D0 by decide]
    exact ⟨word 0x9310 4 0 (by decide) (by decide) (by decide), .inl (word 0x9308 8 1 (by decide) (by decide) (by decide)),
      word 0x300000C8 8 0 (by decide) (by decide) (by decide), ⟨1, Nat.le_refl _, word 0x300000D0 1 1 (by decide) (by decide) (by decide)⟩,
      .inl (word 0x9330 4 3 (by decide) (by decide) (by decide))⟩
  · have := (static_at hr).1
    exact mem_some (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
  · have := (static_at hr).1
    unfold NoWrap; omega
  · exact gotApart_of fun q hq => by have := (static_at hr).2 q hq; omega
  · rw [statics_eq]
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_imp_iff,
      implies_true, List.Pairwise.nil, and_true]
    unfold Apart
    decide
  · have := (static_at hr).2 p hp
    refine ⟨fun h => by have := scrRet h; omega, fun h => by have := heapInvS.own_heap h; omega, fun h => ?_⟩
    rcases h with h | h | h
    · have := rgN (A := 0x8800) (n := 16) h (by decide); omega
    · have := rgN (A := 0x8000) (n := 24) h (by decide); omega
    · have := rgN (A := 0x9800) (n := 8) h (by decide); omega
  · unfold OnceErrnoSlot
    rw [ha]
    refine ⟨mapped a 8 (by omega), by unfold NoWrap; rw [BitVec.toNat_ofNat]; omega, fun i hi hs => ?_⟩
    have := scrRet hs
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    omega
  · rw [ha]
    refine .inl ?_
    show 0x8800 + 16 ≤ (BitVec.ofNat 64 a).toNat
    rw [BitVec.toNat_ofNat]
    omega

theorem counter_one : WordAt mS.dmem (addrOf threadCounterLabel) 8 1 := by
  rw [host_counter]
  exact word 0x9200 8 1 (by decide) (by decide) (by decide)

/-- **`POOL`'s setup returns with two threads**, with no stop: from `mS`, which meets the contract's precondition, it reaches its return
address with the contract's post for `T = 2`. There `COUNTER` is `2`, the late worker's clauses hold (`PoolLive`, `WorkersFresh`,
`StartApart`), and the runtime owns none of the threads' memory (`WorkerMem`). -/
theorem setup_returns : PoolInitPre (wrt 64) 64 σ0 2 mS ∧ WordAt mS.dmem (addrOf threadCounterLabel) 8 1 ∧
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf mS ∧ rspOf st.data = rspOf mS + 8#64 ∧
      WordAt st.data.dmem (addrOf threadCounterLabel) 8 2 ∧
      ∃ σ' p wp, PoolPost (wrt 64) 64 0 σ0 2 mS st.data σ' p wp ∧ PoolLive σ' p wp 2 st.data.dmem ∧
        WorkersFresh 64 σ0 σ' p wp 2 σ'.tls 0 mS st.data ∧ StartApart σ' 2 σ'.tls ∧
        ∀ q, WorkerMem σ' wp 2 σ'.tls st.data.dmem q → ¬ σ'.own q) ⟨mS, Kraken.label! poolInitLabel⟩ := by
  obtain ⟨_, hp⟩ := host_libc
  refine ⟨setup_pre, counter_one, (pool2_returns hp setup_pre (word 0x8000 8 2 (by decide) (by decide) (by decide)) heapInvS.bump
    (by decide)).mono fun st ⟨h1, h2, ⟨σ', p, wp, h3, h4⟩, h5⟩ => ⟨h1, h2, ?_, σ', p, wp, h3, h3.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2.1,
      h3.2.2.2.2.2.2.2.2.1, h4⟩⟩
  have := h5 1 (by rw [← host_counter]; exact counter_one)
  rwa [host_counter]

/-- One step of a program that does not fail has a next state. -/
theorem step_state {e : Executable} {st : MachineState} {Q : MachineState → Prop} (h : step1 e st Q) : ∃ st', Q st' := by
  unfold step1 at h
  generalize Executable.step e st .done = E at h
  induction E with
  | done a => exact ⟨a, h⟩
  | @undefined α i ret ih => exact ih (i.from_hash 0) (h _)
  | require_read_access _ _ ih => exact ih () h
  | require_write_access _ _ ih => exact ih () h
  | require_exec_access _ _ ih => exact ih () h
  | _ => exact h.elim

/-- A run that must reach `Q` reaches a state of it. -/
theorem reached {e : Executable} {st : MachineState} {Q : MachineState → Prop} (h : Eventually (step1 e) Q st) : ∃ st', Q st' := by
  induction h with
  | done s hs => exact ⟨s, hs⟩
  | step s Q' hs _ ih =>
    obtain ⟨s', hs'⟩ := step_state hs
    exact ih s' hs'

/-- **The contract's post for two threads holds of a real end**: some memory `m'` that the setup leaves from `mS` meets it, with `COUNTER`
at `2`. -/
theorem setup_end : ∃ (m' : MachineData) (σ' : RtState) (p wp : BitVec 64), WordAt m'.dmem (addrOf threadCounterLabel) 8 2 ∧
    PoolPost (wrt 64) 64 0 σ0 2 mS m' σ' p wp ∧ ∀ q, WorkerMem σ' wp 2 σ'.tls m'.dmem q → ¬ σ'.own q := by
  obtain ⟨st, -, -, h1, σ', p, wp, h2, -, -, -, h3⟩ := reached setup_returns.2.2
  exact ⟨st.data, σ', p, wp, h1, h2, h3⟩

#guard_axioms setup_returns
#guard_axioms setup_end
#guard_axioms topologyInit_spec
#guard_axioms poolInit_spec

end ProverAsm.Runtime.LibcWitness.SetupRun

end
