module

public import ProverAsm.Runtime.LibcWitness.Alloc
public import ProverAsm.Runtime.LibcWitness.PoolBlocks
public import Bridge.ProverAsm.Statement.Runtime.Setup

/-!
# The thread pool's setup: its contract's two halves, and tools

`PoolInitPre` and `PoolPost`: `PoolInitSpec`'s precondition and postcondition. The setup's run is in `Setup.lean`.

`wordAt_of_write`: the word a block's write leaves.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

public section

theorem byte_digit (a n i : Nat) (hi : i < n) :
    UInt8.ofNat (a / 256 ^ i) = UInt8.ofNat (a % 256 ^ n / 256 ^ i) := by
  apply UInt8.toNat.inj
  simp only [UInt8.toNat_ofNat']
  have e : 256 ^ n = 256 ^ i * 256 ^ (n - i) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.dvd_trans ⟨1, rfl⟩
    (Nat.pow_dvd_pow 256 (show 1 ≤ n - i by omega)))]

/-- **The word a write leaves**: where the newest write covering the `n` bytes at `o` of region
`r` is `v`'s, they hold `v`'s low `n` bytes. -/
theorem wordAt_of_write [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r o n : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz))
    (hle : o + n ≤ sz) {v : Sym} (hw : ∀ i < n, findWrite r (o + i) S.mem = some (v, i))
    {x : Nat} (hx : (v.eval env).toNat % 256 ^ n = x) :
    WordAt m.dmem (b + BitVec.ofNat 64 o) n x := by
  have h := hm.bytesAt_write hb hle hw
  refine wordAt_of_digits (v := x) (n := n) (by rw [← hx]; exact Nat.mod_lt _ (Nat.pow_pos (by decide)))
    fun i hi => ?_
  have := h i (by simpa using hi)
  simp only [List.getElem_map, List.getElem_range] at this
  rw [addr_add, ← addr_add, this, byteOf_eq, ← hx, byte_digit _ n i hi]

/-- Two words at one place are one. -/
theorem WordAt.eq {d : DataMem} {a : BitVec 64} {n v v' : Nat} (h : WordAt d a n v)
    (h' : WordAt d a n v') : v = v' := h.2.symm.trans h'.2

/-- Steps a block's `findWrite` past writes that do not cover the byte to the one that does. -/
macro "find_write" : tactic => `(tactic| (
  intro i hi
  simp only [findWrite, true_and]
  repeat' split
  all_goals first | (simp; done) | omega | (simp; omega)))

/-- An address of the `n` bytes from `a` that do not wrap. -/
theorem eq_add_of_inRange {a p : BitVec 64} {n : Nat} (h : InRange a n p) :
    p = a + BitVec.ofNat 64 (p - a).toNat ∧ (p - a).toNat < n := by
  refine ⟨?_, h⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  bv_omega

/-- What the runtime owns is in the heap. -/
theorem HeapInv.own_heap {σ : RtState} {d : DataMem} {h : Nat} (hi : HeapInv σ d h) {p : BitVec 64}
    (hp : σ.own p) : 0x10000000 ≤ p.toNat ∧ p.toNat < 0x20000000 := by
  have hlo : 0x10000010 ≤ h := hi.lo
  have hhi : h ≤ 0x20000000 := hi.hi
  obtain ⟨hs, w, ho⟩ := hi.owns
  rcases (ho p).1 hp with hp | ⟨h1, h2⟩ | hp
  · rw [inRange_iff (by decide)] at hp
    have : bumpW.toNat = 0x10000000 := rfl
    omega
  · have : p.toNat < 0x20000000 := h2
    omega
  · have := hp.addr (hi.bounds w) (by omega)
    have h3 : heapStart = 0x10000010 := rfl
    omega

/-- The heap's state survives a change below the bump word alone. -/
theorem HeapInv.ofKept {σ : RtState} {d d' : DataMem} {h : Nat} (hi : HeapInv σ d h)
    (he : ∀ p : BitVec 64, 0x10000000 ≤ p.toNat → d'.get? p = d.get? p) : HeapInv σ d' h :=
  hi.frame fun p hp => he p (hi.own_heap hp).1

/-- A word of 8 bytes is below `2 ^ 64`. -/
theorem WordAt.lt64 {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : v < 2 ^ 64 := by
  rw [← h.2]
  unfold wordOf
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.reducePow]
  have hb := fun i => UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 i)).getD 0)
  have := hb 0; have := hb 1; have := hb 2; have := hb 3
  have := hb 4; have := hb 5; have := hb 6; have := hb 7
  omega

theorem eq_of_ofNat64 {v c : Nat} (hv : v < 2 ^ 64) (hc : c < 2 ^ 64)
    (h : BitVec.ofNat 64 v = BitVec.ofNat 64 c) : v = c := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hc] at this

/-- Bytes from the bump word on are none of the `n` bytes from `a`, below it. -/
theorem not_inRange_heap {a p : BitVec 64} {n : Nat} (hn : a.toNat + n ≤ 0x10000000)
    (hp : 0x10000000 ≤ p.toNat) : ¬ InRange a n p := fun hin => by
  rw [inRange_iff (by omega)] at hin
  omega

section
variable [Host] {k B S : Nat}

omit [Host] in
/-- A literal offset added in two steps is added at once. -/
theorem add_lits {x : BitVec 64} {a b c : Nat} (h : a + b = c) :
    x + BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + BitVec.ofNat 64 c := by
  subst h
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **What the setup asks of a machine state** (`PoolInitSpec`'s precondition, word by word). -/
@[expose] def PoolInitPre (rt : Runtime) (S : Nat) (tb : BitVec 64) (off : Nat) (σ : RtState) (T : Nat) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ σ.tls 0 = tb ∧ (∀ i, 0 < i → σ.tls i = 0) ∧
      (∀ q, InRange (tb + addrOf workerIdDtpoffLabel) 8 q → (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ∀ l ∈ startStatics, ¬ InRange (addrOf l.1) l.2 q) ∧
      TopologyAt T m.dmem ∧ T < 2 ^ 64 ∧ PoolUninit m.dmem ∧ NoPanic m.dmem ∧ PoolInitSep S σ m ∧
      OnceVtable S σ poolOnceVtableLabel poolOnceClosureLabel (addrOf poolLabel + 8#64) m ∧
      Mapped m.dmem (addrOf poolLabel) 16 ∧ NoWrap (addrOf poolLabel) 16 ∧
      (∀ p, InRange (addrOf poolLabel) 16 p → ¬ scratchRet m S p ∧ ¬ σ.own p) ∧
      GotApart (addrOf poolLabel) 16 ∧
      (2 ≤ T → CxaThreadAtexitLinked ∧ ScratchDtpoff off ∧ StdUsable (σ.tls 0) m.dmem ∧ StaticsReady S σ (spawnStatics (σ.tls 0)) (fun p ↦ InRange (addrOf poolLabel) 16 p ∨
        InRange (addrOf topologyLabel) 24 p ∨ InRange (addrOf globalPanicCountLabel) 8 p ∨
          InRange (addrOf poolOnceVtableLabel + 32#64) 8 p) m ∧
        SpawnHooksIndex S σ (σ.tls 0) m ∧ PoolSlots S σ (σ.tls 0) m ∧ PoolImage S σ (σ.tls 0) m ∧ WorkerImage S σ (σ.tls 0) m) ∧
      OnceErrnoSlot S m ∧ Apart (addrOf poolLabel) 16 (gotAddr "__errno_location") 8 ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8

/-- **The post of `POOL`'s setup** (`PoolInitSpec`), for the runtime `σ'` after it, the pool at `p` and the workers' array at `wp`. -/
@[expose] def PoolPost (rt : Runtime) (S off : Nat) (σ : RtState) (T : Nat) (m m' : MachineData) (σ' : RtState) (p wp : BitVec 64) :
    Prop :=
  RtPost rt S { σ with tls := σ'.tls, thr := σ'.thr } σ'
      (fun p ↦ InRange (addrOf poolLabel) 16 p ∨ (2 ≤ T ∧ InStatics (spawnStatics (σ.tls 0)) p)) m m' ∧
    σ'.tls 0 = σ.tls 0 ∧ NoGift σ σ' m ∧ KeepsLive σ σ' ∧ PoolAt p wp T m'.dmem ∧ p.toNat % 128 = 0 ∧
    (∃ v, entryClosed ≤ v ∧ WordAt m'.dmem (p + BitVec.ofNat 64 poolEntry) 8 v) ∧ (2 ≤ T → StdUsable (σ.tls 0) m'.dmem) ∧
    (∀ q, PoolMem p wp T m'.dmem q ∨ (∃ i, 0 < i ∧ i < T ∧ InRange (σ'.thr i) threadBytes q) →
      (σ.own q ∨ (m.dmem.get? q).isNone) ∧ ¬ σ'.own q ∧ ¬ scratchRet m S q) ∧
    PoolLive σ' p wp T m'.dmem ∧ WorkersFresh S σ σ' p wp T σ'.tls off m m' ∧
    (StartApart σ' T σ'.tls ∧ ∀ i, 0 < i → i < T → σ'.tls i ≠ 0) ∧ HoleKept m m' ∧ NewFromRt σ σ' m

end

end

end ProverAsm.Runtime.LibcWitness
