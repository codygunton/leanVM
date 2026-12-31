module

public import ProverAsm.Runtime.OnceSlot
public import ProverAsm.Runtime.X64.PoolInit.Many
public import Bridge.ProverX64V3Clmul.Code.Pool.ParallelPoolClosure0
public meta import Bridge.ProverX64V3Clmul.Code.Pool.ParallelPoolClosure0

/-!
# `POOL`'s setup (x86-64)

`OnceLock<&Pool>::initialize` (`poolInitLabel`), ingested as `ProverX64V3Clmul.Pool.ParallelPoolClosure0`: from a fresh
`POOL` it builds the closure's captures in its 48 bytes of frame and calls `Once::call`, which runs the closure
(`poolOnceClosureLabel`) and sets `POOL`'s `Once` word to `0`.

`poolInit_of_closure`: at one thread count `T` the setup meets `PoolInitSpec` (`PoolInitSpecAt`), with the direction
flag clear at the return, from `Once::call`'s contract and the closure's. Its instances:

- `poolInit_one`, `T = 1`: from the contracts of `malloc` and `posix_memalign`. No call of the setup has `T = 1`: each
  comes after a test for two threads or more.
- `poolInit_many`, `T ≥ 2`: also from `__tls_get_addr`'s contract and `SpawnTurn`.

`poolInitSpec_of_turn` puts them together as `PoolInitSpec`.

`poolInit_or`: the setup at any thread count with the ends in any set `E` that has those of the closure's own code
(`ClosureEnds`), from `Once::call` for that set (`OnceCallOr`) and turns that end in `E` (`SpawnTurnOr`).

**Open**: `SpawnTurn` (`Many`), one turn of the loop that starts the threads, with the thread creation inside it. So this file
does not prove the setup with two threads or more, and it does not exclude an internal stop. `SpawnTurn` is false where
`RUST_MIN_STACK` asks for another stack size than the default.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (RtPre.of_push)
open ProverX64V3Clmul.KeccakGkr (Frame Frame.of_post Frame.refl Frame.get_eq Frame.congr not_isNone_of_isSome
  scratchRet_iff scratch_iff stackOk_mapped inRange_num toNat_add_of_lt)
open ProverX64V3Clmul.Pool.ParallelPoolClosure0

set_option Elab.async false

@[expose] public section

/-- What the setup writes for its caller: `POOL`, and with threads to start std's statics. -/
def PoolWrites [Kraken.Labels] (tb : BitVec 64) (T : Nat) (p : BitVec 64) : Prop :=
  InRange (addrOf poolLabel) 16 p ∨ (2 ≤ T ∧ InStatics (spawnStatics tb) p)

/-- What std's statics are apart from: the program's own that the setup reads or writes. -/
def SetupOwn [Kraken.Labels] (p : BitVec 64) : Prop :=
  InRange (addrOf poolLabel) 16 p ∨ InRange (addrOf topologyLabel) 24 p ∨ InRange (addrOf globalPanicCountLabel) 8 p ∨
    InRange (addrOf poolOnceVtableLabel + 32#64) 8 p

/-- **`PoolInitSpec`'s precondition with `T` threads**, `tb` the dispatcher's block of thread-local storage. -/
def InitPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (tb : BitVec 64) (off : Nat)
    (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ σ.tls 0 = tb ∧ (∀ i, 0 < i → σ.tls i = 0) ∧
    (∀ q, InRange (tb + addrOf workerIdDtpoffLabel) 8 q → (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧
      ∀ l ∈ startStatics, ¬ InRange (addrOf l.1) l.2 q) ∧
    TopologyAt T m.dmem ∧ T < 2 ^ 64 ∧ PoolUninit m.dmem ∧ NoPanic m.dmem ∧ PoolInitSep S σ m ∧
    OnceVtable S σ poolOnceVtableLabel poolOnceClosureLabel (addrOf poolLabel + 8#64) m ∧
    Mapped m.dmem (addrOf poolLabel) 16 ∧ NoWrap (addrOf poolLabel) 16 ∧
    (∀ p, InRange (addrOf poolLabel) 16 p → ¬ scratchRet m S p ∧ ¬ σ.own p) ∧ GotApart (addrOf poolLabel) 16 ∧
    (2 ≤ T → CxaThreadAtexitLinked ∧ ScratchDtpoff off ∧ StdUsable tb m.dmem ∧
      StaticsReady S σ (spawnStatics tb) SetupOwn m ∧ SpawnHooksIndex S σ tb m ∧ PoolSlots S σ tb m ∧
      PoolImage S σ tb m ∧ WorkerImage S σ tb m) ∧
    OnceErrnoSlot S m ∧ Apart (addrOf poolLabel) 16 (gotAddr "__errno_location") 8 ∧ m.df = false ∧
    (rspOf m).toNat % 16 = 8

/-- `PoolInitSpec`'s postcondition with `T` threads, the runtime at `σ` before and the calling thread's block of
thread-local storage at `tb`. -/
def PoolInitPost [Kraken.Labels] (rt : Runtime) (S : Nat) (tb : BitVec 64) (off : Nat) (σ : RtState) (T : Nat)
    (m m' : MachineData) : Prop :=
  ∃ σ' p wp, RtPost rt S (likeAt σ σ') σ' (PoolWrites tb T) m m' ∧ σ'.tls 0 = tb ∧ NoGift σ σ' m ∧ KeepsLive σ σ' ∧
    PoolAt p wp T m'.dmem ∧ p.toNat % 128 = 0 ∧
    (∃ v, entryClosed ≤ v ∧ WordAt m'.dmem (p + BitVec.ofNat 64 poolEntry) 8 v) ∧ (2 ≤ T → StdUsable tb m'.dmem) ∧
    (∀ q, PoolMem p wp T m'.dmem q ∨ (∃ i, 0 < i ∧ i < T ∧ InRange (σ'.thr i) threadBytes q) →
      (σ.own q ∨ (m.dmem.get? q).isNone) ∧ ¬ σ'.own q ∧ ¬ scratchRet m S q) ∧
    PoolLive σ' p wp T m'.dmem ∧ WorkersFresh S σ σ' p wp T σ'.tls off m m' ∧
    (StartApart σ' T σ'.tls ∧ ∀ i, 0 < i → i < T → σ'.tls i ≠ 0) ∧ HoleKept m m' ∧ NewFromRt σ σ' m

/-- **`PoolInitSpec` at one thread count `T`**, with the direction flag clear at the return. -/
def PoolInitSpecAt [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (off T : Nat) : Prop :=
  ∀ σ, SpecOrStop (Kraken.label! poolInitLabel) (InitPre rt S σ T tb off)
    (fun m m' ↦ PoolInitPost rt S tb off σ T m m' ∧ m'.df = false)

/-- `PoolInitSpecAt` with the ends in `E`. -/
def PoolInitOrAt [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (off T : Nat) (E : MachineState → Prop) : Prop :=
  ∀ σ, Fmt.SpecOr (step1 Host.exe) E (Kraken.label! poolInitLabel) (InitPre rt S σ T tb off)
    (fun m m' ↦ PoolInitPost rt S tb off σ T m m' ∧ m'.df = false)

/-- **`Once::call` for a closure whose run may end in `E`**: `OnceCallSpec` at one set, which need not be of stop entries. -/
def OnceCallOr [Host] (rt : Runtime) (S : Nat) (E : MachineState → Prop) : Prop :=
  ∀ (σ : RtState) (f : Int64) (P : MachineData → Prop) (Q : MachineData → MachineData → MachineData → Prop),
    (∀ m, P m → Fmt.SpecOr (step1 Host.exe) E f (OnceCallback rt S σ m) (fun m1 m2 ↦ OnceReturn σ m m1 m2 ∧ Q m m1 m2)) →
    Fmt.SpecOr (step1 Host.exe) E (Kraken.label! onceCallLabel) (fun m ↦ P m ∧ OncePre rt S σ f m) (OncePost rt S σ Q)

/-- The setup's stack: the closure's, `Once::call`'s and its own 48 bytes. -/
abbrev initStack (Sc : Nat) : Nat := Sc + 736 + onceFrame + 48

/-- **The setup's entry with `T` threads**: `InitPre`'s clauses, named. -/
structure Entry [Kraken.Labels] (rt : Runtime) (Sc : Nat) (σ : RtState) (T : Nat) (tb : BitVec 64) (m : MachineData) :
    Prop where
  rtp : RtPre rt (initStack Sc) σ m
  topo : TopologyAt T m.dmem
  tLt : T < 2 ^ 64
  fresh : PoolUninit m.dmem
  vtable : OnceVtable (initStack Sc) σ poolOnceVtableLabel poolOnceClosureLabel (addrOf poolLabel + 8#64) m
  noPanic : NoPanic m.dmem
  map : Mapped m.dmem (addrOf poolLabel) 16
  nw : NoWrap (addrOf poolLabel) 16
  off : ∀ q, InRange (addrOf poolLabel) 16 q → ¬ scratchRet m (initStack Sc) q
  got : GotApart (addrOf poolLabel) 16
  tNw : NoWrap (addrOf topologyLabel) topoBytes
  tOff : ∀ q, InRange (addrOf topologyLabel) topoBytes q →
    ¬ scratchRet m (initStack Sc) q ∧ ¬ InRange (addrOf poolLabel) poolStaticBytes q
  pOwn : ∀ q, InRange (addrOf poolLabel) poolStaticBytes q → ¬ σ.own q
  gOff : ∀ q, InRange (addrOf globalPanicCountLabel) 8 q →
    ¬ scratchRet m (initStack Sc) q ∧ ¬ σ.own q ∧ ¬ InRange (addrOf poolLabel) poolStaticBytes q
  df : m.df = false
  al : (rspOf m).toNat % 16 = 8
  errno : OnceErrnoSlot (initStack Sc) m
  errnoOff : Apart (addrOf poolLabel) 16 (gotAddr "__errno_location") 8
  std : 2 ≤ T → StdUsable tb m.dmem ∧ StaticsReady (initStack Sc) σ (spawnStatics tb) SetupOwn m ∧ SpawnHooksIndex (initStack Sc) σ tb m ∧
    PoolSlots (initStack Sc) σ tb m ∧ PoolImage (initStack Sc) σ tb m ∧ WorkerImage (initStack Sc) σ tb m
  tls0 : σ.tls 0 = tb
  noThread : ∀ j, 0 < j → σ.tls j = 0
  workerId : ∀ q, InRange (tb + addrOf workerIdDtpoffLabel) 8 q → (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧
    ∀ l ∈ startStatics, ¬ InRange (addrOf l.1) l.2 q

/-- The setup's entry: region `0` its 48 bytes of frame and the return address, `1` `POOL`, its `Once` word `3`. -/
def iS : SState := (init [56, 16] [(.rsp, .ptr 0 48)] [(poolLabel, 1)]).withKnownBytes 1 8 4 (.lit 3)

/-- After `Once::call`. -/
def bS : SState := init [56] [(.rsp, .ptr 0 8)]

sym_walk wI := run code jumpTargets [] 0 iS
sym_walk wB' := run code jumpTargets [] 17 bS

/-- The base of the setup's frame, entered at `m0`. -/
abbrev ib (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 48

/-- **At `Once::call`'s entry** `m`, from the setup's entry `m0`: RDI the `Once` word, RSI the closure's data word at
`24` in the frame, which points to the captures at `32`, whose first word is `POOL`'s address; RDX the vtable; memory
changed only in the frame. -/
structure AtOnce [Kraken.Labels] (m0 m : MachineData) : Prop where
  rsp : rspOf m = ib m0
  rdi : reg m .rdi = addrOf poolLabel + 8#64
  rsi : reg m .rsi = ib m0 + BitVec.ofNat 64 24
  rdx : reg m .rdx = addrOf poolOnceVtableLabel
  kept : Kept m0.dmem m.dmem
  same : SameOutside m0.dmem m.dmem (InRange (ib m0) 48)
  data : WordAt m.dmem (ib m0 + BitVec.ofNat 64 24) 8 (ib m0 + BitVec.ofNat 64 32).toNat
  cap : WordAt m.dmem (ib m0 + BitVec.ofNat 64 32) 8 (addrOf poolLabel).toNat
  saved : ∀ r, calleeSaved r = true → m.regs.get64 r = m0.regs.get64 r
  df : m.df = false
  hole : HoleKept m0 m

end

public section

theorem init_zero : entryOffset = 0 := by decide +kernel
theorem wI_mem : wI.S0.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 24, 8, .ptr 0 32⟩, ⟨0, 40, 8, .ptr 0 23⟩,
    ⟨0, 32, 8, .label poolLabel⟩] := by decide +kernel
theorem wI_regs : wI.S0.reg .rsp = some (.ptr 0 0) ∧
    wI.S0.reg .rdi = some (.bin .add .W64 (.label poolLabel) (.lit 8)) ∧ wI.S0.reg .rsi = some (.ptr 0 24) ∧
    wI.S0.reg .rdx = some (.label poolOnceVtableLabel) := by decide +kernel
theorem wI_saved : ∀ r, calleeSaved r = true → wI.S0.reg r = some (.reg r) := by
  intro r; cases r <;> decide +kernel
theorem wB'_mem : wB'.S0.mem = [] := by decide +kernel
theorem wB'_rsp : wB'.S0.reg .rsp = some (.ptr 0 56) := by decide +kernel
theorem wB'_saved : ∀ r, calleeSaved r = true → wB'.S0.reg r = some (.reg r) := by
  intro r; cases r <;> decide +kernel

/-! ## The entry's numbers -/

section Nums

variable [Kraken.Labels] {rt : Runtime} {Sc T off : Nat} {σ : RtState} {tb : BitVec 64} {m0 m m1 m2 : MachineData}

omit [Kraken.Labels] in
/-- `Once::call`'s budget: its frame and the closure's stack. -/
theorem onceStack_eq (Sc : Nat) : Sc + 736 + onceFrame = Sc + 848 := by unfold onceFrame; omega

omit [Kraken.Labels] in
/-- The closure's stack, entered at most `112` bytes below `Once::call`'s entry, is in the setup's: on numbers, off
the proofs' contexts. -/
theorem nums_j {r j S q : Nat} (hj : j ≤ 112) (h : r - 48 - j - (S + 736) ≤ q) : r - (S + 896) ≤ q := by
  rw [Nat.sub_le_iff_le_add] at h ⊢
  rw [Nat.sub_le_iff_le_add, Nat.sub_le_iff_le_add] at h
  omega

omit [Kraken.Labels] in
/-- `Once::call`'s stack is in the setup's, on numbers. -/
theorem nums_o {r S q : Nat} (h : r - 48 - (S + 848) ≤ q) : r - (S + 896) ≤ q := by
  rw [Nat.sub_le_iff_le_add] at h ⊢
  rw [Nat.sub_le_iff_le_add] at h
  omega

omit [Kraken.Labels] in
theorem lt_sub2 {r j q : Nat} (h : q < r - 48 - j) : q < r :=
  Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))

/-- The stack's numbers. -/
theorem r0 (h : RtPre rt (initStack Sc) σ m0) : Sc + 896 ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨h.1.1, h.1.2.1⟩

theorem ib_toNat (h : RtPre rt (initStack Sc) σ m0) : (ib m0).toNat = (rspOf m0).toNat - 48 :=
  ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by have := (r0 h).1; omega)

theorem isr_iff (h : RtPre rt (initStack Sc) σ m0) {q : BitVec 64} : scratchRet m0 (initStack Sc) q ↔
    (rspOf m0).toNat - (Sc + 896) ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat + 8 :=
  scratchRet_iff h.1.1 h.1.2.1

theorem is_iff (h : RtPre rt (initStack Sc) σ m0) {q : BitVec 64} : scratch m0 (initStack Sc) q ↔
    (rspOf m0).toNat - (Sc + 896) ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat :=
  scratch_iff h.1.1

theorem istack_mine (h : RtPre rt (initStack Sc) σ m0) {q : BitVec 64} (hq : scratchRet m0 (initStack Sc) q) :
    (m0.dmem.get? q).isSome ∧ ¬ σ.own q := ⟨stackOk_mapped h.1 hq, h.2.2.2.1 q hq⟩

/-- An address of the frame. -/
theorem ib_add (h : RtPre rt (initStack Sc) σ m0) {o : Nat} (ho : o < 56) :
    (ib m0 + BitVec.ofNat 64 o).toNat = (rspOf m0).toNat - 48 + o := by
  have := r0 h
  rw [toNat_add_of_lt (by rw [ib_toNat h]; omega), ib_toNat h]

theorem ib_in (h : RtPre rt (initStack Sc) σ m0) {o n : Nat} {q : BitVec 64} (ho : o + n ≤ 56) (ho' : o < 56) :
    InRange (ib m0 + BitVec.ofNat 64 o) n q ↔
      (rspOf m0).toNat - 48 + o ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 48 + o + n := by
  have := r0 h
  exact inRange_num (ib_add h ho') (by omega)

theorem ib_in0 (h : RtPre rt (initStack Sc) σ m0) {n : Nat} {q : BitVec 64} (hn : n ≤ 56) :
    InRange (ib m0) n q ↔ (rspOf m0).toNat - 48 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 48 + n := by
  have := r0 h
  exact inRange_num (ib_toNat h) (by omega)

omit [Kraken.Labels] in
/-- `POOL`'s `Once` word is in its 12 bytes. -/
theorem word_in {P q : BitVec 64} (h : InRange (P + 8#64) 4 q) : InRange P poolStaticBytes q := by
  obtain ⟨i, hi, rfl⟩ := exists_of_inRange h
  rw [show P + 8#64 + BitVec.ofNat 64 i = P + BitVec.ofNat 64 (8 + i) from addr_add _ _ _]
  exact inRange_ofNat (by simp only [poolStaticBytes]; omega) (by omega)

omit [Kraken.Labels] in
/-- `POOL`'s first word is in its 12 bytes, and off its `Once` word. -/
theorem first_in {P q : BitVec 64} (h : InRange P 8 q) :
    InRange P poolStaticBytes q ∧ ¬ InRange (P + 8#64) 4 q := by
  refine ⟨Nat.lt_of_lt_of_le h (by decide), fun hq ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := exists_of_inRange hq
  rw [show P + 8#64 + BitVec.ofNat 64 i = P + BitVec.ofNat 64 (8 + i) from addr_add _ _ _] at h
  unfold InRange at h
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
  omega

omit [Kraken.Labels] in
theorem static_in {P q : BitVec 64} (h : InRange P poolStaticBytes q) : InRange P 16 q :=
  Nat.lt_of_lt_of_le h (by decide)

/-- `TOPOLOGY`'s count reads only its 20 bytes. -/
theorem topo_congr {d d' : DataMem} (h : TopologyAt T d)
    (he : ∀ q, InRange (addrOf topologyLabel) topoBytes q → d'.get? q = d.get? q) : TopologyAt T d' := by
  obtain ⟨p, e, h1, h2, h3, h4⟩ := h
  refine ⟨p, e, h1.of_agree fun i hi ↦ he _ (inRange_ofNat (by simp only [topoBytes]; omega) (by omega)),
    h2.of_agree fun i hi ↦ ?_, h3.of_agree fun i hi ↦ ?_, h4⟩
  · rw [show addrOf topologyLabel + 8#64 + BitVec.ofNat 64 i = addrOf topologyLabel + BitVec.ofNat 64 (8 + i) from
      addr_add _ _ _]
    exact he _ (inRange_ofNat (by simp only [topoBytes]; omega) (by omega))
  · rw [show addrOf topologyLabel + 16#64 + BitVec.ofNat 64 i = addrOf topologyLabel + BitVec.ofNat 64 (16 + i) from
      addr_add _ _ _]
    exact he _ (inRange_ofNat (by simp only [topoBytes]; omega) (by omega))

/-- The named clauses, from the contract's precondition. -/
theorem Entry.of_pre (h : InitPre rt (initStack Sc) σ T tb off m0) : Entry rt Sc σ T tb m0 := by
  obtain ⟨h1, ht0, hno, hid, h2, h2', h3, h4, ⟨s1, s2, s3, s4⟩, hv, h5, h6, h7, h8, e3, e1, e2, h9, h10⟩ := h
  exact ⟨h1, h2, h2', h3, hv, h4, h5, h6, fun q hq ↦ (h7 q hq).1, h8, s1, fun q hq ↦ ⟨(s2 q hq).1, (s2 q hq).2.2⟩, s3, s4, h9,
    h10, e1, e2, fun hT ↦ (e3 hT).2.2, ht0, hno, hid⟩

/-- A byte of the statics is off the stack, the runtime's memory and the bytes `R`. -/
theorem ready_off {S : Nat} {rs : List (BitVec 64 × Nat)} {R : BitVec 64 → Prop} (h : StaticsReady S σ rs R m)
    {q : BitVec 64} (hq : InStatics rs q) : ¬ scratchRet m S q ∧ ¬ σ.own q ∧ ¬ R q :=
  hq.elim fun r hr ↦ h.2.2 r hr.1 q hr.2

/-! ### `Once::call`'s run of the closure -/

/-- RSP where `Once::call` calls the closure. -/
theorem rsp1 (h : RtPre rt (initStack Sc) σ m0) (a : AtOnce m0 m) {j : Nat} (hj : j ≤ 112)
    (hr : rspOf m1 = rspOf m - BitVec.ofNat 64 j) : (rspOf m1).toNat = (rspOf m0).toNat - 48 - j := by
  have := r0 h
  rw [hr, a.rsp, ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [ib_toNat h]; omega), ib_toNat h]

/-- **What the closure finds** is what `Once::call` was entered with, but for `Once::call`'s frame and the word. -/
theorem same1 (h : RtPre rt (initStack Sc) σ m0) (a : AtOnce m0 m)
    (hs : SameOutside m.dmem m1.dmem (fun p ↦ onceFrameAt m p ∨ InRange (reg m .rdi) 4 p)) {q : BitVec 64}
    (h1 : ¬ ((rspOf m0).toNat - 160 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 48))
    (h2 : ¬ InRange (addrOf poolLabel + 8#64) 4 q) : m1.dmem.get? q = m.dmem.get? q := by
  have := r0 h
  refine hs q fun hq ↦ hq.elim (fun hq ↦ h1 ?_) fun hq ↦ h2 (by rwa [a.rdi] at hq)
  unfold onceFrameAt at hq
  rw [show onceFrame = 112 from rfl, a.rsp, inRange_num (A := (rspOf m0).toNat - 160)
    (by rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [ib_toNat h]; omega), ib_toNat h]; omega)
    (by omega)] at hq
  omega

/-- **The closure's precondition** at its entry, from `Once::call`'s callback. -/
theorem closure_pre (h : Entry rt Sc σ T tb m0) (a : AtOnce m0 m)
    (hcb : OnceCallback rt (Sc + 736) σ m m1) :
    ClosurePre rt Sc σ (ib m0 + BitVec.ofNat 64 32) (addrOf poolLabel) T m1 := by
  obtain ⟨hrt, htopo, htlt, -, -, -, hmap, hnw, hoff, hgot, hsNw, hsT, hsP, -, -, -, -, -, -, -, hno, -⟩ := h
  obtain ⟨⟨j, hj, hr⟩, hal, hdi, hdf, hk1, hs1, hrt1⟩ := hcb
  have hR := r0 hrt
  have hj' : j ≤ 112 := hj
  clear hj
  have hr1 := rsp1 hrt a hj' hr
  -- the closure's stack, in the setup's below its frame
  have hsr : ∀ q, scratchRet m1 (Sc + 736) q → (rspOf m0).toNat - (Sc + 896) ≤ q.toNat ∧
      q.toNat < (rspOf m0).toNat - 48 + 8 := fun q hq ↦ by
    rw [scratchRet_iff (by rw [hr1]; omega) (by rw [hr1]; omega), hr1] at hq
    exact ⟨nums_j hj' hq.1, Nat.lt_of_lt_of_le hq.2 (Nat.add_le_add_right (Nat.sub_le _ _) 8)⟩
  have hsr0 : ∀ q, scratchRet m1 (Sc + 736) q → scratchRet m0 (initStack Sc) q := fun q hq ↦
    (isr_iff hrt).2 (by have := hsr q hq; omega)
  have hframe : ∀ o, o + 8 ≤ 56 → ∀ q, InRange (ib m0 + BitVec.ofNat 64 o) 8 q → scratchRet m0 (initStack Sc) q :=
    fun o ho q hq ↦ (isr_iff hrt).2 (by have := (ib_in hrt ho (by omega)).1 hq; omega)
  have hword : ∀ o v, 8 ≤ o → o + 8 ≤ 48 → WordAt m.dmem (ib m0 + BitVec.ofNat 64 o) 8 v →
      WordAt m1.dmem (ib m0 + BitVec.ofNat 64 o) 8 v := fun o v h1 h2 hw ↦ hw.of_agree fun i hi ↦ by
    have hin := inRange_ofNat (a := ib m0 + BitVec.ofNat 64 o) hi (by omega)
    have e := (ib_in hrt (by omega) (by omega)).1 hin
    exact same1 hrt a hs1 (by omega) fun hq ↦ hoff _ (static_in (word_in hq)) (hframe o (by omega) _ hin)
  have hPin : ∀ q, InRange (addrOf poolLabel) 8 q → InRange (addrOf poolLabel) 16 q := fun q hq ↦
    static_in (first_in hq).1
  have h24 := ib_add hrt (o := 24) (by decide)
  have h32 := ib_add hrt (o := 32) (by decide)
  have hdi' : reg m1 .rdi = ib m0 + BitVec.ofNat 64 24 := hdi.trans a.rsi
  refine ⟨hrt1, hdf, hal, by rw [hdi']; exact hword 24 _ (by decide) (by decide) a.data,
    hword 32 _ (by decide) (by decide) a.cap, topo_congr htopo fun q hq ↦ ?_, htlt,
    fun i hi ↦ hk1 _ (a.kept _ (hmap i (by omega))), by rw [hdi']; unfold NoWrap; rw [h24]; omega,
    by unfold NoWrap; rw [h32]; omega, by unfold NoWrap at hnw ⊢; omega, hsNw, fun q hq ↦ ?_, fun q hq ↦ ?_,
    fun q hq ↦ ?_, fun q hq ↦ ?_, fun l hl i hi hq ↦ ?_, fun l hl i hi hq ↦ hgot l hl i hi (hPin _ hq), hno⟩
  · have ho : ¬ ((rspOf m0).toNat - (Sc + 896) ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat + 8) := fun hc ↦
      (hsT q hq).1 ((isr_iff hrt).2 hc)
    rw [same1 hrt a hs1 (by omega) fun hq' ↦ (hsT q hq).2 (word_in hq')]
    exact a.same q fun hq' ↦ ho (by have := (ib_in0 hrt (by decide)).1 hq'; omega)
  · rw [hdi'] at hq
    have e := (ib_in hrt (by decide) (by decide)).1 hq
    exact ⟨fun hs ↦ by have := hsr q hs; omega, fun hq' ↦ by
      have := (ib_in hrt (by decide) (by decide)).1 hq'; omega⟩
  · have e := (ib_in hrt (by decide) (by decide)).1 hq
    exact ⟨fun hs ↦ by have := hsr q hs; omega, (istack_mine hrt (hframe 32 (by decide) q hq)).2⟩
  · exact ⟨fun hs ↦ hoff q (hPin q hq) (hsr0 q hs), hsP q (first_in hq).1⟩
  · exact ⟨fun hs ↦ (hsT q hq).1 (hsr0 q hs), fun hq' ↦ (hsT q hq).1 (hframe 32 (by decide) q hq')⟩
  · exact hrt.2.2.2.2.2 l hl i hi (hframe 32 (by decide) _ hq)

/-- **The closure's return**, as `Once::call` needs it: it writes neither `Once::call`'s stack, its return address
included, nor the word. -/
theorem closure_ret (h : Entry rt Sc σ T tb m0) (a : AtOnce m0 m)
    (hcb : OnceCallback rt (Sc + 736) σ m m1)
    (hpost : ClosurePostT rt Sc σ (ib m0 + BitVec.ofNat 64 32) (addrOf poolLabel) tb off T m1 m2) :
    OnceReturn σ m m1 m2 := by
  obtain ⟨hrt, -, -, -, -, -, hmap, -, hoff, -, -, -, hsP, -, -, -, -, -, hstd, -, -, -⟩ := h
  obtain ⟨⟨j, hj, hr⟩, -, -, -, hk1, -, -⟩ := hcb
  obtain ⟨hdf2, hhk, σ', p, wp, hrp, -⟩ := hpost
  have hR := r0 hrt
  have hj' : j ≤ 112 := hj
  clear hj
  have hr1 := rsp1 hrt a hj' hr
  have hd : (rspOf m - rspOf m1).toNat = j := by
    have e1 : (rspOf m).toNat = (rspOf m0).toNat - 48 := by rw [a.rsp, ib_toNat hrt]
    rw [BitVec.toNat_sub, hr1, e1]; omega
  refine ⟨⟨hrp.1.1, fun q ho ↦ hrp.1.2 q fun h ↦ h.elim ho id⟩, hdf2, fun q hq ↦ ?_, hhk⟩
  have hq' : ((rspOf m0).toNat - 48 - j ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 48 + 8) ∨
      InRange (addrOf poolLabel + 8#64) 4 q := by
    rcases hq with hq | hq
    · left
      rw [hd, inRange_num hr1 (by omega)] at hq
      omega
    · right; rwa [a.rdi] at hq
  have hmine : (m0.dmem.get? q).isSome ∧ ¬ σ.own q := hq'.elim
    (fun hq ↦ istack_mine hrt ((isr_iff hrt).2 (by omega)))
    fun hq ↦ ⟨mapped_inRange hmap (static_in (word_in hq)), hsP q (word_in hq)⟩
  refine (Frame.of_post hrp).get_eq hmine.2 (fun hs ↦ ?_) (fun hg ↦ ?_) (hk1 _ (a.kept _ hmine.1))
  · rw [scratch_iff (by rw [hr1]; omega), hr1] at hs
    rcases hq' with hq' | hq'
    · exact absurd hs.2 (Nat.not_lt.mpr hq'.1)
    · exact hoff q (static_in (word_in hq')) ((isr_iff hrt).2 ⟨nums_j hj' hs.1, Nat.lt_add_right 8 (lt_sub2 hs.2)⟩)
  · rcases hg with (hg | hg) | ⟨hT2, hg⟩
    · have e := (ib_in hrt (by decide) (by decide)).1 hg
      rcases hq' with hq' | hq'
      · omega
      · exact hoff q (static_in (word_in hq')) ((isr_iff hrt).2 (by omega))
    · rcases hq' with hq' | hq'
      · exact hoff q (static_in (first_in hg).1) ((isr_iff hrt).2 (by omega))
      · exact (first_in hg).2 hq'
    · have hst := ready_off (hstd hT2).2.1 hg
      rcases hq' with hq' | hq'
      · exact hst.1 ((isr_iff hrt).2 (by omega))
      · exact hst.2.2 (.inl (static_in (word_in hq')))

/-- A byte that the setup leaves alone: off its stack, the runtime's memory, std's statics and `POOL`. -/
def OffSetup (Sc : Nat) (σ : RtState) (tb : BitVec 64) (m0 : MachineData) (q : BitVec 64) : Prop :=
  ¬ scratchRet m0 (initStack Sc) q ∧ ¬ σ.own q ∧ ¬ InStatics (spawnStatics tb) q ∧ ¬ InRange (addrOf poolLabel) 16 q

/-- **The setup leaves bytes alone up to the closure's entry `m1`**, and the closure's run does not write them. -/
structure Untouched (Sc : Nat) (σ : RtState) (c P tb : BitVec 64) (m0 m1 : MachineData) : Prop where
  ro : ∀ r : BitVec 64 × Nat, 0 < r.2 → Mapped m0.dmem r.1 r.2 → NoWrap r.1 r.2 →
    (∀ q, InRange r.1 r.2 q → OffSetup Sc σ tb m0 q) → ReadOnly Sc σ c P tb m1 r
  keep : ∀ q, OffSetup Sc σ tb m0 q → m1.dmem.get? q = m0.dmem.get? q

theorem Untouched.byte {c P a : BitVec 64} {n : Nat} (hu : Untouched Sc σ c P tb m0 m1)
    (h : NoWrap a n ∧ ∀ q, InRange a n q → OffSetup Sc σ tb m0 q) {t : Nat} (ht : t < n) :
    m1.dmem.get? (a + BitVec.ofNat 64 t) = m0.dmem.get? (a + BitVec.ofNat 64 t) :=
  hu.keep _ (h.2 _ (inRange_ofNat ht (by
    have hn : a.toNat + n ≤ 2 ^ 64 := h.1
    omega)))

theorem Untouched.bytes {c P a : BitVec 64} {n : Nat} {bs : List UInt8} (hu : Untouched Sc σ c P tb m0 m1)
    (h : NoWrap a n ∧ ∀ q, InRange a n q → OffSetup Sc σ tb m0 q) (hl : bs.length = n) (hb : BytesAt m0.dmem a bs) :
    BytesAt m1.dmem a bs := fun t ht ↦ (hu.byte h (hl ▸ ht)).trans (hb t ht)

theorem Untouched.word {c P a : BitVec 64} {n o v : Nat} (hu : Untouched Sc σ c P tb m0 m1)
    (h : NoWrap a n ∧ ∀ q, InRange a n q → OffSetup Sc σ tb m0 q) (ho : o + 8 ≤ n)
    (hw : WordAt m0.dmem (a + BitVec.ofNat 64 o) 8 v) : WordAt m1.dmem (a + BitVec.ofNat 64 o) 8 v :=
  hw.of_agree fun t ht ↦ by
    rw [addr_add]
    exact hu.byte h (by omega)

theorem Untouched.word0 {c P a : BitVec 64} {v : Nat} (hu : Untouched Sc σ c P tb m0 m1)
    (h : NoWrap a 8 ∧ ∀ q, InRange a 8 q → OffSetup Sc σ tb m0 q) (hw : WordAt m0.dmem a 8 v) : WordAt m1.dmem a 8 v :=
  hw.of_agree fun _ ht ↦ hu.byte h ht

omit [Kraken.Labels] in
theorem poolConsts_mem : (poolNameTemplateLabel, 12) ∈ poolConsts ∧ (minStackNameLabel, 23) ∈ poolConsts ∧
    (".Lanon.0f363c1c2085502831f1e7e323c26323.194", 200) ∈ poolConsts ∧ (topoStrWriteTable, 32) ∈ poolConsts ∧
    ∀ r ∈ poolConsts, 0 < r.2 := by decide +kernel

theorem workerConsts_mem : (addrOf currentTlsIndexLabel, 16) ∈ workerConsts ∧
    (addrOf workerIdTlsIndexLabel, 16) ∈ workerConsts ∧ (addrOf startVtableLabel, 32) ∈ workerConsts ∧
    (addrOf handleVtableLabel, 40) ∈ workerConsts ∧ (gotAddr "__errno_location", 8) ∈ workerConsts :=
  ⟨.head _, .tail _ (.head _), .tail _ (.tail _ (.head _)), .tail _ (.tail _ (.tail _ (.head _))),
    .tail _ (.tail _ (.tail _ (.tail _ (.head _))))⟩

theorem workerConsts_pos : ∀ r ∈ workerConsts, 0 < r.2 := by
  intro r hr
  unfold workerConsts at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl

section Image

variable {c P : BitVec 64}

theorem Untouched.slots (hu : Untouched Sc σ c P tb m0 m1) (hsl : PoolSlots (initStack Sc) σ tb m0)
    (hwi : WorkerImage (initStack Sc) σ tb m0) : ∀ l ∈ "__errno_location" :: (poolLibcSyms ++ workerLibcSyms),
      ReadOnly Sc σ c P tb m1 (gotAddr l, 8) ∧ WordAt m1.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat := by
  intro l hl
  rcases List.mem_cons.1 hl with rfl | hl
  · have h1 := hwi.1 _ workerConsts_mem.2.2.2.2
    exact ⟨hu.ro (gotAddr "__errno_location", 8) (show 0 < 8 by decide) h1.1 h1.2.1 h1.2.2,
      hu.word0 h1.2 hwi.2.2.2.2.2.1⟩
  · have h1 := hsl l hl
    exact ⟨hu.ro (gotAddr l, 8) (show 0 < 8 by decide) h1.1.1 h1.2.1 h1.2.2, hu.word0 h1.2 h1.1⟩

theorem Untouched.consts (hu : Untouched Sc σ c P tb m0 m1) (hpi : PoolImage (initStack Sc) σ tb m0) :
    ∀ r ∈ poolConsts, ReadOnly Sc σ c P tb m1 (addrOf r.1, r.2) := fun r hr ↦
  hu.ro (addrOf r.1, r.2) (poolConsts_mem.2.2.2.2 r hr) (hpi.1 r hr).1 (hpi.1 r hr).2.1 (hpi.1 r hr).2.2

theorem Untouched.tables (hu : Untouched Sc σ c P tb m0 m1) (hidx : SpawnHooksIndex (initStack Sc) σ tb m0)
    (hwi : WorkerImage (initStack Sc) σ tb m0) :
    ∀ r ∈ (addrOf spawnHooksTlsIndexLabel, 16) :: workerConsts, ReadOnly Sc σ c P tb m1 r := by
  intro r hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact hu.ro (addrOf spawnHooksTlsIndexLabel, 16) (show 0 < 16 by decide) hidx.1 hidx.2.1 hidx.2.2.2
  · exact hu.ro r (workerConsts_pos r hr) (hwi.1 r hr).1 (hwi.1 r hr).2.1 (hwi.1 r hr).2.2

theorem Untouched.poolBytes (hu : Untouched Sc σ c P tb m0 m1) (hpi : PoolImage (initStack Sc) σ tb m0) :
    BytesAt m1.dmem (addrOf poolNameTemplateLabel) poolNameTemplate ∧
      BytesAt m1.dmem (addrOf minStackNameLabel) minStackName ∧
      BytesAt m1.dmem (addrOf ".Lanon.0f363c1c2085502831f1e7e323c26323.194") topoDigits ∧
      WordAt m1.dmem (addrOf topoStrWriteTable + 24#64) 8 (addrOf topoWriteStr).toNat := by
  obtain ⟨hc, c1, c2, c3, -, c5, -⟩ := hpi
  obtain ⟨k1, k2, k3, k4, -⟩ := poolConsts_mem
  exact ⟨hu.bytes (hc _ k1).2 (by decide) c1, hu.bytes (hc _ k2).2 (by decide) c2,
    hu.bytes (hc _ k3).2 (show topoDigits.length = 200 by decide +kernel) c3,
    hu.word (o := 24) (hc _ k4).2 (show 24 + 8 ≤ 32 by decide) c5⟩

theorem Untouched.workerWords (hu : Untouched Sc σ c P tb m0 m1) (hwi : WorkerImage (initStack Sc) σ tb m0) :
    WordAt m1.dmem (addrOf currentTlsIndexLabel + 8#64) 8 0 ∧
      WordAt m1.dmem (addrOf workerIdTlsIndexLabel + 8#64) 8 0 ∧
      WordAt m1.dmem (addrOf startVtableLabel + 24#64) 8 (addrOf startCallLabel).toNat ∧
      WordAt m1.dmem (addrOf handleVtableLabel + 32#64) 8 (addrOf handleClosureLabel).toNat := by
  obtain ⟨ht, t1, t2, t3, t4, -⟩ := hwi
  obtain ⟨k5, k6, k7, k8, -⟩ := workerConsts_mem
  exact ⟨hu.word (o := 8) (ht _ k5).2 (show 8 + 8 ≤ 16 by decide) t1,
    hu.word (o := 8) (ht _ k6).2 (show 8 + 8 ≤ 16 by decide) t2,
    hu.word (o := 24) (ht _ k7).2 (show 24 + 8 ≤ 32 by decide) t3,
    hu.word (o := 32) (ht _ k8).2 (show 32 + 8 ≤ 40 by decide) t4⟩

/-- **The image's facts at the closure's entry**, from the setup's entry. -/
theorem Untouched.image (hu : Untouched Sc σ c P tb m0 m1) (hidx : SpawnHooksIndex (initStack Sc) σ tb m0)
    (hsl : PoolSlots (initStack Sc) σ tb m0) (hpi : PoolImage (initStack Sc) σ tb m0)
    (hwi : WorkerImage (initStack Sc) σ tb m0) : SpawnImage Sc σ c P tb m1 := by
  obtain ⟨b1, b2, b3, b4⟩ := hu.poolBytes hpi
  obtain ⟨w1, w2, w3, w4⟩ := hu.workerWords hwi
  exact ⟨hu.slots hsl hwi, hu.consts hpi, hu.tables hidx hwi, b1, b2, b3, b4, w1, w2, w3, w4, hwi.2.2.2.2.2.2.1,
    hpi.2.2.2.2.2.2.1, hpi.2.2.2.2.2.2.2, hwi.2.2.2.2.2.2.2⟩

end Image

/-- **From the setup's entry `m0` to the closure's `m1`**: the closure's stack is the setup's, no data memory is lost, and a byte off the
setup's stack and `POOL` is as it was; if it is data memory and none of the runtime's, the closure's own code does not write it. -/
structure OnceKept (Sc : Nat) (σ : RtState) (c : BitVec 64) (m0 m1 : MachineData) : Prop where
  stack : ∀ q, scratchRet m1 (Sc + 736) q → scratchRet m0 (initStack Sc) q
  map : Kept m0.dmem m1.dmem
  keep : ∀ q, ¬ scratchRet m0 (initStack Sc) q → ¬ InRange (addrOf poolLabel) 16 q → m1.dmem.get? q = m0.dmem.get? q
  offV : ∀ q, ¬ scratchRet m0 (initStack Sc) q → ¬ InRange (addrOf poolLabel) 16 q → ¬ σ.own q → (m0.dmem.get? q).isSome →
    ¬ V Sc σ c (addrOf poolLabel) m1 q

/-- So it has what `Untouched` asks. -/
theorem OnceKept.untouched {c : BitVec 64} (h : OnceKept Sc σ c m0 m1) : Untouched Sc σ c (addrOf poolLabel) tb m0 m1 :=
  ⟨fun _ h0 h1 h2 h3 ↦ ⟨h0, h2, fun t ht ↦ h.map _ (h1 t ht), fun q hq ↦
    have g := h3 q hq
    ⟨fun hv ↦ hv.elim (h.offV q g.1 g.2.2.2 g.2.1 (mapped_inRange h1 hq)) g.2.2.1, fun hs ↦ g.1 (h.stack q hs)⟩⟩,
    fun q hq ↦ h.keep q hq.1 hq.2.2.2⟩

/-- **What `Once::call` leaves for the closure.** -/
theorem once_kept (h : Entry rt Sc σ T tb m0) (a : AtOnce m0 m) (hcb : OnceCallback rt (Sc + 736) σ m m1) :
    OnceKept Sc σ (ib m0 + BitVec.ofNat 64 32) m0 m1 := by
  obtain ⟨⟨j, hj, hr⟩, -, -, -, hk1, hs1, -⟩ := hcb
  have hrt := h.rtp
  have hR := r0 hrt
  have hj' : j ≤ 112 := hj
  clear hj
  have hrr := rsp1 hrt a hj' hr
  have hsr0 : ∀ q, scratchRet m1 (Sc + 736) q → scratchRet m0 (initStack Sc) q := fun q hq ↦ by
    rw [scratchRet_iff (by rw [hrr]; omega) (by rw [hrr]; omega), hrr] at hq
    exact (isr_iff hrt).2 ⟨nums_j hj' hq.1, Nat.lt_of_lt_of_le hq.2 (Nat.add_le_add_right (Nat.le_trans (Nat.sub_le _ _)
      (Nat.sub_le _ _)) 8)⟩
  have hs0 : ∀ q, scratch m1 (Sc + 736) q → scratchRet m0 (initStack Sc) q := fun q hq ↦ by
    rw [scratch_iff (by rw [hrr]; omega), hrr] at hq
    exact (isr_iff hrt).2 ⟨nums_j hj' hq.1, Nat.lt_add_right 8 (lt_sub2 hq.2)⟩
  have hcs : ∀ q, InRange (ib m0 + BitVec.ofNat 64 32) 8 q → scratchRet m0 (initStack Sc) q := fun q hq ↦
    (isr_iff hrt).2 (by have := (ib_in hrt (by decide) (by decide)).1 hq; omega)
  -- a byte off the setup's stack and `POOL` is as at the setup's entry
  have hkeep : ∀ q, ¬ scratchRet m0 (initStack Sc) q → ¬ InRange (addrOf poolLabel) 16 q →
      m1.dmem.get? q = m0.dmem.get? q := fun q h1 h2 ↦ by
    have ho : ¬ ((rspOf m0).toNat - (Sc + 896) ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat + 8) := fun hc ↦
      h1 ((isr_iff hrt).2 hc)
    rw [same1 hrt a hs1 (by omega) fun hq' ↦ h2 (static_in (word_in hq'))]
    exact a.same q fun hq' ↦ ho (by have := (ib_in0 hrt (by decide)).1 hq'; omega)
  have hV : ∀ q, ¬ scratchRet m0 (initStack Sc) q → ¬ InRange (addrOf poolLabel) 16 q → ¬ σ.own q →
      (m0.dmem.get? q).isSome → ¬ V Sc σ (ib m0 + BitVec.ofNat 64 32) (addrOf poolLabel) m1 q :=
    fun q h1 h2 h3 h4 hv ↦ by
      rcases hv with hv | (hv | hv) | hv | hv
      · exact h1 (hs0 q hv)
      · exact h1 (hcs q hv)
      · exact h2 (static_in (first_in hv).1)
      · exact h3 hv
      · exact not_isNone_of_isSome (hk1 _ (a.kept _ h4)) hv
  exact ⟨hsr0, fun q hq ↦ hk1 _ (a.kept _ hq), hkeep, hV⟩

/-- **What the closure needs to start threads** (`SpawnReady`), at its entry, from the setup's. -/
theorem spawn_ready (h : Entry rt Sc σ T tb m0) (hT2 : 2 ≤ T) (a : AtOnce m0 m)
    (hcb : OnceCallback rt (Sc + 736) σ m m1) :
    SpawnReady Sc σ (ib m0 + BitVec.ofNat 64 32) (addrOf poolLabel) tb m1 := by
  have hok := once_kept h a hcb
  obtain ⟨⟨hlk, hdl, hk0, ⟨b, hb, hk8⟩, hmn⟩, hready, ⟨him, hin, hiw, hio⟩, hsl, hpi, hwi⟩ := h.std hT2
  have hr3 := fun q hq ↦ ready_off hready (q := q) hq
  obtain ⟨hr1, hr2, -⟩ := hready
  obtain ⟨hsr0, hk1, hkeep, hV⟩ := id hok
  have hst : ∀ q, InStatics (spawnStatics tb) q → m1.dmem.get? q = m0.dmem.get? q := fun q hq ↦
    hkeep q (hr3 q hq).1 fun hp ↦ (hr3 q hq).2.2 (.inl hp)
  have hword : ∀ {r : BitVec 64 × Nat}, r ∈ spawnStatics tb → ∀ {o n v : Nat}, o + n ≤ r.2 →
      WordAt m0.dmem (r.1 + BitVec.ofNat 64 o) n v → WordAt m1.dmem (r.1 + BitVec.ofNat 64 o) n v :=
    fun {r} hr {o n v} ho hw ↦ hw.of_agree fun t ht ↦ hst _ ⟨r, hr, in_sub (hr1 r hr).2.1 ho (inRange_ofNat ht (by
      have := (hr1 r hr).2.1
      unfold NoWrap at this
      omega))⟩
  have w0 : ∀ {a : BitVec 64} {n v : Nat} {d : DataMem}, WordAt d (a + BitVec.ofNat 64 0) n v → WordAt d a n v :=
    fun hw ↦ by rwa [BitVec.add_zero] at hw
  have hsome : ∀ q, InStatics (spawnStatics tb) q → (m0.dmem.get? q).isSome := fun q ⟨r, hr, hq⟩ ↦ mapped_inRange (hr1 r hr).1 hq
  have hdls : ∀ {v : Nat}, WordAt m0.dmem (addrOf minStackDlsymLabel) 8 v →
      WordAt m1.dmem (addrOf minStackDlsymLabel) 8 v := fun hw ↦
    w0 (hword (r := (addrOf minStackDlsymLabel, 8)) (by simp [spawnStatics]) (show 0 + 8 ≤ 8 by decide) (wz hw))
  have himage : SpawnImage Sc σ (ib m0 + BitVec.ofNat 64 32) (addrOf poolLabel) tb m1 :=
    Untouched.image hok.untouched ⟨him, hin, hiw, hio⟩ hsl hpi hwi
  have hmin : ∀ {v : Nat}, WordAt m0.dmem (addrOf spawnMinLabel) 8 v → WordAt m1.dmem (addrOf spawnMinLabel) 8 v := fun hw ↦
    w0 (hword (r := (addrOf spawnMinLabel, 8)) (by simp [spawnStatics]) (show 0 + 8 ≤ 8 by decide) (wz hw))
  refine ⟨⟨w0 (hword (r := (addrOf envLockLabel, 12)) (by simp [spawnStatics]) (show 0 + 4 ≤ 12 by decide)
      (wz hlk)),
    hdl.imp hdls fun h ↦ h.imp hdls hdls,
    w0 (hword (r := (spawnHooksCell tb, 16)) (by simp [spawnStatics]) (show 0 + 8 ≤ 16 by decide)
      (wz hk0)), ⟨b, hb,
    hword (r := (spawnHooksCell tb, 16)) (by simp [spawnStatics]) (o := 8)
      (show 8 + 1 ≤ 16 by decide) hk8⟩, hmn.imp hmin hmin⟩,
    fun r hr ↦ ⟨fun t ht ↦ hk1 _ ((hr1 r hr).1 t ht), (hr1 r hr).2⟩, hr2, fun q hq ↦
      ⟨hV q (hr3 q hq).1 (fun hp ↦ (hr3 q hq).2.2 (.inl hp)) (hr3 q hq).2.1 (hsome q hq), fun hs ↦
        (hr3 q hq).1 (hsr0 q hs)⟩, fun t ht ↦ hk1 _ (him t ht), hin, hiw.of_agree fun t ht ↦ ?_,
    fun q hq ↦ ?_, himage⟩
  · have hq := hio _ (in_sub (o := 8) (n := 8) hin (by decide) (inRange_ofNat ht (by omega)))
    exact hkeep _ hq.1 hq.2.2.2
  · obtain ⟨g1, g2, g3, g4⟩ := hio q hq
    exact fun hv ↦ hv.elim (hV q g1 g4 g2 (mapped_inRange him hq)) g3

end Nums

/-! ## The run -/

section Run

variable [Host] {k : Nat} {rt : Runtime} {Sc T off : Nat} {σ : RtState} {tb : BitVec 64} {m0 m : MachineData}
  {E : MachineState → Prop}

/-- A run from `st`, given from its data at the address `st` is at. -/
theorem run_at {R : MachineState → Prop} {st : MachineState} {pc : Int64} (hpc : st.pc = pc)
    (h : Eventually (step1 Host.exe) R ⟨st.data, pc⟩) : Eventually (step1 Host.exe) R st := by
  obtain ⟨d, q⟩ := st
  subst hpc
  exact h

/-- **From the setup's entry to `Once::call`.** -/
theorem to_once (hp : NativeRustcX64.Placed code k) (h : Entry rt Sc σ T tb m0) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Kraken.label! onceCallLabel ∧
      retOf st.data = Host.addrOf (k + 17) ∧ AtOnce m0 st.data) ⟨m0, Host.addrOf (k + 0)⟩ := by
  obtain ⟨hrt, -, -, hfresh, -, -, hmap, hnw, hoff, -, -, -, -, -, hdf, -, -, -, -, -, -, -⟩ := h
  have hR := r0 hrt
  have hB := ib_toNat hrt
  have hBs : ∀ q, InRange (ib m0) 56 q → scratchRet m0 (initStack Sc) q := fun q hq ↦
    (isr_iff hrt).2 (by have := (ib_in0 hrt (Nat.le_refl _)).1 hq; omega)
  have hBnw : NoWrap (ib m0) 56 := by unfold NoWrap; rw [hB]; omega
  let env : Env := Env.ofMachine m0 [(ib m0, 56), (addrOf poolLabel, 16)] (fun _ ↦ 0)
    (Host.addrOf (k + 17)).toBitVec
  have hwf : env.WF := by
    refine Env.wf_of (env := env) ⟨⟨fun i hi ↦ ?_, hBnw⟩, ⟨hmap, hnw⟩, trivial⟩ (List.pairwise_pair.mpr ?_)
    · have hi' : i < 56 := hi
      exact (istack_mine hrt (hBs _ (inRange_ofNat hi' (by omega)))).1
    · show Apart (ib m0) 56 (addrOf poolLabel) 16
      exact apart_of_inRange (by decide) (by decide) hBnw hnw fun q hq hq' ↦ hoff q hq' (hBs q hq)
  have hm : Match env iS m0 := by
    have hb : Match env (init [56, 16] [(.rsp, .ptr 0 48)] [(poolLabel, 1)]) m0 := by
      refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
      show rspOf m0 = ib m0 + BitVec.ofInt 64 48
      rw [show BitVec.ofInt 64 48 = BitVec.ofNat 64 48 by decide, BitVec.sub_add_cancel]
    exact hb.withKnownBytes (known_word (x := 3) hfresh (by decide) rfl)
  refine Eventually.bind (walk_df hp wI hwf.toWFRo (by
    intro lf hlf
    simp only [List.mem_singleton] at hlf
    subst hlf; rfl) rfl hm) fun st ⟨lf, hlf, hh, hdf'⟩ ↦ ?_
  simp only [List.mem_singleton] at hlf
  subst hlf
  have hm' : Match env wI.S0 st.data := hh.1
  obtain ⟨hrsp, hrdi, hrsi, hrdx⟩ := wI_regs
  have hb0 : env.regions[0]? = some (ib m0, 56) := rfl
  have hso := same_of_covers hm' hwf.toWFRo (L := [(0, 0, 48)]) (by rw [wI_mem]; decide)
  refine .done _ ⟨hh.2.2.1, hh.2.2.2, (hm'.regs _ _ hrsp).trans (ptr0_eval env 0),
    (hm'.regs _ _ hrdi).trans (add_apply _ _), hm'.regs _ _ hrsi, hm'.regs _ _ hrdx, hm'.kept hwf,
    fun q hq ↦ hso q fun ⟨x, hx, hin⟩ ↦ hq ?_, ?_, ?_, fun r hr ↦ hm'.regs _ _ (wI_saved r hr), hdf'.trans hdf,
    hole_walk hm' hwf.toWFRo rfl⟩
  · simp only [List.mem_singleton] at hx
    subst hx
    have hin' : InRange (ib m0 + BitVec.ofNat 64 0) 48 q := hin
    rwa [BitVec.add_zero] at hin'
  · exact wordAt_leaf hm' (v := .ptr 0 32) hb0 (by decide) (by decide) (BitVec.isLt _) (ofNat_toNat64 _).symm
      (by rw [wI_mem]; decide)
  · exact wordAt_leaf hm' (v := .label poolLabel) hb0 (by decide) (by decide) (BitVec.isLt _)
      (ofNat_toNat64 _).symm (by rw [wI_mem]; decide)

/-- **From `Once::call`'s return**, the closure run and the word `0`, to the setup's return: the pool between two
dispatches. -/
theorem back (hp : NativeRustcX64.Placed code k) (h : Entry rt Sc σ T tb m0)
    (a : AtOnce m0 m) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 17))
    (hr : rspOf st.data = rspOf m + 8#64) (hsv : SavedOff σ.own m st.data) (hdf : st.data.df = false)
    {m1 m2 : MachineData} (hcb : OnceCallback rt (Sc + 736) σ m m1)
    (hpost : ClosurePostT rt Sc σ (ib m0 + BitVec.ofNat 64 32) (addrOf poolLabel) tb off T m1 m2)
    (hk2 : Kept m2.dmem st.data.dmem) (hw0 : WordAt st.data.dmem (reg m .rdi) 4 0)
    (hs2 : SameOutside m2.dmem st.data.dmem
      (fun q ↦ InRange (reg m .rdi) 4 q ∨ scratch m (Sc + 736 + onceFrame) q)) (hhk : HoleKept m st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      PoolInitPost rt (initStack Sc) tb off σ T m0 st'.data ∧ st'.data.df = false) ∨ E st') st := by
  obtain ⟨hrt, -, -, -, -, hnp, hmap, -, hoff, hgot, -, -, hsP, hsG, -, -, -, -, hstd, htls0, -, hid⟩ := h
  obtain ⟨⟨j, hj, hrj⟩, -, -, -, hk1, hs1, -⟩ := hcb
  obtain ⟨-, -, σ2, p, w, hrp, hng, wP, hmade, hthr, hlock⟩ := hpost
  rw [a.rdi] at hw0 hs2
  have hR := r0 hrt
  have hB := ib_toNat hrt
  have hj' : j ≤ 112 := hj
  clear hj
  have hr1 := rsp1 hrt a hj' hrj
  have hrm : (rspOf m).toNat = (rspOf m0).toNat - 48 := by rw [a.rsp, hB]
  -- the bytes of the setup's own: its stack and `POOL`'s 12
  have hPm : ∀ q, InRange (addrOf poolLabel) poolStaticBytes q → (m0.dmem.get? q).isSome ∧ ¬ σ.own q := fun q hq ↦
    ⟨mapped_inRange hmap (static_in hq), hsP q hq⟩
  let V0 : BitVec 64 → Prop := fun q ↦ scratch m0 (initStack Sc) q ∨ PoolWrites tb T q ∨ σ.own q ∨
    (m0.dmem.get? q).isNone
  -- a write that is on the stack or in `POOL`'s 12 bytes
  let O : BitVec 64 → Prop := fun q ↦ scratch m0 (initStack Sc) q ∨ InRange (addrOf poolLabel) poolStaticBytes q
  have hOm : ∀ q, O q → (m0.dmem.get? q).isSome ∧ ¬ σ.own q := fun q hq ↦ hq.elim
    (fun hq ↦ istack_mine hrt ((isr_iff hrt).2 (by have := (is_iff hrt).1 hq; omega))) (hPm q)
  have hOV : ∀ q, O q → V0 q := fun q hq ↦ hq.elim .inl fun hq ↦ .inr (.inl (.inl (static_in hq)))
  have hOg : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ O (gotAddr l + BitVec.ofNat 64 i) := fun l hl i hi hq ↦ hq.elim
    (fun hq ↦ hrt.2.2.2.2.2 l hl i hi ((isr_iff hrt).2 (by have := (is_iff hrt).1 hq; omega)))
    fun hq ↦ hgot l hl i hi (static_in hq)
  have mono : ∀ {d d' : DataMem} {W : BitVec 64 → Prop}, SameOutside d d' W → (∀ q, W q → O q) →
      SameOutside d d' O := fun hs hW q hq ↦ hs q fun hw ↦ hq (hW q hw)
  have e1 : SameOutside m0.dmem m.dmem O := mono a.same fun q hq ↦ .inl ((is_iff hrt).2 (by
    have := (ib_in0 hrt (by decide)).1 hq; omega))
  have e2 : SameOutside m.dmem m1.dmem O := fun q hq ↦ same1 hrt a hs1
    (fun hc ↦ hq (.inl ((is_iff hrt).2 (by omega)))) fun hc ↦ hq (.inr (word_in hc))
  have e4 : SameOutside m2.dmem st.data.dmem O := mono hs2 fun q hq ↦ hq.elim (fun hq ↦ .inr (word_in hq)) fun hq ↦ by
    refine .inl ((is_iff hrt).2 ?_)
    rw [onceStack_eq, scratch_iff (by rw [hrm]; omega), hrm] at hq
    exact ⟨nums_o hq.1, Nat.lt_of_lt_of_le hq.2 (Nat.sub_le _ _)⟩
  have f1 : Fr rt σ σ V0 m0 m :=
    frame_step (Frame.refl hrt) a.kept e1 (fun q hq ↦ ⟨hOV q hq, (hOm q hq).2⟩) hOg
  have f2 : Fr rt σ σ V0 m0 m1 :=
    frame_step f1 hk1 e2 (fun q hq ↦ ⟨hOV q hq, (hOm q hq).2⟩) hOg
  have f3 : Fr rt σ σ2 V0 m0 m2 := frame_callStep f2 hrp hng fun q hq ↦ by
    rcases hq with hq | (hq | hq) | hq
    · rw [scratch_iff (by rw [hr1]; omega), hr1] at hq
      exact .inl ((is_iff hrt).2 ⟨nums_j hj' hq.1, lt_sub2 hq.2⟩)
    · exact .inl ((is_iff hrt).2 (by have := (ib_in hrt (by decide) (by decide)).1 hq; omega))
    · exact .inr (.inl (.inl (static_in (first_in hq).1)))
    · exact .inr (.inl (.inr hq))
  have f4 : Fr rt σ σ2 V0 m0 st.data :=
    frame_step f3 hk2 e4 (fun q hq ↦ ⟨hOV q hq, frame_own f3 (hOm q hq).1 (hOm q hq).2⟩) hOg
  -- the last walk: the frame released, `ret`
  let env : Env := Env.ofMachine st.data [(ib m0, 56)] (fun _ ↦ 0) 0
  have hBs : ∀ i < 56, scratchRet m0 (initStack Sc) (ib m0 + BitVec.ofNat 64 i) := fun i hi ↦
    (isr_iff hrt).2 (by rw [ib_add hrt hi]; omega)
  have hwf : env.WFRo := (Env.wf_of (env := env) ⟨⟨fun i hi ↦
    f4.off _ (istack_mine hrt (hBs i hi)).2 (istack_mine hrt (hBs i hi)).1, by
    show (ib m0).toNat + 56 ≤ 2 ^ 64; rw [hB]; omega⟩, trivial⟩ (List.pairwise_singleton _ _)).toWFRo
  have hm : Match env bS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf st.data = ib m0 + BitVec.ofInt 64 8
    rw [hr, a.rsp]; rfl
  refine Eventually.bind (walk_df hp wB' hwf (by
    intro lf hlf
    simp only [List.mem_singleton] at hlf
    subst hlf; trivial) hpc hm) fun st' ⟨lf, hlf, hh, hdf'⟩ ↦ ?_
  simp only [List.mem_singleton] at hlf
  subst hlf
  have hm' : Match env wB'.S0 st'.data := hh.1
  have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq_ro hwf wB'_mem
  have hfr : Fr rt σ σ2 V0 m0 st'.data := f4.congr hd
  -- the pool, as the closure left it: `Once::call`'s own writes are off the memory the run got
  have hk : Kept m0.dmem m1.dmem := fun q hq ↦ hk1 q (a.kept q hq)
  have hpool : PoolMade σ m0 σ2 st'.data.dmem p w T T σ2.tls off := (hmade.base hk).move (fun q hq ↦
    ⟨by rw [hd]; exact e4 q fun ho ↦ hq.1.elim (hOm q ho).2 (not_isNone_of_isSome (hOm q ho).1), hq.2.1⟩)
    (fun _ hb ↦ hb) rfl
  have hth : ThreadsAt σ m0 σ2 st'.data.dmem off T := (hthr.base hk).write
    fun q hq _ _ _ ↦ by
      rw [hd]; exact e4 q fun ho ↦ hq.elim (hOm q ho).2 (not_isNone_of_isSome (hOm q ho).1)
  have hoffS : ∀ q, (σ.own q ∨ (m0.dmem.get? q).isNone) → ¬ scratchRet m0 (initStack Sc) q := fun q hq hs ↦
    hq.elim (istack_mine hrt hs).2 (not_isNone_of_isSome (istack_mine hrt hs).1)
  have hla : LiveApart σ2 st'.data.dmem := hfr.2.2.1
  refine .done _ (.inl ⟨?_, ?_, ⟨σ2, p, w, rtPost_of_frame (fun r hr' ↦ ?_) hfr fun _ h ↦ h,
    hth.first.trans htls0, fun q hq ↦ frame_new hfr hq, hpool.keeps,
    ⟨?_, ?_, fun i hi ↦ (hpool.pNew _ (inRange_ofNat hi (by unfold poolBytes at hi; omega))).2.2, hpool.pNw,
      hpool.dispatch, hpool.panicL, hpool.payload, hpool.workers, hpool.len, fun i hi ↦ (hpool.wNew _ (inRange_ofNat hi
        (by have := hpool.wNw; unfold NoWrap at this; omega))).2.2, hpool.wNw, fun q hq ↦ (hpool.mem hq).2.2, ?_⟩,
    hpool.aligned, ⟨_, Nat.le_refl _, hpool.entry⟩, fun hT2 ↦ usable_agree (hlock hT2) fun q hq ↦ ?_, fun q hq ↦ ?_,
    hpool.live, hth.fresh (fun q hs ↦ istack_mine hrt hs) (fun q hq ↦ hpool.inLive hla.2.2 hq) fun j h0 hj ↦
      ⟨(hpool.cells j h0 hj).1, fun q hq ↦ ((hpool.cells j h0 hj).2 q hq).2.2⟩,
    ⟨hth.startApart (fun j h0 hj ↦ ⟨(hpool.thrs j h0 hj).1, (hpool.thrs j h0 hj).2.2.2.2⟩) (by rw [htls0]; exact hid)
      fun hT2 l hl q hq ↦ ?_, hth.named⟩, ?_, hth.blocks⟩,
    hdf'.trans hdf⟩)
  · -- the return address
    refine Eq.trans (show st'.pc = Int64.ofBitVec (env.load 0 48 8) from hh.2.2) (retOf_load (fun i hi ↦ ?_)
      fun i hi ↦ ?_)
    · exact (istack_mine hrt ((isr_iff hrt).2 (by rw [toNat_add_of_lt (by omega)]; omega))).1
    · have e : ib m0 + BitVec.ofNat 64 (48 + i) = rspOf m0 + BitVec.ofNat 64 i := by
        rw [← addr_add, BitVec.sub_add_cancel]
      show st.data.dmem.get? (ib m0 + BitVec.ofNat 64 (48 + i)) = _
      rw [e]
      have hn : (rspOf m0 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat + i := toNat_add_of_lt (by omega)
      have hs : scratchRet m0 (initStack Sc) (rspOf m0 + BitVec.ofNat 64 i) := (isr_iff hrt).2 (by omega)
      have hmine := istack_mine hrt hs
      refine f4.get_eq hmine.2 (fun hv ↦ ?_) id hmine.1
      rcases hv with hv | (hv | ⟨hT2, hv⟩) | hv | hv
      · rw [is_iff hrt] at hv; omega
      · exact hoff _ hv hs
      · exact (ready_off (hstd hT2).2.1 hv).1 hs
      · exact hmine.2 hv
      · exact not_isNone_of_isSome hmine.1 hv
  · refine (hm'.regs _ _ wB'_rsp).trans ?_
    show ib m0 + BitVec.ofInt 64 56 = _
    rw [show BitVec.ofInt 64 56 = BitVec.ofNat 64 (48 + 8) by decide, ← addr_add, BitVec.sub_add_cancel]
  · exact (hm'.regs _ _ (wB'_saved r hr')).trans ((hsv.1 r hr').trans (a.saved r hr'))
  · -- `POOL`'s first word: `Once::call` writes its stack and the word after the closure
    refine wP.of_agree fun i hi ↦ ?_
    have hin := inRange_ofNat (a := addrOf poolLabel) hi (by omega)
    rw [hd]
    refine hs2 _ fun hq ↦ hq.elim (first_in hin).2 fun hq ↦ hoff _ (static_in (first_in hin).1) ?_
    rw [onceStack_eq, scratch_iff (by rw [hrm]; omega), hrm] at hq
    exact (isr_iff hrt).2 ⟨nums_o hq.1, Nat.lt_add_right 8 (Nat.lt_of_lt_of_le hq.2 (Nat.sub_le _ _))⟩
  · rw [hd]; exact hw0
  · -- no thread is panicking
    unfold NoPanic at hnp ⊢
    refine hnp.of_agree fun i hi ↦ ?_
    have hg := hsG _ (inRange_ofNat (a := addrOf globalPanicCountLabel) hi (by omega))
    have hmp := hnp.1 i hi
    have hV : ¬ O (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) := fun ho ↦ ho.elim
      (fun hs ↦ hg.1 ((isr_iff hrt).2 (by have := (is_iff hrt).1 hs; omega))) hg.2.2
    have hq1 := (e2 _ hV).trans (e1 _ hV)
    rw [hd, e4 _ hV, ← hq1]
    refine (Frame.of_post hrp).get_eq hg.2.1 (fun hs ↦ ?_) (fun hc ↦ ?_) (hk _ hmp)
    · rw [scratch_iff (by rw [hr1]; omega), hr1] at hs
      exact hg.1 ((isr_iff hrt).2 ⟨nums_j hj' hs.1, Nat.lt_add_right 8 (lt_sub2 hs.2)⟩)
    · rcases hc with (hc | hc) | ⟨hT2, hc⟩
      · exact hg.1 ((isr_iff hrt).2 (by have := (ib_in hrt (by decide) (by decide)).1 hc; omega))
      · exact hg.2.2 (first_in hc).1
      · exact (ready_off (hstd hT2).2.1 hc).2.2 (.inr (.inr (.inl (inRange_ofNat hi (by omega)))))
  · -- std's private statics: `Once::call` does not write them
    have hst := ready_off (hstd hT2).2.1 hq
    rw [hd]
    refine e4 _ fun ho ↦ ho.elim (fun hs ↦ hst.1 ((isr_iff hrt).2 ?_)) fun hs ↦ hst.2.2 (.inl (static_in hs))
    have := (is_iff hrt).1 hs
    omega
  · rcases hq with hq | ⟨j, h0, hj, hq⟩
    · exact ⟨(hpool.mem hq).1, (hpool.mem hq).2.1, hoffS q (hpool.mem hq).1⟩
    · obtain ⟨g1, -, -, -, g4⟩ := hpool.thrs j h0 hj
      obtain ⟨t, ht, rfl⟩ := exists_of_inRange hq
      exact ⟨g4 _ hq, hla.1 _ g1 t ht, hoffS _ (g4 _ hq)⟩
  · have hr : (addrOf l.1, l.2) ∈ spawnStatics tb := List.mem_append_right _ (List.mem_map_of_mem hl)
    exact ⟨mapped_inRange ((hstd hT2).2.1.1 _ hr).1 hq, (ready_off (hstd hT2).2.1 ⟨_, hr, hq⟩).2.1⟩
  · exact fun q hq h0 ↦ by rw [hd]; exact hhk q hq (a.hole q hq h0)

/-- **The setup up to its call of `Once::call`**, and what is known there: the callee's precondition; at each entry of the closure the closure's own; at the closure's return what `Once::call` asks of it; and from `Once::call`'s return
the setup's. -/
theorem to_once_known (hp : NativeRustcX64.Placed code k) {σ : RtState} {m0 : MachineData} (h0 : InitPre rt (initStack Sc) σ T tb off m0) :
    Eventually (step1 Host.exe) (fun st1 ↦ st1.pc = Kraken.label! onceCallLabel ∧ ∃ c, OncePre rt (Sc + 736) σ (Kraken.label! poolOnceClosureLabel) st1.data ∧
      (∀ m1, OnceCallback rt (Sc + 736) σ st1.data m1 → OnceKept Sc σ c m0 m1 ∧ ClosurePre rt Sc σ c (addrOf poolLabel) T m1 ∧ (2 ≤ T → SpawnReady Sc σ c (addrOf poolLabel) tb m1)) ∧
      (∀ m1 m2, OnceCallback rt (Sc + 736) σ st1.data m1 → ClosurePostT rt Sc σ c (addrOf poolLabel) tb off T m1 m2 → OnceReturn σ st1.data m1 m2) ∧
      ∀ st2, st2.pc = retOf st1.data ∧ rspOf st2.data = rspOf st1.data + 8#64 ∧ OncePost rt (Sc + 736) σ (fun _ m1 m2 ↦ ClosurePostT rt Sc σ c (addrOf poolLabel) tb off T m1 m2) st1.data st2.data →
        Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ PoolInitPost rt (initStack Sc) tb off σ T m0 st.data ∧ st.data.df = false) st2)
      ⟨m0, Kraken.label! poolInitLabel⟩ := by
  have h : Entry rt Sc σ T tb m0 := Entry.of_pre h0
  rw [show poolInitLabel = entryLabel from rfl, hp.label entry_at, init_zero]
  refine (to_once hp h).mono fun st1 ⟨hpc1, hret1, a⟩ ↦ ?_
  obtain ⟨hrt, -, -, hw3, ⟨hvt, hvnw, hvoff⟩, -, -, hnw, hoff, hgot, -, -, hpOwn, -, -, hal, herr, herrOff, -, -, -, -⟩ := id h
  have hR := r0 hrt
  have hrm : (rspOf st1.data).toNat = (rspOf m0).toNat - 48 := by rw [a.rsp, ib_toNat hrt]
  have hpreO : RtPre rt (Sc + 736 + onceFrame) σ st1.data := RtPre.of_push (j := 48) hrt a.rsp a.kept a.same
  -- `Once::call`'s stack is the setup's
  have hsr : ∀ q, scratchRet st1.data (Sc + 736 + onceFrame) q → scratchRet m0 (initStack Sc) q := fun q hq ↦ by
    rw [onceStack_eq, scratchRet_iff (by rw [hrm]; omega) (by rw [hrm]; omega), hrm] at hq
    exact (isr_iff hrt).2 ⟨nums_o hq.1, Nat.lt_of_lt_of_le hq.2 (Nat.add_le_add_right (Nat.sub_le _ _) 8)⟩
  have hB : ∀ q, InRange (ib m0) 48 q → scratchRet m0 (initStack Sc) q := fun q hq ↦
    (isr_iff hrt).2 (by have := (ib_in0 hrt (by decide)).1 hq; omega)
  have hW : ∀ q, InRange (addrOf poolLabel + 8#64) 4 q → InRange (addrOf poolLabel) 16 q := fun q hq ↦
    static_in (word_in hq)
  have hw3' : WordAt st1.data.dmem (reg st1.data .rdi) 4 3 := by
    rw [a.rdi]
    exact hw3.of_agree fun i hi ↦ a.same _ fun hq ↦ hoff _ (hW _ (inRange_ofNat hi (by omega))) (hB _ hq)
  have hwnw : NoWrap (reg st1.data .rdi) 4 := by
    rw [a.rdi]
    unfold NoWrap at hnw ⊢
    rw [show addrOf poolLabel + 8#64 = addrOf poolLabel + BitVec.ofNat 64 8 from rfl, toNat_add_of_lt (by omega)]
    omega
  have hwg : GotApart (reg st1.data .rdi) 4 := by
    rw [a.rdi]; exact fun l hl i hi hq ↦ hgot l hl i hi (hW _ hq)
  have hwerr : Apart (reg st1.data .rdi) 4 (gotAddr "__errno_location") 8 := by
    rw [a.rdi]
    unfold NoWrap at hnw
    unfold Apart at herrOff ⊢
    rw [show addrOf poolLabel + 8#64 = addrOf poolLabel + BitVec.ofNat 64 8 from rfl, toNat_add_of_lt (by omega)]
    omega
  have hvt' : WordAt st1.data.dmem (reg st1.data .rdx + 32#64) 8
      (Kraken.label! poolOnceClosureLabel).toBitVec.toNat := by
    rw [a.rdx]
    exact hvt.of_agree fun i hi ↦ a.same _ fun hq ↦ (hvoff _ (inRange_ofNat hi (by omega))).1 (hB _ hq)
  refine ⟨hpc1, ib m0 + BitVec.ofNat 64 32, ⟨hpreO, a.df, by omega, .inl hw3', hwnw, fun q hq ↦ ?_, hwg, hvt', by rw [a.rdx]; exact hvnw, fun q hq ↦ ?_,
      herr.frame a.kept hsr, hwerr⟩, fun m1 hcb ↦ ⟨once_kept h a hcb, closure_pre h a hcb, fun hT2 ↦ spawn_ready h hT2 a hcb⟩, fun m1 m2 hcb h3 ↦ closure_ret h a hcb h3, fun st2 ⟨hpc2, hr2, hsv, hdf2, hpost2, _, hhk⟩ ↦ ?_⟩
  · rw [a.rdi] at hq
    exact ⟨hpOwn q (word_in hq), fun hs ↦ hoff q (hW q hq) (hsr q hs)⟩
  · rw [a.rdx] at hq
    exact ⟨fun hs ↦ (hvoff q hq).1 (hsr q hs), fun hq' ↦ (hvoff q hq).2.2 (by rwa [a.rdi] at hq')⟩
  · obtain ⟨m1, m2, hcb, -, hq, hk2, hw0, hs2⟩ := hpost2 hw3'
    exact (back (E := fun _ ↦ False) hp h a (hpc2.trans hret1) hr2 hsv hdf2 hcb hq hk2 hw0 hs2 hhk).mono fun _ h ↦ h.resolve_right id

/-- **`POOL`'s setup from one entry `m0`**, from `Once::call`'s contract (its closure with `Sc + 736` bytes of stack) and the closure's run
from each of its entries that `m0` leads to (`OnceKept`), the ends of both in `E`. -/
theorem poolInit_of_closure_at (hp : NativeRustcX64.Placed code k) (honce : OnceCallOr rt (Sc + 736) E) {σ : RtState} {m0 : MachineData}
    (h0 : InitPre rt (initStack Sc) σ T tb off m0)
    (hclosure : ∀ c m1, OnceKept Sc σ c m0 m1 → ClosurePre rt Sc σ c (addrOf poolLabel) T m1 → (2 ≤ T → SpawnReady Sc σ c (addrOf poolLabel) tb m1) →
      Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m1 ∧ rspOf st.data = rspOf m1 + 8#64 ∧
        ClosurePostT rt Sc σ c (addrOf poolLabel) tb off T m1 st.data) ∨ E st) ⟨m1, Kraken.label! poolOnceClosureLabel⟩) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      PoolInitPost rt (initStack Sc) tb off σ T m0 st.data ∧ st.data.df = false) ∨ E st) ⟨m0, Kraken.label! poolInitLabel⟩ := by
  refine Eventually.bind (to_once_known hp h0) fun st1 ⟨hpc1, c, hpre, hcl, hret, hback⟩ ↦ ?_
  refine run_at hpc1 (Eventually.bind (honce σ (Kraken.label! poolOnceClosureLabel) (fun m ↦ m = st1.data) (fun _ m1 m2 ↦ ClosurePostT rt Sc σ c (addrOf poolLabel) tb off T m1 m2) ?_ st1.data ⟨rfl, hpre⟩)
    fun st2 hst2 ↦ ?_)
  · rintro m rfl m1 hcb
    obtain ⟨g1, g2, g3⟩ := hcl m1 hcb
    exact (hclosure _ m1 g1 g2 g3).mono fun st h' ↦ h'.imp (fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, hret m1 _ hcb h3, h3⟩) id
  · exact hst2.elim (fun h ↦ (hback st2 h).mono fun _ ↦ .inl) fun h ↦ .done _ (.inr h)

/-- **`POOL`'s setup at one thread count meets its contract**, from `Once::call`'s and the closure's at that count, the ends of both in
`E`. -/
theorem poolInit_of_closure_or (hp : NativeRustcX64.Placed code k) (honce : OnceCallOr rt (Sc + 736) E)
    (hclosure : ∀ σ c P, P = addrOf poolLabel → Fmt.SpecOr (step1 Host.exe) E (Kraken.label! poolOnceClosureLabel)
      (fun m ↦ ClosurePre rt Sc σ c P T m ∧ (2 ≤ T → SpawnReady Sc σ c P tb m)) (ClosurePostT rt Sc σ c P tb off T)) :
    PoolInitOrAt rt (initStack Sc) tb off T E := fun σ _ h0 ↦
  poolInit_of_closure_at hp honce h0 fun c m1 _ h1 h2 ↦ hclosure σ c _ rfl m1 ⟨h1, h2⟩

/-- **`Once::call` with what follows its closure and itself**: if each return of the call leads to `E`, and each entry of the closure does where its return does, the call leads to `E`. -/
@[expose] def OnceCallThen (rt : Runtime) (S : Nat) (E : MachineState → Prop) : Prop :=
  ∀ (σ : RtState) (f : Int64) (Q : MachineData → MachineData → Prop) (m : MachineData), OncePre rt S σ f m →
    (∀ m1, OnceCallback rt S σ m m1 → (∀ st, st.pc = retOf m1 ∧ rspOf st.data = rspOf m1 + 8#64 ∧ OnceReturn σ m m1 st.data ∧ Q m1 st.data → Eventually (step1 Host.exe) E st) → Eventually (step1 Host.exe) E ⟨m1, f⟩) →
    (∀ st, st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ OncePost rt S σ (fun _ ↦ Q) m st.data → Eventually (step1 Host.exe) E st) →
    Eventually (step1 Host.exe) E ⟨m, Kraken.label! onceCallLabel⟩

/-- **The setup with what follows it**: if each state at its return leads to `E`, its call does. -/
@[expose] def PoolInitThen (rt : Runtime) (S : Nat) (tb : BitVec 64) (off T : Nat) (E : MachineState → Prop) : Prop :=
  ∀ (σ : RtState) (m : MachineData), InitPre rt S σ T tb off m →
    (∀ st, st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PoolInitPost rt S tb off σ T m st.data ∧ st.data.df = false → Eventually (step1 Host.exe) E st) →
    Eventually (step1 Host.exe) E ⟨m, Kraken.label! poolInitLabel⟩

/-- **`POOL`'s setup with what follows it**, from `Once::call` and the closure in this form. -/
theorem poolInit_of_closure_then (hp : NativeRustcX64.Placed code k) (honce : OnceCallThen rt (Sc + 736) E)
    (hclosure : ∀ σ c P m, P = addrOf poolLabel → ClosurePre rt Sc σ c P T m ∧ (2 ≤ T → SpawnReady Sc σ c P tb m) →
      (∀ st, st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ClosurePostT rt Sc σ c P tb off T m st.data → Eventually (step1 Host.exe) E st) →
      Eventually (step1 Host.exe) E ⟨m, Kraken.label! poolOnceClosureLabel⟩) : PoolInitThen rt (initStack Sc) tb off T E := by
  intro σ m0 h0 hX
  refine Eventually.bind (to_once_known hp h0) fun st1 ⟨hpc1, c, hpre, hcl, hret, hback⟩ ↦ ?_
  refine run_at hpc1 (honce σ _ (fun m1 m2 ↦ ClosurePostT rt Sc σ c (addrOf poolLabel) tb off T m1 m2) st1.data hpre (fun m1 hcb hk ↦ ?_) fun st2 h2 ↦ (hback st2 h2).bind hX)
  exact hclosure σ _ _ m1 rfl (hcl m1 hcb).2 fun st ⟨h1, h2, h3⟩ ↦ hk st ⟨h1, h2, hret m1 _ hcb h3, h3⟩

/-- `Once::call`'s contract is the case of the stop entries. -/
theorem onceCallOr_atStop {S : Nat} (h : OnceCallSpec rt S) : OnceCallOr rt S AtStop := fun σ f P Q hcl m hm ↦
  (h (fun _ ↦ True) σ f P Q (fun m hP m1 hcb ↦ (hcl m hP m1 hcb).mono fun _ h' ↦ h'.imp_right (⟨·, trivial⟩)) m hm).mono
    fun _ h' ↦ h'.imp_right (·.1)

/-- **`POOL`'s setup at one thread count meets its contract**, from `Once::call`'s (its closure with `Sc + 736` bytes of
stack) and the closure's at that count. -/
theorem poolInit_of_closure (hp : NativeRustcX64.Placed code k) (honce : OnceCallSpec rt (Sc + 736))
    (hclosure : ∀ σ c P, SpecOrStop (Kraken.label! poolOnceClosureLabel)
      (fun m ↦ ClosurePre rt Sc σ c P T m ∧ (2 ≤ T → SpawnReady Sc σ c P tb m)) (ClosurePostT rt Sc σ c P tb off T)) :
    PoolInitSpecAt rt (initStack Sc) tb off T :=
  poolInit_of_closure_or hp (onceCallOr_atStop honce) fun σ c P _ ↦ hclosure σ c P

/-- With one thread, what the closure leaves is a pool with no thread started. -/
theorem ClosurePost.many {c P : BitVec 64} {m m' : MachineData} (h : ClosurePost rt Sc σ c P m m')
    (hno : ∀ j, 0 < j → σ.tls j = 0) : ClosurePostT rt Sc σ c P tb off 1 m m' := by
  obtain ⟨hdf, hh, σ', p, wp, hrp, hng, hlive, hbp, hbw, wP, wD, wL, wY, wW, wN, hal, wE, wO, hsame⟩ := h
  have hnew : ∀ {b : BitVec 64} {n : Nat}, Blk σ m σ' m' b n → ∀ q, InRange b n q → NewAt σ m σ' m'.dmem q :=
    fun hb q hq ↦ by
      obtain ⟨t, ht, rfl⟩ := exists_of_inRange hq
      exact ⟨(hb.2.2 t ht).1, (hb.2.2 t ht).2, hb.1 t ht⟩
  refine ⟨hdf, hh, σ', p, wp, ⟨hrp.1, hrp.inv, hrp.apart, fun q hq ↦ hrp.frame q fun h ↦ hq ?_,
    fun q hq ↦ (hrp.owns q hq).imp_right fun h ↦ h.imp_right .inl, hrp.got,
    rfl, rfl⟩, hng, wP, ⟨Nat.le_refl _, hnew hbp, hnew hbw,
    hbp.2.1, hbw.2.1, wD, wL, wY, wW, wN, hal, wE, fun j hj ↦ .inl ?_,
    fun j h0 h1 ↦ by omega, fun j h0 h1 ↦ by omega, ?_, ?_, fun b hb ↦ ?_, fun j h0 h1 ↦ by omega⟩,
    .none hno hsame.1 fun b hb hn q hq ↦ ?_, fun h2 ↦ absurd h2 (by decide)⟩
  · exact h.imp_right fun h ↦ h.imp_right fun h ↦ h.imp_left .inl
  · obtain rfl : j = 0 := by omega
    exact wO
  · rw [hlive]; exact List.mem_cons_self
  · rw [hlive]; exact List.mem_cons_of_mem _ List.mem_cons_self
  · rw [hlive]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)
  · rw [hlive] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hbp.new hq
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact hbw.new hq
      · exact absurd hb hn

/-- **`POOL`'s setup with one thread**: from `Once::call`, `malloc` and `posix_memalign` alone. No thread is created. -/
theorem poolInit_one {k' : Nat} (hp : NativeRustcX64.Placed code k)
    (hp' : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure02.code k')
    (honce : OnceCallSpec rt (Sc + 736)) (hmal : MallocSpec rt Sc) (hpos : PosixMemalignSpec rt Sc) :
    PoolInitSpecAt rt (initStack Sc) tb off 1 :=
  poolInit_of_closure hp honce fun σ c P m h ↦ (closure_one hp' hmal hpos σ c P m h.1).mono fun _ h' ↦
    h'.imp_left fun ⟨a, b, c⟩ ↦ ⟨a, b, c.many h.1.noThread⟩

/-- **`POOL`'s setup with `T ≥ 2` threads**, from one turn of the closure's loop (`SpawnTurn`, open). -/
theorem poolInit_many {k' : Nat} (hp : NativeRustcX64.Placed code k)
    (hp' : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure02.code k')
    (honce : OnceCallSpec rt (Sc + 736)) (hmal : MallocSpec rt Sc) (hpos : PosixMemalignSpec rt Sc)
    (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr") (hturn : SpawnTurn rt Sc off k' tb)
    (hT2 : 2 ≤ T) : PoolInitSpecAt rt (initStack Sc) tb off T :=
  poolInit_of_closure hp honce fun σ c P m h ↦
    closure_many hp' hmal hpos htls hplt hturn hT2 σ c P m ⟨h.1, h.2 hT2⟩

/-- **`PoolInitSpec` at every thread count**, from `Once::call`, the C library's three contracts, the placement of the two
functions and one turn of the closure's loop (`SpawnTurn`, open). -/
theorem poolInit_at {k' : Nat} (hp : NativeRustcX64.Placed code k)
    (hp' : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure02.code k')
    (honce : OnceCallSpec rt (Sc + 736)) (hmal : MallocSpec rt Sc) (hpos : PosixMemalignSpec rt Sc)
    (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr") (hturn : SpawnTurn rt Sc off k' tb) :
    ∀ T, PoolInitSpecAt rt (initStack Sc) tb off T := by
  intro T σ m h
  have hT : 1 ≤ T := (Entry.of_pre h).topo.elim fun _ h ↦ h.elim fun _ h ↦ h.2.2.2.2
  rcases Nat.lt_or_ge T 2 with hT2 | hT2
  · obtain rfl : T = 1 := by omega
    exact poolInit_one hp hp' honce hmal hpos σ m h
  · exact poolInit_many hp hp' honce hmal hpos htls hplt hturn hT2 σ m h

/-- **`POOL`'s setup from one entry `m`, its ends in `E`**, which has the ends of the closure's own code; the turns of the closure end in `E`
too, from each of its entries that `m` leads to (`OnceKept`). With one thread there is no turn. -/
theorem poolInit_or_at {k' : Nat} (hp : NativeRustcX64.Placed code k)
    (hp' : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure02.code k')
    (honce : OnceCallOr rt (Sc + 736) E) (hmal : MallocSpec rt Sc) (hpos : PosixMemalignSpec rt Sc)
    (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr") (hE : ClosureEnds T (addrOf poolLabel) E)
    {σ : RtState} {m : MachineData} (h : InitPre rt (initStack Sc) σ T tb off m)
    (hturn : 2 ≤ T → ∀ c m1, OnceKept Sc σ c m m1 → ClosurePre rt Sc σ c (addrOf poolLabel) T m1 → SpawnReady Sc σ c (addrOf poolLabel) tb m1 →
      ∀ p wp, SpawnTurnAt rt Sc off k' tb E σ c (addrOf poolLabel) T m1 p wp) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      PoolInitPost rt (initStack Sc) tb off σ T m st.data ∧ st.data.df = false) ∨ E st) ⟨m, Kraken.label! poolInitLabel⟩ := by
  have hT : 1 ≤ T := (Entry.of_pre h).topo.elim fun _ h ↦ h.elim fun _ h ↦ h.2.2.2.2
  rcases Nat.lt_or_ge T 2 with hT2 | hT2
  · obtain rfl : T = 1 := by omega
    exact poolInit_of_closure_at hp honce h fun c m1 _ h1 _ ↦ (closure_one_or hp' hmal hpos σ c _ hE m1 h1).mono
      fun _ h' ↦ h'.imp_left fun ⟨a, b, c⟩ ↦ ⟨a, b, c.many h1.noThread⟩
  · exact poolInit_of_closure_at hp honce h fun c m1 g h1 h2 ↦
      closure_many_at hp' hmal hpos htls hplt hT2 hE h1 (h2 hT2) (hturn hT2 c m1 g h1 (h2 hT2))

/-- **`POOL`'s setup at every thread count, its ends in `E`**, from one turn of the loop at every entry of the closure (`SpawnTurnOr`). -/
theorem poolInit_or {k' : Nat} (hp : NativeRustcX64.Placed code k)
    (hp' : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure02.code k')
    (honce : OnceCallOr rt (Sc + 736) E) (hmal : MallocSpec rt Sc) (hpos : PosixMemalignSpec rt Sc)
    (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr") (hE : ClosureEnds T (addrOf poolLabel) E)
    (hturn : 2 ≤ T → SpawnTurnOr rt Sc off k' tb E) : PoolInitOrAt rt (initStack Sc) tb off T E := fun σ _ h ↦
  poolInit_or_at hp hp' honce hmal hpos htls hplt hE h fun hT2 c m1 _ h1 h2 p wp ↦ hturn hT2 σ c _ T m1 p wp h1 h2

/-- **`POOL`'s setup at every thread count, with what follows it.** -/
theorem poolInit_then {k' : Nat} (hp : NativeRustcX64.Placed code k)
    (hp' : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure02.code k')
    (honce : OnceCallThen rt (Sc + 736) E) (hmal : MallocSpec rt Sc) (hpos : PosixMemalignSpec rt Sc)
    (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr") (hE : ClosureEnds T (addrOf poolLabel) E)
    (hturn : 2 ≤ T → SpawnTurnThen rt Sc off k' tb E) : PoolInitThen rt (initStack Sc) tb off T E := by
  intro σ m h
  have hT : 1 ≤ T := (Entry.of_pre h).topo.elim fun _ h ↦ h.elim fun _ h ↦ h.2.2.2.2
  rcases Nat.lt_or_ge T 2 with hT2 | hT2
  · obtain rfl : T = 1 := by omega
    exact poolInit_of_closure_then hp honce (fun σ c P m e h hX ↦ (closure_one_or hp' hmal hpos σ c P (e ▸ hE) m h.1).bind
      fun st h' ↦ h'.elim (fun ⟨a, b, c⟩ ↦ hX st ⟨a, b, c.many h.1.noThread⟩) (.done _)) σ m h
  · exact poolInit_of_closure_then hp honce (fun σ c P m e h hX ↦ closure_many_then hp' hmal hpos htls hplt (hturn hT2) hT2 (e ▸ hE) h.1 (h.2 hT2) hX) σ m h

/-- **`PoolInitSpec`**, if each turn of the thread loop meets `SpawnTurn`, and from the library's contracts: its precondition
and its postcondition are `InitPre` and `PoolInitPost`.

The stack: with the library at `Sc` bytes, `Once::call` at `Sc + 736`, the contract comes at `initStack Sc`, which is
`Sc + 736 + onceFrame + 48`. A `RuntimeContracts` whose setup has the budget `S` itself needs the library at the smaller
`Sc` with `initStack Sc = S`. -/
theorem poolInitSpec_of_turn {k' : Nat} (hp : NativeRustcX64.Placed code k)
    (hp' : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure02.code k')
    (honce : OnceCallSpec rt (Sc + 736)) (hmal : MallocSpec rt Sc) (hpos : PosixMemalignSpec rt Sc)
    (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr") (hturn : SpawnTurn rt Sc off k' tb) :
    PoolInitSpec rt (initStack Sc) tb off := by
  intro σ T m h
  obtain rfl : σ.tls 0 = tb := h.2.1
  exact (poolInit_at hp hp' honce hmal hpos htls hplt hturn T σ m h).mono fun _ h' ↦
    h'.imp_left fun ⟨a, b, c⟩ ↦ ⟨a, b, c.1⟩

end Run

end

#guard_axioms poolInit_or_at
#guard_axioms poolInit_or
#guard_axioms poolInit_then
#guard_axioms poolInit_one
#guard_axioms poolInit_many
#guard_axioms poolInitSpec_of_turn

end ProverAsm.Runtime.X64.PoolInit
