module

public import ProverAsm.Contract.Prove.ImageAll
public import ProverAsm.Witness.EntryProve
public import ProverAsm.Contract.Prove.ReturnsWarm
public import ProverAsm.Runtime.LibcWitness.TwoSite
public import ProverX64V3Clmul.Shim.Main
import ProverAsm.Contract.Prove.ColdPool
import ProverAsm.Heavy
public meta import ProverAsm.Contract.Prove.ColdStatics
public meta import ProverAsm.Contract.Prove.ImageListsAll

/-!
# A second call, with a pool of two threads

The state between two calls has a premise of its own (`WarmPre`), and a return gives it (`LeftCore`). Here one state
`mW` meets both for the whole image `proveImageAll`, on each host with the facts of `HostFacts` and `ThreadFacts`: the
pool is set up with two threads, and worker `1` has not started.

- `left_core`, `frame_ok`: `mW` is what a first call from the entry `mP` can leave, with the frame of a return.
- `left_ready`, `call_off`: so it meets the premise of `next_call`, but for `RuntimeContracts`.
- `warm_clauses`: the same state is the entry of a second call. `WarmClauses.warmPre` says what is missing for
  `WarmPre`: `RuntimeContracts` at the same witnesses.

The memory in the heap is the one that the pool's setup leaves on the small host (`Two.End`), but for the worker's block
of thread-local storage, which has the offsets of this host. The rest is the memory of the first entry, with `TOPOLOGY`
detected (two workers) and `POOL` set.

**What it does not show.** That a run of the entry goes from `mP` to `mW`.
-/

namespace ProverAsm.Witness.WarmProve

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness (wrt σ0 tlsBase CContracts rgN rgN')
open ProverAsm.Runtime.LibcWitness.Two (End σ2 tbE pE wE recA hE own2 live2 live_eq2 lines tb0 tb1 stw poolMem2)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.EntryLoaded (argR stackE wInput retE nat_ofNat nat_add no_buf dm_get)
open ProverAsm.Statement (Input InputAt OutputAt)
open ProverAsm.Statement.Commit.X64 (InRegions Scratches PoolReady PoolReadyCore)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)

attribute [local instance] ProverAsm.Runtime.LibcWitness.host

@[expose] public section

/-! ## The clauses -/

/-- **`WarmPre`'s clauses at given witnesses**, with `CContracts` for `RuntimeContracts`. -/
structure WarmClauses [Host] (I : Image) (rt : Runtime) (σ : RtState) (tb cell : BitVec 64) (off S n unit : Nat)
    (x : Input) (R M : BitVec 64 → Prop) (P : PoolSt) (buf : BitVec 64) (cap : Nat) (m : MachineData) (ret : Int64) :
    Prop where
  input : InputAt R m.dmem (reg m .rdi) x
  output : OutputAt m.dmem (reg m .rsi) buf cap unit
  stack : StackOk m n
  align : (rspOf m).toNat % 16 = 8
  df : m.df = false
  ret : BytesAt m.dmem (rspOf m) (LeanVM.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec ret.toBitVec))
  fits : RuntimeFits rt S
  cellEq : cell = tb + addrOf workerIdDtpoffLabel
  contracts : CContracts rt S tb
  pre : RtPre rt S σ m
  image : CallImage I σ tb off n unit R buf cap m
  ready : ReadyState σ tb cell off M m.dmem
  safe : MemSafe I σ M
  apart : ∀ p, CallByte n unit R buf cap m p → ¬ M p
  pool : P.At σ tb cell off m.dmem
  poolMem : ∀ p, P.mem σ m.dmem p → M p
  areas : ∀ p, R p → ¬ InRange (reg m .rsi) 32 p ∧ ¬ InRange buf (unit * cap) p ∧
    ¬ InRange (rspOf m - BitVec.ofNat 64 n) (n + 8) p ∧ ¬ σ.own p
  outp : ∀ p, InRange (reg m .rsi) 32 p → ¬ InRange buf (unit * cap) p ∧
    ¬ InRange (rspOf m - BitVec.ofNat 64 n) (n + 8) p ∧ ¬ σ.own p
  buffer : ∀ p, InRange buf (unit * cap) p → ¬ InRange (rspOf m - BitVec.ofNat 64 n) (n + 8) p ∧ ¬ σ.own p
  hole : HoleUnmapped m.dmem

/-- **What `WarmPre` asks beside these clauses**: `RuntimeContracts` at the same witnesses. -/
theorem WarmClauses.warmPre [Host] {I : Image} {rt : Runtime} {σ : RtState} {tb cell : BitVec 64}
    {off S Sw n unit : Nat} {x : Input} {R M : BitVec 64 → Prop} {P : PoolSt} {buf : BitVec 64} {cap : Nat}
    {m : MachineData} {ret : Int64}
    (h : WarmClauses I rt σ tb cell off S n unit x R M P buf cap m ret) (hc : RuntimeContracts rt S Sw tb cell off) :
    WarmPre I S Sw n unit x R buf cap m ret rt σ tb cell off M P where
  entry := ⟨h.input, h.output, h.stack, h.align, h.df, h.ret, ⟨rt, σ, tb, cell, off, hc, h.pre, rfl⟩, h.areas, h.outp,
    h.buffer, h.hole, h.canon⟩
  contracts := hc
  image := h.image
  ready := h.ready
  safe := h.safe
  apart := h.apart
  pool := h.pool
  poolMem := h.poolMem

/-! ## The state of the setup's end exists -/

theorem end_exists : Nonempty End := by
  obtain ⟨_, -, -, E, -⟩ := LibcWitness.Two.runs_of ProverAsm.Runtime.LibcWitness.host_tp.symm LibcWitness.Two.setup_site
  exact ⟨E⟩

/-! ## The facts on the host -/

/-- The thread-locals of a worker that the pool speaks of. -/
def warmLocals : List (Label × Nat) :=
  (scratchDtpoffLabel, scratchCellBytes) :: (workerIdDtpoffLabel, 8) :: startLocals

/-- **The thread-locals of a worker** are at the offsets `C`, below `CURRENT`'s, and two of them are apart. -/
structure ThreadFacts [Kraken.Labels] (C : Label → Nat) : Prop where
  addr : ∀ l ∈ warmLocals, addrOf l.1 = BitVec.ofNat 64 (C l.1) ∧ C l.1 + l.2 ≤ 152
  apart : ∀ a ∈ warmLocals, ∀ b ∈ warmLocals, a ≠ b → C a.1 + a.2 ≤ C b.1 ∨ C b.1 + b.2 ≤ C a.1

theorem scratch_mem : ((scratchDtpoffLabel, scratchCellBytes) : Label × Nat) ∈ warmLocals := List.mem_cons_self

theorem worker_mem : ((workerIdDtpoffLabel, 8) : Label × Nat) ∈ warmLocals :=
  List.mem_cons_of_mem _ List.mem_cons_self

theorem start_mem {l : Label × Nat} (h : l ∈ startLocals) : l ∈ warmLocals :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

theorem inTask_mem : ((inTaskDtpoffLabel, 1) : Label × Nat) ∈ warmLocals := start_mem List.mem_cons_self

theorem locals_diff : ∀ l ∈ startLocals, l ≠ (scratchDtpoffLabel, scratchCellBytes) ∧ l ≠ (workerIdDtpoffLabel, 8) := by
  heavy_decide

theorem scratch_worker : ((workerIdDtpoffLabel, 8) : Label × Nat) ≠ (scratchDtpoffLabel, scratchCellBytes) := by
  heavy_decide

/-- `TOPOLOGY`, `POOL` and the count of panics. -/
def dispatchStatics : List (Label × Nat) := [(topologyLabel, 24), (poolLabel, 16), (globalPanicCountLabel, 8)]

theorem start_statics : ∀ l ∈ startStatics, l ∈ proveImageAll.statics := by heavy_decide

theorem dispatch_statics : ∀ l ∈ dispatchStatics, l ∈ proveImageAll.statics := by heavy_decide

theorem setup_in : ∀ o ∈ setupObjs, o.In proveImageAll := by heavy_decide

theorem start_dispatch : ∀ l ∈ startStatics, ∀ s ∈ dispatchStatics, l ≠ s := by heavy_decide

theorem ready_dispatch : ∀ l ∈ [((globalPanicCountLabel, 8) : Label × Nat), (envLockLabel, 12), (hrkDevice, 8),
    (hrkAvail, 1), (hrkInsecure, 1), (gPowTablesLabel, 56)],
    l ∈ proveImageAll.statics ∧ l ≠ (topologyLabel, 24) ∧ l ≠ (poolLabel, 16) := by
  heavy_decide

theorem topo_ne_pool : ((topologyLabel, 24) : Label × Nat) ≠ (poolLabel, 16) := by heavy_decide

section
variable [Host] {G C : Label → Nat}

/-- A static is in its window. -/
theorem static_at (hF : HostFacts G C) {s : Label × Nat} (hs : s ∈ proveImageAll.statics) :
    addrOf s.1 = BitVec.ofNat 64 (idxAddr proveLabels s.1) ∧ 0x1000000 ≤ idxAddr proveLabels s.1 ∧
      idxAddr proveLabels s.1 + 0x4000 ≤ 0x5000000 ∧ s.2 ≤ 0x4000 := by
  have hl : s.1 ∈ proveLabels := static_labels hs
  have hx := List.idxOf_lt_length_of_mem hl
  have hn := hF.few
  have h2 : s.2 ≤ 0x4000 := prove_fits.statics s hs
  refine ⟨hF.data _ hl, ?_, ?_, h2⟩ <;> unfold idxAddr <;> omega

theorem static_rg (hF : HostFacts G C) {s : Label × Nat} (hs : s ∈ proveImageAll.statics) {q : BitVec 64}
    (h : InRange (addrOf s.1) s.2 q) : idxAddr proveLabels s.1 ≤ q.toNat ∧ q.toNat < idxAddr proveLabels s.1 + s.2 := by
  obtain ⟨e, h1, h2, h3⟩ := static_at hF hs
  rw [e] at h
  exact rgN h (by omega)

/-- One byte is in one static. -/
theorem static_one (hF : HostFacts G C) {a b : Label × Nat} (ha : a ∈ proveImageAll.statics)
    (hb : b ∈ proveImageAll.statics)
    {q : BitVec 64} (h : InRange (addrOf a.1) a.2 q) (h' : InRange (addrOf b.1) b.2 q) : a = b :=
  Classical.byContradiction fun hab => by
    obtain ⟨e, h1, h2, h3⟩ := static_at hF ha
    obtain ⟨e', h1', h2', h3'⟩ := static_at hF hb
    have hA := (link_ok hF).apart a ha b hb hab
    unfold Apart at hA
    rw [e, e', nat_ofNat (by omega), nat_ofNat (by omega)] at hA
    have := static_rg hF ha h
    have := static_rg hF hb h'
    omega

/-- A byte from `4744` on is off the runtime's GOT slots. -/
theorem got_off (hF : HostFacts G C) {a : BitVec 64} {n : Nat} (h : ∀ q, InRange a n q → 4744 ≤ q.toNat) :
    GotApart a n :=
  fun l hl i hi hin => by
    obtain ⟨e, h1, h2⟩ := hF.slot l (List.mem_append_right _ hl)
    have hq := h _ hin
    rw [e, nat_add (by omega)] at hq
    omega

omit [Host] in
theorem byte_one {p q : BitVec 64} (h : InRange p 1 q) : q = p := by
  unfold InRange at h
  have h0 : q - p = 0 := BitVec.eq_of_toNat_eq (by
    show (q - p).toNat = 0
    omega)
  exact (BitVec.sub_eq_iff_eq_add.mp h0).trans (BitVec.zero_add p)

theorem got_byte (hF : HostFacts G C) {p : BitVec 64} (h : 4744 ≤ p.toNat) : GotApart p 1 :=
  got_off hF fun q hq => by
    rw [byte_one hq]
    exact h

/-! ## The threads' blocks -/

/-- A thread-local of the thread `i`, by address: the dispatcher's block is at `0x30000000`, worker `1`'s at
`0x10000390`. -/
theorem local_at (hT : ThreadFacts C) {i : Nat} (hi : i < 2) {l : Label × Nat} (hl : l ∈ warmLocals) {q : BitVec 64}
    (h : InRange (tbE i + addrOf l.1) l.2 q) : C l.1 + l.2 ≤ 152 ∧
      ((i = 0 ∧ 0x30000000 + C l.1 ≤ q.toNat ∧ q.toNat < 0x30000000 + C l.1 + l.2) ∨
        (i = 1 ∧ 0x10000390 + C l.1 ≤ q.toNat ∧ q.toNat < 0x10000390 + C l.1 + l.2)) := by
  obtain ⟨e, h1⟩ := hT.addr l hl
  refine ⟨h1, ?_⟩
  have hi' : i = 0 ∨ i = 1 := by omega
  rcases hi' with rfl | rfl
  · rw [tb0, e, ← BitVec.ofNat_add] at h
    exact .inl ⟨rfl, rgN h (by omega)⟩
  · rw [tb1, e, ← BitVec.ofNat_add] at h
    exact .inr ⟨rfl, rgN h (by omega)⟩

theorem cell_eq (hT : ThreadFacts C) (i : Nat) :
    scratchCell (tbE i) (C scratchDtpoffLabel) = tbE i + addrOf scratchDtpoffLabel :=
  congrArg (tbE i + ·) (hT.addr _ scratch_mem).1.symm

/-- The words of a thread, as thread-locals. -/
theorem word_local {i : Nat} {q : BitVec 64} (h : ThreadWord tbE i q) :
    ∃ l ∈ warmLocals, l ≠ (scratchDtpoffLabel, scratchCellBytes) ∧ InRange (tbE i + addrOf l.1) l.2 q := by
  rcases h with h | ⟨-, l, hl, h⟩
  · exact ⟨_, worker_mem, scratch_worker, h⟩
  · exact ⟨l, start_mem hl, (locals_diff l hl).1, h⟩

/-- Two thread-locals share no byte, of one thread or of two. -/
theorem local_ne (hT : ThreadFacts C) {i j : Nat} (hi : i < 2) (hj : j < 2) {a b : Label × Nat} (ha : a ∈ warmLocals)
    (hb : b ∈ warmLocals) (hab : a ≠ b) {q : BitVec 64} (h : InRange (tbE i + addrOf a.1) a.2 q) :
    ¬ InRange (tbE j + addrOf b.1) b.2 q := fun h' => by
  have h1 := local_at hT hi ha h
  have h2 := local_at hT hj hb h'
  rcases hT.apart a ha b hb hab with h3 | h3 <;> omega

omit [Host] in
/-- Bytes in the two threads' blocks: off what the runtime owns, off the live blocks. -/
theorem block_off {q : BitVec 64} (h : (0x30000000 ≤ q.toNat ∧ q.toNat < 0x30000098) ∨
    (0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428)) : ¬ σ2.own q ∧ ∀ b ∈ σ2.live, ¬ InRange b.1 b.2 q :=
  ⟨fun h' => by have := own2 h'; omega, fun b hb h' => by have := live2 hb h'; omega⟩

theorem local_block (hT : ThreadFacts C) {i : Nat} (hi : i < 2) {l : Label × Nat} (hl : l ∈ warmLocals)
    {q : BitVec 64} (h : InRange (tbE i + addrOf l.1) l.2 q) : (0x30000000 ≤ q.toNat ∧ q.toNat < 0x30000098) ∨
      (0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428) := by
  have := local_at hT hi hl h
  omega

/-- The threads' own memory: worker `1`'s record and its thread-locals. -/
theorem own_at (hT : ThreadFacts C) {q : BitVec 64} (h : LateOwn σ2 2 tbE q) :
    (0x10000350 ≤ q.toNat ∧ q.toNat < 0x10000380) ∨ (0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428) := by
  rcases h with ⟨i, h0, hi, h | ⟨l, hl, h⟩⟩ | ⟨i, h0, hi, h⟩
  · obtain rfl : i = 1 := by omega
    exact .inl (rgN (A := 0x10000350) (n := 48) h (by decide))
  · obtain rfl : i = 1 := by omega
    have h1 := local_at hT hi (start_mem hl) h
    exact .inr (by omega)
  · obtain rfl : i = 1 := by omega
    have h1 := local_at hT hi worker_mem h
    exact .inr (by omega)

/-- What the pool's threads write between two dispatches: their own memory and some statics. -/
theorem late_at (hT : ThreadFacts C) {q : BitVec 64} (h : LateMem σ2 2 tbE q) :
    ((0x10000350 ≤ q.toNat ∧ q.toNat < 0x10000380) ∨ (0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428)) ∨
      StartStatic q :=
  (lateMem_iff.mp h).imp_left (own_at hT)

/-! ## The memory -/

variable [End]

/-- `TOPOLOGY`'s window and `POOL`'s. -/
abbrev topoAt : Nat := idxAddr proveLabels topologyLabel
abbrev poolAt : Nat := idxAddr proveLabels poolLabel

/-- The memory's bytes: worker `1`'s block, the heap of the setup's end, `TOPOLOGY` at `T` with two workers, `POOL` at
`P` with the `Pool`'s address, and the first entry's bytes. -/
def bytW (T P : Nat) (G C : Label → Nat) (i : Nat) : UInt8 :=
  if 0x10000390 ≤ i ∧ i < 0x10000428 then if i = 0x10000390 + C scratchDtpoffLabel + 16 then 0x40 else 0
  else if 0x10000000 ≤ i ∧ i < 0x20000000 then (End.e.dmem.get? (BitVec.ofNat 64 i)).getD 0
  else if T ≤ i ∧ i < T + 24 then if i = T then 2 else 0
  else if P ≤ i ∧ i < P + 16 then UInt8.ofNat (0x10000080 / 256 ^ (i - P))
  else bytP G C i

theorem bytW_topo {T P o : Nat} (hT : T + 0x4000 ≤ 0x5000000) (ho : o < 24) :
    bytW T P G C (T + o) = if o = 0 then 2 else 0 := by
  unfold bytW
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  by_cases h0 : o = 0
  · exact (ite_eq_left (by omega)).trans (ite_eq_left h0).symm
  · exact (ite_eq_right (by omega)).trans (ite_eq_right h0).symm

theorem bytW_pool {T P i : Nat} (hP : P + 0x4000 ≤ 0x5000000) (h : T + 24 ≤ P ∨ P + 16 ≤ T) (hi : i < 16) :
    bytW T P G C (P + i) = UInt8.ofNat (0x10000080 / 256 ^ i) := by
  unfold bytW
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

/-- The memory at the return, and at the next entry. -/
def dW (G C : Label → Nat) : DataMem := writeBytes ∅ 0#64 (bytW topoAt poolAt G C) 0x40001000

/-- The state: the registers of an entry. -/
def mW (G C : Label → Nat) : MachineData where
  regs := { rsp := 0x40000008, rdi := 0x28000000, rsi := 0x28000300 }
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp
  dmem := dW G C

theorem dW_get (p : BitVec 64) :
    (dW G C).get? p = if p.toNat < 0x40001000 then some (bytW topoAt poolAt G C p.toNat) else none := by
  rw [dW, get?_writeBytes _ _ _ _ _ (by decide), BitVec.sub_zero, Std.ExtHashMap.get?_eq_getElem?,
    Std.ExtHashMap.getElem?_empty]

theorem dW_at {A : Nat} (h : A < 0x40001000) : (dW G C).get? (BitVec.ofNat 64 A) = some (bytW topoAt poolAt G C A) := by
  rw [dW_get, nat_ofNat (by omega), ite_eq_left h]

theorem dW_some {p : BitVec 64} (h : p.toNat < 0x40001000) : ((dW G C).get? p).isSome := by
  rw [dW_get, ite_eq_left h]
  rfl

theorem dW_mapped {A n : Nat} (h : A + n ≤ 0x40001000) : Mapped (dW G C) (BitVec.ofNat 64 A) n := fun i hi =>
  dW_some (by rw [nat_add (by omega)]; omega)

/-- The stack below the return address is mapped. -/
theorem stack_ok {n : Nat} (hn : n ≤ 0x4000) : StackOk (mW G C) n := by
  have e : rspOf (mW G C) - BitVec.ofNat 64 n = BitVec.ofNat 64 (0x40000008 - n) := stack_low hn
  have hm : Mapped (dW G C) (BitVec.ofNat 64 (0x40000008 - n)) (n + 8) := dW_mapped (by omega)
  refine ⟨Nat.le_trans hn (show 0x4000 ≤ (0x40000008#64).toNat by decide),
    show (0x40000008#64).toNat + 8 ≤ 2 ^ 64 by decide, ?_⟩
  rw [e]
  exact hm

omit [End] in
/-- The windows of `TOPOLOGY` and `POOL`. -/
theorem windows_at (hF : HostFacts G C) : (0x1000000 ≤ topoAt ∧ topoAt + 0x4000 ≤ 0x5000000) ∧
    (0x1000000 ≤ poolAt ∧ poolAt + 0x4000 ≤ 0x5000000) ∧ (topoAt + 24 ≤ poolAt ∨ poolAt + 16 ≤ topoAt) := by
  have h1 := dispatch_statics (topologyLabel, 24) List.mem_cons_self
  have h2 := dispatch_statics (poolLabel, 16) (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨e1, a1, a2, -⟩ := static_at hF h1
  obtain ⟨e2, b1, b2, -⟩ := static_at hF h2
  have hA := (link_ok hF).apart _ h1 _ h2 topo_ne_pool
  unfold Apart at hA
  dsimp only at e1 e2 a1 a2 b1 b2 hA
  rw [e1, e2, nat_ofNat (by omega), nat_ofNat (by omega)] at hA
  exact ⟨⟨a1, a2⟩, ⟨b1, b2⟩, hA⟩

/-- In the heap, off worker `1`'s block, the memory is that of the setup's end. -/
theorem dW_heap {p : BitVec 64} (h : 0x10000000 ≤ p.toNat ∧ p.toNat < 0x20000000)
    (h' : p.toNat < 0x10000390 ∨ 0x10000428 ≤ p.toNat) : (dW G C).get? p = End.e.dmem.get? p := by
  have e : BitVec.ofNat 64 p.toNat = p := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (End.kept p (by omega))
  rw [dW_get, ite_eq_left (by omega), hb]
  refine congrArg some ?_
  unfold bytW
  rw [ite_eq_right (by omega), ite_eq_left h]
  have h3 : End.e.dmem.get? (BitVec.ofNat 64 p.toNat) = some b := by
    rw [e]
    exact hb
  exact congrArg (fun o ↦ Option.getD o 0) h3

/-- Off the heap, `TOPOLOGY` and `POOL`, the memory is that of the first entry. -/
theorem dW_off {p : BitVec 64} (h : p.toNat < 0x10000000 ∨ 0x20000000 ≤ p.toNat)
    (h1 : p.toNat < topoAt ∨ topoAt + 24 ≤ p.toNat) (h2 : p.toNat < poolAt ∨ poolAt + 16 ≤ p.toNat) :
    (dW G C).get? p = (dP G C).get? p := by
  have e : bytW topoAt poolAt G C p.toNat = bytP G C p.toNat := by
    unfold bytW
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [dW_get, dP_get, e]

omit [Host] [End] in
/-- A range at the start of a window. The address `A` is a variable here: a goal of `omega` with a closed address makes
Lean compute the place of the label in the list. -/
theorem window_in {A n : Nat} {q : BitVec 64} (h : A ≤ q.toNat ∧ q.toNat < A + n) (hA : A + 0x4000 ≤ 0x5000000)
    (hn : n ≤ 0x4000) : InRange (BitVec.ofNat 64 A) n q := rgN' h (by omega)

/-- Another static of the image is as at the first entry. -/
theorem dW_static (hF : HostFacts G C) {s : Label × Nat} (hs : s ∈ proveImageAll.statics) (h1 : s ≠ (topologyLabel, 24))
    (h2 : s ≠ (poolLabel, 16)) {q : BitVec 64} (hq : InRange (addrOf s.1) s.2 q) :
    (dW G C).get? q = (dP G C).get? q := by
  obtain ⟨⟨t1, t2⟩, ⟨p1, p2⟩, -⟩ := windows_at hF
  have m1 := dispatch_statics (topologyLabel, 24) List.mem_cons_self
  have m2 := dispatch_statics (poolLabel, 16) (List.mem_cons_of_mem _ List.mem_cons_self)
  have hr := static_rg hF hs hq
  obtain ⟨-, a1, a2, a3⟩ := static_at hF hs
  refine dW_off (by omega) (Classical.byContradiction fun h => h1 ?_) (Classical.byContradiction fun h => h2 ?_)
  · refine static_one hF hs m1 hq ?_
    show InRange (addrOf topologyLabel) 24 q
    rw [(static_at hF m1).1]
    exact window_in (A := topoAt) (by omega) t2 (by decide)
  · refine static_one hF hs m2 hq ?_
    show InRange (addrOf poolLabel) 16 q
    rw [(static_at hF m2).1]
    exact window_in (A := poolAt) (by omega) p2 (by decide)

/-- What the program only reads is as at the first entry. -/
theorem dW_fixed (hF : HostFacts G C) {r : BitVec 64 × Nat} (hr : r ∈ proveImageAll.fixed) {q : BitVec 64}
    (hq : InRange r.1 r.2 q) : (dW G C).get? q = (dP G C).get? q := by
  obtain ⟨⟨t1, t2⟩, ⟨p1, p2⟩, -⟩ := windows_at hF
  have m1 := dispatch_statics (topologyLabel, 24) List.mem_cons_self
  have m2 := dispatch_statics (poolLabel, 16) (List.mem_cons_of_mem _ List.mem_cons_self)
  have hoff := (link_ok hF).off r hr
  obtain ⟨A, e, h⟩ := region_at hF (List.mem_append_left _ hr)
  have hq' := hq
  rw [e] at hq'
  have hb := rgN hq' (by omega)
  refine dW_off (by omega) (Classical.byContradiction fun h => ?_) (Classical.byContradiction fun h => ?_)
  · refine hoff (addrOf topologyLabel, 24) (List.mem_map.mpr ⟨_, m1, rfl⟩) q hq ?_
    show InRange (addrOf topologyLabel) 24 q
    rw [(static_at hF m1).1]
    exact window_in (A := topoAt) (by omega) t2 (by decide)
  · refine hoff (addrOf poolLabel, 16) (List.mem_map.mpr ⟨_, m2, rfl⟩) q hq ?_
    show InRange (addrOf poolLabel) 16 q
    rw [(static_at hF m2).1]
    exact window_in (A := poolAt) (by omega) p2 (by decide)

/-- A word of the setup's end, off worker `1`'s block. -/
theorem heap_word {A n v : Nat} (h : ProverAsm.Runtime.WordAt End.e.dmem (BitVec.ofNat 64 A) n v)
    (hA : 0x10000000 ≤ A ∧ A + n ≤ 0x10000390) : ProverAsm.Runtime.WordAt (dW G C) (BitVec.ofNat 64 A) n v :=
  h.of_agree fun i hi => by
    have e := nat_add (A := A) (i := i) (by omega)
    exact dW_heap (by omega) (by omega)

/-- A word that the setup wrote at `hE + b`, before worker `1`'s block. -/
theorem setup_word {b n v : Nat} {a : BitVec 64}
    (h : ProverAsm.Runtime.WordAt End.e.dmem (BitVec.ofNat 64 hE + BitVec.ofNat 64 b) n v) (hb : b + n ≤ 800)
    (e : a = BitVec.ofNat 64 (hE + b)) : ProverAsm.Runtime.WordAt (dW G C) a n v := by
  have h0 : hE = 0x10000070 := rfl
  rw [e]
  exact heap_word (stw h) (by omega)

/-- A word of the first entry, at a place that did not change. -/
theorem low_word (hF : HostFacts G C) {l : Label} {k o n v : Nat} (hs : (l, k) ∈ proveImageAll.statics)
    (h1 : (l, k) ≠ (topologyLabel, 24)) (h2 : (l, k) ≠ (poolLabel, 16)) (hn : o + n ≤ k)
    (h : ProverAsm.Runtime.WordAt (dP G C) (addrOf l + BitVec.ofNat 64 o) n v) :
    ProverAsm.Runtime.WordAt (dW G C) (addrOf l + BitVec.ofNat 64 o) n v := h.of_agree fun i hi => by
  have hk : k ≤ 0x4000 := (static_at hF hs).2.2.2
  refine dW_static hF hs h1 h2 ?_
  show InRange (addrOf l) k _
  rw [ProverAsm.Runtime.add_ofNat_add]
  exact ProverAsm.Runtime.inRange_add (by omega)

theorem low_word0 (hF : HostFacts G C) {l : Label} {k n v : Nat} (hs : (l, k) ∈ proveImageAll.statics)
    (h1 : (l, k) ≠ (topologyLabel, 24)) (h2 : (l, k) ≠ (poolLabel, 16)) (hn : n ≤ k)
    (h : ProverAsm.Runtime.WordAt (dP G C) (addrOf l) n v) : ProverAsm.Runtime.WordAt (dW G C) (addrOf l) n v :=
  h.of_agree fun i hi => dW_static hF hs h1 h2
    (show InRange (addrOf l) k _ from ProverAsm.Runtime.inRange_add (by omega))

/-- A word in the dispatcher's block is as at the first entry. -/
theorem block_word (hF : HostFacts G C) {A n v : Nat} (hA : 0x30000000 ≤ A ∧ A + n ≤ 0x31000000)
    (h : ProverAsm.Runtime.WordAt (dP G C) (BitVec.ofNat 64 A) n v) :
    ProverAsm.Runtime.WordAt (dW G C) (BitVec.ofNat 64 A) n v := h.of_agree fun i hi => by
  obtain ⟨⟨t1, t2⟩, ⟨p1, p2⟩, -⟩ := windows_at hF
  have e := nat_add (A := A) (i := i) (by omega)
  exact dW_off (by omega) (by omega) (by omega)

/-! ## The runtime -/

omit [Host] [End] in
/-- The live blocks are in the heap. -/
theorem live_heap {b : BitVec 64 × Nat} (hb : b ∈ σ2.live) {q : BitVec 64} (h : InRange b.1 b.2 q) :
    0x10000080 ≤ q.toNat ∧ q.toNat < 0x10000380 := by
  have := live2 hb h
  omega

theorem rt_at (hF : HostFacts G C) : RtAt (wrt 64) σ2 (dW G C) := by
  obtain ⟨hi, ⟨l1, l2, l3⟩, -⟩ := End.rt
  obtain ⟨-, -, -, -, ⟨g1, -, g3⟩, -⟩ := rtPre hF
  refine ⟨(wrt 64).inv_frame _ _ _ hi fun p hp => ?_, ⟨l1, l2, fun b hb => ⟨fun i hi => ?_, (l3 b hb).2⟩⟩,
    fun l hl => ⟨?_, (g1 l hl).2.1, fun i hi ho => ?_⟩, fun b hb => got_off hF fun q hq => ?_, g3⟩
  · have := own2 hp
    exact dW_heap (by omega) (by omega)
  · exact dW_some (by have := live_heap hb (ProverAsm.Runtime.inRange_add hi); omega)
  · refine ProverAsm.Runtime.WordAt.of_agree (g1 l hl).1 fun i hi => ?_
    obtain ⟨⟨t1, t2⟩, ⟨p1, p2⟩, -⟩ := windows_at hF
    obtain ⟨e, h1, h2⟩ := hF.slot l (List.mem_append_right _ hl)
    have e' : (gotAddr l + BitVec.ofNat 64 i).toNat = G l + i := by rw [e, nat_add (by omega)]
    exact dW_off (by omega) (by omega) (by omega)
  · have h1 := own2 ho
    obtain ⟨e, h2, h3⟩ := hF.slot l (List.mem_append_right _ hl)
    rw [e, nat_add (by omega)] at h1
    omega
  · have := live_heap hb hq
    omega

/-! ## The scratches -/

omit [Host] [End] in
/-- An empty scratch at `B`, from its bytes. -/
theorem scratch_at {d : DataMem} {B : Nat} (hB : B + 40 ≤ 2 ^ 63)
    (h : ∀ o < 40, d.get? (BitVec.ofNat 64 (B + o)) = some (if o = 16 then 0x40 else 0)) :
    ScratchAt d (BitVec.ofNat 64 B) scratchEmpty := by
  have z : ∀ o n, o + n ≤ 16 ∨ 24 ≤ o ∧ o + n ≤ 40 →
      ProverAsm.Runtime.WordAt d (BitVec.ofNat 64 B + BitVec.ofNat 64 o) n 0 := fun o n ho => zero_word fun i hi => by
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_assoc, h (o + i) (by omega), ite_eq_right (by omega)]
  have z0 := z 0 8 (by decide)
  rw [show BitVec.ofNat 64 B + BitVec.ofNat 64 0 = BitVec.ofNat 64 B from BitVec.add_zero _] at z0
  refine ⟨z0, z 8 8 (by decide), ?_, ⟨0, z 24 8 (by decide), Nat.le_refl _⟩, ⟨0, z 32 1 (by decide), .inl rfl⟩,
    by decide, show (0x40#64).toNat + 64 * 0 ≤ 2 ^ 64 by decide, fun i hi => absurd hi (Nat.not_lt_zero _),
    fun i hi => ?_, ?_⟩
  · show ProverAsm.Runtime.WordAt d (BitVec.ofNat 64 B + BitVec.ofNat 64 16) 8 0x40
    refine wordAt_of_digits (by decide) fun i hi => ?_
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_assoc, h (16 + i) (by omega)]
    refine congrArg some ?_
    have hd : ∀ i < 8, (if 16 + i = 16 then (0x40 : UInt8) else 0) = UInt8.ofNat (0x40 / 256 ^ i) := by decide
    exact hd i hi
  · have hi : i < 40 := hi
    rw [← BitVec.ofNat_add, h i hi]
    rfl
  · unfold NoWrap
    rw [nat_ofNat (by omega)]
    show B + 40 ≤ 2 ^ 64
    omega

/-- The scratches of the two threads. -/
def scW (C : Label → Nat) : Scratches := ⟨tbE, C scratchDtpoffLabel, lines⟩

omit [Host] [End] in
theorem no_line {i : Nat} {q : BitVec 64} : ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q :=
  LibcWitness.Two.no_line

theorem tls_scratch (hF : HostFacts G C) (hT : ThreadFacts C) :
    TlsScratch σ2 2 tbE (C scratchDtpoffLabel) lines (dW G C) := by
  have hc : ∀ i, scratchCell (tbE i) (C scratchDtpoffLabel) = tbE i + addrOf scratchDtpoffLabel := cell_eq hT
  have hs : C scratchDtpoffLabel + 40 ≤ 152 := (hT.addr _ scratch_mem).2
  intro i hi
  refine ⟨?_, fun h => absurd h (Nat.lt_irrefl 0), fun j hj hij p hp hq => ?_, fun p hp => ⟨?_, no_line⟩, rfl,
    fun p hp => ?_, fun p hp => ?_⟩
  · have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl
    · have e : scratchCell (tbE 0) (C scratchDtpoffLabel) = BitVec.ofNat 64 (0x30000000 + C scratchDtpoffLabel) := by
        unfold scratchCell
        rw [tb0, ← BitVec.ofNat_add]
      rw [e]
      refine scratch_at (by omega) fun o ho => ?_
      obtain ⟨⟨t1, t2⟩, ⟨p1, p2⟩, -⟩ := windows_at hF
      have e' := nat_ofNat (A := 0x30000000 + C scratchDtpoffLabel + o) (by omega)
      rw [dW_off (p := BitVec.ofNat 64 (0x30000000 + C scratchDtpoffLabel + o)) (by omega) (by omega) (by omega),
        dP_at (by omega)]
      refine congrArg some ?_
      unfold bytP
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      by_cases h : o = 16
      · subst h
        exact (ite_eq_left rfl).trans (ite_eq_left rfl).symm
      · exact (ite_eq_right (by omega)).trans (ite_eq_right h).symm
    · have e : scratchCell (tbE 1) (C scratchDtpoffLabel) = BitVec.ofNat 64 (0x10000390 + C scratchDtpoffLabel) := by
        unfold scratchCell
        rw [tb1, ← BitVec.ofNat_add]
      rw [e]
      refine scratch_at (by omega) fun o ho => ?_
      rw [dW_at (by omega)]
      refine congrArg some ?_
      unfold bytW
      rw [ite_eq_left (by omega)]
      by_cases h : o = 16
      · subst h
        exact (ite_eq_left rfl).trans (ite_eq_left rfl).symm
      · exact (ite_eq_right (by omega)).trans (ite_eq_right h).symm
  · have hp := hp.resolve_right no_line
    have hq := hq.resolve_right no_line
    rw [hc] at hp hq
    have h1 := local_at hT hi scratch_mem hp
    have h2 := local_at hT hj scratch_mem hq
    omega
  · rw [hc] at hp
    exact (block_off (local_block hT hi scratch_mem hp)).1
  · obtain ⟨l, hl, hne, h⟩ := word_local hp
    have hb := local_block hT hi hl h
    refine ⟨dW_some (by omega), (block_off hb).1, fun j hj h' => ?_⟩
    rw [hc] at h'
    exact local_ne hT hi hj hl scratch_mem hne h h'
  · have hb : (0x30000000 ≤ p.toNat ∧ p.toNat < 0x30000098) ∨ (0x10000390 ≤ p.toNat ∧ p.toNat < 0x10000428) := by
      rcases hp with hp | hp
      · rw [hc] at hp
        exact local_block hT hi scratch_mem hp
      · obtain ⟨l, hl, -, h⟩ := word_local hp
        exact local_block hT hi hl h
    exact (block_off hb).2

/-! ## The pool -/

theorem once_new {i : Nat} (hi : i < 2) : ProverAsm.Runtime.WordAt (dW G C) (onceAddr wE i) 4 3 := by
  match i, hi with
  | 0, _ => exact setup_word End.st.o0 (by decide) (by decide)
  | 1, _ => exact setup_word End.st.o1 (by decide) (by decide)

/-- No worker has set its handle. -/
theorem not_started {i : Nat} (hi : i < 2) : ¬ ProverAsm.Runtime.WordAt (dW G C) (onceAddr wE i) 4 0 := fun h =>
  absurd (h.2.symm.trans (once_new hi).2) (by decide)

theorem pool_mem {q : BitVec 64} (h : PoolMem pE wE 2 (dW G C) q) :
    (0x10000080 ≤ q.toNat ∧ q.toNat < 0x10000300) ∨ (0x10000310 ≤ q.toNat ∧ q.toNat < 0x10000340) :=
  (poolMem2 (not_started (by decide)) (fun h => absurd h (not_started (by decide))) h).imp_right fun h =>
    h.resolve_right fun h => not_started (by decide) h.1

/-- The dispatcher's number. -/
abbrev cellW : BitVec 64 := tbP + addrOf workerIdDtpoffLabel

omit [Host] [End] in
theorem tb_eq : tbP = tbE 0 := tb0.symm

omit [End] in
/-- The statics that a dispatch reads are off the heap. -/
theorem statics_at (hF : HostFacts G C) (hT : ThreadFacts C) {q : BitVec 64} (h : DispatchStatics cellW q) :
    (0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000) ∨ (0x30000000 ≤ q.toNat ∧ q.toNat < 0x30000098) := by
  have m1 := dispatch_statics (topologyLabel, 24) List.mem_cons_self
  have m2 := dispatch_statics (poolLabel, 16) (List.mem_cons_of_mem _ List.mem_cons_self)
  rcases h with h | h | h
  · have h1 := static_rg hF m1 (q := q) (Nat.lt_of_lt_of_le h (by decide))
    have h2 := static_at hF m1
    dsimp only at h1 h2
    omega
  · have h1 := static_rg hF m2 (q := q) (Nat.lt_of_lt_of_le h (by decide))
    have h2 := static_at hF m2
    dsimp only at h1 h2
    omega
  · rw [show cellW = tbE 0 + addrOf workerIdDtpoffLabel from congrArg (· + addrOf workerIdDtpoffLabel) tb_eq] at h
    have h1 := local_at hT (i := 0) (by decide) worker_mem h
    dsimp only at h1
    omega

omit [End] in
theorem panic_at (hF : HostFacts G C) {q : BitVec 64} (h : InRange (addrOf globalPanicCountLabel) 8 q) :
    0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000 := by
  have m := (ready_dispatch (globalPanicCountLabel, 8) List.mem_cons_self).1
  have h1 := static_rg hF m h
  have h2 := static_at hF m
  dsimp only at h1 h2
  omega

theorem no_panic (hF : HostFacts G C) : NoPanic (dW G C) := by
  obtain ⟨m, h1, h2⟩ := ready_dispatch (globalPanicCountLabel, 8) List.mem_cons_self
  exact low_word0 hF m h1 h2 (Nat.le_refl 8) (first_state hF).panic

theorem pool_word (hF : HostFacts G C) : ProverAsm.Runtime.WordAt (dW G C) (addrOf poolLabel) 8 0x10000080 := by
  obtain ⟨-, ⟨p1, p2⟩, h3⟩ := windows_at hF
  rw [(static_at hF (dispatch_statics (poolLabel, 16) (List.mem_cons_of_mem _ List.mem_cons_self))).1]
  refine wordAt_of_digits (by decide) fun i hi => ?_
  show (dW G C).get? (BitVec.ofNat 64 poolAt + BitVec.ofNat 64 i) = _
  rw [← BitVec.ofNat_add, dW_at (by omega)]
  exact congrArg some (bytW_pool p2 h3 (by omega))

theorem pool_once (hF : HostFacts G C) :
    ProverAsm.Runtime.WordAt (dW G C) (addrOf poolLabel + BitVec.ofNat 64 8) 4 0 := by
  obtain ⟨-, ⟨p1, p2⟩, h3⟩ := windows_at hF
  rw [(static_at hF (dispatch_statics (poolLabel, 16) (List.mem_cons_of_mem _ List.mem_cons_self))).1]
  refine zero_word fun i hi => ?_
  show (dW G C).get? (BitVec.ofNat 64 poolAt + BitVec.ofNat 64 8 + BitVec.ofNat 64 i) = _
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_assoc poolAt 8 i, dW_at (by omega)]
  have hd : ∀ i < 4, UInt8.ofNat (0x10000080 / 256 ^ (8 + i)) = 0 := by decide
  exact congrArg some ((bytW_pool p2 h3 (by omega)).trans (hd i hi))

/-- The words of `TOPOLOGY`: two workers, and the setup complete. -/
theorem topo_word (hF : HostFacts G C) {o n v : Nat} (hn : o + n ≤ 24) (hv : v < 256 ^ n)
    (h : ∀ i < n, (if o + i = 0 then (2 : UInt8) else 0) = UInt8.ofNat (v / 256 ^ i)) :
    ProverAsm.Runtime.WordAt (dW G C) (addrOf topologyLabel + BitVec.ofNat 64 o) n v := by
  obtain ⟨⟨t1, t2⟩, -, -⟩ := windows_at hF
  rw [(static_at hF (dispatch_statics (topologyLabel, 24) List.mem_cons_self)).1]
  refine wordAt_of_digits hv fun i hi => ?_
  show (dW G C).get? (BitVec.ofNat 64 topoAt + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = _
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_assoc topoAt o i, dW_at (by omega)]
  exact congrArg some ((bytW_topo t2 (by omega)).trans (h i hi))

theorem topology_at (hF : HostFacts G C) : TopologyAt 2 (dW G C) := by
  have h := topo_word hF (o := 0) (n := 8) (v := 2) (by decide) (by decide) (by decide)
  rw [show addrOf topologyLabel + BitVec.ofNat 64 0 = addrOf topologyLabel from BitVec.add_zero _] at h
  exact ⟨2, 0, h, topo_word hF (o := 8) (n := 8) (v := 0) (by decide) (by decide) (by decide),
    topo_word hF (o := 16) (n := 4) (v := 0) (by decide) (by decide) (by decide), rfl, by decide⟩

omit [End] in
/-- The cell of `IN_TASK`. -/
theorem task_at (hT : ThreadFacts C) : (tbE 0 + addrOf inTaskDtpoffLabel).toNat = 0x30000000 + C inTaskDtpoffLabel ∧
    C inTaskDtpoffLabel + 1 ≤ 152 := by
  obtain ⟨e, h⟩ := hT.addr _ inTask_mem
  dsimp only at e h
  rw [tb0, e, nat_add (by omega)]
  exact ⟨rfl, h⟩

theorem pool_pre (hF : HostFacts G C) (hT : ThreadFacts C) :
    PoolPre pE wE 2 (tbE 0 + addrOf inTaskDtpoffLabel) cellW σ2 (dW G C) where
  align := by decide
  closed := ⟨2 ^ 64 - 1, by decide, setup_word End.st.en (by decide) (by decide)⟩
  pool := ⟨pool_word hF, pool_once hF, dW_mapped (A := 0x10000080) (n := 640) (by decide),
    show (0x10000080#64).toNat + 640 ≤ 2 ^ 64 by decide, setup_word End.st.l1 (by decide) (by decide),
    setup_word End.st.l2 (by decide) (by decide), setup_word End.st.pl (by decide) (by decide),
    setup_word End.st.wk (by decide) (by decide), setup_word End.st.wl (by decide) (by decide),
    dW_mapped (A := 0x10000310) (n := 48) (by decide), show (0x10000310#64).toNat + 48 ≤ 2 ^ 64 by decide,
    fun q hq => dW_some (by have := pool_mem hq; omega), no_panic hF⟩
  workers := .inl (by decide)
  statics q hq := by
    have h1 := pool_mem hq
    exact ⟨fun h => by have := statics_at hF hT h; omega, fun h => by have := panic_at hF h; omega⟩
  itApart hq := by
    have h1 := pool_mem hq
    have h2 := task_at hT
    omega
  cellApart i hi hq := by
    have h1 := pool_mem hq
    have h2 := statics_at hF hT (.inr (.inr (ProverAsm.Runtime.inRange_add hi)))
    omega
  own q hq ho := by
    have h1 := pool_mem hq
    have h2 := own2 ho
    omega
  got l hl i hi hq := by
    have h1 := pool_mem hq
    obtain ⟨e, h2, h3⟩ := hF.slot l (List.mem_append_right _ hl)
    rw [e, nat_add (by omega)] at h1
    omega
  parker _ hi hw := absurd hw (not_started hi)
  parkAligned _ _ hi hw := absurd hw (not_started hi)

omit [End] in
/-- What the threads write is off the pool and off what a dispatch reads. -/
theorem late_off (hF : HostFacts G C) (hT : ThreadFacts C) : LateOff σ2 pE wE 2 tbE cellW := fun _ q hq => by
  have h := late_at hT hq
  have hst : ∀ {l : Label × Nat}, l ∈ startStatics → InRange (addrOf l.1) l.2 q →
      (0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000) ∧ ∀ s ∈ dispatchStatics, ¬ InRange (addrOf s.1) s.2 q :=
    fun {l} hl hi => by
      have h1 := static_rg hF (start_statics l hl) hi
      have h2 := static_at hF (start_statics l hl)
      exact ⟨by omega, fun s hs hi' => start_dispatch l hl s hs
        (static_one hF (start_statics l hl) (dispatch_statics s hs) hi hi')⟩
  refine ⟨fun h' => ?_, fun h' => ?_, fun h' => ?_, fun h' => ?_⟩
  · have h1 := rgN (A := 0x10000080) (n := 640) h' (by decide)
    rcases h with h | ⟨l, hl, hi⟩
    · omega
    · have := (hst hl hi).1
      omega
  · have h1 := rgN (A := 0x10000310) (n := 48) h' (by decide)
    rcases h with h | ⟨l, hl, hi⟩
    · omega
    · have := (hst hl hi).1
      omega
  · rcases h with h | ⟨l, hl, hi⟩
    · have := statics_at hF hT h'
      omega
    · obtain ⟨h1, h2⟩ := hst hl hi
      rcases h' with h' | h' | h'
      · exact h2 (topologyLabel, 24) List.mem_cons_self (Nat.lt_of_lt_of_le h' (by decide))
      · exact h2 (poolLabel, 16) (List.mem_cons_of_mem _ List.mem_cons_self) (Nat.lt_of_lt_of_le h' (by decide))
      · rw [show cellW = tbE 0 + addrOf workerIdDtpoffLabel from
          congrArg (· + addrOf workerIdDtpoffLabel) tb_eq] at h'
        have := local_at hT (i := 0) (by decide) worker_mem h'
        dsimp only at this
        omega
  · rcases h with h | ⟨l, hl, hi⟩
    · have := panic_at hF h'
      omega
    · exact (hst hl hi).2 (globalPanicCountLabel, 8)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) h'

omit [Host] [End] in
theorem got_syms : ∀ l ∈ threadSyms, l ∈ proveImageAll.got := by heavy_decide

omit [Host] [End] in
theorem thread_tls : ∀ l ∈ threadTlsIndexes, l ∈ proveImageAll.tls := by heavy_decide

omit [Host] [End] in
theorem vtables_read : ((startVtableLabel, 32) : Label × Nat) ∈ proveImageAll.reads ∧
    ((handleVtableLabel, 40) : Label × Nat) ∈ proveImageAll.reads := by heavy_decide

omit [End] in
/-- What a worker's start only reads is a part of the image that the program only reads. -/
theorem ro_fixed {q : BitVec 64} (h : ThreadRo q) : ∃ r ∈ proveImageAll.fixed, InRange r.1 r.2 q := by
  have hread : ∀ {l : Label} {n : Nat}, (l, n) ∈ proveImageAll.reads → (addrOf l, n) ∈ proveImageAll.fixed := fun h =>
    List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_map.mpr ⟨_, h, rfl⟩))))
  rcases h with (⟨l, hl, h⟩ | h | h) | ⟨l, hl, h⟩
  · exact ⟨(gotAddr l, 8), List.mem_append_right _ (List.mem_append_left _
      (List.mem_map.mpr ⟨l, List.mem_append_left _ (got_syms l hl), rfl⟩)), h⟩
  · exact ⟨_, hread vtables_read.1, h⟩
  · exact ⟨_, hread vtables_read.2, h⟩
  · exact ⟨(addrOf l, 16), List.mem_append_right _ (List.mem_append_right _
      (List.mem_map.mpr ⟨l, thread_tls l hl, rfl⟩)), h⟩

omit [End] in
/-- A byte that the program only reads is below the heap, and in no static. -/
theorem fixed_off (hF : HostFacts G C) {r : BitVec 64 × Nat} (hr : r ∈ proveImageAll.fixed) {q : BitVec 64}
    (hq : InRange r.1 r.2 q) : q.toNat < 0x5000000 ∧ ∀ s ∈ proveImageAll.statics, ¬ InRange (addrOf s.1) s.2 q := by
  obtain ⟨A, e, h⟩ := region_at hF (List.mem_append_left _ hr)
  have hq' := hq
  rw [e] at hq'
  have hb := rgN hq' (by omega)
  exact ⟨by omega, fun s hs => (link_ok hF).off r hr _ (List.mem_map.mpr ⟨s, hs, rfl⟩) q hq⟩

omit [End] in
/-- What the threads write is not what the program only reads. -/
theorem late_ro (hF : HostFacts G C) (hT : ThreadFacts C) {r : BitVec 64 × Nat} (hr : r ∈ proveImageAll.fixed)
    {q : BitVec 64} (hq : InRange r.1 r.2 q) : ¬ LateMem σ2 2 tbE q := fun h => by
  obtain ⟨h1, h2⟩ := fixed_off hF hr hq
  rcases late_at hT h with h | ⟨l, hl, hi⟩
  · omega
  · exact h2 l (start_statics l hl) hi

/-- **The pool is ready for a dispatch**, with two threads. -/
theorem pool_ready (hF : HostFacts G C) (hT : ThreadFacts C) :
    PoolReady σ2 2 pE wE cellW (scW C) (dW G C) := by
  have hw : ProverAsm.Runtime.WordAt (dW G C) cellW 8 0 := by
    have h := (first_state hF).worker
    have h1 : C workerIdDtpoffLabel + 8 ≤ 160 := (hF.cell _ proveImageAll_statics.worker).2
    have e : tbP + addrOf workerIdDtpoffLabel = BitVec.ofNat 64 (0x30000000 + C workerIdDtpoffLabel) :=
      (cell_addr hF proveImageAll_statics.worker :)
    show ProverAsm.Runtime.WordAt (dW G C) (tbP + addrOf workerIdDtpoffLabel) 8 0
    rw [e] at h ⊢
    exact block_word hF (by omega) h
  have hnw : NoWrap cellW 8 := (held_apart hF).cellsNoWrap _
    (List.mem_map.mpr ⟨_, proveImageAll_statics.worker, rfl⟩)
  refine ⟨⟨topology_at hF, fun _ => pool_pre hF hT, hw, tls_scratch hF hT,
      congrArg (· + addrOf workerIdDtpoffLabel) tb_eq, hnw, fun _ => ⟨?_, ?_, fun i hi h => absurd h (not_started hi),
        fun i h0 hi => ?_⟩, ?_, no_panic hF⟩, fun i hi => ⟨?_, fun p hp => ?_⟩, late_off hF hT,
    fun _ => ⟨fun hq => ?_, fun i h0 hi => ?_, fun q hq => ⟨fun h => ?_, fun h => ?_⟩⟩,
    fun i _ hi h => absurd h (not_started hi)⟩
  · rw [live_eq2]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rw [live_eq2]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · obtain rfl : i = 1 := by omega
    rw [show σ2.thr 1 = recA by decide, live_eq2]
    exact ⟨List.mem_cons_self, by decide, fun h => absurd h (not_started hi), by decide⟩
  · intro i hi
    have hi : i < 12 := hi
    have m := dispatch_statics (poolLabel, 16) (List.mem_cons_of_mem _ List.mem_cons_self)
    have h1 := static_rg hF m (q := addrOf poolLabel + BitVec.ofNat 64 i)
      (ProverAsm.Runtime.inRange_add (show i < 16 by omega))
    have h2 := static_at hF m
    dsimp only at h1 h2
    exact dW_some (by omega)
  · refine got_off hF fun q hq => ?_
    have hq : InRange (scratchCell (tbE i) (C scratchDtpoffLabel)) scratchCellBytes q := hq
    rw [cell_eq hT i] at hq
    have := local_block hT hi scratch_mem hq
    omega
  · obtain ⟨l, hl, -, h⟩ := word_local hp
    have := local_block hT hi hl h
    exact got_byte hF (by omega)
  · have h1 := late_at hT hq
    have h2 := task_at hT
    have h3 : ((scW C).tbs 0 + addrOf inTaskDtpoffLabel).toNat = 0x30000000 + C inTaskDtpoffLabel := h2.1
    rcases h1 with h | ⟨l, hl, hi⟩
    · omega
    · have h4 := static_rg hF (start_statics l hl) hi
      have h5 := static_at hF (start_statics l hl)
      omega
  · obtain rfl : i = 1 := by omega
    decide
  · obtain ⟨r, hr, hin⟩ := ro_fixed hq
    have := pool_mem h
    have := (fixed_off hF hr hin).1
    omega
  · obtain ⟨r, hr, hin⟩ := ro_fixed hq
    exact late_ro hF hT hr hin h

omit [End] in
/-- Where the statics that a set-up writes are. -/
theorem setup_at (hF : HostFacts G C) {q : BitVec 64} (h : SetupStatic tbP q) :
    (0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000) ∨ (0x30000000 ≤ q.toNat ∧ q.toNat < 0x300000A0) := by
  obtain ⟨o, ho, hin⟩ := setupStatic_obj h
  have hi := setup_in o ho
  cases o with
  | static l =>
    have h1 := static_rg hF hi hin
    have h2 := static_at hF hi
    omega
  | cell l =>
    obtain ⟨A, e, h1, h2⟩ := cell_at hF (List.mem_map.mpr ⟨l, hi, rfl⟩)
    dsimp only at e h2
    have hin : InRange (tbP + addrOf l.1) l.2 q := hin
    rw [e] at hin
    have := rgN hin (by omega)
    omega

/-- **The places of the pool and its threads.** -/
theorem pool_places (hF : HostFacts G C) (hT : ThreadFacts C) : PoolPlaces σ2 2 pE wE cellW (scW C) (dW G C) where
  start := by
    refine ⟨fun q hq w hw h => ?_, fun w h0 hw => ?_⟩
    · have hb := local_block hT hw worker_mem h
      rcases hq with ⟨i, h0, hi, hq | ⟨l, hl, hq⟩⟩ | ⟨l, hl, hq⟩
      · obtain rfl : i = 1 := by omega
        rw [show σ2.thr 1 = recA by decide] at hq
        have := rgN (A := 0x10000350) (n := 48) hq (by decide)
        omega
      · exact local_ne hT hi hw (start_mem hl) worker_mem (locals_diff l hl).2 hq h
      · have h1 := static_rg hF (start_statics l hl) hq
        have h2 := static_at hF (start_statics l hl)
        omega
    · obtain rfl : w = 1 := by omega
      obtain ⟨e, h⟩ := hT.addr _ worker_mem
      dsimp only at e h
      unfold NoWrap
      show (tbE 1 + _).toNat + 8 ≤ _
      rw [tb1, e, nat_add (by omega)]
      omega
  lines i _ q hq := absurd hq (no_line (i := i) (q := q))
  cells i h0 hi q hq hp := by
    have hq : InRange (scratchCell (tbE i) (C scratchDtpoffLabel)) scratchCellBytes q := hq
    rw [cell_eq hT i] at hq
    obtain rfl : i = 1 := by omega
    have hq := local_at hT hi scratch_mem hq
    dsimp only at hq
    rcases hp with hp | hp | hp | hp | ⟨l, hl, hp⟩
    · have := statics_at hF hT hp
      omega
    · have := panic_at hF hp
      omega
    · have h3 : ((scW C).tbs 0 + addrOf inTaskDtpoffLabel).toNat = 0x30000000 + C inTaskDtpoffLabel := (task_at hT).1
      rw [← hp] at h3
      omega
    · obtain ⟨r, hr, hin⟩ := ro_fixed hp
      have := (fixed_off hF hr hin).1
      omega
    · have h1 := static_rg hF (start_statics l hl) hp
      have h2 := static_at hF (start_statics l hl)
      omega
  words i h0 hi q hq hs := by
    have hs : SetupStatic (tbE 0) q := hs
    rw [← tb_eq] at hs
    have hs := setup_at hF hs
    obtain rfl : i = 1 := by omega
    rcases hq with hq | hq
    · have hq : InRange (scratchCell (tbE 1) (C scratchDtpoffLabel)) scratchCellBytes q := hq
      rw [cell_eq hT 1] at hq
      have := local_at hT hi scratch_mem hq
      omega
    · obtain ⟨l, hl, -, h⟩ := word_local hq
      have := local_at hT hi hl h
      omega

/-! ## The statics' memory -/

/-- **The memory that the pool and the statics hold.** -/
def memW (G C : Label → Nat) (p : BitVec 64) : Prop :=
  PoolMem pE wE 2 (dW G C) p ∨ InRegions ((scW C).regions 2) p ∨ (∃ i < 2, ThreadWord tbE i p) ∨
    (2 ≤ 2 ∧ LateOwn σ2 2 tbE p) ∨ OwnThread tbP cellW (C scratchDtpoffLabel) p

/-- Where this memory is. -/
theorem mem_at (hF : HostFacts G C) (hT : ThreadFacts C) {p : BitVec 64} (h : memW G C p) :
    ((0x10000080 ≤ p.toNat ∧ p.toNat < 0x10000300) ∨ (0x10000310 ≤ p.toNat ∧ p.toNat < 0x10000340) ∨
      (0x10000350 ≤ p.toNat ∧ p.toNat < 0x10000380) ∨ (0x10000390 ≤ p.toNat ∧ p.toNat < 0x10000428)) ∨
      (0x30000000 ≤ p.toNat ∧ p.toNat < 0x300000A0) := by
  rcases h with h | ⟨r, hr, h⟩ | ⟨i, hi, h⟩ | ⟨-, h⟩ | h
  · have := pool_mem h
    omega
  · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
    have hi : i < 2 := List.mem_range.mp hi
    rcases List.mem_cons.mp hr with rfl | hr
    · have h : InRange (scratchCell (tbE i) (C scratchDtpoffLabel)) scratchCellBytes p := h
      rw [cell_eq hT i] at h
      have := local_block hT hi scratch_mem h
      omega
    · obtain rfl := List.mem_singleton.mp hr
      exact absurd h (no_line (i := i))
  · obtain ⟨l, hl, -, h⟩ := word_local h
    have := local_block hT hi hl h
    omega
  · have := own_at hT h
    omega
  · have key : ∃ c ∈ proveImageAll.cells tbP, InRange c.1 c.2 p :=
      ownThread_cell proveImageAll_statics (hF.cell _ proveImageAll_statics.scratch).1.symm h
    obtain ⟨c, hc, h⟩ := key
    obtain ⟨A, e, h1, h2⟩ := cell_at hF hc
    rw [e] at h
    have := rgN h (by omega)
    omega

/-- **It is the program's own memory.** -/
theorem mem_safe (hF : HostFacts G C) (hT : ThreadFacts C) : MemSafe proveImageAll σ2 (memW G C) := fun p hp => by
  have h := mem_at hF hT hp
  refine ⟨fun ho => ?_, got_byte hF (by omega), ?_⟩
  · have h1 := own2 ho
    omega
  · rintro ⟨r, hr, hq⟩
    obtain ⟨A, e, h1⟩ := region_at hF hr
    rw [e] at hq
    have := rgN hq (by omega)
    omega

/-- **What a dispatch writes is off what no dispatch writes**: the statics of the image, `SPAWN_HOOKS` and `TABLES`' buffers. -/
theorem mem_still (hF : HostFacts G C) (hT : ThreadFacts C) {p : BitVec 64} (hb : ¬ InRegions (gPowBlocks (dW G C)) p)
    (h : PoolMem pE wE 2 (dW G C) p ∨ InRegions ((scW C).regions 2) p ∨ (∃ i < 2, ThreadWord tbE i p) ∨ 2 ≤ 2 ∧ LateOwn σ2 2 tbE p) :
    ¬ Still tbP (dW G C) p := by
  have hat := mem_at hF hT (p := p) (by
    rcases h with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h))))
  rintro (hx | ⟨l, hl, hx⟩ | hx)
  · exact hb hx
  · have hs := proveImageAll_statics.statics l hl
    have h1 := static_rg hF hs hx
    have h2 := static_at hF hs
    omega
  · have hk : ((spawnHooksDtpoffLabel, 16) : Label × Nat) ∈ warmLocals := start_mem (by decide +kernel)
    have hx : InRange (tbE 0 + addrOf spawnHooksDtpoffLabel) 16 p := tb_eq ▸ hx
    have h0 := local_at hT (i := 0) (by decide) hk hx
    rcases h with h | ⟨r, hr, h⟩ | ⟨i, hi, h | ⟨hi0, l, hl, h⟩⟩ | ⟨-, h⟩
    · have := pool_mem h
      omega
    · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
      have hi : i < 2 := List.mem_range.mp hi
      rcases List.mem_cons.mp hr with rfl | hr
      · have h : InRange (scratchCell (tbE i) (C scratchDtpoffLabel)) scratchCellBytes p := h
        rw [cell_eq hT i] at h
        exact local_ne hT (by decide) hi hk scratch_mem (by decide +kernel) hx h
      · obtain rfl := List.mem_singleton.mp hr
        exact absurd h (no_line (i := i))
    · exact local_ne hT (by decide) hi hk worker_mem (by decide +kernel) hx h
    · have := local_at hT hi (start_mem hl) h
      omega
    · have := own_at hT h
      omega

/-! ## The ready state -/

/-- **The statics are ready**, the pool between two dispatches with two threads. -/
theorem ready (hF : HostFacts G C) (hT : ThreadFacts C) :
    ReadyState σ2 tbP cellW (C scratchDtpoffLabel) (memW G C) (dW G C) := by
  have hL := loaded hF
  have hR := first_state hF
  have r := fun l hl => ready_dispatch l hl
  obtain ⟨g1, g2, g3⟩ := r (gPowTablesLabel, 56) (by simp)
  obtain ⟨e1, e2, e3⟩ := r (envLockLabel, 12) (by simp)
  obtain ⟨d1, d2, d3⟩ := r (hrkDevice, 8) (by simp)
  obtain ⟨a1, a2, a3⟩ := r (hrkAvail, 1) (by simp)
  obtain ⟨i1, i2, i3⟩ := r (hrkInsecure, 1) (by simp)
  have hg := low_word hF g1 g2 g3 (o := 48) (n := 4) (by decide) (tables_word hL proveImageAll_statics)
  have hblocks : ∀ p, ¬ InRegions (gPowBlocks (dW G C)) p := fun p => by
    have hne : ¬ wordOf (dW G C) (addrOf gPowTablesLabel + BitVec.ofNat 64 48) 4 = 0 := by
      rw [hg.2]
      decide
    rw [gPowBlocks_none hne]
    rintro ⟨r, hr, -⟩
    exact absurd hr List.not_mem_nil
  obtain ⟨s1, s2, s3, s4⟩ := static_at hF g1
  have hst : ∀ i < 56, idxAddr proveLabels gPowTablesLabel ≤ (addrOf gPowTablesLabel + BitVec.ofNat 64 i).toNat ∧
      (addrOf gPowTablesLabel + BitVec.ofNat 64 i).toNat < idxAddr proveLabels gPowTablesLabel + 56 := fun i hi => by
    have h := static_rg hF g1 (ProverAsm.Runtime.inRange_add hi)
    dsimp only at h
    exact h
  dsimp only at s1 s2 s3 s4
  exact {
    topology := .inr ⟨2, by decide, topology_at hF⟩
    pool := .inr ⟨2, pE, wE, scW C, tb0, rfl, pool_ready hF hT, fun _ => pool_places hF hT, fun p hp => by
      refine ⟨?_, mem_still hF hT (hblocks p) hp⟩
      rcases hp with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))⟩
    starts := by
      have hs : ∀ l ∈ startStatics, ∀ q, InRange (addrOf l.1) l.2 q → 0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000 :=
        fun l hl q hq => by
          have h1 := static_rg hF (start_statics l hl) hq
          have h2 := static_at hF (start_statics l hl)
          omega
      refine ⟨fun l hl i hi => dW_some ?_, fun l hl => ?_, fun q hq => ?_⟩
      · have := hs l hl _ (ProverAsm.Runtime.inRange_add hi)
        omega
      · exact (link_ok hF).noWrap (addrOf l.1, l.2)
          (List.mem_append_right _ (List.mem_map.mpr ⟨l, start_statics l hl, rfl⟩))
      · obtain ⟨l, hl, hq⟩ := hq
        have := hs l hl q hq
        exact ⟨fun ho => by have := own2 ho; omega, fun b hb hq' => by have := live_heap hb hq'; omega⟩
    tables := gPowTables_new (fun i hi ho => by have := own2 ho; have := hst i hi; omega)
      (fun i hi => dW_some (by have := hst i hi; omega)) (ProverAsm.Contract.Prove.EntryImage.static_at hL g1).2.1
      (align_at hL proveImageAll_statics.align) hg
    tablesMem := fun p hp => absurd hp (hblocks p)
    panic := no_panic hF
    env := low_word0 hF e1 e2 e3 (by decide) hR.std.1
    random := by
      obtain ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩, h3⟩ := hR.random
      exact ⟨⟨a, ha, low_word0 hF a1 a2 a3 (Nat.le_refl 1) h1⟩, ⟨b, hb, low_word0 hF i1 i2 i3 (Nat.le_refl 1) h2⟩,
        h3.imp (fun h => low_word0 hF d1 d2 d3 (by decide) h) fun h => low_word0 hF d1 d2 d3 (by decide) h⟩
    inTask := by
      have h := hR.inTask
      have h1 : C inTaskDtpoffLabel + 1 ≤ 160 := (hF.cell _ proveImageAll_statics.inTask).2
      have e : tbP + addrOf inTaskDtpoffLabel = BitVec.ofNat 64 (0x30000000 + C inTaskDtpoffLabel) :=
        (cell_addr hF proveImageAll_statics.inTask :)
      rw [e] at h ⊢
      exact block_word hF (by omega) h
    thread := fun _ hp => .inr (.inr (.inr (.inr hp))) }

/-! ## What a first call leaves -/

/-- The objects of the image are mapped, off the runtime's memory and the live blocks. -/
theorem image_kept (hF : HostFacts G C) : ∀ r ∈ (proveImageAll.fixed ++ proveImageAll.writable) ++
    proveImageAll.cells tbP,
    Mapped (dW G C) r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → ¬ σ2.own q ∧ ∀ b ∈ σ2.live, ¬ InRange b.1 b.2 q := by
  intro r hr
  have key : ∃ A, r.1 = BitVec.ofNat 64 A ∧ (A + r.2 ≤ 0x5000000 ∨ 0x30000000 ≤ A ∧ A + r.2 ≤ 0x300000A0) := by
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨A, e, h⟩ := region_at hF hr
      exact ⟨A, e, .inl h⟩
    · obtain ⟨A, e, h⟩ := cell_at hF hr
      exact ⟨A, e, .inr h⟩
  obtain ⟨A, e, h⟩ := key
  rw [e]
  refine ⟨dW_mapped (by omega), fun q hq => ?_⟩
  have h1 := rgN hq (by omega)
  exact ⟨fun ho => by have := own2 ho; omega, fun b hb hq' => by have := live_heap hb hq'; omega⟩

theorem hole_kept : HoleUnmapped (dW G C) := fun p hp => by
  have hp : 2 ^ 62 ≤ p.toNat := hp.1
  show ((dW G C).get? p).isNone = true
  rw [dW_get, ite_eq_right (by omega)]
  rfl

omit [Host] [End] in
/-- The runtime owned the whole heap at the first entry. -/
theorem heap_own {p : BitVec 64} (h : 0x10000000 ≤ p.toNat ∧ p.toNat < 0x20000000) : σ0.own p := by
  by_cases h1 : p.toNat < 0x10000010
  · exact Or.inl (rgN' (A := 0x10000000) (n := 16) (by omega) (by decide))
  · exact Or.inr (Or.inl ⟨show 0x10000010 ≤ p.toNat by omega, h.2⟩)

/-- **What a first call from the entry `mP` can leave**: the pool set up with two threads. -/
theorem left_core (hF : HostFacts G C) (hT : ThreadFacts C) :
    LeftCore proveImageAll (wrt 64) σ0 σ2 tbP cellW (C scratchDtpoffLabel)
      (OwnThread tbP cellW (C scratchDtpoffLabel)) (memW G C) (mP G C) (mW G C) where
  run := rt_at hF
  ready := ready hF hT
  safe := mem_safe hF hT
  image := image_kept hF
  hole := hole_kept
  own p hp := .inl (heap_own (own2 hp).1)
  mem p hp := by
    rcases mem_at hF hT hp with h | h
    · exact .inl (heap_own (by omega))
    · rcases hp with h' | ⟨r, hr, h'⟩ | ⟨i, hi, h'⟩ | ⟨-, h'⟩ | h'
      · have := pool_mem h'
        omega
      · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
        have hi : i < 2 := List.mem_range.mp hi
        rcases List.mem_cons.mp hr with rfl | hr
        · have h2 : InRange (scratchCell (tbE i) (C scratchDtpoffLabel)) scratchCellBytes p := h'
          have h3 := h2
          rw [cell_eq hT i] at h3
          have h4 := local_at hT hi scratch_mem h3
          obtain rfl : i = 0 := by omega
          rw [← tb_eq] at h2
          exact .inr (.inl (.inl h2))
        · obtain rfl := List.mem_singleton.mp hr
          exact absurd h' (no_line (i := i))
      · obtain ⟨l, hl, -, h2⟩ := word_local h'
        have h3 := local_at hT hi hl h2
        obtain rfl : i = 0 := by omega
        rcases h' with h' | ⟨h0, -⟩
        · rw [← tb_eq] at h'
          exact .inr (.inl (.inr (.inl h')))
        · exact absurd h0 (Nat.lt_irrefl 0)
      · have := own_at hT h'
        omega
      · exact .inr (.inl h')
  live b hb p hp := .inr (.inl (heap_own (by have := live_heap hb hp; omega)))

/-- **The first call's frame**: from `mP` to `mW` only the runtime's memory and the statics of the frame change. -/
theorem frame_ok (hF : HostFacts G C) : SameOutside (mP G C).dmem (mW G C).dmem
    (RetFrame stackE 1 σ0.own (ReturnW σ0 tbP (.cold scratchEmpty) (mP G C).dmem) 0#64 0 (mP G C)) := fun p hp => by
  have m1 := dispatch_statics (topologyLabel, 24) List.mem_cons_self
  have m2 := dispatch_statics (poolLabel, 16) (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨⟨t1, t2⟩, ⟨p1, p2⟩, -⟩ := windows_at hF
  refine dW_off (Classical.byContradiction fun h => hp ?_) (Classical.byContradiction fun h => hp ?_)
    (Classical.byContradiction fun h => hp ?_)
  · exact .inr (.inr (.inl (heap_own (by omega))))
  · refine .inr (.inr (.inr (.inl (topology_returnW ?_))))
    rw [(static_at hF m1).1]
    exact window_in (A := topoAt) (by omega) t2 (by decide)
  · refine .inr (.inr (.inr (.inl (.inl ⟨(addrOf poolLabel, 16), List.mem_map.mpr ⟨(poolLabel, 16),
      List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩, ?_⟩))))
    show InRange (addrOf poolLabel) 16 p
    rw [(static_at hF m2).1]
    exact window_in (A := poolAt) (by omega) p2 (by decide)

end

/-! ## The next call -/

section
variable [Host] [End] {G C : Label → Nat}

/-- **What a return leaves** (`LeftReady`), the premise of `next_call` on the first call. -/
theorem left_ready (hF : HostFacts G C) (hT : ThreadFacts C) :
    LeftReady proveImageAll (wrt 64) σ2 tbP cellW (C scratchDtpoffLabel) (memW G C) (mW G C) where
  run := rt_at hF
  ready := ready hF hT
  safe := mem_safe hF hT
  file := (loaded hF).file.of_same fun _ hr _ hq => dW_fixed hF hr hq
  loader := (loaded hF).loader.of_same fun _ hr _ hq => dW_fixed hF hr hq
  image := image_kept hF
  hole := hole_kept

theorem out_at {q : BitVec 64} (h : InRange (reg (mW G C) .rsi) 32 q) :
    0x28000300 ≤ q.toNat ∧ q.toNat < 0x28000320 := rgN (A := 0x28000300) (n := 32) h (by decide)

theorem stack_at {n : Nat} (hn : n ≤ 0x4000) {q : BitVec 64} (h : scratchRet (mW G C) n q) :
    0x3FFFC008 ≤ q.toNat ∧ q.toNat < 0x40000010 := by
  have e : rspOf (mW G C) - BitVec.ofNat 64 n = BitVec.ofNat 64 (0x40000008 - n) := by
    show 0x40000008#64 - BitVec.ofNat 64 n = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  unfold scratchRet at h
  rw [e] at h
  have := rgN h (by omega)
  omega

/-- The objects of the call are at `0x28000000` and on the stack. -/
theorem call_at {q : BitVec 64} (h : CallByte stackE 1 argR 0#64 0 (mW G C) q) :
    (0x28000000 ≤ q.toNat ∧ q.toNat < 0x28000320) ∨ (0x3FFFC008 ≤ q.toNat ∧ q.toNat < 0x40000010) := by
  rcases h with h | h | h | h
  · unfold argR at h
    omega
  · have := out_at h
    omega
  · exact absurd h no_buf
  · exact .inr (stack_at (Nat.le_refl _) h)

omit [Host] [End] in
theorem not_own2 {q : BitVec 64} (h : q.toNat < 0x10000000 ∨ 0x20000000 ≤ q.toNat) : ¬ σ2.own q := fun ho => by
  have := own2 ho
  omega

/-- The memory from the heap's end on is that of the first entry. -/
theorem dW_far (hF : HostFacts G C) {p : BitVec 64} (h : 0x20000000 ≤ p.toNat) :
    (dW G C).get? p = (dP G C).get? p := by
  obtain ⟨⟨t1, t2⟩, ⟨p1, p2⟩, -⟩ := windows_at hF
  exact dW_off (by omega) (by omega) (by omega)

theorem held_apart (hF : HostFacts G C) : HeldApart proveImageAll σ2 tbP stackE 1 argR 0#64 0 (mW G C) where
  held r hr := by
    obtain ⟨h1, h2⟩ := image_kept hF r (List.mem_append_left _ hr)
    refine ⟨h1, fun q hq => ⟨(h2 q hq).1, (h2 q hq).2, fun hc => ?_⟩⟩
    obtain ⟨A, e, h⟩ := region_at hF hr
    rw [e] at hq
    have := rgN hq (by omega)
    have := call_at hc
    omega
  cells r hr := by
    obtain ⟨h1, h2⟩ := image_kept hF r (List.mem_append_right _ hr)
    refine ⟨h1, fun q hq => ⟨(h2 q hq).1, (h2 q hq).2, fun hc => ?_⟩⟩
    obtain ⟨A, e, h3, h4⟩ := cell_at hF hr
    rw [e] at hq
    have := rgN hq (by omega)
    have := call_at hc
    omega
  cellsNoWrap := (EntryProve.held_apart hF).cellsNoWrap
  cellsGot := (EntryProve.held_apart hF).cellsGot
  cellsOff := (EntryProve.held_apart hF).cellsOff
  cellsApart := (EntryProve.held_apart hF).cellsApart

/-- **No object of the next call is held**: the other premise of `next_call`. -/
theorem call_off (hF : HostFacts G C) (hT : ThreadFacts C) :
    ∀ p, CallByte stackE 1 argR 0#64 0 (mW G C) p → ¬ Held proveImageAll σ2 tbP (memW G C) p := fun p hp h => by
  have h1 := call_at hp
  rcases h with h | h | ⟨r, hr, h⟩ | ⟨l, hl, h⟩ | h | ⟨b, hb, h⟩
  · have := own2 h
    omega
  · have := mem_at hF hT h
    omega
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨A, e, h2⟩ := region_at hF hr
      rw [e] at h
      have := rgN h (by omega)
      omega
    · obtain ⟨A, e, h2, h3⟩ := cell_at hF hr
      rw [e] at h
      have := rgN h (by omega)
      omega
  · obtain ⟨e, h2, h3⟩ := hF.slot l (List.mem_append_right _ hl)
    rw [e] at h
    have := rgN h (by omega)
    omega
  · have h2 : 2 ^ 62 ≤ p.toNat := h.1
    omega
  · have := live_heap hb h
    omega

/-- **All clauses at the entry of a second call, together**, the pool set up with two threads. -/
theorem warm_clauses (hF : HostFacts G C) (hT : ThreadFacts C) (hf : RuntimeFits (wrt 64) 64)
    (hc : CContracts (wrt 64) 64 tbP) :
    WarmClauses proveImageAll (wrt 64) σ2 tbP cellW (C scratchDtpoffLabel) 64 stackE 1 wInput argR (memW G C)
      (.warm 2 pE wE (scW C)) 0#64 0 (mW G C) retE where
  input := by
    have h : InputAt argR (dP G C) (BitVec.ofNat 64 0x28000000) wInput := (entry_clauses hF hf hc).input
    refine ProverX64V3Clmul.Shim.InputAt.congr h fun p hp => ?_
    unfold argR at hp
    exact dW_far hF (by omega)
  output := by
    have h : OutputAt (dP G C) (BitVec.ofNat 64 0x28000300) 0#64 0 1 := (entry_clauses hF hf hc).output
    refine ProverX64V3Clmul.Shim.OutputAt.congr h (fun p hp => ?_) fun i hi => ?_
    · rw [dP_get] at hp
      split at hp
      · rename_i h
        exact dW_some h
      · cases hp
    have e := nat_add (A := 0x28000300) (i := i) (by omega)
    exact dW_far hF (p := BitVec.ofNat 64 0x28000300 + BitVec.ofNat 64 i) (by omega)
  stack := stack_ok (Nat.le_refl _)
  align := show (0x40000008#64).toNat % 16 = 8 by decide
  df := rfl
  ret := fun i hi => by
    have h : BytesAt (dP G C) (BitVec.ofNat 64 0x40000008)
      (LeanVM.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec retE.toBitVec)) := (entry_clauses hF hf hc).ret
    have hi8 : i < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi
    have e := nat_add (A := 0x40000008) (i := i) (by omega)
    exact (dW_far hF (p := BitVec.ofNat 64 0x40000008 + BitVec.ofNat 64 i) (by omega)).trans (h i hi)
  fits := hf
  cellEq := rfl
  contracts := hc
  pre := ⟨stack_ok (by decide), (rt_at hF).1, (rt_at hF).2.1,
    fun p hp => not_own2 (by have := stack_at (by decide) hp; omega), (rt_at hF).2.2, fun l hl i hi hs => by
      have h1 := stack_at (by decide) hs
      obtain ⟨e, h2, h3⟩ := hF.slot l (List.mem_append_right _ hl)
      rw [e, nat_add (by omega)] at h1
      omega⟩
  image := ⟨link_ok hF, (loaded hF).file.of_same fun _ hr _ hq => dW_fixed hF hr hq,
    (loaded hF).loader.of_same fun _ hr _ hq => dW_fixed hF hr hq, held_apart hF⟩
  ready := ready hF hT
  safe := mem_safe hF hT
  apart p hp hm := by
    have h1 := call_at hp
    have h2 := mem_at hF hT hm
    omega
  pool := ⟨tb0, rfl, pool_ready hF hT⟩
  poolMem p hp := by
    rcases hp with h | h | ⟨i, -, hi, h⟩ | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨i, hi, h⟩))
    · exact .inr (.inr (.inr (.inl h)))
  areas p hp := by
    unfold argR at hp
    refine ⟨fun h => ?_, no_buf, fun h => ?_, not_own2 (by omega)⟩
    · have := out_at h
      omega
    · have := stack_at (Nat.le_refl _) h
      omega
  outp p hp := by
    have hp := out_at hp
    refine ⟨no_buf, fun h => ?_, not_own2 (by omega)⟩
    have := stack_at (Nat.le_refl _) h
    omega
  buffer _ hp := absurd hp no_buf
  hole := hole_kept

end

end

#guard_axioms WarmClauses.warmPre
#guard_axioms end_exists
#guard_axioms left_core
#guard_axioms frame_ok
#guard_axioms left_ready
#guard_axioms call_off
#guard_axioms warm_clauses

end ProverAsm.Witness.WarmProve
