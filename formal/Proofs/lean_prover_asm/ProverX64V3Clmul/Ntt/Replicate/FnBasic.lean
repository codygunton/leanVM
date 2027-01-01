module

public import ProverX64V3Clmul.Ntt.Replicate.FnContract
public import ProverX64V3Clmul.Ntt.Replicate.FnModel
public import ProverX64V3Clmul.Mle.FillTab.Claims
public import ProverX64V3Clmul.Runtime.Publish
public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Runtime.PoolCarry
public import ProverAsm.Runtime.ThereOf
import ProverAsm.Heavy

/-!
# `source::replicate`'s run: its parameters and what holds along it (x86-64)

`RX` bundles a call's parameters: the stack `S`, the runtime at `σ`, the pool (`T` threads at `pool`, its workers at
`wp`, the
dispatcher's `WORKER_ID` at `cell`), the workers' scratches `sc`, the window's shape and the message's words, and the
entry `m0`. From
them: the frame (`fb`, the `176` bytes below the entry's RSP, then the return address), the window (`w`, `winB` bytes),
the message
(`msgA`, in place or held apart), `IN_TASK` (`it`), the closure's captures in the frame (`cap`, `env`), the message's
bytes (`B`).

`Chg` is what the run may change. `RInv` is what holds of memory `d` with the runtime at `σc` and the scratches' lines
`lc`, from the
entry to the return: memory is the entry's off `Chg`, and the runtime is as a call that dispatches leaves it.
`RInv.writes` carries it
across the run's own writes, `RInv.rtPost` across `__tls_get_addr`. `RInv.ready` gives the pool ready for the next
dispatch.
-/

namespace ProverX64V3Clmul.Ntt.ReplicateFn

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs ProverX64V3Clmul.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Ntt.Replicate (Capture FnShared fnArgs)

@[expose] public section

/-- **A call of `replicate`**: `S` bytes of stack, the runtime at `σ`, `T` threads, the pool at `pool` with its workers
at `wp`, the
dispatcher's `WORKER_ID` at `cell`, the workers' scratches `sc`, the window of `held` rows of `numNtts` words, the
message of `msgRows` rows (`msgW` its words when held apart), the entry `m0`. -/
structure RX where
  S : Nat
  σ : RtState
  T : Nat
  pool : BitVec 64
  wp : BitVec 64
  cell : BitVec 64
  sc : Scratches
  numNtts : Nat
  held : Nat
  msgRows : Nat
  msgW : List K
  m0 : MachineData

namespace RX

variable (X : RX)

/-- The frame: `176` bytes below the entry's RSP (the six pushes, `120` bytes of locals, the calls' return slot), then
the return address. -/
def fb : BitVec 64 := rspOf X.m0 - BitVec.ofNat 64 176

/-- The window's base. -/
def w : BitVec 64 := reg X.m0 .rdi

/-- The window's bytes. -/
def winB : Nat := 8 * (X.held * X.numNtts)

/-- Whether the message is the window's first replica (RDX `0`). -/
def inPlace : Bool := decide (reg X.m0 .rdx = 0)

/-- The message's address: the window's base in place, else RDX. -/
def msgA : BitVec 64 := if reg X.m0 .rdx = 0 then reg X.m0 .rdi else reg X.m0 .rdx

/-- The replicas, `held / msgRows`. -/
def R : Nat := X.held / X.msgRows

/-- The message's words, `msgRows · numNtts`. -/
def L : Nat := X.msgRows * X.numNtts

/-- **The closure's captures in the frame**: the closure at `fb + 88`, its five words the addresses of `replicas` (`fb +
64`),
`in_place` (`fb + 23`), `msg_len` (`fb + 56`), the window's base (`fb + 72`) and the message's address (`fb + 80`). -/
def cap : Capture where
  cl := X.fb + BitVec.ofNat 64 88
  pR := X.fb + BitVec.ofNat 64 64
  pI := X.fb + BitVec.ofNat 64 23
  pL := X.fb + BitVec.ofNat 64 56
  pD := X.fb + BitVec.ofNat 64 72
  pM := X.fb + BitVec.ofNat 64 80
  replicas := X.R
  inPlace := X.inPlace
  msgLen := X.L
  dst := X.w
  msg := X.msgA

/-- The job's environment: the frame's word at `fb + 48`, the closure's address. -/
def env : BitVec 64 := X.fb + BitVec.ofNat 64 48

/-- The message's bytes at the entry. -/
def B : Nat → UInt8 := msgBytes X.m0.dmem X.msgA

section
variable [Kraken.Labels]

/-- The dispatcher's `IN_TASK`. -/
def it : BitVec 64 := X.sc.tbs 0 + addrOf inTaskDtpoffLabel

/-- What the runtime may change, in the entry's memory. -/
abbrev Rt (q : BitVec 64) : Prop := RtMem X.σ X.T X.sc.lines X.m0.dmem q

/-- A byte of the pool's or its threads' memory at the entry. -/
abbrev PB (q : BitVec 64) : Prop := PoolBytes X.σ X.T X.pool X.wp X.cell X.sc.tbs X.m0.dmem q

/-- What the run itself writes: the stack, `IN_TASK`, the window, the `Pool` (with two threads). -/
def Wr (q : BitVec 64) : Prop :=
  scratch X.m0 X.S q ∨ q = X.it ∨ InRange X.w X.winB q ∨ (2 ≤ X.T ∧ InRange X.pool poolBytes q)

/-- **What the run may change**: what it writes (`Wr`), what the runtime may change, what the pool's threads may write
at any time. -/
def Chg (q : BitVec 64) : Prop := X.Wr q ∨ X.Rt q ∨ (2 ≤ X.T ∧ LateFree X.σ X.wp X.T X.sc.tbs q)

/-- The arguments' regions. -/
def rs : List (BitVec 64 × Nat) := fnArgs X.numNtts X.held X.msgW X.m0

/-- **`replicate`'s precondition** for these parameters. -/
def Pre (rt : Runtime) : Prop :=
  ReplicateFnPre rt X.S X.σ X.T X.pool X.wp X.cell X.sc X.numNtts X.held X.msgRows X.msgW X.m0 ∧
    FnShared X.S X.σ X.T X.pool X.wp X.cell X.sc X.rs X.it X.m0

end

end RX

end

public section

theorem eq_add_of_inRange' {a q : BitVec 64} {n : Nat} (h : InRange a n q) :
    ∃ j < n, q = a + BitVec.ofNat 64 j :=
  ⟨(q - a).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

theorem inRange_self' (x : BitVec 64) : InRange x 1 x := by simp [InRange]

theorem inRange_add_lt {b : BitVec 64} {N i : Nat} (hi : i < N) : InRange b N (b + BitVec.ofNat 64 i) :=
  by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

/-- A byte of a mapped run is mapped. -/
theorem mapped_at {d : DataMem} {a q : BitVec 64} {n : Nat} (hm : Mapped d a n) (hq : InRange a n q) :
    (d.get? q).isSome := BarFix.mapped hm hq

/-- Bytes of two apart runs that do not wrap around are distinct. -/
theorem not_both_apart {a b q : BitVec 64} {n m : Nat} (h : Apart a n b m) (ha : NoWrap a n)
    (hb : NoWrap b m) (hqa : InRange a n q) (hqb : InRange b m q) : False := by
  rw [ProverX64V3Clmul.Runtime.inRange_iff ha] at hqa
  rw [ProverX64V3Clmul.Runtime.inRange_iff hb] at hqb
  unfold Apart at h
  omega

/-- Bytes off the runtime's GOT slots (`GotApart` each) are apart from a slot. -/
theorem got_apart [Kraken.Labels] {l : Label} (hl : l ∈ runtimeSyms) {a : BitVec 64} {n : Nat} (hn : 0 < n)
    (h : ∀ i < n, GotApart (a + BitVec.ofNat 64 i) 1) : Apart (gotAddr l) 8 a n :=
  ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) hn fun i hi hin ↦ by
    obtain ⟨j, hj, he⟩ := eq_add_of_inRange' hin
    exact h i hi l hl j hj (by rw [he]; exact inRange_self' _)

/-! ## The precondition's parts -/

section
variable [Kraken.Labels] {rt : Runtime} {X : RX}

namespace RX.Pre

theorem df (h : X.Pre rt) : X.m0.df = false := h.1.1
theorem rsp16 (h : X.Pre rt) : (rspOf X.m0).toNat % 16 = 8 := h.1.2.1
theorem rtPre (h : X.Pre rt) : RtPre rt X.S X.σ X.m0 := h.1.2.2.1
theorem ready (h : X.Pre rt) : PoolReady X.σ X.T X.pool X.wp X.cell X.sc X.m0.dmem := h.1.2.2.2.1
theorem rsi (h : X.Pre rt) : (reg X.m0 .rsi).toNat = X.held * X.numNtts := h.1.2.2.2.2.1
theorem rcx (h : X.Pre rt) : (reg X.m0 .rcx).toNat = X.msgRows * X.numNtts := h.1.2.2.2.2.2.1
theorem nPos (h : X.Pre rt) : 0 < X.numNtts := h.1.2.2.2.2.2.2.1
theorem mPos (h : X.Pre rt) : 0 < X.msgRows := h.1.2.2.2.2.2.2.2.1
theorem dvd (h : X.Pre rt) : X.msgRows ∣ X.held := h.1.2.2.2.2.2.2.2.2.1
theorem winMapped (h : X.Pre rt) : Mapped X.m0.dmem X.w X.winB := h.1.2.2.2.2.2.2.2.2.2.1
theorem winNw (h : X.Pre rt) : NoWrap X.w X.winB := h.1.2.2.2.2.2.2.2.2.2.2.1
theorem msg (h : X.Pre rt) : reg X.m0 .rdx ≠ 0 →
    KsAt X.m0.dmem (reg X.m0 .rdx) X.msgW ∧ X.msgW.length = X.msgRows * X.numNtts :=
  h.1.2.2.2.2.2.2.2.2.2.2.2.1
theorem vt (h : X.Pre rt) :
    VtablesAt X.m0.dmem [(replicateVtableLabel, (transformVtables.lookup replicateVtableLabel).getD "")] :=
  h.1.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regions (h : X.Pre rt) : Regions X.σ X.m0 X.S X.rs := h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem scratchPre (h : X.Pre rt) : ScratchPre X.T X.sc X.rs := h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem panicFree (h : X.Pre rt) : PanicFree X.S (X.rs ++ X.sc.regions X.T) X.m0 := h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shared (h : X.Pre rt) : SharedApart X.σ X.S X.pool X.wp X.T X.cell X.sc X.rs X.m0 [] :=
  h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
theorem sh (h : X.Pre rt) : FnShared X.S X.σ X.T X.pool X.wp X.cell X.sc X.rs X.it X.m0 := h.2

theorem poolPre (h : X.Pre rt) (hT : 2 ≤ X.T) : PoolPre X.pool X.wp X.T X.it X.cell X.σ X.m0.dmem := h.ready.1.2.1 hT
theorem poolAt (h : X.Pre rt) (hT : 2 ≤ X.T) : PoolAt X.pool X.wp X.T X.m0.dmem := (h.poolPre hT).pool
theorem tlsScratch (h : X.Pre rt) : TlsScratch X.σ X.T X.sc.tbs X.sc.off X.sc.lines X.m0.dmem := h.ready.1.2.2.2.1
theorem stackOk (h : X.Pre rt) : StackOk X.m0 X.S := h.rtPre.1
theorem inTask (h : X.Pre rt) : WordAt X.m0.dmem X.it 1 0 := h.sh.itByte

/-! ### The regions -/

omit [Kraken.Labels] in
theorem win_mem : winRegion X.w X.numNtts X.held ∈ X.rs := List.mem_cons_self

omit [Kraken.Labels] in
theorem msg_mem (hd : reg X.m0 .rdx ≠ 0) : (reg X.m0 .rdx, 8 * X.msgW.length) ∈ X.rs := by
  unfold RX.rs fnArgs
  rw [ite_eq_right hd]
  exact List.mem_cons_of_mem _ List.mem_cons_self

/-- An argument's byte: off the stack, not the runtime's, off the GOT. -/
theorem region_byte (h : X.Pre rt) {r : BitVec 64 × Nat} (hr : r ∈ X.rs) {q : BitVec 64}
    (hq : InRange r.1 r.2 q) : ¬ scratchRet X.m0 X.S q ∧ ¬ X.σ.own q ∧ GotApart q 1 := by
  obtain ⟨ho, hown, hg⟩ := h.regions.1 r hr
  refine ⟨Fragment.not_scratchRet_of_offStack h.stackOk ho hq, ?_, GotApart.mono hg fun p hp ↦ by
    rw [ProverX64V3Clmul.Runtime.eq_of_inRange_one hp]; exact hq⟩
  rw [← eq_add_off (a := r.1) (q := q)]
  exact hown _ hq

/-- An argument's byte is in no scratch. -/
theorem region_sc (h : X.Pre rt) {r s : BitVec 64 × Nat} (hr : r ∈ X.rs) (hs : s ∈ X.sc.regions X.T)
    {q : BitVec 64} (hq : InRange r.1 r.2 q) (hqs : InRange s.1 s.2 q) : False :=
  h.scratchPre q ⟨s, hs, hqs⟩ ⟨r, hr, hq⟩

/-- `IN_TASK`: off the stack, not the runtime's, off the GOT. -/
theorem it_byte (h : X.Pre rt) : ¬ scratchRet X.m0 X.S X.it ∧ ¬ X.σ.own X.it ∧ GotApart X.it 1 :=
  ⟨h.sh.itOff.1, h.sh.itOff.2.1, h.sh.itOff.2.2.1⟩

theorem it_some (h : X.Pre rt) : (X.m0.dmem.get? X.it).isSome := by
  have := h.inTask.1 0 (by decide)
  rwa [BitVec.add_zero] at this

/-- `IN_TASK` is in no argument. -/
theorem it_region (h : X.Pre rt) {r : BitVec 64 × Nat} (hr : r ∈ X.rs) : ¬ InRange r.1 r.2 X.it := fun hq ↦
  h.sh.itOff.2.2.2 ⟨r, List.mem_append_right _ hr, hq⟩

/-- **A byte of the pool or its threads** is off the stack, not the runtime's, off the GOT, in no scratch or argument.
-/
theorem preads (h : X.Pre rt) {q : BitVec 64} (hq : X.PB q) :
    ¬ scratchRet X.m0 X.S q ∧ ¬ X.σ.own q ∧ GotApart q 1 ∧ ¬ InRegions (X.sc.regions X.T ++ X.rs) q :=
  h.shared.2.2.2.1 q hq

theorem reads (h : X.Pre rt) {q : BitVec 64} (hq : DispatchReads X.pool X.wp X.T X.cell X.m0.dmem q) :
    ¬ scratchRet X.m0 X.S q ∧ ¬ X.σ.own q ∧ GotApart q 1 ∧ ¬ InRegions (X.sc.regions X.T ++ X.rs) q :=
  h.preads (.inl hq)

theorem reads_some (h : X.Pre rt) {q : BitVec 64} (hq : DispatchReads X.pool X.wp X.T X.cell X.m0.dmem q) :
    (X.m0.dmem.get? q).isSome := PoolReady.reads_mapped h.ready (.inl hq)

omit [Kraken.Labels] in
theorem cell_mem {i : Nat} (hi : i < X.T) :
    (scratchCell (X.sc.tbs i) X.sc.off, scratchCellBytes) ∈ X.sc.regions X.T :=
  List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩

omit [Kraken.Labels] in
theorem line_mem {i : Nat} (hi : i < X.T) : lineBlock (X.sc.lines i) ∈ X.sc.regions X.T :=
  List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩

omit [Kraken.Labels] in
/-- A mapped byte that is not the runtime's and in no scratch is none that the runtime may change. -/
theorem not_rt {q : BitVec 64} (h1 : ¬ X.σ.own q) (h2 : (X.m0.dmem.get? q).isSome)
    (h3 : ∀ s ∈ X.sc.regions X.T, ¬ InRange s.1 s.2 q) : ¬ X.Rt q := by
  rintro (hx | hx | ⟨i, hi, hx⟩)
  · exact h1 hx
  · exact ProverAsm.Runtime.not_none_of_some h2 hx
  · exact h3 _ (line_mem hi) hx

/-- **What the run writes is mapped, not the runtime's, off the GOT and in no scratch.** -/
theorem wr_byte (h : X.Pre rt) {q : BitVec 64} (hq : X.Wr q) :
    (X.m0.dmem.get? q).isSome ∧ ¬ X.σ.own q ∧ GotApart q 1 ∧ ∀ s ∈ X.sc.regions X.T, ¬ InRange s.1 s.2 q := by
  rcases hq with hq | hq | hq | ⟨hT, hq⟩
  · have hr := Trace.scratchRet_of_scratch hq
    refine ⟨mapped_at h.stackOk.2.2 hr, h.rtPre.2.2.2.1 q hr, fun l hl i hi hin ↦ ?_,
      fun s hs hqs ↦ h.sh.scr q ⟨s, hs, hqs⟩ hr⟩
    rw [← ProverX64V3Clmul.Runtime.eq_of_inRange_one hin] at hr
    exact h.rtPre.2.2.2.2.2 l hl i hi hr
  · subst hq
    exact ⟨h.it_some, h.it_byte.2.1, h.it_byte.2.2, fun s hs hqs ↦
      h.sh.itOff.2.2.2 ⟨s, List.mem_append_left _ hs, hqs⟩⟩
  · obtain ⟨-, ho, hg⟩ := h.region_byte win_mem hq
    exact ⟨mapped_at h.winMapped hq, ho, hg, fun s hs hqs ↦ h.region_sc win_mem hs hq hqs⟩
  · have hr : DispatchReads X.pool X.wp X.T X.cell X.m0.dmem q := .inl ⟨hT, .inl hq⟩
    obtain ⟨-, ho, hg, hn⟩ := h.reads hr
    exact ⟨h.reads_some hr, ho, hg, fun s hs hqs ↦ hn ⟨s, List.mem_append_left _ hs, hqs⟩⟩

theorem wr_not_rt (h : X.Pre rt) {q : BitVec 64} (hq : X.Wr q) : ¬ X.Rt q :=
  let ⟨h1, h2, _, h4⟩ := h.wr_byte hq
  not_rt h2 h1 h4

/-- The call's stack with its return address is none that the runtime may change. -/
theorem stk_not_rt (h : X.Pre rt) {q : BitVec 64} (hq : scratchRet X.m0 X.S q) : ¬ X.Rt q :=
  not_rt (h.rtPre.2.2.2.1 q hq) (mapped_at h.stackOk.2.2 hq) fun s hs hqs ↦ h.sh.scr q ⟨s, hs, hqs⟩ hq

/-- The bytes that a dispatch reads are none that the runtime may change. -/
theorem reads_not_rt (h : X.Pre rt) {q : BitVec 64} (hq : DispatchReads X.pool X.wp X.T X.cell X.m0.dmem q) :
    ¬ X.Rt q :=
  not_rt (h.reads hq).2.1 (h.reads_some hq) fun s hs hqs ↦ (h.reads hq).2.2.2 ⟨s, List.mem_append_left _ hs, hqs⟩

omit [Kraken.Labels] in
/-- A worker's entry is in the workers' array. -/
theorem entry_arr {wp q : BitVec 64} {T i : Nat} (hi : i < T)
    (hq : InRange (wp + BitVec.ofNat 64 (workerBytes * i)) workerBytes q) : InRange wp (workerBytes * T) q := by
  have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
  unfold InRange workerBytes at hq ⊢
  unfold workerBytes at h1
  bv_omega

/-- What the pool's threads may write at any time is the pool's or its threads'. -/
theorem late_pb (hT : 2 ≤ X.T) {q : BitVec 64} (hq : LateFree X.σ X.wp X.T X.sc.tbs q) : X.PB q := by
  rcases hq with (hq | ⟨i, h0, hi, hq⟩) | ⟨i, h0, hi, hq⟩
  · exact .inr (.inr ⟨hT, hq⟩)
  · exact .inr (.inl ⟨i, hi, .inr hq⟩)
  · exact .inl (.inl ⟨hT, .inr (.inl (entry_arr hi hq))⟩)

/-- **The bytes that a ready pool fixes are none that the run may change.** -/
theorem fixed_not_chg (h : X.Pre rt) {q : BitVec 64} (hq : PoolFixed X.T X.wp X.cell q) : ¬ X.Chg q := by
  have hr : DispatchReads X.pool X.wp X.T X.cell X.m0.dmem q := by
    rcases hq with (hq | hq | hq) | hq | ⟨hT, hq⟩
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr (.inl hq)))
    · exact .inr (.inr (.inr (.inr hq)))
    · exact .inl ⟨hT, .inr (.inl (Nat.lt_of_lt_of_le hq (Nat.le_mul_of_pos_right _ (by omega))))⟩
  obtain ⟨h1, -, -, h4⟩ := h.reads hr
  rintro ((hx | hx | hx | ⟨hT, hx⟩) | hx | ⟨hT, hx⟩)
  · exact h1 (Trace.scratchRet_of_scratch hx)
  · exact h.sh.itPool (hx ▸ .inl hr)
  · exact h4 ⟨_, List.mem_append_right _ win_mem, hx⟩
  · have PP := h.poolPre hT
    have hA := ProverX64V3Clmul.Runtime.PoolAt.array PP.pool
    rcases hq with hq | hq | ⟨-, hq⟩
    · exact (PP.statics q ⟨hT, .inl hx⟩).1 hq
    · exact (PP.statics q ⟨hT, .inl hx⟩).2 hq
    · exact not_inRange_of_apart PP.workers (ProverX64V3Clmul.Runtime.PoolAt.bytes PP.pool).2 hA.2
        (Nat.lt_of_lt_of_le hq (Nat.le_mul_of_pos_right _ (by omega))) hx
  · exact h.reads_not_rt hr hx
  · have PP := h.poolPre hT
    have hnw := (ProverX64V3Clmul.Runtime.PoolAt.array PP.pool).2
    rcases hx with hx | ⟨i, h0, hi, hx⟩
    · obtain ⟨-, l2, l3, l4⟩ := h.ready.2.2.1 hT q hx
      rcases hq with hq | hq | ⟨-, hq⟩
      · exact l3 hq
      · exact l4 hq
      · exact l2 (Nat.lt_of_lt_of_le hq (Nat.le_mul_of_pos_right _ (by omega)))
    · have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
      have h2 := Nat.mul_le_mul_left workerBytes h0
      unfold NoWrap workerBytes at hnw
      unfold workerBytes at h1 h2 hx
      have ha : InRange X.wp (workerBytes * X.T) q := entry_arr hi hx
      rcases hq with hq | hq | ⟨-, hq⟩
      · exact (PP.statics q ⟨hT, .inr (.inl ha)⟩).1 hq
      · exact (PP.statics q ⟨hT, .inr (.inl ha)⟩).2 hq
      · unfold InRange workerBytes at hq
        unfold InRange at hx
        bv_omega

/-- The run writes no byte of the workers' array. -/
theorem wr_arr (h : X.Pre rt) (hT : 2 ≤ X.T) {q : BitVec 64} (hq : InRange X.wp (workerBytes * X.T) q) : ¬ X.Wr q := by
  have hr : DispatchReads X.pool X.wp X.T X.cell X.m0.dmem q := .inl ⟨hT, .inr (.inl hq)⟩
  obtain ⟨h1, -, -, h4⟩ := h.reads hr
  have PP := h.poolPre hT
  rintro (hx | hx | hx | ⟨-, hx⟩)
  · exact h1 (Trace.scratchRet_of_scratch hx)
  · exact h.sh.itPool (hx ▸ .inl hr)
  · exact h4 ⟨_, List.mem_append_right _ win_mem, hx⟩
  · exact not_inRange_of_apart PP.workers (ProverX64V3Clmul.Runtime.PoolAt.bytes PP.pool).2
      (ProverX64V3Clmul.Runtime.PoolAt.array PP.pool).2 hq hx

/-- The run writes no worker's `WORKER_ID`. -/
theorem wr_not_id (h : X.Pre rt) {q : BitVec 64} (hq : IdMem X.T X.sc.tbs q) : ¬ X.Wr q := by
  obtain ⟨i, h0, hi, hx⟩ := hq
  obtain ⟨h1, -, -, h4⟩ := h.shared.2.2.2.1 q (.inr (.inl ⟨i, hi, .inr hx⟩))
  rintro (hw | hw | hw | ⟨hT, hw⟩)
  · exact h1 (Trace.scratchRet_of_scratch hw)
  · exact h.sh.itPool (hw ▸ .inr (.inl ⟨i, hi, .inr hx⟩))
  · exact h4 ⟨_, List.mem_append_right _ win_mem, hw⟩
  · exact (h.ready.2.2.1 hT q (.inr ⟨i, h0, hi, hx⟩)).1 hw

/-- What the dispatch reads of the job's vtable, and the pool's bytes, as the pool's lemmas take them. -/
theorem entryOk (h : X.Pre rt) :
    EntryOk rt X.S X.σ X.T X.pool X.wp X.cell X.sc [] (addrOf replicateVtableLabel) X.m0 where
  rt := h.rtPre
  ready := h.ready
  shared := ProverAsm.Runtime.SharedApart.of_sub h.shared (fun _ hr ↦ absurd hr List.not_mem_nil) fun _ hr ↦
      absurd hr List.not_mem_nil
  scr := h.sh.scr
  given := fun _ ⟨_, hr, _⟩ ↦ absurd hr List.not_mem_nil
  ro := fun _ _ _ ⟨_, hr, _⟩ ↦ absurd hr List.not_mem_nil
  vt := fun q hq ↦ by
    obtain ⟨h1, h2, h3, -⟩ := h.sh.vt q hq
    refine ⟨mapped_at (h.vt _ List.mem_cons_self).1.1 hq, h1, h2, fun ⟨r, hr, hx⟩ ↦ h3 ⟨r, ?_, hx⟩⟩
    rw [List.append_nil] at hr
    exact List.mem_append_left _ hr

end RX.Pre

end

end

/-! ## The invariant -/

@[expose] public section

/-- **What holds along the run** of memory `d`, the runtime at `σc`, the scratches holding `lc`: memory is data memory
and the entry's
off what the runtime may change and off `Chg`; the runtime's state (`RtAt`); each block live at the entry but the old
lines still
live; the runtime owns only what it could change at the entry; the scratches in place with `lc`, their lines and the
blocks newly live
in that memory; no block newly live but a line; the threads the same, the hole unmapped, the workers' array as `Woken`
says. -/
structure RInv [Kraken.Labels] (rt : Runtime) (X : RX) (σc : RtState) (lc : Nat → BitVec 64 × Nat) (d : DataMem) :
    Prop where
  kept : KeptOff X.Rt X.m0.dmem d
  same : ∀ q, ¬ X.Chg q → d.get? q = X.m0.dmem.get? q
  rtAt : RtAt rt σc d
  live : ∀ b ∈ X.σ.live, (∀ i < X.T, b ≠ lineBlock (X.sc.lines i)) → b ∈ σc.live
  own : ∀ q, σc.own q → X.Rt q
  tls : TlsScratch σc X.T X.sc.tbs X.sc.off lc d
  newLines : ∀ i < X.T, ∀ q, InRange (lineBlock (lc i)).1 (lineBlock (lc i)).2 q → X.Rt q
  newLive : ∀ b ∈ σc.live, b ∉ X.σ.live → ∀ q, InRange b.1 b.2 q → X.Rt q
  newIn : NewLiveIn X.σ σc X.T X.sc.lines lc []
  threads : SameThreads X.σ σc
  hole : ∀ p, InHole p → (X.m0.dmem.get? p).isNone → (d.get? p).isNone
  woken : 2 ≤ X.T → Woken X.T X.wp X.σ.thr X.m0.dmem d
  /-- Each started worker holds its number (`PoolReady` asks it at the next dispatch). -/
  ids : WorkerIdsSet X.T X.wp X.sc.tbs d

end

public section

variable [Kraken.Labels] {rt : Runtime} {X : RX}

namespace RInv

variable {σc : RtState} {lc : Nat → BitVec 64 × Nat} {d d' : DataMem}

/-- At the entry. -/
theorem start (h : X.Pre rt) : RInv rt X X.σ X.sc.lines X.m0.dmem where
  kept := fun _ _ h ↦ h
  same := fun _ _ ↦ rfl
  rtAt := ⟨h.rtPre.2.1, h.rtPre.2.2.1, h.rtPre.2.2.2.2.1⟩
  live := fun _ hb _ ↦ hb
  own := fun _ h ↦ .inl h
  tls := h.tlsScratch
  newLines := fun i hi _ hq ↦ .inr (.inr ⟨i, hi, hq⟩)
  newLive := fun _ hb hn ↦ absurd hb hn
  newIn := fun _ hb hc ↦ .inr (hc.resolve_left fun hn ↦ hn hb)
  threads := ⟨rfl, rfl⟩
  hole := fun _ _ h ↦ h
  woken := fun _ ↦ Woken.of_kept fun _ _ ↦ rfl
  ids := h.ready.2.2.2.2

/-- What the runtime may change later, it could change at the entry. -/
theorem loose (hi : RInv rt X σc lc d) {q : BitVec 64} (hq : RtMem σc X.T lc d q) : X.Rt q := by
  rcases hq with hq | hq | ⟨i, hi', hq⟩
  · exact hi.own q hq
  · refine Classical.byContradiction fun hn ↦ ?_
    cases hd : X.m0.dmem.get? q with
    | none => exact hn (.inr (.inl (by rw [hd]; rfl)))
    | some _ => exact ProverAsm.Runtime.not_none_of_some (hi.kept q hn (by rw [hd]; rfl)) hq
  · exact hi.newLines i hi' q hq

/-- The call's stack with its return address is data memory along the run. -/
theorem stk (h : X.Pre rt) (hi : RInv rt X σc lc d) {q : BitVec 64} (hq : scratchRet X.m0 X.S q) : (d.get? q).isSome :=
  hi.kept q (h.stk_not_rt hq) (mapped_at h.stackOk.2.2 hq)

/-- What the run writes is data memory along the run. -/
theorem wr_some (h : X.Pre rt) (hi : RInv rt X σc lc d) {q : BitVec 64} (hq : X.Wr q) : (d.get? q).isSome :=
  hi.kept q (h.wr_not_rt hq) (h.wr_byte hq).1

/-- **Across the run's own writes**: memory kept mapped and changed only where the run writes (`Wr`). -/
theorem writes (h : X.Pre rt) (hi : RInv rt X σc lc d) (hk : Kept d d')
    (hs : SameOutside d d' X.Wr) : RInv rt X σc lc d' where
  kept := fun q hn hq ↦ hk q (hi.kept q hn hq)
  same := fun q hq ↦ (hs q fun hw ↦ hq (.inl hw)).trans (hi.same q hq)
  rtAt := ProverX64V3Clmul.Runtime.RtAt.of_same hi.rtAt hk hs (fun q hq ho ↦ h.wr_not_rt hq (hi.own q ho))
    fun l hl j hj hw ↦ (h.wr_byte hw).2.2.1 l hl j hj (inRange_self' _)
  live := hi.live
  own := hi.own
  tls := ProverX64V3Clmul.Mle.FillTab.TlsScratch.of_sameOutside hi.tls hk hs
    fun _ hi' q hq hw ↦ (h.wr_byte hw).2.2.2 _ (RX.Pre.cell_mem hi') hq
  newLines := hi.newLines
  newLive := hi.newLive
  newIn := hi.newIn
  threads := hi.threads
  hole := fun p hp hn ↦ by
    rw [hs p fun hw ↦ ProverAsm.Runtime.not_none_of_some (h.wr_byte hw).1 hn]
    exact hi.hole p hp hn
  woken := fun hT ↦ (hi.woken hT).trans (Woken.of_kept fun q hq ↦ hs q (h.wr_arr hT hq))
  ids := hi.ids.of_same (fun hT q hq ↦ hs q (h.wr_arr hT hq)) fun q hq ↦ hs q (h.wr_not_id hq)

/-- **Across a runtime call that gives the runtime nothing** (`__tls_get_addr`'s `RtPost` with no `G`) whose stack is
the entry's, the live blocks the same. -/
theorem rtPost (h : X.Pre rt) {σ1 : RtState} {m m' : MachineData}
    (hi : RInv rt X σc lc m.dmem) {Sr : Nat} (hp : RtPost rt Sr σc σ1 (fun _ ↦ False) m m')
    (hlive : σ1.live = σc.live) (hhole : HoleKept m m') (hsc : ∀ q, scratch m Sr q → scratch X.m0 X.S q) :
    RInv rt X σ1 lc m'.dmem := by
  obtain ⟨hsv, hinv, hla, hso, hown, hgot, hthr⟩ := hp
  have hk : ∀ q, ¬ σc.own q → (m.dmem.get? q).isSome → (m'.dmem.get? q).isSome := fun q h1 h2 ↦
    hsv.2 q (fun h ↦ h.elim h1 False.elim) h2
  -- a mapped byte off the runtime and off the call's stack is kept
  have same : ∀ q, ¬ σc.own q → (m.dmem.get? q).isSome → ¬ scratchRet X.m0 X.S q → m'.dmem.get? q = m.dmem.get? q :=
    fun q h1 h2 h3 ↦ hso q fun hc ↦ by
      rcases hc with hc | hc | hc | hc
      · exact h1 hc
      · exact h3 (Trace.scratchRet_of_scratch (hsc q hc))
      · exact hc
      · exact ProverAsm.Runtime.not_none_of_some h2 hc
  -- the workers' array and their `WORKER_ID`s are kept
  have arr : 2 ≤ X.T → ∀ q, InRange X.wp (workerBytes * X.T) q → m'.dmem.get? q = m.dmem.get? q := fun hT q hq ↦ by
    have hr : DispatchReads X.pool X.wp X.T X.cell X.m0.dmem q := .inl ⟨hT, .inr (.inl hq)⟩
    exact same q (fun ho ↦ h.reads_not_rt hr (hi.own q ho)) (hi.kept q (h.reads_not_rt hr) (h.reads_some hr))
        (h.reads hr).1
  have ids : ∀ q, IdMem X.T X.sc.tbs q → m'.dmem.get? q = m.dmem.get? q := fun q ⟨i, _, hi', hx⟩ ↦
    have t := (hi.tls i hi').2.2.2.2.2.1 q (.inl hx)
    same q t.2.1 t.1 (h.shared.2.2.2.1 q (.inr (.inl ⟨i, hi', .inr hx⟩))).1
  have nown : ∀ q, ¬ σc.own q → (m.dmem.get? q).isSome → ¬ σ1.own q := fun q h1 h2 ho ↦ by
    rcases hown q ho with ho | hu | hf
    · exact h1 ho
    · exact ProverAsm.Runtime.not_none_of_some h2 hu
    · exact hf
  refine ⟨fun q hn hq ↦ hk q (fun ho ↦ hn (hi.own q ho)) (hi.kept q hn hq), fun q hq ↦ ?_, ⟨hinv, hla, hgot⟩,
    fun b hb hne ↦ by rw [hlive]; exact hi.live b hb hne, fun q hq ↦ ?_, fun i hi' ↦ ?_,
    hi.newLines, fun b hb ↦ by rw [hlive] at hb; exact hi.newLive b hb, ?_,
    ⟨hthr.1.trans hi.threads.1, hthr.2.trans hi.threads.2⟩, fun p hp hn ↦ hhole p hp (hi.hole p hp hn),
    fun hT ↦ (hi.woken hT).trans (Woken.of_kept (arr hT)), hi.ids.of_same arr ids⟩
  · refine (hso q fun hc ↦ ?_).trans (hi.same q hq)
    rcases hc with ho | hs | hf | hu
    · exact hq (.inr (.inl (hi.own q ho)))
    · exact hq (.inl (.inl (hsc q hs)))
    · exact hf
    · exact hq (.inr (.inl (hi.loose (.inr (.inl hu)))))
  · rcases hown q hq with ho | hu | hf
    · exact hi.own q ho
    · exact hi.loose (.inr (.inl hu))
    · exact hf.elim
  · obtain ⟨hsa, hl, hdj, hno, ht, hw, hb⟩ := hi.tls i hi'
    have hcm : ∀ q, InRange (scratchCell (X.sc.tbs i) X.sc.off) scratchCellBytes q → (m.dmem.get? q).isSome :=
      fun q hq ↦ mapped_at hsa.2.2.2.2.2.2.2.2.1 hq
    refine ⟨LocalJob.scratchAt_congr hsa (fun q hq ↦ same q (hno q hq).1 (hcm q hq) fun hs ↦
        h.sh.scr q ⟨_, RX.Pre.cell_mem hi', hq⟩ hs) ?_, fun hpos ↦ by rw [hlive]; exact hl hpos, hdj,
      fun q hq ↦ ⟨nown q (hno q hq).1 (hcm q hq), (hno q hq).2⟩, by rw [hthr.1]; exact ht,
      fun p hp ↦ ⟨hk p (hw p hp).2.1 (hw p hp).1, nown p (hw p hp).2.1 (hw p hp).1, (hw p hp).2.2⟩, fun p hp ↦ by
        rw [hlive]; exact hb p hp⟩
    by_cases hpos : 0 < (lc i).2
    · exact (hla.2.2 _ (by rw [hlive]; exact hl hpos)).1
    · intro j hj
      have : (lc i).2 = 0 := by omega
      rw [this] at hj
      omega
  · intro b hb hc
    rw [hlive] at hb
    exact hi.newIn b hb hc

/-- **From the entry**, as the pool's lemmas take it: the workers' array and its pointer as the invariant says. -/
theorem since (h : X.Pre rt) (hi : RInv rt X σc lc d) (hT : 2 ≤ X.T)
    (hw : ∀ i < 8, d.get? (X.pool + BitVec.ofNat 64 poolWorkers + BitVec.ofNat 64 i) =
      X.m0.dmem.get? (X.pool + BitVec.ofNat 64 poolWorkers + BitVec.ofNat 64 i)) :
    CallSince X.T X.pool X.wp [] X.σ X.sc.lines X.m0.dmem σc lc d where
  kept := fun q hn hm ↦ hi.kept q (fun h ↦ hn (.inl h)) hm
  own := fun q hq ↦ .inl (hi.own q hq)
  lines := fun w hw' q hq ↦ .inl (hi.newLines w hw' q hq)
  threads := hi.threads
  workers := wordOf_congr hw
  started := fun _ hi' ho ↦ (hi.woken hT).started
    (fun q hq ↦ hi.same q (h.fixed_not_chg (.inr (.inr ⟨hT, hq⟩)))) hi' ho
  ids := fun _ ↦ hi.ids.congr_tbs fun i hi' ↦ ((h.ready.1.2.2.2.1 i hi').2.2.2.2.1).symm

/-- **The pool is ready for the next dispatch**, if its words are those of a pool between two dispatches. -/
theorem ready (h : X.Pre rt) (hi : RInv rt X σc lc d) (hw : 2 ≤ X.T → PoolWords X.pool X.wp X.T d) :
    PoolReady σc X.T X.pool X.wp X.cell { X.sc with lines := lc } d := by
  refine PoolReady.carry h.ready hi.threads hi.rtAt.2.1 hi.rtAt.2.2 hi.tls
      (fun b hb ⟨q, hq, hm⟩ ↦ hi.live b hb fun i hi' e ↦ ?_)
    (fun i h0 hi' ↦ hi.live _ ?_ fun j _ ↦ threadBlock_ne_line _ _) hw
    (fun q hq ↦ hi.same q (h.fixed_not_chg hq)) hi.woken fun _ ↦ hi.ids
  · rw [e] at hq
    exact (h.reads (.inl hm)).2.2.2 ⟨_, List.mem_append_left _ (RX.Pre.line_mem hi'), hq⟩
  · exact ((h.ready.1.2.2.2.2.2.2.1 (by omega)).2.2.2 i h0 hi').1

end RInv

end

#guard_axioms RInv.writes
#guard_axioms RInv.rtPost
#guard_axioms RInv.ready

end ProverX64V3Clmul.Ntt.ReplicateFn
