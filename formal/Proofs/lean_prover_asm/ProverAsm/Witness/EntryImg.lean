module

public import ProverAsm.Witness.EntryImg.Mem
public import ProverAsm.Runtime.Ranges

/-!
# The entries' image premise holds on both paths (`EntryImg`)

`EntryImg` (`Bridge.ProverAsm.StatementX64.Image`) is the end statements' premise on the loaded image, the statics and
the live heap at a call of an entry. It holds, with every clause, on the two memories of `EntryImg/Mem.lean`, for a call
with an input, an output buffer and any `n ≤ 2 ^ 30` bytes of stack:

- `entryImg_fresh`: the pool is not initialized (`PoolUninit`), and no static has changed since the program was loaded;
- `entryImg_ready`: the pool is between two dispatches (`PoolReady`), of one worker, the dispatcher;
- `entryImg_two`: the same with two workers. Worker `1` is a started thread, with its own block of thread-local storage,
  its `SCRATCH` holding a line, its thread's block with the parker word, and its stack (`worker_stack`).

On the ready paths the pool's blocks (and worker `1`'s thread and line) are live heap blocks, and every other static has
not changed.

The statics' memory is `MJ r`: the dispatcher's thread-local cells, the pool's memory (empty with one worker,
`PoolMem`) and the workers' scratches. `staticsOk_needs`: every memory that `StaticsOk` admits holds the first two. On
the first two paths they are all of `MJ r`, so it is the least; with two workers there is no least one, since
`StaticsOk` does not say where worker `1`'s block is.

`clause_needed` is a counterexample: without `StaticsOk`'s `ScratchesOff`, the premise would admit scratches that lie in
the `Pool`, and so would not give `SharedApart`, which the calls that dispatch ask for.

The labels are any that meet `LabelPlan`; `EntryImg/Host.lean`'s host has some (`labelPlan`).
-/

@[expose] public section

namespace ProverAsm.Witness.EntryImg

open NativeRustcX64 NativeRustcX64.BinaryBridge XmssAsm.Witness ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.X64 ProverAsm.Statement.TranscriptTier ProverAsm.Witness.Commit

/-! ## The call and the runtime's state -/

/-- **The entry state**: the input's struct at RDI, the output's at RSI, RSP `8` modulo `16`, the direction
flag clear. -/
def mJ [Kraken.Labels] (r : Path) : MachineData where
  regs := { rsp := 0x80000008, rdi := 0x5100000, rsi := 0x5000000 }
  dmem := mem r

/-- The input's bytes: its struct and its instruction record. -/
def RJ (p : BitVec 64) : Prop := InRange inpJ 192 p ∨ InRange insJ 96 p

/-- The live heap blocks: the `Pool`, the workers' array, and with two workers worker `1`'s thread's block and its
scratch's line buffer. -/
def blocks : Path → List (BitVec 64 × Nat)
  | .fresh => []
  | .one => [(poolJ, poolBytes), (wpJ, workerBytes * 1)]
  | .two => [(poolJ, poolBytes), (wpJ, workerBytes * 2), (thJ, threadBytes), (lnJ, lineBytes * 2)]

/-- **The runtime's state**: it owns the heap but for the live blocks. -/
def σJ (r : Path) : RtState :=
  ⟨fun p ↦ (0x10000000 ≤ p.toNat ∧ p.toNat < 0x20000000) ∧ ∀ b ∈ blocks r, ¬ InRange b.1 b.2 p, blocks r⟩

/-- The live blocks' bytes. -/
def LvJ (r : Path) (p : BitVec 64) : Prop := ∃ b ∈ (σJ r).live, InRange b.1 b.2 p

/-- The dispatcher's scratch: empty, its pointer Rust's dangling `0x40`. -/
abbrev lineJ : BitVec 64 × Nat := (BitVec.ofNat 64 0x40, 0)

/-- The workers' blocks of thread-local storage and their scratches' lines: the dispatcher's, then worker `1`'s. -/
def tbsJ : Nat → BitVec 64
  | 0 => tb0
  | _ + 1 => tb1

def linesJ : Nat → BitVec 64 × Nat
  | 0 => lineJ
  | _ + 1 => (lnJ, 2)

/-- The workers' scratches. -/
def scJ [Kraken.Labels] : ProverAsm.Statement.Commit.X64.Scratches := ⟨tbsJ, hostScratchOff, linesJ⟩

/-- The scratches of the threads that have one: the dispatcher's, and with two workers worker `1`'s. -/
def LJ : Path → ScratchList
  | .two => [(tb0, lineJ), (tb1, (lnJ, 2))]
  | _ => [(tb0, lineJ)]

/-- **The statics' memory**: the dispatcher's thread-local cells, the pool's memory and the workers' scratches. -/
def MJ [Kraken.Labels] (r : Path) (p : BitVec 64) : Prop :=
  TlsCells tb0 (hostWorkerCell tb0) hostScratchOff p ∨ PoolMem poolJ wpJ (workers r) (mem r) p ∨
    ProverAsm.Statement.Commit.X64.InRegions (scJ.regions (workers r)) p

/-! ## Windows -/

theorem own_win {r : Path} {p : BitVec 64} (h : (σJ r).own p) : 0x10000000 ≤ p.toNat ∧ p.toNat < 0x20000000 := h.1

theorem live_reg {r : Path} {b : BitVec 64 × Nat} (hb : b ∈ (σJ r).live) :
    0x10000080 ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ 0x10000440 := by
  have h : ∀ b ∈ blocks r, 0x10000080 ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ 0x10000440 := by cases r <;> decide
  exact h b hb

theorem live_win {r : Path} {p : BitVec 64} (h : LvJ r p) : 0x10000080 ≤ p.toNat ∧ p.toNat < 0x10000440 := by
  obtain ⟨b, hb, hp⟩ := h
  exact inRange_win (live_reg hb) (by decide) hp

/-- No live block holds a byte of the runtime's. -/
theorem live_not_own {r : Path} {p : BitVec 64} (h : LvJ r p) : ¬ (σJ r).own p := by
  obtain ⟨b, hb, hp⟩ := h
  exact fun ho ↦ ho.2 b hb hp

theorem rj_win {p : BitVec 64} (h : RJ p) : 0x5100000 ≤ p.toNat ∧ p.toNat < 0x5100160 := by
  rcases h with h | h
  · have := (inRange_lit_iff (a := 0x5100000) (n := 192) (by decide)).1 h
    omega
  · have := (inRange_lit_iff (a := 0x5100100) (n := 96) (by decide)).1 h
    omega

theorem out_win {p : BitVec 64} (h : InRange outJ 32 p) : 0x5000000 ≤ p.toNat ∧ p.toNat < 0x5000020 :=
  (inRange_lit_iff (a := 0x5000000) (n := 32) (by decide)).1 h

theorem buf_win {unit : Nat} (hu : unit = 1 ∨ unit = 8) {p : BitVec 64} (h : InRange bufJ (unit * 1) p) :
    0x5200000 ≤ p.toNat ∧ p.toNat < 0x5200008 := by
  have hn : unit * 1 ≤ 8 := by omega
  have := (inRange_lit_iff (a := 0x5200000) (n := unit * 1) (by omega)).1 h
  omega

/-- `n` bytes below RSP. -/
theorem toNat_rspSub {n : Nat} (hn : n ≤ 2 ^ 30) : (rspJ - BitVec.ofNat 64 n).toNat = 0x80000008 - n := by
  have hr : rspJ.toNat = 0x80000008 := by decide
  have key : ∀ x : BitVec 64, n ≤ x.toNat → (x - BitVec.ofNat 64 n).toNat = x.toNat - n := fun x hx ↦ by
    have hx' : n < 2 ^ 64 := lt_of_le_of_lt hx x.isLt
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx']; exact hx),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx']
  exact (key rspJ (by rw [hr]; omega)).trans (by rw [hr])

theorem stk_win {n : Nat} (hn : n ≤ 2 ^ 30) {p : BitVec 64} (h : InRange (rspJ - BitVec.ofNat 64 n) (n + 8) p) :
    0x40000000 ≤ p.toNat ∧ p.toNat < 0x80000010 :=
  inRange_win (hi := 0x80000010) (by rw [toNat_rspSub hn]; omega) (by decide) h

/-- The call's objects: its input, output's struct, buffer and stack. -/
theorem callObj_win [Kraken.Labels] {r : Path} {n unit : Nat} (hn : n ≤ 2 ^ 30) (hu : unit = 1 ∨ unit = 8)
    {p : BitVec 64} (h : CallObjects (mJ r) n unit RJ bufJ 1 p) :
    (0x5000000 ≤ p.toNat ∧ p.toNat < 0x5200008) ∨ (0x40000000 ≤ p.toNat ∧ p.toNat < 0x80000010) := by
  rcases h with h | h | h | h
  · have := rj_win h
    omega
  · have := out_win h
    omega
  · have := buf_win hu h
    omega
  · exact .inr (stk_win hn h)

theorem tables_ne : Build.X64.gPowTablesLabel ≠ topologyLabel ∧ Build.X64.gPowTablesLabel ≠ poolLabel := by
  decide +kernel

theorem panic_ne : globalPanicCountLabel ≠ topologyLabel ∧ globalPanicCountLabel ≠ poolLabel := by
  decide +kernel

theorem envLock_ne : envLockLabel ≠ topologyLabel ∧ envLockLabel ≠ poolLabel := by
  decide +kernel

theorem hrk_ne : (hrkAvail ≠ topologyLabel ∧ hrkAvail ≠ poolLabel) ∧
    (hrkInsecure ≠ topologyLabel ∧ hrkInsecure ≠ poolLabel) ∧ hrkDevice ≠ topologyLabel ∧ hrkDevice ≠ poolLabel := by
  decide +kernel

theorem dlog_ne : Build.X64.dlogTableLabel ≠ topologyLabel ∧ Build.X64.dlogTableLabel ≠ poolLabel := by
  decide +kernel

section
variable [Kraken.Labels]

theorem gotApart_win (P : LabelPlan) {a : BitVec 64} {n : Nat} (hn : a.toNat + n ≤ 2 ^ 62)
    (h : a.toNat + n ≤ 0xA000 ∨ 0xA068 ≤ a.toNat) : GotApart a n :=
  gotApart_at P.got (le_trans hn (by decide)) (by decide) (by omega)

/-! ### The thread-locals, in both modes of the link -/

/-- The program's thread-locals start at `tb0`, or 160 bytes below it. -/
theorem hostTls_cases (P : LabelPlan) : hostTls = tb0 ∨ hostTls = BitVec.ofNat 64 0x2FFFFF60 := by
  obtain ⟨neg, h⟩ := P.scratch
  have e : hostTls = BitVec.ofNat 64 (0x30000000 + modOff neg) := by
    unfold hostTls
    rw [h, BitVec.ofNat_add]
  cases neg with
  | false => exact .inl (e.trans (by decide +kernel))
  | true =>
    refine .inr (e.trans (BitVec.eq_of_toNat_eq ?_))
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    decide +kernel

theorem scratchCell_eq : scratchCell tb0 hostScratchOff = hostTls := by
  unfold scratchCell hostScratchOff hostTls
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem spawnHooks_eq (P : LabelPlan) : spawnHooksCell tb0 = hostTls + BitVec.ofNat 64 0x28 := by
  unfold spawnHooksCell hostTls
  rw [P.spawnHooks, BitVec.add_assoc]

theorem inTask_eq (P : LabelPlan) : tb0 + addrOf inTaskDtpoffLabel = hostTls + BitVec.ofNat 64 0x58 := by
  unfold hostTls
  rw [P.inTask, BitVec.add_assoc]

theorem workerCell_eq (P : LabelPlan) : hostWorkerCell tb0 = hostTls + BitVec.ofNat 64 0x60 := by
  unfold hostWorkerCell hostTls
  rw [P.workerId, BitVec.add_assoc]

theorem keys_eq (P : LabelPlan) : keysCell tb0 = hostTls + BitVec.ofNat 64 0x78 := by
  unfold keysCell hostTls
  rw [P.keys, BitVec.add_assoc]

/-- `n` bytes at the place `j` of the thread-locals. -/
theorem tls_bounds (P : LabelPlan) {j n : Nat} (h : j + n ≤ 160) :
    0x2FFFFF60 ≤ (hostTls + BitVec.ofNat 64 j).toNat ∧ (hostTls + BitVec.ofNat 64 j).toNat + n ≤ 0x300000A0 := by
  rcases hostTls_cases P with e | e
  · have e0 : hostTls.toNat = 0x30000000 := (congrArg BitVec.toNat e).trans (by decide)
    have e1 := toNat_byte (a := hostTls) (i := j) (hi := 0x300000A0) (by omega) (by decide)
    omega
  · have e0 : hostTls.toNat = 0x2FFFFF60 := (congrArg BitVec.toNat e).trans (by decide)
    have e1 := toNat_byte (a := hostTls) (i := j) (hi := 0x300000A0) (by omega) (by decide)
    omega

theorem tls_noWrap (P : LabelPlan) {j n : Nat} (h : j + n ≤ 160) : NoWrap (hostTls + BitVec.ofNat 64 j) n := by
  unfold NoWrap
  exact le_trans (tls_bounds P h).2 (by decide)

theorem scratch_bounds (P : LabelPlan) : 0x2FFFFF60 ≤ (scratchCell tb0 hostScratchOff).toNat ∧
    (scratchCell tb0 hostScratchOff).toNat + scratchCellBytes ≤ 0x300000A0 := by
  have h := tls_bounds P (j := 0) (n := scratchCellBytes) (by decide)
  rwa [BitVec.add_zero, ← scratchCell_eq] at h

/-- The dispatcher's thread-local cells are in one of the two blocks. -/
theorem tlsCells_win (P : LabelPlan) {p : BitVec 64} (h : TlsCells tb0 (hostWorkerCell tb0) hostScratchOff p) :
    0x2FFFFF60 ≤ p.toNat ∧ p.toNat < 0x300000A0 := by
  have key : ∀ {j n : Nat}, j + n ≤ 160 → InRange (hostTls + BitVec.ofNat 64 j) n p →
      0x2FFFFF60 ≤ p.toNat ∧ p.toNat < 0x300000A0 := fun hj h ↦ inRange_win (tls_bounds P hj) (by decide) h
  rcases h with h | h | h | h | h
  · exact inRange_win (scratch_bounds P) (by decide) h
  · rw [workerCell_eq P] at h
    exact key (by decide) h
  · rw [inTask_eq P] at h
    exact key (by decide) h
  · rw [keys_eq P] at h
    exact key (n := 24) (by decide) h
  · rw [spawnHooks_eq P] at h
    exact key (by decide) h

theorem hold_tlsJ (P : LabelPlan) {r : Path} : HoldsAt (mem r) hostTls tlsBlock := by
  rcases hostTls_cases P with e | e
  · rw [e]
    exact hold_tb
  · rw [e]
    exact hold_tbNeg

/-- A word of the thread-locals. -/
theorem tlsWord (P : LabelPlan) {r : Path} (j n v : Nat) (hj : j + n ≤ 160)
    (hv : ((List.range n).map fun i ↦ (tlsBlock.getD (j + i) 0).toNat * 256 ^ i).sum = v) :
    ProverAsm.Runtime.WordAt (mem r) (hostTls + BitVec.ofNat 64 j) n v := by
  have hl : j + n ≤ tlsBlock.length := le_trans hj (by decide +kernel)
  exact ⟨mapped_at (hold_tlsJ P) j n hl, (wordOf_at (hold_tlsJ P) j n hl).trans hv⟩

/-- `WORKER_ID` holds `0`. -/
theorem workerWord (P : LabelPlan) {r : Path} : ProverAsm.Runtime.WordAt (mem r) (hostWorkerCell tb0) 8 0 := by
  rw [workerCell_eq P]
  exact tlsWord P 0x60 8 0 (by decide) (by decide +kernel)

theorem workerNoWrap (P : LabelPlan) : NoWrap (hostWorkerCell tb0) 8 := by
  rw [workerCell_eq P]
  exact tls_noWrap P (by decide)

/-! ### The started worker's -/

/-- The started worker's thread-locals start at `tb1`, or 160 bytes below it. -/
theorem hostTls1_cases (P : LabelPlan) : hostTls1 = tb1 ∨ hostTls1 = BitVec.ofNat 64 0x301FFF60 := by
  obtain ⟨neg, h⟩ := P.scratch
  have e : hostTls1 = BitVec.ofNat 64 (0x30200000 + modOff neg) := by
    unfold hostTls1
    rw [h, BitVec.ofNat_add]
  cases neg with
  | false => exact .inl (e.trans (by decide +kernel))
  | true =>
    refine .inr (e.trans (BitVec.eq_of_toNat_eq ?_))
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    decide +kernel

theorem scratchCell1_eq : scratchCell tb1 hostScratchOff = hostTls1 := by
  unfold scratchCell hostScratchOff hostTls1
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- `n` bytes at the place `j` of the started worker's thread-locals. -/
theorem tls1_bounds (P : LabelPlan) {j n : Nat} (h : j + n ≤ 160) :
    0x301FFF60 ≤ (hostTls1 + BitVec.ofNat 64 j).toNat ∧
      (hostTls1 + BitVec.ofNat 64 j).toNat + n ≤ 0x302000A0 := by
  rcases hostTls1_cases P with e | e
  · have e0 : hostTls1.toNat = 0x30200000 := (congrArg BitVec.toNat e).trans (by decide)
    have e1 := toNat_byte (a := hostTls1) (i := j) (hi := 0x302000A0) (by omega) (by decide)
    omega
  · have e0 : hostTls1.toNat = 0x301FFF60 := (congrArg BitVec.toNat e).trans (by decide)
    have e1 := toNat_byte (a := hostTls1) (i := j) (hi := 0x302000A0) (by omega) (by decide)
    omega

theorem scratch1_bounds (P : LabelPlan) : 0x301FFF60 ≤ (scratchCell tb1 hostScratchOff).toNat ∧
    (scratchCell tb1 hostScratchOff).toNat + scratchCellBytes ≤ 0x302000A0 := by
  have h := tls1_bounds P (j := 0) (n := scratchCellBytes) (by decide)
  rwa [BitVec.add_zero, ← scratchCell1_eq] at h

theorem hold_tls1J (P : LabelPlan) {r : Path} : HoldsAt (mem r) hostTls1 workerTls := by
  rcases hostTls1_cases P with e | e
  · rw [e]
    exact hold_tb1
  · rw [e]
    exact hold_tb1Neg

/-- A word of the started worker's thread-locals. -/
theorem tls1Word (P : LabelPlan) {r : Path} (j n v : Nat) (hj : j + n ≤ 160)
    (hv : ((List.range n).map fun i ↦ (workerTls.getD (j + i) 0).toNat * 256 ^ i).sum = v) :
    ProverAsm.Runtime.WordAt (mem r) (hostTls1 + BitVec.ofNat 64 j) n v := by
  have hl : j + n ≤ workerTls.length := le_trans hj (by decide +kernel)
  exact ⟨mapped_at (hold_tls1J P) j n hl, (wordOf_at (hold_tls1J P) j n hl).trans hv⟩

/-! ### The pool's memory, with two workers -/

/-- Worker `0`'s `Once` word is not `0`: the dispatcher runs its claims itself. -/
theorem once_ne : ¬ ProverAsm.Runtime.WordAt (mem .two) (onceAddr wpJ 0) 4 0 := by
  rintro ⟨-, hz⟩
  have h : ((List.range 4).map fun i ↦ ((workersBytes .two).getD (8 + i) 0).toNat * 256 ^ i).sum = 0 :=
    (wordOf_at (hold_wp (r := .two)) 8 4 (by decide +kernel)).symm.trans hz
  exact absurd h (by decide +kernel)

/-- Worker `1`'s thread handle is `thJ`. -/
theorem handle1 : wordOf (mem .two) (wpJ + BitVec.ofNat 64 (workerBytes * 1)) 8 = thJ.toNat :=
  (wordOf_at (hold_wp (r := .two)) 24 8 (by decide +kernel)).trans (by decide +kernel)

omit [Kraken.Labels] in
/-- Worker `1`'s parker word is in its thread's block. -/
theorem parker_th {q : BitVec 64} (h : InRange (BitVec.ofNat 64 thJ.toNat + BitVec.ofNat 64 threadParker) 4 q) :
    InRange thJ threadBytes q := by
  have h1 := inRange_win (lo := 0x10000388) (hi := 0x1000038C) (by decide) (by decide) h
  exact (inRange_lit_iff (a := 0x10000360) (n := 48) (by decide)).2 (by omega)

/-- The pool's memory: the `Pool`, its workers' array, and worker `1`'s parker word. -/
theorem poolMem_cases {q : BitVec 64} (h : PoolMem poolJ wpJ 2 (mem .two) q) :
    InRange poolJ poolBytes q ∨ InRange wpJ (workerBytes * 2) q ∨ InRange thJ threadBytes q := by
  rcases h with ⟨-, h | h | ⟨i, hi, hz, hq⟩⟩
  · exact .inl h
  · exact .inr (.inl h)
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact absurd hz once_ne
    · rw [handle1] at hq
      exact .inr (.inr (parker_th hq))

theorem poolMem_live {r : Path} {q : BitVec 64} (h : PoolMem poolJ wpJ (workers r) (mem r) q) : LvJ r q := by
  cases r with
  | fresh => exact absurd h.1 (by decide)
  | one => exact absurd h.1 (by decide)
  | two =>
    rcases poolMem_cases h with h | h | h
    · exact ⟨_, List.mem_cons_self, h⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), h⟩

/-- A byte of the workers' scratches: of the dispatcher's cell, of worker `1`'s, or of worker `1`'s line, which is
live. -/
theorem scr_cases {r : Path} {p : BitVec 64}
    (h : ProverAsm.Statement.Commit.X64.InRegions (scJ.regions (workers r)) p) :
    InRange (scratchCell tb0 hostScratchOff) scratchCellBytes p ∨
      InRange (scratchCell tb1 hostScratchOff) scratchCellBytes p ∨
      (r = .two ∧ InRange lnJ (lineBytes * 2) p) := by
  obtain ⟨a, ha, hp⟩ := h
  obtain ⟨i, hi, ha⟩ := List.mem_flatMap.1 ha
  have hi := List.mem_range.1 hi
  cases i with
  | zero =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact .inl hp
    · obtain rfl := List.mem_singleton.1 ha
      exact absurd hp (Nat.not_lt_zero _)
  | succ i =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact .inr (.inl hp)
    · obtain rfl := List.mem_singleton.1 ha
      cases r with
      | fresh => exact absurd hi (Nat.not_lt_zero _)
      | one => exact absurd (Nat.lt_of_succ_lt_succ hi) (Nat.not_lt_zero _)
      | two => exact .inr (.inr ⟨rfl, hp⟩)

omit [Kraken.Labels] in
theorem line_live {p : BitVec 64} (h : InRange lnJ (lineBytes * 2) p) : LvJ .two p :=
  ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))), h⟩

/-- The statics' memory: in a thread-local block, or in a live block. -/
theorem mj_cases (P : LabelPlan) {r : Path} {p : BitVec 64} (h : MJ r p) :
    ((0x2FFFFF60 ≤ p.toNat ∧ p.toNat < 0x300000A0) ∨ (0x301FFF60 ≤ p.toNat ∧ p.toNat < 0x302000A0)) ∨ LvJ r p := by
  rcases h with h | h | h
  · exact .inl (.inl (tlsCells_win P h))
  · exact .inr (poolMem_live h)
  · rcases scr_cases h with h1 | h1 | ⟨rfl, h1⟩
    · exact .inl (.inl (inRange_win (scratch_bounds P) (by decide) h1))
    · exact .inl (.inr (inRange_win (scratch1_bounds P) (by decide) h1))
    · exact .inr (line_live h1)

/-- The statics' memory is in `[0x10000080, 0x10000440)` or `[0x2FFFFF60, 0x302000A0)`. -/
theorem mj_win (P : LabelPlan) {r : Path} {p : BitVec 64} (h : MJ r p) :
    (0x2FFFFF60 ≤ p.toNat ∧ p.toNat < 0x302000A0) ∨ (0x10000080 ≤ p.toNat ∧ p.toNat < 0x10000440) := by
  rcases mj_cases P h with h | h
  · omega
  · exact .inr (live_win h)

/-! ## The image -/

theorem ro_reg (P : LabelPlan) {r : Path} {a : BitVec 64 × Nat} (ha : a ∈ tableRegions proverRodata) :
    (0x1000000 ≤ a.1.toNat ∧ a.1.toNat + a.2 ≤ 0x2000000) ∧ Mapped (mem r) a.1 a.2 := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (rodata_mem t ht)
  have h1 := roSecs_length
  have h2 := roSecs_size _ (List.getElem_mem hj)
  have hn := toNat_lit (n := roAddr j) (by unfold roAddr; omega)
  show (0x1000000 ≤ (addrOf (roSecs[j]'hj).1).toNat ∧
      (addrOf (roSecs[j]'hj).1).toNat + (roSecs[j]'hj).2.length ≤ 0x2000000) ∧
    Mapped (mem r) (addrOf (roSecs[j]'hj).1) (roSecs[j]'hj).2.length
  rw [P.ro j hj, hn]
  refine ⟨?_, mapped_of (hold_ro hj) _ (le_refl _)⟩
  unfold roAddr
  omega

theorem rel_reg (P : LabelPlan) {r : Path} {a : BitVec 64 × Nat} (ha : a ∈ relroRegions proverRelro) :
    (0x2000000 ≤ a.1.toNat ∧ a.1.toNat + a.2 ≤ 0x2200000) ∧ Mapped (mem r) a.1 a.2 := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
  have h1 := relro_length
  have h2 := relro_size _ (List.getElem_mem hj)
  have hn := toNat_lit (n := relAddr j) (by unfold relAddr; omega)
  show (0x2000000 ≤ (addrOf (proverRelro[j]'hj).1).toNat ∧
      (addrOf (proverRelro[j]'hj).1).toNat + ((proverRelro[j]'hj).2.map RelroItem.size).sum ≤ 0x2200000) ∧
    Mapped (mem r) (addrOf (proverRelro[j]'hj).1) ((proverRelro[j]'hj).2.map RelroItem.size).sum
  have hm : Mapped (mem r) (BitVec.ofNat 64 (relAddr j)) ((proverRelro[j]'hj).2.map RelroItem.size).sum :=
    mapped_of (hold_rel hj) _ (by rw [length_relBytes])
  rw [P.rel j hj, hn]
  refine ⟨?_, hm⟩
  unfold relAddr
  omega

/-- A static's region is in `[0x8000, 0xE000)`, off the GOT slots. -/
theorem dat_reg (P : LabelPlan) {r : Path} {a : BitVec 64 × Nat} (ha : a ∈ relroRegions proverData) :
    (0x8000 ≤ a.1.toNat ∧ a.1.toNat + a.2 ≤ 0xE000) ∧ (a.1.toNat + a.2 ≤ 0xA000 ∨ 0xA068 ≤ a.1.toNat) ∧
      Mapped (mem r) a.1 a.2 := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
  obtain ⟨i, hi, rfl⟩ := mem_dat ht
  obtain ⟨h1, h2, h3⟩ := dat_bounds i hi
  have hn := toNat_lit (n := datAddr i) (by omega)
  show (0x8000 ≤ (addrOf (dat i).1).toNat ∧ (addrOf (dat i).1).toNat + datSize i ≤ 0xE000) ∧
    ((addrOf (dat i).1).toNat + datSize i ≤ 0xA000 ∨ 0xA068 ≤ (addrOf (dat i).1).toNat) ∧
    Mapped (mem r) (addrOf (dat i).1) (datSize i)
  rw [P.dat i hi, hn]
  exact ⟨⟨h1, h2⟩, h3, mapped_of (hold_dat hi) _ (by rw [length_staticBytes hi])⟩

theorem tls_reg (P : LabelPlan) {r : Path} {a : BitVec 64 × Nat} (ha : a ∈ tlsIndexRegions (tlsIndexSyms.map addrOf)) :
    (0x2200000 ≤ a.1.toNat ∧ a.1.toNat + a.2 ≤ 0x2200090) ∧ Mapped (mem r) a.1 a.2 := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hb
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
  have h1 := tls_length
  have hn := toNat_lit (n := tlsAddr j) (by unfold tlsAddr; omega)
  show (0x2200000 ≤ (addrOf tlsIndexSyms[j]).toNat ∧ (addrOf tlsIndexSyms[j]).toNat + 16 ≤ 0x2200090) ∧
    Mapped (mem r) (addrOf tlsIndexSyms[j]) 16
  have hm : Mapped (mem r) (BitVec.ofNat 64 0x2200000 + BitVec.ofNat 64 (16 * j)) 16 :=
    mapped_at hold_tls (16 * j) 16 (by rw [List.length_replicate]; omega)
  rw [P.tls j hj, hn]
  refine ⟨?_, ?_⟩
  · unfold tlsAddr
    omega
  · unfold tlsAddr
    rw [BitVec.ofNat_add]
    exact hm

/-- **Every `tls_index` of the image is in place**, its offset word `0`. -/
theorem tls_at (P : LabelPlan) {r : Path} {l : Label} (hl : l ∈ tlsIndexSyms) : TlsIndexAt (mem r) (addrOf l) := by
  have hr := tls_reg P (r := r) (List.mem_map_of_mem (f := fun t : BitVec 64 ↦ (t, 16))
    (List.mem_map_of_mem (f := addrOf) hl))
  dsimp only at hr
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
  have h1 := tls_length
  have hz : ∀ j < 9, ((List.range 8).map fun i ↦
      ((List.replicate 144 (0 : UInt8)).getD (16 * j + 8 + i) 0).toNat * 256 ^ i).sum = 0 := by decide +kernel
  have hb : 16 * j + 8 + 8 ≤ (List.replicate 144 (0 : UInt8)).length := by rw [List.length_replicate]; omega
  have e : addrOf tlsIndexSyms[j] + 8#64 = BitVec.ofNat 64 0x2200000 + BitVec.ofNat 64 (16 * j + 8) := by
    rw [P.tls j hj]
    unfold tlsAddr
    rw [BitVec.ofNat_add 0x2200000 (16 * j), BitVec.ofNat_add (16 * j) 8, BitVec.add_assoc]
  refine ⟨hr.2, ?_, ?_⟩
  · have := hr.1.2
    unfold NoWrap
    omega
  · rw [e]
    exact ⟨mapped_at hold_tls _ 8 hb, (wordOf_at hold_tls _ 8 hb).trans (hz j (by omega))⟩

/-- Every region of the image: in `[0x8000, 0x2200090)`, off the GOT slots, and mapped. -/
theorem img_reg (P : LabelPlan) {r : Path} {a : BitVec 64 × Nat} (ha : a ∈ imageRegions) :
    (0x8000 ≤ a.1.toNat ∧ a.1.toNat + a.2 ≤ 0x2200090) ∧ (a.1.toNat + a.2 ≤ 0xA000 ∨ 0xA068 ≤ a.1.toNat) ∧
      Mapped (mem r) a.1 a.2 := by
  simp only [imageRegions, List.mem_append] at ha
  rcases ha with ((h | h) | h) | h
  · obtain ⟨h1, hm⟩ := tls_reg P (r := r) h
    exact ⟨by omega, by omega, hm⟩
  · obtain ⟨h1, hm⟩ := ro_reg P (r := r) h
    exact ⟨by omega, by omega, hm⟩
  · obtain ⟨h1, hm⟩ := rel_reg P (r := r) h
    exact ⟨by omega, by omega, hm⟩
  · obtain ⟨h1, h2, hm⟩ := dat_reg P (r := r) h
    exact ⟨by omega, h2, hm⟩

/-- A byte of the image. -/
theorem img_win (P : LabelPlan) {p : BitVec 64} (h : InRegions imageRegions p) :
    0x8000 ≤ p.toNat ∧ p.toNat < 0x2200090 := by
  obtain ⟨a, ha, hp⟩ := h
  exact inRange_win (img_reg P (r := .fresh) ha).1 (by decide) hp

/-- The statics' regions, as addresses and sizes. -/
theorem data_regions (P : LabelPlan) :
    relroRegions proverData = (List.range 17).map fun i ↦ (BitVec.ofNat 64 (datAddr i), datSize i) := by
  have hl : (relroRegions proverData).length = 17 := (List.length_map _).trans data_length
  apply List.ext_getElem
  · rw [hl, List.length_map, List.length_range]
  · intro i h1 h2
    have hi : i < proverData.length := by rw [data_length, ← hl]; exact h1
    have e : proverData[i] = dat i := by simp [dat, List.getD_eq_getElem?_getD, hi]
    have hr : (relroRegions proverData)[i] = (addrOf proverData[i].1, (proverData[i].2.map RelroItem.size).sum) :=
      List.getElem_map _
    have ht : (relroRegions proverData)[i] = (addrOf (dat i).1, datSize i) :=
      hr.trans (congrArg (fun t : Label × List RelroItem ↦ (addrOf t.1, (t.2.map RelroItem.size).sum)) e)
    rw [P.dat i (hl ▸ h1)] at ht
    have hm : ((List.range 17).map fun i ↦ (BitVec.ofNat 64 (datAddr i), datSize i))[i]'h2 =
        (BitVec.ofNat 64 (datAddr i), datSize i) := by
      rw [List.getElem_map, List.getElem_range]
    exact ht.trans hm.symm

/-- The five thread-locals' offsets: `SCRATCH`'s plus their places after it. -/
theorem tlsCellOffs_eq (P : LabelPlan) : tlsCellOffs =
    ([(0, 40), (0x60, 8), (0x58, 1), (0x78, 24), (0x28, 16)] : List (Nat × Nat)).map fun r ↦
      (addrOf scratchDtpoffLabel + BitVec.ofNat 64 r.1, r.2) := by
  have h0 : addrOf scratchDtpoffLabel = addrOf scratchDtpoffLabel + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  have hk : addrOf keysDtpoffLabel = addrOf scratchDtpoffLabel + BitVec.ofNat 64 0x78 := P.keys
  have hs : addrOf spawnHooksDtpoffLabel = addrOf scratchDtpoffLabel + BitVec.ofNat 64 0x28 := P.spawnHooks
  exact congr (congrArg List.cons (congrArg (·, 40) h0)) (congr (congrArg List.cons (congrArg (·, 8) P.workerId))
    (congr (congrArg List.cons (congrArg (·, 1) P.inTask)) (congr (congrArg List.cons (congrArg (·, 24) hk))
      (congr (congrArg List.cons (congrArg (·, 16) hs)) rfl))))

/-- **The thread-locals are apart in their block**, in both modes. -/
theorem tlsApart (P : LabelPlan) :
    tlsCellOffs.Pairwise fun a b ↦ ∀ p, InRange a.1 a.2 p → ¬ InRange b.1 b.2 p := by
  rw [tlsCellOffs_eq P, List.pairwise_map]
  have h : ([(0, 40), (0x60, 8), (0x58, 1), (0x78, 24), (0x28, 16)] : List (Nat × Nat)).Pairwise fun a b ↦
      (a.1 + a.2 ≤ b.1 ∨ b.1 + b.2 ≤ a.1) ∧ a.1 + a.2 ≤ 2 ^ 62 ∧ b.1 + b.2 ≤ 2 ^ 62 := by decide
  have shift : ∀ {j n : Nat} {p : BitVec 64}, InRange (addrOf scratchDtpoffLabel + BitVec.ofNat 64 j) n p →
      InRange (BitVec.ofNat 64 j) n (p - addrOf scratchDtpoffLabel) := fun h ↦ by
    unfold InRange at h ⊢
    rwa [BitVec.sub_sub]
  refine h.imp fun {a b} ⟨h0, h3, h4⟩ p ha hb ↦ ?_
  have h1 := (inRange_lit_iff (a := a.1) (n := a.2) h3).1 (shift ha)
  have h2 := (inRange_lit_iff (a := b.1) (n := b.2) h4).1 (shift hb)
  omega

theorem sectionsApart (P : LabelPlan) : ImageSectionsApart := by
  have hd : ∀ {p}, InRegions (relroRegions proverData) p → 0x8000 ≤ p.toNat ∧ p.toNat < 0xE000 := fun ⟨_, ha, hp⟩ ↦
    inRange_win (dat_reg P (r := .fresh) ha).1 (by decide) hp
  have hr : ∀ {p}, InRegions (relroRegions proverRelro) p → 0x2000000 ≤ p.toNat ∧ p.toNat < 0x2200000 :=
    fun ⟨_, ha, hp⟩ ↦ inRange_win (rel_reg P (r := .fresh) ha).1 (by decide) hp
  refine ⟨fun p hp hq ↦ ?_, fun p hp hq ↦ ?_, ?_, tlsApart P⟩
  · obtain ⟨a, ha, hpa⟩ := hp
    have h1 := inRange_win (ro_reg P (r := .fresh) ha).1 (by decide) hpa
    obtain ⟨b, hb, hpb⟩ := hq
    rcases List.mem_append.1 hb with hb | hb
    · have h2 := hr ⟨b, hb, hpb⟩
      omega
    · have h2 := hd ⟨b, hb, hpb⟩
      omega
  · have h1 := hr hp
    have h2 := hd hq
    omega
  · rw [data_regions P]
    unfold TranscriptTier.Disjoint NoWrap Apart
    decide +kernel

theorem imageSafe (P : LabelPlan) {r : Path} : ImageSafe (σJ r) (mem r) := by
  refine ⟨fun a ha ↦ ?_, sectionsApart P⟩
  obtain ⟨h1, h2, hm⟩ := img_reg P (r := r) ha
  refine ⟨hm, le_trans h1.2 (by decide), gotApart_win P (le_trans h1.2 (by decide)) h2, fun i hi ↦ ?_⟩
  have e := toNat_byte (a := a.1) (i := i) (hi := 0x2200090) (by omega) (by decide)
  refine ⟨fun h ↦ ?_, fun b hb hin ↦ ?_⟩
  · have := own_win h
    rw [e] at this
    omega
  · have := live_win (r := r) ⟨b, hb, hin⟩
    rw [e] at this
    omega

/-! ## The statics -/

/-- The address of a static, by its label. -/
theorem static_win (P : LabelPlan) {i : Nat} (hi : i < 17) {l : Label} (hl : (dat i).1 = l) :
    (addrOf l).toNat = datAddr i := by
  have h := dat_bounds i hi
  rw [← hl, P.dat i hi]
  exact toNat_lit (by omega)

theorem hold_tables (P : LabelPlan) {r : Path} : HoldsAt (mem r) (addrOf Build.X64.gPowTablesLabel)
    (List.replicate 48 0 ++ [3, 0, 0, 0, 0, 0, 0, 0]) :=
  hold_static P (by decide) dat7_eq (.inr tables_ne)

theorem tables_word (P : LabelPlan) {r : Path} :
    ProverAsm.Runtime.WordAt (mem r) (addrOf Build.X64.gPowTablesLabel + 48#64) 4 3 :=
  ⟨mapped_at (hold_tables P) 48 4 (by decide), (wordOf_at (hold_tables P) 48 4 (by decide)).trans (by decide +kernel)⟩

/-- `TABLES` is not built, so it has no buffers. -/
theorem gPowBlocks_nil (P : LabelPlan) {r : Path} : Build.X64.gPowBlocks (mem r) = [] := by
  have h : ¬ Build.X64.TablesBuilt (mem r) := fun h ↦
    absurd ((tables_word P (r := r)).2.symm.trans h) (by decide)
  exact ite_eq_right h

theorem gPowTables (P : LabelPlan) {r : Path} : Build.X64.GPowTablesAt (σJ r) (mem r) := by
  have ha : (addrOf Build.X64.gPowTablesLabel).toNat = 0xBC00 :=
    static_win P (i := 7) (by decide) (congrArg Prod.fst dat7_eq)
  refine ⟨fun i hi h ↦ ?_, mapped_of (hold_tables P) 56 (by decide), ?_, ?_, .inl (tables_word P)⟩
  · have e := toNat_byte (a := addrOf Build.X64.gPowTablesLabel) (i := i) (hi := 0xE000) (by omega) (by decide)
    have := own_win h
    rw [e] at this
    omega
  · show (addrOf Build.X64.gPowTablesLabel).toNat + 56 ≤ 2 ^ 64
    omega
  · show (addrOf Build.X64.gPowTablesLabel).toNat % 8 = 0
    omega

theorem noPanic (P : LabelPlan) {r : Path} : NoPanic (mem r) := by
  have h : HoldsAt (mem r) (addrOf globalPanicCountLabel) (List.replicate 8 0) :=
    hold_static P (by decide) dat2_eq (.inr panic_ne)
  exact ⟨mapped_of h 8 (by decide), (wordOf_base h 8 (by decide)).trans (by decide +kernel)⟩

/-- `ENV_LOCK` is free, on both paths. -/
theorem envLockWord (P : LabelPlan) {r : Path} : ProverAsm.Runtime.WordAt (mem r) (addrOf envLockLabel) 4 0 := by
  have h := hold_static P (r := r) (i := 3) (by decide) dat3_eq (.inr envLock_ne)
  exact ⟨mapped_of h 4 (by decide), (wordOf_base h 4 (by decide)).trans (by decide +kernel)⟩

/-- `hashmap_random_keys`' statics are as the image holds them, on both paths. -/
theorem randomStatics (P : LabelPlan) {r : Path} : RandomStatics (mem r) := by
  have h1 := hold_static P (r := r) (i := 11) (by decide) dat11_eq (.inr hrk_ne.1)
  have h2 := hold_static P (r := r) (i := 12) (by decide) dat12_eq (.inr hrk_ne.2.1)
  have h3 := hold_static P (r := r) (i := 13) (by decide) dat13_eq (.inr hrk_ne.2.2)
  exact ⟨⟨1, le_refl _, mapped_of h1 1 (by decide), (wordOf_base h1 1 (by decide)).trans (by decide +kernel)⟩,
    ⟨1, le_refl _, mapped_of h2 1 (by decide), (wordOf_base h2 1 (by decide)).trans (by decide +kernel)⟩,
    .inl ⟨mapped_of h3 4 (by decide), (wordOf_base h3 4 (by decide)).trans (by decide +kernel)⟩⟩

/-- The empty scratch. -/
theorem scratchAt (P : LabelPlan) {r : Path} : ScratchAt (mem r) (scratchCell tb0 hostScratchOff) lineJ := by
  rw [scratchCell_eq]
  have h0 := tlsWord P (r := r) 0 8 0 (by decide) (by decide +kernel)
  have hn := tls_noWrap P (j := 0) (n := scratchCellBytes) (by decide)
  rw [BitVec.add_zero] at h0 hn
  exact ⟨h0, tlsWord P 8 8 0 (by decide) (by decide +kernel), tlsWord P 16 8 0x40 (by decide) (by decide +kernel),
    ⟨0, tlsWord P 24 8 0 (by decide) (by decide +kernel), le_refl _⟩,
    ⟨1, tlsWord P 32 1 1 (by decide) (by decide +kernel), .inr rfl⟩, by decide, by unfold NoWrap; decide,
    fun i hi ↦ absurd hi (Nat.not_lt_zero _), mapped_of (hold_tlsJ P) _ (by decide +kernel), hn⟩

/-- Worker `1`'s scratch: two lines at `lnJ`, one in use. -/
theorem scratchAt1 (P : LabelPlan) {r : Path} : ScratchAt (mem r) (scratchCell tb1 hostScratchOff) (lnJ, 2) := by
  rw [scratchCell1_eq]
  have h0 := tls1Word P (r := r) 0 8 0 (by decide) (by decide +kernel)
  have hb := tls1_bounds P (j := 0) (n := scratchCellBytes) (by decide)
  rw [BitVec.add_zero] at h0 hb
  exact ⟨h0, tls1Word P 8 8 2 (by decide) (by decide +kernel), tls1Word P 16 8 _ (by decide) (by decide +kernel),
    ⟨1, tls1Word P 24 8 1 (by decide) (by decide +kernel), by decide⟩,
    ⟨0, tls1Word P 32 1 0 (by decide) (by decide +kernel), .inl rfl⟩, by decide, by unfold NoWrap; decide,
    mapped_of hold_ln _ (by rw [List.length_replicate]; decide), mapped_of (hold_tls1J P) _ (by decide +kernel),
    le_trans hb.2 (by decide)⟩

/-- **The scratches of the dispatcher and of a worker `1`**: `TlsScratch` for any worker `1` whose cell holds its line,
whose line is empty or live, and whose scratch is off the dispatcher's cell, its cell being none of the runtime's and
off its line. -/
theorem tlsScratch_of (P : LabelPlan) {r : Path} {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat} {T : Nat}
    (h0 : tbs 0 = tb0) (hl0 : lines 0 = lineJ) (hT : T ≤ 2)
    (h1 : 1 < T → ScratchAt (mem r) (scratchCell (tbs 1) hostScratchOff) (lines 1) ∧
      (0 < (lines 1).2 → lineBlock (lines 1) ∈ (σJ r).live) ∧
      (∀ p, InScratch (scratchCell (tbs 1) hostScratchOff) (lines 1) p →
        ¬ InRange (scratchCell tb0 hostScratchOff) scratchCellBytes p) ∧
      ∀ p, InRange (scratchCell (tbs 1) hostScratchOff) scratchCellBytes p →
        ¬ (σJ r).own p ∧ ¬ InRange (lineBlock (lines 1)).1 (lineBlock (lines 1)).2 p) :
    TlsScratch (σJ r) T tbs hostScratchOff lines (mem r) := by
  have hin : ∀ p, InScratch (scratchCell tb0 hostScratchOff) lineJ p →
      InRange (scratchCell tb0 hostScratchOff) scratchCellBytes p := fun p hp ↦
    hp.elim id fun h ↦ absurd h (Nat.not_lt_zero _)
  intro i hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rw [h0, hl0]
    refine ⟨scratchAt P, fun h ↦ (Nat.lt_irrefl 0 h).elim, fun j hj hij p hp hq ↦ ?_, fun p hp ↦
      ⟨fun h ↦ ?_, fun h ↦ absurd h (Nat.not_lt_zero _)⟩⟩
    · obtain rfl : j = 1 := by omega
      exact (h1 hj).2.2.1 p hq (hin p hp)
    · have h2 : 0x2FFFFF60 ≤ p.toNat ∧ p.toNat < 0x300000A0 := inRange_win (scratch_bounds P) (by decide) hp
      have := own_win h
      omega
  · obtain ⟨hs, hl, ha, ho⟩ := h1 hi
    refine ⟨hs, hl, fun j hj hij p hp hq ↦ ?_, ho⟩
    obtain rfl : j = 0 := by omega
    rw [h0, hl0] at hq
    exact ha p hp (hin p hq)

theorem tlsScratch (P : LabelPlan) {r : Path} {T : Nat} (hT : T ≤ 2) (hr : 1 < T → r = .two) :
    TlsScratch (σJ r) T tbsJ hostScratchOff linesJ (mem r) := by
  refine tlsScratch_of P rfl rfl hT fun h ↦ ?_
  obtain rfl := hr h
  have hcell : ∀ p, InRange (scratchCell tb1 hostScratchOff) scratchCellBytes p →
      0x301FFF60 ≤ p.toNat ∧ p.toNat < 0x302000A0 := fun p hp ↦ inRange_win (scratch1_bounds P) (by decide) hp
  refine ⟨scratchAt1 P, fun _ ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_singleton_self _))), fun p hp hq ↦ ?_, fun p hp ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have h2 : 0x2FFFFF60 ≤ p.toNat ∧ p.toNat < 0x300000A0 := inRange_win (scratch_bounds P) (by decide) hq
    rcases hp with hp | hp
    · have := hcell p hp
      omega
    · have := live_win (line_live hp)
      omega
  · have h1 := hcell p hp
    have h2 := own_win h
    omega
  · have h1 := hcell p hp
    have h2 := live_win (line_live h)
    omega

/-- `IN_TASK` clear. -/
theorem inTaskWord (P : LabelPlan) {r : Path} :
    ProverAsm.Runtime.WordAt (mem r) (tb0 + addrOf inTaskDtpoffLabel) 1 0 := by
  rw [inTask_eq P]
  exact tlsWord P 0x58 1 0 (by decide) (by decide +kernel)

theorem keysMapped (P : LabelPlan) {r : Path} : Mapped (mem r) (keysCell tb0) keysBytes := by
  rw [keys_eq P]
  exact mapped_at (hold_tlsJ P) 0x78 24 (by decide +kernel)

theorem keysNoWrap (P : LabelPlan) : NoWrap (keysCell tb0) keysBytes := by
  rw [keys_eq P]
  exact tls_noWrap P (by decide)

theorem spawnMapped (P : LabelPlan) {r : Path} : Mapped (mem r) (spawnHooksCell tb0) 16 := by
  rw [spawnHooks_eq P]
  exact mapped_at (hold_tlsJ P) 0x28 16 (by decide +kernel)

theorem spawnNoWrap (P : LabelPlan) : NoWrap (spawnHooksCell tb0) 16 := by
  rw [spawnHooks_eq P]
  exact tls_noWrap P (by decide)

theorem noBlocks (P : LabelPlan) {r : Path} {p : BitVec 64}
    (h : InRegions (Build.X64.gPowBlocks (mem r)) p) : False := by
  rw [gPowBlocks_nil P] at h
  obtain ⟨a, ha, -⟩ := h
  exact List.not_mem_nil ha

/-! ### Fresh -/

theorem hold_poolF (P : LabelPlan) :
    HoldsAt (mem .fresh) (addrOf poolLabel) [0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0] :=
  hold_static P (by decide) dat5_eq (.inl rfl)

/-- The fresh path: `POOL`'s `Once` word is `3`, not initialized. -/
theorem poolUninit (P : LabelPlan) : PoolUninit (mem .fresh) :=
  ⟨3, ⟨mapped_at (hold_poolF P) 8 4 (by decide), (wordOf_at (hold_poolF P) 8 4 (by decide)).trans (by decide +kernel)⟩,
    by decide⟩

/-- **`std`'s private statics are as before the first spawn**: `ENV_LOCK` and `DLSYM` as the image holds them, no spawn
hook, `SPAWN_HOOKS`' state byte the `1` of `.tdata`. -/
theorem stdIdle (P : LabelPlan) : StdIdle tb0 (mem .fresh) := by
  have hE := hold_static P (r := .fresh) (i := 3) (by decide) dat3_eq (.inl rfl)
  have hD := hold_static P (r := .fresh) (i := 14) (by decide) dat14_eq (.inl rfl)
  unfold StdIdle
  rw [spawnHooks_eq P]
  refine ⟨⟨mapped_of hE 4 (by decide), (wordOf_base hE 4 (by decide)).trans (by decide +kernel)⟩,
    ⟨mapped_of hD 8 (by decide), (wordOf_base hD 8 (by decide)).trans (by decide +kernel)⟩,
    tlsWord P 0x28 8 0 (by decide) (by decide +kernel), 1, le_refl _, ?_⟩
  rw [BitVec.add_assoc, show BitVec.ofNat 64 0x28 + 8#64 = BitVec.ofNat 64 0x30 by decide]
  exact tlsWord P 0x30 1 1 (by decide) (by decide +kernel)

theorem staticsOk_fresh (P : LabelPlan) :
    StaticsOk (σJ .fresh) tb0 (hostWorkerCell tb0) hostScratchOff (LJ .fresh) (MJ .fresh) (mem .fresh) := by
  unfold StaticsOk
  exact ⟨.inl (fresh_of P (.inl rfl)),
    .inl ⟨poolUninit P, fresh_of P (.inl rfl), workerWord P, workerNoWrap P, (stdIdle P).usable,
      spawnMapped P, spawnNoWrap P, lineJ, tlsScratch_of P rfl rfl (by decide) fun h ↦ absurd h (Nat.lt_irrefl _),
      fun _ h ↦ absurd h (Nat.not_lt_zero _), rfl⟩,
    gPowTables P, ⟨fun _ h ↦ (noBlocks P h).elim, fun _ _ _ _ h ↦ noBlocks P h⟩, .inl (fresh_of P (.inl rfl)),
    noPanic P, envLockWord P,
    randomStatics P, inTaskWord P, keysMapped P, keysNoWrap P, fun _ h ↦ Or.inl h⟩

/-! ### Ready -/

section
variable {r : Path}

/-- `POOL` holds `poolJ`. -/
theorem pool_word (P : LabelPlan) (hr : r ≠ .fresh) :
    ProverAsm.Runtime.WordAt (mem r) (addrOf poolLabel) 8 poolJ.toNat :=
  ⟨mapped_of (hold_poolR P hr) 8 (by decide +kernel), (wordOf_base (hold_poolR P hr) 8 (by decide +kernel)).trans
    (by decide +kernel)⟩

/-- `POOL`'s `Once` word is `0`, initialized. -/
theorem pool_once (P : LabelPlan) (hr : r ≠ .fresh) :
    ProverAsm.Runtime.WordAt (mem r) (addrOf poolLabel + 8#64) 4 0 :=
  ⟨mapped_at (hold_poolR P hr) 8 4 (by decide +kernel), (wordOf_at (hold_poolR P hr) 8 4 (by decide +kernel)).trans
    (by decide +kernel)⟩

/-- `TOPOLOGY`'s counts: `workers r` performance workers, no efficiency worker. -/
theorem topo_perf (P : LabelPlan) (hr : r ≠ .fresh) :
    ProverAsm.Runtime.WordAt (mem r) (addrOf topologyLabel) 8 (workers r) := by
  have hl : 8 ≤ (topoReady r).length := by cases r <;> decide +kernel
  exact ⟨mapped_of (hold_topoR P hr) 8 hl, (wordOf_base (hold_topoR P hr) 8 hl).trans (by cases r <;> decide +kernel)⟩

theorem topo_eff (P : LabelPlan) (hr : r ≠ .fresh) :
    ProverAsm.Runtime.WordAt (mem r) (addrOf topologyLabel + 8#64) 8 0 := by
  have hl : 8 + 8 ≤ (topoReady r).length := by cases r <;> decide +kernel
  exact ⟨mapped_at (hold_topoR P hr) 8 8 hl,
    (wordOf_at (hold_topoR P hr) 8 8 hl).trans (by cases r <;> decide +kernel)⟩

theorem topologyAt (P : LabelPlan) (hr : r ≠ .fresh) : TopologyAt (workers r) (mem r) := by
  have hl : 16 + 4 ≤ (topoReady r).length := by cases r <;> decide +kernel
  exact ⟨workers r, 0, topo_perf P hr, topo_eff P hr, ⟨mapped_at (hold_topoR P hr) 16 4 hl,
    (wordOf_at (hold_topoR P hr) 16 4 hl).trans (by cases r <;> decide +kernel)⟩, rfl, by
      cases r with
      | fresh => exact absurd rfl hr
      | one => decide
      | two => decide⟩

/-- A word of the `Pool`. -/
theorem poolWord (j n v : Nat) (hj : j + n ≤ 640)
    (hv : ((List.range n).map fun i ↦ ((poolBlock r).getD (j + i) 0).toNat * 256 ^ i).sum = v) :
    ProverAsm.Runtime.WordAt (mem r) (poolJ + BitVec.ofNat 64 j) n v := by
  have hl : j + n ≤ (poolBlock r).length := le_trans hj (by cases r <;> decide +kernel)
  exact ⟨mapped_at hold_pool j n hl, (wordOf_at hold_pool j n hl).trans hv⟩

end

/-- **The pool of two workers between two dispatches.** -/
theorem poolAt (P : LabelPlan) : PoolAt poolJ wpJ 2 (mem .two) := by
  have hp : Mapped (mem .two) poolJ poolBytes := mapped_of hold_pool _ (by decide +kernel)
  have hw : Mapped (mem .two) wpJ (workerBytes * 2) := mapped_of hold_wp _ (by decide +kernel)
  have ht : Mapped (mem .two) thJ threadBytes := mapped_of hold_th _ (by decide +kernel)
  unfold PoolAt
  refine ⟨pool_word P (by decide), pool_once P (by decide), hp, by unfold NoWrap; decide,
    poolWord 536 5 0 (by decide) (by decide +kernel), poolWord 544 5 0 (by decide) (by decide +kernel),
    poolWord 552 8 0 (by decide) (by decide +kernel), poolWord 576 8 _ (by decide) (by decide +kernel),
    poolWord 584 8 2 (by decide) (by decide +kernel), hw, by unfold NoWrap; decide, fun q hq ↦ ?_, noPanic P⟩
  rcases poolMem_cases hq with h | h | h
  · exact mapped_inRange hp h
  · exact mapped_inRange hw h
  · exact mapped_inRange ht h

theorem poolPre (P : LabelPlan) :
    PoolPre poolJ wpJ 2 (tb0 + addrOf inTaskDtpoffLabel) (hostWorkerCell tb0) (σJ .two) (mem .two) := by
  have hlv : ∀ q, PoolMem poolJ wpJ 2 (mem .two) q → LvJ .two q := fun q h ↦ poolMem_live (r := .two) h
  have hq : ∀ q, PoolMem poolJ wpJ 2 (mem .two) q → 0x10000080 ≤ q.toNat ∧ q.toNat < 0x10000440 := fun q h ↦
    live_win (hlv q h)
  have ht : (addrOf topologyLabel).toNat = 0x8000 := static_win P (i := 1) (by decide) dat1_eq
  have hp : (addrOf poolLabel).toNat = 0x8800 := static_win P (i := 5) (by decide) (congrArg Prod.fst dat5_eq)
  have hc : (addrOf globalPanicCountLabel).toNat = 0x9800 :=
    static_win P (i := 2) (by decide) (congrArg Prod.fst dat2_eq)
  refine ⟨poolAt P, by unfold Apart; decide, fun q h ↦ ?_, fun h ↦ ?_, fun i hi h ↦ ?_,
    fun q h ↦ live_not_own (hlv q h), fun l hl i hi h ↦ ?_, fun i hi h0 ↦ ?_⟩
  · have h1 := hq q h
    refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
    · unfold DispatchStatics at hs
      rcases hs with hs | hs | hs
      · have h2 := inRange_win (lo := 0x8000) (hi := 0x8018) (by rw [ht]; decide) (by decide) hs
        omega
      · have h2 := inRange_win (lo := 0x8800) (hi := 0x8810) (by rw [hp]; decide) (by decide) hs
        omega
      · rw [workerCell_eq P] at hs
        have h2 := inRange_win (tls_bounds P (by decide)) (by decide) hs
        omega
    · have h2 := inRange_win (lo := 0x9800) (hi := 0x9808) (by rw [hc]; decide) (by decide) hs
      omega
  · have h1 := hq _ h
    have b := tls_bounds P (j := 0x58) (n := 1) (by decide)
    rw [← inTask_eq P] at b
    omega
  · have h1 := hq _ h
    have b := tls_bounds P (j := 0x60) (n := 8) (by decide)
    rw [← workerCell_eq P] at b
    have e := toNat_byte (a := hostWorkerCell tb0) (i := i) (hi := 0x300000A0) (by omega) (by decide)
    rw [e] at h1
    omega
  · have h1 := hq _ h
    have h2 := runtimeSyms_idxOf_lt l hl
    have e0 := toNat_gotAddr P.got (by decide) hl
    have e := toNat_byte (a := gotAddr l) (i := i) (hi := 0xB000) (by omega) (by decide)
    rw [e, e0] at h1
    omega
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact absurd h0 once_ne
    · unfold parkerOf
      rw [handle1]
      unfold NoWrap InRange
      decide

/-- The pool's blocks are live: the `Pool`, the workers' array and worker `1`'s thread's. -/
theorem poolLive : PoolLive (σJ .two) poolJ wpJ 2 (mem .two) := by
  refine ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self, fun i hi h0 ↦ ?_⟩
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact absurd h0 once_ne
  · have e : threadOf (mem .two) wpJ 1 = thJ := by
      unfold threadOf
      rw [handle1]
      decide
    rw [e]
    exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), by decide⟩

/-- **The pool between two dispatches** on a ready path, for the scratches `sc` of the dispatcher at `tb0`. -/
theorem poolReadyCore_of (P : LabelPlan) {r : Path} (hr : r ≠ .fresh)
    {sc : ProverAsm.Statement.Commit.X64.Scratches} (h0 : sc.tbs 0 = tb0)
    (hs : TlsScratch (σJ r) (workers r) sc.tbs sc.off sc.lines (mem r)) :
    ProverAsm.Statement.Commit.X64.PoolReadyCore (σJ r) (workers r) poolJ wpJ (hostWorkerCell tb0) sc (mem r) := by
  have h2 : 2 ≤ workers r → r = .two := fun h ↦ by
    cases r with
    | fresh => exact absurd rfl hr
    | one => exact absurd h (by decide)
    | two => rfl
  have h1 : 0 < workers r := by
    cases r with
    | fresh => exact absurd rfl hr
    | one => decide
    | two => decide
  refine ⟨topologyAt P hr, fun h ↦ ?_, ⟨0, workerWord P, h1⟩, hs, by rw [h0]; rfl, workerNoWrap P, fun h ↦ ?_,
    ProverAsm.Witness.TranscriptTier.mapped_pool (pool_word P hr) (pool_once P hr), noPanic P⟩
  · obtain rfl := h2 h
    rw [h0]
    exact poolPre P
  · obtain rfl := h2 h
    exact poolLive

omit [Kraken.Labels] in
theorem workers_two {r : Path} : workers r ≤ 2 ∧ (1 < workers r → r = .two) := by
  cases r with
  | fresh => exact ⟨by decide, fun h ↦ absurd h (by decide)⟩
  | one => exact ⟨by decide, fun h ↦ absurd h (by decide)⟩
  | two => exact ⟨by decide, fun _ ↦ rfl⟩

theorem poolReadyCore (P : LabelPlan) {r : Path} (hr : r ≠ .fresh) :
    ProverAsm.Statement.Commit.X64.PoolReadyCore (σJ r) (workers r) poolJ wpJ (hostWorkerCell tb0) scJ (mem r) :=
  poolReadyCore_of P hr rfl (tlsScratch P workers_two.1 workers_two.2)

/-- The pool ready for a call that dispatches: the workers' `SCRATCH` cells are apart from the GOT slots too. -/
theorem poolReady (P : LabelPlan) {r : Path} (hr : r ≠ .fresh) :
    ProverAsm.Statement.Commit.X64.PoolReady (σJ r) (workers r) poolJ wpJ (hostWorkerCell tb0) scJ (mem r) :=
  ⟨poolReadyCore P hr, fun i _ ↦ by
    cases i with
    | zero =>
      have b := scratch_bounds P
      exact gotApart_win (a := scratchCell tb0 hostScratchOff) P (by omega) (.inr (by omega))
    | succ i =>
      have b := scratch1_bounds P
      exact gotApart_win (a := scratchCell tb1 hostScratchOff) P (by omega) (.inr (by omega))⟩

theorem rodataSafe (P : LabelPlan) {r : Path} :
    RodataSafe (σJ r) poolJ wpJ (workers r) (mem r) imageRegions := fun a ha ↦ by
  obtain ⟨h1, -, hm⟩ := img_reg P (r := r) ha
  refine ⟨hm, fun i hi ↦ ?_⟩
  have e := toNat_byte (a := a.1) (i := i) (hi := 0x2200090) (by omega) (by decide)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := own_win h
    rw [e] at this
    omega
  · have := live_win (poolMem_live h)
    rw [e] at this
    omega

/-- **`StaticsOk` on a ready path**, for the scratches `sc` of the dispatcher at `tb0` and a memory `M`
that holds `MJ`'s thread-local cells and pool's memory and `sc`'s scratches. -/
theorem staticsOk_of (P : LabelPlan) {r : Path} (hr : r ≠ .fresh)
    {sc : ProverAsm.Statement.Commit.X64.Scratches} (h0 : sc.tbs 0 = tb0) (ho : sc.off = hostScratchOff)
    (hs : TlsScratch (σJ r) (workers r) sc.tbs sc.off sc.lines (mem r)) {M : BitVec 64 → Prop}
    (hT : ∀ p, TlsCells tb0 (hostWorkerCell tb0) hostScratchOff p → M p)
    (hM : ∀ p, PoolMem poolJ wpJ (workers r) (mem r) p ∨
      ProverAsm.Statement.Commit.X64.InRegions (sc.regions (workers r)) p → M p)
    (hP : ScratchesOff hostScratchOff (scratchedOf sc (workers r)) (PoolMem poolJ wpJ (workers r) (mem r)))
    (hW : WorkersOffTls tb0 (hostWorkerCell tb0) hostScratchOff (scratchedOf sc (workers r))) :
    StaticsOk (σJ r) tb0 (hostWorkerCell tb0) hostScratchOff (scratchedOf sc (workers r)) M (mem r) := by
  unfold StaticsOk
  exact ⟨.inr ⟨workers r, topologyAt P hr⟩,
    .inr ⟨workers r, poolJ, wpJ, sc, h0, ho, poolReadyCore_of P hr h0 hs, rodataSafe P, hM, rfl, hP, hW⟩,
    gPowTables P, ⟨fun _ h ↦ (noBlocks P h).elim, fun _ _ _ _ h ↦ noBlocks P h⟩, .inl (fresh_of P (.inr dlog_ne)),
    noPanic P, envLockWord P,
    randomStatics P, inTaskWord P, keysMapped P, keysNoWrap P, hT⟩

/-- **The scratches are off the pool's memory, and worker `1`'s cell is off the dispatcher's thread-local cells.** -/
theorem scratches_off (P : LabelPlan) {r : Path} (hr : r ≠ .fresh) :
    ScratchesOff hostScratchOff (scratchedOf scJ (workers r)) (PoolMem poolJ wpJ (workers r) (mem r)) ∧
      WorkersOffTls tb0 (hostWorkerCell tb0) hostScratchOff (scratchedOf scJ (workers r)) := by
  have two : ScratchesOff hostScratchOff (LJ .two) (PoolMem poolJ wpJ 2 (mem .two)) ∧
      WorkersOffTls tb0 (hostWorkerCell tb0) hostScratchOff (LJ .two) := by
    refine ⟨fun s hs p hp hq ↦ ?_, fun s hs h0 p hp hq ↦ ?_⟩
    · have h1 : 0x10000080 ≤ p.toNat ∧ p.toNat < 0x10000390 := by
        rcases poolMem_cases hq with h | h | h
        · have := (inRange_lit_iff (a := 0x10000080) (n := 640) (by decide)).1 h
          omega
        · have := (inRange_lit_iff (a := 0x10000320) (n := 48) (by decide)).1 h
          omega
        · have := (inRange_lit_iff (a := 0x10000360) (n := 48) (by decide)).1 h
          omega
      rcases List.mem_cons.1 hs with rfl | hs
      · rcases hp with hp | hp
        · have := inRange_win (scratch_bounds P) (by decide) hp
          omega
        · exact Nat.not_lt_zero _ hp
      · obtain rfl := List.mem_singleton.1 hs
        rcases hp with hp | hp
        · have := inRange_win (scratch1_bounds P) (by decide) hp
          omega
        · have := (inRange_lit_iff (a := 0x100003C0) (n := 128) (by decide)).1 hp
          omega
    · rcases List.mem_cons.1 hs with rfl | hs
      · exact h0 rfl
      · obtain rfl := List.mem_singleton.1 hs
        have h1 := inRange_win (scratch1_bounds P) (by decide) hp
        have h2 := tlsCells_win P hq
        omega
  cases r with
  | fresh => exact absurd rfl hr
  | one =>
    refine ⟨fun _ _ _ _ h ↦ absurd h.1 (by decide), fun s hs h0 ↦ ?_⟩
    have hs' : s ∈ LJ .one := hs
    obtain rfl := List.mem_singleton.1 hs'
    exact absurd rfl h0
  | two => exact two

theorem staticsOk (P : LabelPlan) (r : Path) :
    StaticsOk (σJ r) tb0 (hostWorkerCell tb0) hostScratchOff (LJ r) (MJ r) (mem r) := by
  have key : ∀ r : Path, r ≠ .fresh → StaticsOk (σJ r) tb0 (hostWorkerCell tb0) hostScratchOff
      (scratchedOf scJ (workers r)) (MJ r) (mem r) := fun r hr ↦ by
    have hs : TlsScratch (σJ r) (workers r) scJ.tbs scJ.off scJ.lines (mem r) :=
      tlsScratch P workers_two.1 workers_two.2
    exact staticsOk_of (sc := scJ) (M := MJ r) P hr rfl rfl hs (fun _ h ↦ Or.inl h) (fun _ h ↦ Or.inr h)
      (scratches_off P hr).1 (scratches_off P hr).2
  cases r with
  | fresh => exact staticsOk_fresh P
  | one => exact key .one (by decide)
  | two => exact key .two (by decide)

/-- **What every admissible statics' memory holds**, at the state of any path: every `M` that `StaticsOk` admits there
holds the dispatcher's thread-local cells and the pool's memory. `POOL`, `TOPOLOGY` and the `Pool` name `poolJ`, `wpJ`
and the number of workers. -/
theorem staticsOk_needs (P : LabelPlan) {r : Path} {L : ScratchList} {M : BitVec 64 → Prop}
    (h : StaticsOk (σJ r) tb0 (hostWorkerCell tb0) hostScratchOff L M (mem r)) :
    ∀ p, TlsCells tb0 (hostWorkerCell tb0) hostScratchOff p ∨ PoolMem poolJ wpJ (workers r) (mem r) p → M p := by
  rintro p (hp | hp)
  · exact h.2.2.2.2.2.2.2.2.2.2.2 p hp
  obtain rfl : r = .two := workers_two.2 hp.1
  rcases h.2.1 with ⟨⟨s, hs, hs0⟩, -⟩ |
    ⟨T, pool, wp, sc, -, -, ⟨⟨perf, eff, h1, h2, -, hT, -⟩, hpp, -⟩, -, hM, -, -, -⟩
  · exact absurd (hs.2.symm.trans (pool_once P (by decide)).2) hs0
  · have e1 : perf = 2 := h1.2.symm.trans (topo_perf P (by decide)).2
    have e2 : eff = 0 := h2.2.symm.trans (topo_eff P (by decide)).2
    obtain rfl : T = 2 := by omega
    obtain ⟨hp1, -, -, -, -, -, -, hw1, -⟩ := (hpp (le_refl _)).pool
    obtain rfl : pool = poolJ := BitVec.eq_of_toNat_eq (hp1.2.symm.trans (pool_word P (by decide)).2)
    have hwp : ProverAsm.Runtime.WordAt (mem .two) (poolJ + BitVec.ofNat 64 576) 8 wpJ.toNat :=
      poolWord 576 8 _ (by decide) (by decide +kernel)
    obtain rfl : wp = wpJ := BitVec.eq_of_toNat_eq (hw1.2.symm.trans hwp.2)
    exact hM p (.inl hp)

/-- Without a started worker `MJ` is the dispatcher's thread-local cells. -/
theorem mj_iff {r : Path} (hr : r ≠ .two) {p : BitVec 64} :
    MJ r p ↔ TlsCells tb0 (hostWorkerCell tb0) hostScratchOff p := by
  refine ⟨fun h ↦ ?_, Or.inl⟩
  have h1 : ¬ 1 < workers r := fun h ↦ hr (workers_two.2 h)
  rcases h with h | h | ⟨a, ha, hp⟩
  · exact h
  · exact absurd h.1 h1
  · obtain ⟨i, hi, ha⟩ := List.mem_flatMap.1 ha
    have hi := List.mem_range.1 hi
    obtain rfl : i = 0 := by omega
    rcases List.mem_cons.1 ha with rfl | ha
    · exact .inl hp
    · obtain rfl := List.mem_singleton.1 ha
      exact absurd hp (Nat.not_lt_zero _)

/-! ## The premise -/

-- `mem` is a concrete memory: where `(mJ r).dmem` meets `mem r`, only `mJ` may unfold.
seal mem

/-- **`EntryImg` from `StaticsOk`** on the path `r`, for a call with `n ≤ 2 ^ 30` bytes of stack and a buffer of one
unit, of one byte (`prove`) or eight (`execute`), whatever scratches `L` the statics name, their memory `MJ r` and
the live heap's bytes the live blocks'. -/
theorem entryImg_of (P : LabelPlan) {r : Path} {L : ScratchList}
    (hS : StaticsOk (σJ r) tb0 (hostWorkerCell tb0) hostScratchOff L (MJ r) (mem r)) {n unit : Nat} (hn : n ≤ 2 ^ 30)
    (hu : unit = 1 ∨ unit = 8) :
    ProverAsm.Statement.X64.EntryImg tb0 (hostWorkerCell tb0) hostScratchOff L (MJ r) (LvJ r) n unit RJ bufJ 1
      (σJ r) (mJ r) := by
  unfold ProverAsm.Statement.X64.EntryImg ImageApart StaticsMemSafe
  refine ⟨⟨imageSafe P, fun p hp hc ↦ ?_, fun p hp ↦ ?_⟩, hS,
    fun p hc hM ↦ ?_, fun p hM ↦ ⟨fun h ↦ ?_, ?_, fun hi ↦ ?_⟩,
    fun b hb p hp ↦ ⟨b, hb, hp⟩, fun p hs hL ↦ ?_, fun p hT hL ↦ ?_⟩
  · have h1 := img_win P hp
    have h2 := callObj_win hn hu hc
    omega
  · have h1 := callObj_win (r := r) hn hu (.inr hp)
    exact gotApart_win P (by omega) (.inr (by omega))
  · have h1 := mj_win P hM
    have h2 := callObj_win hn hu hc
    omega
  · rcases mj_cases P hM with h1 | h1
    · have h2 := own_win h
      omega
    · exact live_not_own h1 h
  · have h1 := mj_win P hM
    exact gotApart_win P (by omega) (.inr (by omega))
  · have h1 := mj_win P hM
    have h2 := img_win P hi
    omega
  · have h1 := stk_win hn hs
    have h2 := live_win hL
    omega
  · have h1 := tlsCells_win P hT
    have h2 := live_win hL
    omega

/-- **The entries' image premise holds** on every path. -/
theorem entryImg (P : LabelPlan) (r : Path) {n unit : Nat} (hn : n ≤ 2 ^ 30) (hu : unit = 1 ∨ unit = 8) :
    ProverAsm.Statement.X64.EntryImg tb0 (hostWorkerCell tb0) hostScratchOff (LJ r) (MJ r) (LvJ r) n unit RJ
      bufJ 1 (σJ r) (mJ r) := entryImg_of P (staticsOk P r) hn hu

/-- **`EntryImg` with the pool not initialized** (`PoolUninit`). -/
theorem entryImg_fresh (P : LabelPlan) {n unit : Nat} (hn : n ≤ 2 ^ 30) (hu : unit = 1 ∨ unit = 8) :
    PoolUninit (mJ .fresh).dmem ∧
      ProverAsm.Statement.X64.EntryImg tb0 (hostWorkerCell tb0) hostScratchOff (LJ .fresh) (MJ .fresh) (LvJ .fresh) n
        unit RJ bufJ 1 (σJ .fresh) (mJ .fresh) :=
  ⟨poolUninit P, entryImg P .fresh hn hu⟩

/-- **`EntryImg` with the pool ready** (`PoolReady`, one worker). -/
theorem entryImg_ready (P : LabelPlan) {n unit : Nat} (hn : n ≤ 2 ^ 30) (hu : unit = 1 ∨ unit = 8) :
    ProverAsm.Statement.Commit.X64.PoolReady (σJ .one) 1 poolJ wpJ (hostWorkerCell tb0) scJ (mJ .one).dmem ∧
      ProverAsm.Statement.X64.EntryImg tb0 (hostWorkerCell tb0) hostScratchOff (LJ .one) (MJ .one) (LvJ .one) n
        unit RJ bufJ 1 (σJ .one) (mJ .one) :=
  ⟨poolReady P (r := .one) (by decide), entryImg P .one hn hu⟩

/-- **`EntryImg` with the pool ready and a started worker** (`PoolReady`, two workers). -/
theorem entryImg_two (P : LabelPlan) {n unit : Nat} (hn : n ≤ 2 ^ 30) (hu : unit = 1 ∨ unit = 8) :
    ProverAsm.Statement.Commit.X64.PoolReady (σJ .two) 2 poolJ wpJ (hostWorkerCell tb0) scJ (mJ .two).dmem ∧
      ProverAsm.Statement.X64.EntryImg tb0 (hostWorkerCell tb0) hostScratchOff (LJ .two) (MJ .two) (LvJ .two) n
        unit RJ bufJ 1 (σJ .two) (mJ .two) :=
  ⟨poolReady P (r := .two) (by decide), entryImg P .two hn hu⟩

/-- **The started worker's stack**, `0xFFF60` bytes below its thread-local block: data memory, none of the runtime's, of
the statics', of a live block's, of the image's, of a GOT slot's or of the call's objects. No premise names a worker's
stack; this only shows that the state has one. -/
theorem worker_stack (P : LabelPlan) {n unit : Nat} (hn : n ≤ 2 ^ 30) (hu : unit = 1 ∨ unit = 8) :
    Mapped (mem .two) stk1 0xFFF60 ∧ ∀ p, InRange stk1 0xFFF60 p → ¬ (σJ .two).own p ∧ ¬ MJ .two p ∧ ¬ LvJ .two p ∧
      ¬ InRegions imageRegions p ∧ GotApart p 1 ∧ ¬ CallObjects (mJ .two) n unit RJ bufJ 1 p := by
  refine ⟨mapped_of hold_stk1 _ (by rw [List.length_replicate]), fun p hp ↦ ?_⟩
  have h := (inRange_lit_iff (a := 0x30100000) (n := 0xFFF60) (by decide)).1 hp
  refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_, fun h1 ↦ ?_, fun h1 ↦ ?_, gotApart_win P (by omega) (.inr (by omega)), fun h1 ↦ ?_⟩
  · have := own_win h1
    omega
  · rcases mj_cases P h1 with h2 | h2
    · omega
    · have := live_win h2
      omega
  · have := live_win h1
    omega
  · have := img_win P h1
    omega
  · have := callObj_win hn hu h1
    omega

/-! ## A counterexample: what `ScratchesOff` excludes

`SharedApart` (`Statement/Commit/X64.lean`), which the calls that dispatch ask for, says that no byte a dispatch reads,
the pool's memory among them, is in a worker's scratch. Of worker `1`'s `SCRATCH` cell the rest of `StaticsOk` says only
that it is none of the runtime's, off the dispatcher's scratch and off its own line. That admits a cell in the `Pool`'s
first 40 bytes: they are zeros, which read as an empty scratch. -/

/-- Scratches with worker `1`'s cell on the `Pool`'s first bytes. -/
def scBad : ProverAsm.Statement.Commit.X64.Scratches where
  tbs
    | 0 => tb0
    | _ + 1 => poolJ - addrOf scratchDtpoffLabel
  off := hostScratchOff
  lines
    | 0 => lineJ
    | _ + 1 => (0#64, 0)

theorem scratchCell_bad : scratchCell (scBad.tbs 1) hostScratchOff = poolJ := by
  show poolJ - addrOf scratchDtpoffLabel + BitVec.ofNat 64 (addrOf scratchDtpoffLabel).toNat = poolJ
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.sub_add_cancel]

theorem tlsScratch_bad (P : LabelPlan) :
    TlsScratch (σJ .two) 2 scBad.tbs hostScratchOff scBad.lines (mem .two) := by
  have hlv : ∀ p, InRange poolJ scratchCellBytes p → LvJ .two p := fun p hp ↦
    ⟨_, List.mem_cons_self, Nat.lt_of_lt_of_le hp (by decide)⟩
  have h0 := poolWord (r := .two) 0 8 0 (by decide) (by decide +kernel)
  rw [BitVec.add_zero] at h0
  refine tlsScratch_of P rfl rfl (le_refl _) fun _ ↦ ?_
  rw [scratchCell_bad]
  refine ⟨⟨h0, poolWord 8 8 0 (by decide) (by decide +kernel), poolWord 16 8 0 (by decide) (by decide +kernel),
      ⟨0, poolWord 24 8 0 (by decide) (by decide +kernel), le_refl _⟩,
      ⟨0, poolWord 32 1 0 (by decide) (by decide +kernel), .inl rfl⟩,
      show (0#64 : BitVec 64).toNat % lineBytes = 0 by decide,
      show (0#64 : BitVec 64).toNat + lineBytes * 0 ≤ 2 ^ 64 by decide,
      fun i hi ↦ absurd hi (Nat.not_lt_zero _), mapped_of hold_pool _ (by decide +kernel), by unfold NoWrap; decide⟩,
    fun h ↦ absurd h (Nat.lt_irrefl _), fun p hp hq ↦ ?_, fun p hp ↦ ⟨live_not_own (hlv p hp), fun h ↦
      absurd h (Nat.not_lt_zero _)⟩⟩
  have h2 : 0x2FFFFF60 ≤ p.toNat ∧ p.toNat < 0x300000A0 := inRange_win (scratch_bounds P) (by decide) hq
  rcases hp with hp | hp
  · have := live_win (hlv p hp)
    omega
  · exact absurd hp (Nat.not_lt_zero _)

/-- **`ScratchesOff` is needed**: the scratches `scBad` meet every other condition of `StaticsOk`'s ready case (the pool
between two dispatches, the image safe from it, the statics' memory `MJ`, the other workers' cells off the dispatcher's
thread-local cells), and `SharedApart` fails for them at every stack budget, whatever regions the call writes. -/
theorem clause_needed (P : LabelPlan) :
    ProverAsm.Statement.Commit.X64.PoolReadyCore (σJ .two) 2 poolJ wpJ (hostWorkerCell tb0) scBad (mem .two) ∧
      RodataSafe (σJ .two) poolJ wpJ 2 (mem .two) imageRegions ∧
      (∀ p, PoolMem poolJ wpJ 2 (mem .two) p ∨
        ProverAsm.Statement.Commit.X64.InRegions (scBad.regions 2) p → MJ .two p) ∧
      WorkersOffTls tb0 (hostWorkerCell tb0) hostScratchOff (scratchedOf scBad 2) ∧
      ¬ ScratchesOff hostScratchOff (scratchedOf scBad 2) (PoolMem poolJ wpJ 2 (mem .two)) ∧
      ∀ S rs, ¬ ProverAsm.Statement.Commit.X64.SharedApart (σJ .two) S poolJ wpJ 2 (hostWorkerCell tb0) scBad rs
        (mJ .two) := by
  have hpool : ∀ p, InRange poolJ scratchCellBytes p → PoolMem poolJ wpJ 2 (mem .two) p := fun p hp ↦
    ⟨le_refl _, .inl (Nat.lt_of_lt_of_le hp (by decide))⟩
  have hM : ∀ p, PoolMem poolJ wpJ 2 (mem .two) p ∨
      ProverAsm.Statement.Commit.X64.InRegions (scBad.regions 2) p → MJ .two p := by
    rintro p (h | ⟨a, ha, hp⟩)
    · exact Or.inr (Or.inl h)
    · obtain ⟨i, hi, ha⟩ := List.mem_flatMap.1 ha
      have hi := List.mem_range.1 hi
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · rcases List.mem_cons.1 ha with rfl | ha
        · exact Or.inl (Or.inl hp)
        · obtain rfl := List.mem_singleton.1 ha
          exact absurd hp (Nat.not_lt_zero _)
      · rcases List.mem_cons.1 ha with rfl | ha
        · have hp' : InRange (scratchCell (scBad.tbs 1) hostScratchOff) scratchCellBytes p := hp
          rw [scratchCell_bad] at hp'
          exact Or.inr (Or.inl (hpool p hp'))
        · obtain rfl := List.mem_singleton.1 ha
          exact absurd hp (Nat.not_lt_zero _)
  have hin : InRange poolJ scratchCellBytes poolJ := by
    unfold InRange
    decide
  have hmem : ((scBad.tbs 1, scBad.lines 1) : BitVec 64 × BitVec 64 × Nat) ∈ scratchedOf scBad 2 :=
    List.mem_map.2 ⟨1, List.mem_range.2 (by decide), rfl⟩
  have hcell : InRange (scratchCell (scBad.tbs 1) hostScratchOff) scratchCellBytes poolJ := by
    rw [scratchCell_bad]
    exact hin
  refine ⟨poolReadyCore_of P (r := .two) (by decide) rfl (tlsScratch_bad P), rodataSafe P (r := .two), hM,
    fun s hs h0 p hp hT ↦ ?_, fun h ↦ h _ hmem poolJ (.inl hcell) (hpool _ hin), fun S rs h ↦ ?_⟩
  · unfold scratchedOf at hs
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hs
    have hi := List.mem_range.1 hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact h0 rfl
    · have hp' : InRange (scratchCell (scBad.tbs 1) hostScratchOff) scratchCellBytes p := hp
      rw [scratchCell_bad] at hp'
      have h1 := live_win (poolMem_live (r := .two) (hpool p hp'))
      have h2 := tlsCells_win P hT
      omega
  refine (h.2.2.2 poolJ (.inl (hpool _ hin))).2.2.2 ⟨(scratchCell (scBad.tbs 1) hostScratchOff, scratchCellBytes),
    List.mem_append_left _ (List.mem_flatMap.2 ⟨1, List.mem_range.2 (by decide), List.mem_cons_self⟩), hcell⟩

end

#guard_axioms entryImg_fresh
#guard_axioms entryImg_ready
#guard_axioms entryImg_two
#guard_axioms staticsOk_needs
#guard_axioms worker_stack
#guard_axioms clause_needed

end ProverAsm.Witness.EntryImg

end
