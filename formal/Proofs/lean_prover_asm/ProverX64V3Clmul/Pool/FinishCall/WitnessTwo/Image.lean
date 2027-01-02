module

public import ProverX64V3Clmul.Pool.FinishCall.CallSite
public import ProverAsm.Runtime.FinishSite
public import ProverAsm.Runtime.Witness
public import ProverX64V3Clmul.Runtime.Join

/-!
# The witness of `finish`'s two passes: labels, memories and values

The witness has two threads and `L` outputs, for any `L` from `1` to `65`; `First` and `Posts` take `L = 65`, two tasks of the fixups, and `L = 2`, one
task. This module has its placement of the labels (`witLabels`), and for the stages `s = 0, 1, 2` (`L567`, `L608` when the fixups have joined, `L731`
when the count pass has joined) its memory `mem L s`, the runtime's state `sig L s` and the workers' lines `lns s`; its values are `F L`.

A memory has the bytes `[0x10000, 0x60000)`. An aligned word's value is a function of its address (`val`), so that a word of output `j` is found by
arithmetic for every `j` at once:

| place | bytes |
|---|---|
| `0x10300`, `0x10400` | the two threads' blocks: `SCRATCH` at `0`, `WORKER_ID` at `0x40`, `IN_TASK` at `0x48`, what a start writes to `0x88`, `CURRENT` at `0x90` |
| `0x10600` to `0x10690` | `TOPOLOGY`, `POOL`, `GLOBAL_PANIC_COUNT`, the statics of a thread's start |
| `0x10700` to `0x107B0` | the threads' vtables and `tls_index`es |
| `0x10900`, `0x10940`, `0x10980` | the fixups' vtable, the count pass's, the fixups' trampoline's jump table |
| `0x10A00`, `0x10C00` | the six tables' vtables, `IN_TASK`'s TLS descriptor |
| `0x10D00`, `0x10D80` | the GOT slots of the runtime's functions, and of the threads' |
| `0x10E00`, `0x10E80` | the run's count of the pc; the run's state, whose counts' `Vec` has its address at `32`, its length at `40` |
| `0x10F00`, `0x10F40` | `steps`' header, the `RowSet` |
| `0x12000`, `0x12300`, `0x12400` | the `Pool`, its two workers, worker `1`'s record |
| `0x1FDC0`, `0x20000` | `run`'s stack for its calls (568 bytes and the return slot), its frame |
| `0x30000 + 584 j` | output `j` |
| `0x40000 + 1024 j` | output `j`'s count at `0`, chunks' `Vec` at `0x40`, row at `0x80`, fixup at `0x100`, overlay's table at `0x140`, lane at `0x200` |
| `0x58000` | `4096` bytes of the runtime's heap: the count pass's buffer at `0`, worker `1`'s lines at `0x400`, then at `0x440` |
-/

namespace ProverX64V3Clmul.Pool.FinishCall.WitnessTwo

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Trace.Append (Tbl InLive Parts)

@[expose] public section

/-! ## The labels -/

/-- The witness's addresses, by label; every other label is at `0`. -/
def labelTab : List (Label × Nat) :=
  [(topologyLabel, 0x10600), (poolLabel, 0x10620), (globalPanicCountLabel, 0x10640), (startVtableLabel, 0x10700),
    (handleVtableLabel, 0x10740), (currentTlsIndexLabel, 0x10780), (spawnHooksTlsIndexLabel, 0x10790),
    (workerIdTlsIndexLabel, 0x107A0), (".Lanon.fa7bb112913a791c48da4d7d7df50f96.21", 0x10900),
    (".Lanon.fa7bb112913a791c48da4d7d7df50f96.22", 0x10940), (fixupsJT, 0x10980), (inTaskTlsld, 0x10C00), (workerIdDtpoffLabel, 0x40)] ++
    (List.range 6).map (fun i ↦ (fixupsArm i, 0x10980)) ++
    Tbl.all.map (fun tb ↦ (tb.vtLabel, 0x10A00 + 0x40 * tb.idx)) ++
    (startStatics.map (·.1)).zip [0x10660, 0x10670, 0x10680, 0x10688] ++
    (startLocals.map (·.1)).zip [0x48, 0x50, 0x58, 0x78] ++
    (runtimeSyms.map gotLabel).zip ((List.range 13).map (0x10D00 + 8 * ·)) ++
    (threadSyms.map gotLabel).zip ((List.range 6).map (0x10D80 + 8 * ·))

def witAddr (l : Label) : Int64 := Int64.ofNat ((labelTab.lookup l).getD 0)

/-- The witness's placement of the labels. -/
abbrev witLabels : Kraken.Labels := ⟨fun l ↦ some (witAddr l)⟩

attribute [local instance] witLabels

theorem label!_eq (l : Label) : Kraken.label! l = witAddr l :=
  Kraken.Labels.label!_of_label? (a := witAddr l) rfl

theorem addrOf_eq (l : Label) : addrOf l = (witAddr l).toBitVec := by rw [addrOf, label!_eq]

theorem a_topo : addrOf topologyLabel = 0x10600#64 := by rw [addrOf_eq]; decide +kernel
theorem a_pool : addrOf poolLabel = 0x10620#64 := by rw [addrOf_eq]; decide +kernel
theorem a_panic : addrOf globalPanicCountLabel = 0x10640#64 := by rw [addrOf_eq]; decide +kernel
theorem a_startVt : addrOf startVtableLabel = 0x10700#64 := by rw [addrOf_eq]; decide +kernel
theorem a_handleVt : addrOf handleVtableLabel = 0x10740#64 := by rw [addrOf_eq]; decide +kernel
theorem a_tlsld : addrOf inTaskTlsld = 0x10C00#64 := by rw [addrOf_eq]; decide +kernel
theorem a_inTask : addrOf inTaskDtpoffLabel = 0x48#64 := by rw [addrOf_eq]; decide +kernel
theorem a_wid : addrOf workerIdDtpoffLabel = 0x40#64 := by rw [addrOf_eq]; decide +kernel
theorem a_jt : addrOf fixupsJT = 0x10980#64 := by rw [addrOf_eq]; decide +kernel
theorem a_arm : ∀ i < 6, addrOf (fixupsArm i) = 0x10980#64 := by
  intro i; rw [addrOf_eq]; revert i; decide +kernel
theorem a_startCall : addrOf startCallLabel = 0#64 := by rw [addrOf_eq]; decide +kernel
theorem a_handleCl : addrOf handleClosureLabel = 0#64 := by rw [addrOf_eq]; decide +kernel

theorem a_idx : ∀ l ∈ threadTlsIndexes, 0x10780 ≤ (addrOf l).toNat ∧ (addrOf l).toNat ≤ 0x107A0 := by
  intro l; rw [addrOf_eq]; revert l; decide +kernel
theorem a_statics : ∀ l ∈ startStatics, 0x10660 ≤ (addrOf l.1).toNat ∧ (addrOf l.1).toNat + l.2 ≤ 0x10690 := by
  intro l; rw [addrOf_eq]; revert l; decide +kernel
theorem a_locals : ∀ l ∈ startLocals, 0x48 ≤ (addrOf l.1).toNat ∧ (addrOf l.1).toNat + l.2 ≤ 0x88 := by
  intro l; rw [addrOf_eq]; revert l; decide +kernel
theorem a_tgot : ∀ l ∈ threadSyms, 0x10D80 ≤ (gotAddr l).toNat ∧ (gotAddr l).toNat + 8 ≤ 0x10DB0 := by
  intro l; rw [gotAddr, label!_eq]; revert l; decide +kernel
theorem a_tbl (tb : Tbl) : tb.vt = BitVec.ofNat 64 (0x10A00 + 0x40 * tb.idx) := by
  show (Kraken.label! tb.vtLabel).toBitVec = _; rw [label!_eq]; cases tb <;> decide +kernel
theorem l_tbl (tb : Tbl) : Kraken.label! tb.kind.trampoline = 0 := by
  rw [label!_eq]; cases tb <;> decide +kernel
theorem l_syms : ∀ l ∈ runtimeSyms ++ threadSyms, Kraken.label! l = 0 := by
  intro l; rw [label!_eq]; revert l; decide +kernel

theorem got_labels : ∀ l ∈ runtimeSyms,
    (witAddr (gotLabel l)).toBitVec = BitVec.ofNat 64 (0x10D00 + 8 * runtimeSyms.idxOf l) ∧
      runtimeSyms.idxOf l < 13 := by
  decide +kernel

theorem gotAddr_toNat {l : Label} (h : l ∈ runtimeSyms) : (gotAddr l).toNat = 0x10D00 + 8 * runtimeSyms.idxOf l := by
  have := got_labels l h
  rw [gotAddr, label!_eq, this.1]
  have := this.2
  bv_omega

theorem gotAddr_add {l : Label} (h : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    0x10D00 ≤ (gotAddr l + BitVec.ofNat 64 i).toNat ∧ (gotAddr l + BitVec.ofNat 64 i).toNat < 0x10D68 := by
  have := gotAddr_toNat h
  have := (got_labels l h).2
  bv_omega

/-- A run of bytes off the GOT. -/
theorem gotApart {a : BitVec 64} {n : Nat} (hn : a.toNat + n ≤ 2 ^ 64)
    (h : a.toNat + n ≤ 0x10D00 ∨ 0x10D68 ≤ a.toNat) : GotApart a n := by
  intro l hl i hi hin
  have := gotAddr_add hl hi
  rw [ProverX64V3Clmul.Runtime.inRange_iff hn] at hin
  omega

theorem gotApart1 {q : BitVec 64} (h : q.toNat < 0x10D00 ∨ 0x10D68 ≤ q.toNat) : GotApart q 1 :=
  gotApart (by have := q.isLt; omega) (by omega)

/-! ## The memories -/

/-- The low bytes' words that no pass writes, by address; every other one is `0`. -/
def words : List (Nat × Nat) :=
  [(0x10440, 1), (0x10490, 0x12410), (0x10600, 2), (0x10EA0, 0x10E00), (0x10EA8, 1), (0x10620, 0x12000), (0x12100, 2 ^ 63), (0x12240, 0x12300), (0x12248, 2), (0x12308, 3), (0x12318, 0x12400)]

def lowWord (n : Nat) : Nat := (words.lookup n).getD 0

/-- Worker `1`'s lines: none, then one, then two in a new block. -/
def line1 (s : Nat) : BitVec 64 × Nat := if s = 1 then (0x58400#64, 1) else if s = 2 then (0x58440#64, 2) else (0#64, 0)

/-- The low bytes' words: the run's count, `IN_TASK`, which the head of the first pass sets, and worker `1`'s scratch may change. -/
def lowVal (L s n : Nat) : Nat :=
  if n = 0x10E00 then if s = 2 then 5 + 2 * L else 5
  else if n = 0x10348 then if s = 0 then 0 else 1
  else if n = 0x10408 then (line1 s).2
  else if n = 0x10410 then (line1 s).1.toNat
  else lowWord n

/-- The frame's words, by offset from `R`: `L`, the outputs' base, `IN_TASK`'s address, the outputs' end, the run's state, `steps`, the pair mask, the `RowSet`; and
once the count pass has joined, its buffer. -/
def frameVal (L s o : Nat) : Nat :=
  if o = 528 then if s = 2 then L else 0
  else if o = 536 then if s = 2 then 0x58000 else 0
  else if o = 16 then L else if o = 24 then 0x30000 else if o = 64 then 0x10348 else if o = 104 then 0x30000 + 584 * L
  else if o = 120 then 0x10E80 else if o = 272 then 0x10F00 else if o = 984 then 2 ^ 55 - 2 else if o = 992 then 0x10F40 else 0

/-- Output `j`'s words, by offset: its offsets, its `XOR` table's chunks, its fixups, its overlay's table, its lane. -/
def outVal (j o : Nat) : Nat :=
  if o = 32 then 0x40000 + 1024 * j else if o = 40 then 1 else if o = 48 then 1 else if o = 56 then 0x40000 + 1024 * j + 0x40
  else if o = 64 then 1 else if o = 72 then 1 else if o = 320 then 0x40000 + 1024 * j + 0x100 else if o = 328 then 1
  else if o = 408 then 0x40000 + 1024 * j + 0x1A0 else if o = 416 then 1 else if o = 432 then 1
  else if o = 568 then 0x40000 + 1024 * j + 0x200 else if o = 576 then 1 else 0

/-- What output `j` points to, by offset: its count (`2`, then serial), its chunks' `Vec`, its row's first count (`4`, then with the fixup's `3 + j`)
and `bytecode_read` (`1`), its fixup (all `0`), its overlay's table (two buckets with the delta `3 + j`, the first full). -/
def itemVal (L s j o : Nat) : Nat :=
  if o = 0 then if s = 2 ∧ j < L then 5 + 2 * j else 2
  else if o = 0x88 then if s ≠ 0 ∧ j < L then 7 + j else 4
  else if o = 0x40 then 1 else if o = 0x48 then 0x40000 + 1024 * j + 0x80 else if o = 0x50 then 1 else if o = 0x90 then 2 ^ 32
  else if o = 0x168 then (3 + j) * 2 ^ 32 else if o = 0x198 then (3 + j) * 2 ^ 32
  else if o = 0x1A0 then 2 ^ 64 - 2 ^ 8 else if o = 0x1A8 then 2 ^ 64 - 1 else if o = 0x1B0 then 2 ^ 16 - 1 else 0

/-- The heap: the count pass's buffer, the outputs' counts' addresses. -/
def heapVal (L s o : Nat) : Nat := if s = 2 ∧ o < 8 * L then 0x40000 + 1024 * (o / 8) else 0

/-- The word at the aligned address `n`, at stage `s`. -/
def val (L s n : Nat) : Nat :=
  if n < 0x1F000 then lowVal L s n
  else if n < 0x20000 then 0
  else if n < 0x30000 then frameVal L s (n - 0x20000)
  else if n < 0x40000 then outVal ((n - 0x30000) / 584) ((n - 0x30000) % 584)
  else if n < 0x58000 then itemVal L s ((n - 0x40000) / 1024) ((n - 0x40000) % 1024)
  else heapVal L s (n - 0x58000)

/-- The byte at the address `n`. -/
def byteAt (L s n : Nat) : UInt8 := UInt8.ofNat (val L s (n / 8 * 8) / 256 ^ (n % 8))

/-- The memory with its value, opaque: the kernel compares two facts about it by their addresses and never runs the writes. -/
opaque memBox (L s : Nat) : { d : DataMem // d = writeBytes ∅ 0x10000#64 (fun k ↦ byteAt L s (0x10000 + k)) 0x50000 } := ⟨_, rfl⟩

/-- **The memory at stage `s`**: `L567` (`0`), `L608` (`1`), `L731` (`2`). -/
def mem (L s : Nat) : DataMem := (memBox L s).1

variable {L s : Nat}

theorem get_mem {q : BitVec 64} (h1 : 0x10000 ≤ q.toNat) (h2 : q.toNat < 0x60000) : (mem L s).get? q = some (byteAt L s q.toNat) := by
  have e : (q - 0x10000#64).toNat = q.toNat - 0x10000 := by bv_omega
  rw [mem, (memBox L s).2, get?_writeBytes _ _ _ _ _ (by decide), e, ite_eq_left (by omega), show 0x10000 + (q.toNat - 0x10000) = q.toNat by omega]

theorem get_out {q : BitVec 64} (h : ¬ (0x10000 ≤ q.toNat ∧ q.toNat < 0x60000)) : (mem L s).get? q = none := by
  have e : ¬ (q - 0x10000#64).toNat < 0x50000 := by bv_omega
  rw [mem, (memBox L s).2, get?_writeBytes _ _ _ _ _ (by decide), ite_eq_right e]
  exact Std.ExtHashMap.getElem?_empty

theorem mapped {q : BitVec 64} (h1 : 0x10000 ≤ q.toNat) (h2 : q.toNat < 0x60000) : ((mem L s).get? q).isSome := by
  rw [get_mem h1 h2]; rfl

/-- What one stage has mapped, each has. -/
theorem kept {s' : Nat} : Kept (mem L s) (mem L s') := fun q hq ↦ by
  by_cases h : 0x10000 ≤ q.toNat ∧ q.toNat < 0x60000
  · exact mapped h.1 h.2
  · rw [get_out h] at hq; cases hq

/-- Two stages have the same byte where its word's digit is the same. -/
theorem get_same {s' : Nat} {q : BitVec 64} (h : val L s (q.toNat / 8 * 8) / 256 ^ (q.toNat % 8) = val L s' (q.toNat / 8 * 8) / 256 ^ (q.toNat % 8)) :
    (mem L s).get? q = (mem L s').get? q := by
  by_cases hq : 0x10000 ≤ q.toNat ∧ q.toNat < 0x60000
  · rw [get_mem hq.1 hq.2, get_mem hq.1 hq.2, byteAt, byteAt, h]
  · rw [get_out hq, get_out hq]

/-! ## The words -/

/-- **The bytes inside one aligned word.** -/
theorem word {a : BitVec 64} {n v : Nat} (h : 0x10000 ≤ a.toNat ∧ a.toNat + n ≤ 0x60000 ∧ a.toNat % 8 + n ≤ 8)
    (hv : val L s (a.toNat / 8 * 8) / 256 ^ (a.toNat % 8) % 256 ^ n = v) : WordAt (mem L s) a n v := by
  refine wordAt_of_digits (by rw [← hv]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))) fun i hi ↦ ?_
  have e : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by bv_omega
  rw [get_mem (by omega) (by omega), byteAt, e, show (a.toNat + i) / 8 * 8 = a.toNat / 8 * 8 by omega, show (a.toNat + i) % 8 = a.toNat % 8 + i by omega,
    Nat.pow_add, ← Nat.div_div_eq_div_mul, ← hv]
  generalize val L s (a.toNat / 8 * 8) / 256 ^ (a.toNat % 8) = V
  obtain ⟨m, rfl⟩ : ∃ m, n = i + (m + 1) := ⟨n - i - 1, by omega⟩
  rw [Nat.pow_add, Nat.mod_mul_right_div_self, Nat.pow_succ]
  refine congrArg some (UInt8.toNat_inj.1 ?_)
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat', Nat.mul_comm, Nat.mod_mul_right_mod]

/-- An aligned word. -/
theorem word8 {a : BitVec 64} {v : Nat} (h : 0x10000 ≤ a.toNat ∧ a.toNat + 8 ≤ 0x60000 ∧ a.toNat % 8 = 0) (hv : v < 2 ^ 64)
    (e : val L s a.toNat = v) : WordAt (mem L s) a 8 v :=
  word (by omega) (by rw [show a.toNat / 8 * 8 = a.toNat by omega, h.2.2, e, Nat.pow_zero, Nat.div_one]; exact Nat.mod_eq_of_lt hv)

/-- A low word that no stage changes. -/
theorem wlow {a : BitVec 64} {n v : Nat} (h : 0x10000 ≤ a.toNat ∧ a.toNat < 0x1F000 ∧ a.toNat % 8 + n ≤ 8 ∧ a.toNat / 8 * 8 ≠ 0x10E00 ∧
    a.toNat / 8 * 8 ≠ 0x10348 ∧ a.toNat / 8 * 8 ≠ 0x10408 ∧ a.toNat / 8 * 8 ≠ 0x10410 ∧
    lowWord (a.toNat / 8 * 8) / 256 ^ (a.toNat % 8) % 256 ^ n = v) : WordAt (mem L s) a n v :=
  word (by omega) (by
    rw [val, ite_eq_left (by omega), lowVal, ite_eq_right h.2.2.2.1, ite_eq_right h.2.2.2.2.1, ite_eq_right h.2.2.2.2.2.1, ite_eq_right h.2.2.2.2.2.2.1]
    exact h.2.2.2.2.2.2.2)

/-- A low word at a literal address. -/
macro "w_at" : tactic => `(tactic| exact wlow (by decide +kernel))

/-- A run of low bytes all `0`. -/
theorem wzero {a : BitVec 64} {n lo N : Nat} (h1 : lo ≤ a.toNat ∧ a.toNat + n ≤ lo + N) (h2 : 0x10000 ≤ lo ∧ lo + N ≤ 0x1F000)
    (h : ∀ k < N, lowWord ((lo + k) / 8 * 8) = 0 ∧ (lo + k) / 8 * 8 ≠ 0x10E00 ∧ (lo + k) / 8 * 8 ≠ 0x10348 ∧ (lo + k) / 8 * 8 ≠ 0x10408 ∧
      (lo + k) / 8 * 8 ≠ 0x10410) : WordAt (mem L s) a n 0 :=
  wordAt_zero_iff.2 fun i hi ↦ by
    have e : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by bv_omega
    obtain ⟨h0, h3, h4, h5, h6⟩ := h (a.toNat + i - lo) (by omega)
    rw [show lo + (a.toNat + i - lo) = a.toNat + i by omega] at h0 h3 h4 h5 h6
    rw [get_mem (by omega) (by omega), byteAt, e, val, ite_eq_left (by omega), lowVal, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, h0,
      Nat.zero_div]
    rfl

theorem wordFrame {o v : Nat} (ho : o % 8 = 0 ∧ o + 8 ≤ 2448) (hv : frameVal L s o = v) (hv' : v < 2 ^ 64) :
    WordAt (mem L s) (0x20000#64 + BitVec.ofNat 64 o) 8 v := by
  have e : (0x20000#64 + BitVec.ofNat 64 o).toNat = 0x20000 + o := by bv_omega
  refine word8 (by omega) hv' ?_
  rw [e, val, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show 0x20000 + o - 0x20000 = o by omega, hv]

theorem val_out {j o : Nat} (hj : j < 65) (ho : o < 584) : val L s (0x30000 + 584 * j + o) = outVal j o := by
  rw [val, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    show (0x30000 + 584 * j + o - 0x30000) / 584 = j by omega, show (0x30000 + 584 * j + o - 0x30000) % 584 = o by omega]

theorem val_item {j o : Nat} (hj : j < 96) (ho : o < 1024) : val L s (0x40000 + 1024 * j + o) = itemVal L s j o := by
  rw [val, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    show (0x40000 + 1024 * j + o - 0x40000) / 1024 = j by omega, show (0x40000 + 1024 * j + o - 0x40000) % 1024 = o by omega]

/-- **An aligned word of output `j`.** -/
theorem out8 {j : Nat} (o : Nat) (hj : j < 65) {a : BitVec 64} {v : Nat} (ha : a.toNat = 0x30000 + 584 * j + o) (ho : o % 8 = 0 ∧ o < 584)
    (hv : v < 2 ^ 64) (e : outVal j o = v) : WordAt (mem L s) a 8 v :=
  word8 (by omega) hv (by rw [ha, val_out hj ho.2, e])

/-- **An aligned word of output `j`'s items.** -/
theorem item8 {j : Nat} (o : Nat) (hj : j < 65) {a : BitVec 64} {v : Nat} (ha : a.toNat = 0x40000 + 1024 * j + o) (ho : o % 8 = 0 ∧ o < 1024)
    (hv : v < 2 ^ 64) (e : itemVal L s j o = v) : WordAt (mem L s) a 8 v :=
  word8 (by omega) hv (by rw [ha, val_item (by omega) ho.2, e])

/-- Bytes of a word of output `j`'s items: `o` the word's offset, `r` theirs in it. -/
theorem itemN {j : Nat} (o r : Nat) (hj : j < 65) {a : BitVec 64} {n v : Nat} (ha : a.toNat = 0x40000 + 1024 * j + (o + r)) (ho : o % 8 = 0 ∧ o < 1024)
    (hr : r + n ≤ 8 ∧ r < 8) (e : itemVal L s j o / 256 ^ r % 256 ^ n = v) : WordAt (mem L s) a n v :=
  word (by omega) (by rw [show a.toNat / 8 * 8 = 0x40000 + 1024 * j + o by omega, show a.toNat % 8 = r by omega, val_item (by omega) ho.2, e])

/-! ## The runtime -/

/-- The threads' blocks of thread-local storage; there are two threads. -/
def tls (i : Nat) : BitVec 64 := if i = 0 then 0x10300#64 else if i = 1 then 0x10400#64 else 0#64

/-- Worker `1`'s record. -/
def thr (_ : Nat) : BitVec 64 := 0x12400#64

/-- The workers' lines at stage `s`. -/
def lns (s : Nat) (i : Nat) : BitVec 64 × Nat := if i = 1 then line1 s else (0#64, 0)

/-- The bytes of the heap that a block has at stage `s`, by address: worker `1`'s lines, the count pass's buffer. -/
def Taken (L s n : Nat) : Prop :=
  (s = 1 ∧ 0x58400 ≤ n ∧ n < 0x58440) ∨ (s = 2 ∧ ((0x58000 ≤ n ∧ n < 0x58000 + 8 * L) ∨ (0x58440 ≤ n ∧ n < 0x584C0)))

/-- The blocks of the heap. -/
def heap (L s : Nat) : List (BitVec 64 × Nat) :=
  if s = 1 then [(0x58400#64, 64)] else if s = 2 then [(0x58000#64, 8 * L), (0x58440#64, 128)] else []

/-- What output `j` points to: each block's offset and size. The first three are what `RowSet::append` reads. -/
def itemOff : List (Nat × Nat) := [(0, 4), (0x40, 24), (0x80, 24), (0x100, 12), (0x140, 114), (0x200, 200)]

def itemB (j : Nat) (x : Nat × Nat) : BitVec 64 × Nat := (BitVec.ofNat 64 (0x40000 + 1024 * j + x.1), x.2)

/-- The live blocks: the heap's; the `Pool`, its workers and worker `1`'s record; the outputs and what they point to. -/
def blocks (L s : Nat) : List (BitVec 64 × Nat) :=
  heap L s ++ ([(0x12000#64, 640), (0x12300#64, 48), (0x12400#64, 48), (0x30000#64, 584 * L)] ++
    (List.range L).flatMap fun j ↦ itemOff.map (itemB j))

/-- **The runtime at stage `s`**: it owns worker `1`'s `CURRENT` and the heap but its blocks. -/
def sig (L s : Nat) : RtState where
  own q := (0x10490 ≤ q.toNat ∧ q.toNat < 0x10498) ∨ (0x58000 ≤ q.toNat ∧ q.toNat < 0x59000 ∧ ¬ Taken L s q.toNat)
  live := blocks L s
  tls := tls
  thr := thr
  arg _ := 0#64

/-- The runtime whose invariant says where the threads' blocks and records are, `CURRENT` at `0x90`. -/
def rt : Runtime := Witness.trivialRuntimeAt 0x90#64 tls thr

/-! ## The values -/

/-- What `RowSet::append` reads: an empty `RowSet`; `L` outputs, each with one row of `XOR` and one offset. -/
def A (L : Nat) : ASrc where
  start _ := 0
  hc0 _ := ⟨0#64, 0#64⟩
  c0 _ := 0
  cp0 _ _ := 0#64
  op j := BitVec.ofNat 64 (0x40000 + 1024 * j + 0)
  ol _ := 1
  cp tb j := if tb = .xor then BitVec.ofNat 64 (0x40000 + 1024 * j + 0x40) else 0#64
  nc tb _ := if tb = .xor then 1 else 0
  cl _ _ _ := 1
  src _ j _ := BitVec.ofNat 64 (0x40000 + 1024 * j + 0x80)
  Bs := (0x30000#64, 584 * L) :: (List.range L).flatMap fun j ↦ (itemOff.take 3).map (itemB j)

/-- `L567`'s memory, and the RSP whose `3016` bytes of stack and return address are `run`'s stack and frame. -/
def m0 (L : Nat) : MachineData where
  regs := { rsp := 0x20988 }
  fsBase := 0
  dmem := mem L 0

/-- **The witness's values.** Output `j`'s fixup adds `3 + j` to its row's first count. -/
def F (L : Nat) : FinG where
  m0 := m0 L
  S0 := 3016
  R := 0x20000#64
  sv := 0x10F00#64
  h0 := ⟨0#64, 0#64⟩
  len0 := 0
  B0 := []
  base := 0x30000#64
  L := L
  ln j := BitVec.ofNat 64 (0x40000 + 1024 * j + 0x200)
  nl _ := 1
  rows := 0x10F40#64
  A := A L
  T := 2
  p := 0x12000#64
  wp := 0x12300#64
  cell := 0x10340#64
  tbs := tls
  off := 0
  lines := lns 0
  σ := sig L 0
  fx j := [(BitVec.ofNat 64 (0x40000 + 1024 * j + 0x88), 3 + j)]
  tot := 0x10E00#64
  seg j := BitVec.ofNat 64 (0x40000 + 1024 * j + 0)
  P := 1
  S := 568
  Sr := 0
  Sm := 0
  Sa := 0
  Sap := 336
  Sw := 0
  Sd := 208

end

end ProverX64V3Clmul.Pool.FinishCall.WitnessTwo
