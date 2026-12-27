module

public import ProverX64V3Clmul.Pool.FinishCall.CallSite
public import ProverAsm.Runtime.FinishSite
public import ProverAsm.Runtime.Witness

/-!
# The witness of `RowSet::append`'s call after both passes: labels, memory and places

The witness of `append_call_of_passes`'s hypotheses has two threads and two outputs. This module has its placement of the
labels (`witLabels`), its memory at `L567` (`mem`), its values (`F`), and what each byte that the hypotheses name is, by
place (`…_iff`). `[0x10000, 0x14000)` is:

| place | bytes |
|---|---|
| `0x10300`, `0x10400` | the two threads' blocks: `SCRATCH` at `0`, `WORKER_ID` at `0x40`, `IN_TASK` at `0x48`, what a start writes to `0x88`, `CURRENT` at `0x90` |
| `0x10600` to `0x10690` | `TOPOLOGY`, `POOL`, `GLOBAL_PANIC_COUNT`, the statics of a thread's start |
| `0x10700` to `0x107B0` | the threads' vtables and `tls_index`es |
| `0x10900`, `0x10980` | the fixups' vtable, their trampoline's jump table |
| `0x10A00`, `0x10C00` | the six tables' vtables, `IN_TASK`'s TLS descriptor |
| `0x10D00`, `0x10D80` | the GOT slots of the runtime's functions, and of the threads' |
| `0x10E00` | the run's count of the pc |
| `0x10F00`, `0x10F40` | `steps`' header, the `RowSet` |
| `0x11000` | the two outputs |
| `0x11500`, `0x11600`, `0x11700` | output `j`'s count, chunks' `Vec` and row, each `0x40` apart |
| `0x11800`, `0x11860` | output `j`'s fixup, overlay's table (control bytes at `0x118C0`), each `0x100` apart |
| `0x12000`, `0x12300`, `0x12400` | the `Pool`, its two workers, worker `1`'s record |
| `0x13000` | `256` bytes that the runtime owns, of which the count pass's buffer is allocated |
| `0x13800` | the outputs' lanes, `0x100` apart |

`run`'s frame is at `0x20000`, with `568` bytes of stack for its calls.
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
    (workerIdTlsIndexLabel, 0x107A0), (".Lanon.fa7bb112913a791c48da4d7d7df50f96.21", 0x10900), (fixupsJT, 0x10980), (inTaskTlsld, 0x10C00), (workerIdDtpoffLabel, 0x40)] ++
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

/-! ## The memory -/

/-- The low bytes' words, by offset from `0x10000`; every other byte is `0`, but the overlays' control bytes. -/
def words : List (Nat × Nat) :=
  [(0x490, 0x12410), (0x600, 2), (0x620, 0x12000), (0xE00, 5),
    (0x1020, 0x11500), (0x1028, 1), (0x1030, 1), (0x1038, 0x11600), (0x1040, 1), (0x1048, 1),
    (0x1140, 0x11800), (0x1148, 1), (0x1198, 0x118C0), (0x11A0, 1), (0x11B0, 1), (0x1238, 0x13800), (0x1240, 1),
    (0x1268, 0x11540), (0x1270, 1), (0x1278, 1), (0x1280, 0x11640), (0x1288, 1), (0x1290, 1),
    (0x1388, 0x11900), (0x1390, 1), (0x13E0, 0x119C0), (0x13E8, 1), (0x13F8, 1), (0x1480, 0x13900), (0x1488, 1),
    (0x1500, 2), (0x1540, 3), (0x1600, 1), (0x1608, 0x11700), (0x1610, 1), (0x1640, 1), (0x1648, 0x11740), (0x1650, 1),
    (0x1708, 4), (0x1710, 2 ^ 32), (0x1748, 6), (0x1750, 2 * 2 ^ 32),
    (0x1888, 3 * 2 ^ 32), (0x18B8, 3 * 2 ^ 32), (0x1988, 4 * 2 ^ 32), (0x19B8, 4 * 2 ^ 32),
    (0x2100, 2 ^ 63), (0x2240, 0x12300), (0x2248, 2), (0x2308, 3), (0x2318, 0x12400)]

/-- The low bytes' byte `k`, from `0x10000`. -/
def lowByte (k : Nat) : UInt8 :=
  if (0x18C1 ≤ k ∧ k < 0x18D2) ∨ (0x19C1 ≤ k ∧ k < 0x19D2) then 0xFF
  else ((words.find? fun w ↦ w.1 ≤ k && decide (k < w.1 + 8)).map fun w ↦ UInt8.ofNat (w.2 / 256 ^ (k - w.1))).getD 0

/-- The frame's words, by offset from `R`: `L`, the outputs' base, `IN_TASK`'s address, the outputs' end, `steps`, the pair
mask, the `RowSet`. -/
def frameVal (o : Nat) : Nat :=
  if o = 16 then 2 else if o = 24 then 0x11000 else if o = 64 then 0x10348 else if o = 104 then 0x11490 else if o = 272 then 0x10F00
  else if o = 984 then 2 ^ 55 - 2 else if o = 992 then 0x10F40 else 0

/-- The stack's byte `k`, from `R - 576`. -/
def stkByte (k : Nat) : UInt8 := UInt8.ofNat (frameVal ((k - 576) / 8 * 8) / 256 ^ ((k - 576) % 8))

/-- The memory with its value, opaque: the kernel compares two facts about it by their addresses and never
runs the writes. -/
opaque memBox : { d : DataMem // d = writeBytes (writeBytes ∅ 0x10000#64 lowByte 0x4000) 0x1FDC0#64 stkByte 3024 } :=
  ⟨_, rfl⟩

/-- The memory at `L567`: the low bytes, and `run`'s frame and stack. -/
def mem : DataMem := memBox.1

theorem mem_eq : mem = writeBytes (writeBytes ∅ 0x10000#64 lowByte 0x4000) 0x1FDC0#64 stkByte 3024 := memBox.2

theorem get_stk {q : BitVec 64} (h1 : 0x1FDC0 ≤ q.toNat) (h2 : q.toNat < 0x20990) :
    mem.get? q = some (stkByte (q.toNat - 0x1FDC0)) := by
  have e : (q - 0x1FDC0#64).toNat = q.toNat - 0x1FDC0 := by bv_omega
  rw [mem_eq, get?_writeBytes _ _ _ _ _ (by decide), e, ite_eq_left (by omega)]

theorem get_low {q : BitVec 64} (h1 : 0x10000 ≤ q.toNat) (h2 : q.toNat < 0x14000) :
    mem.get? q = some (lowByte (q.toNat - 0x10000)) := by
  have e : (q - 0x10000#64).toNat = q.toNat - 0x10000 := by bv_omega
  have e' : ¬ (q - 0x1FDC0#64).toNat < 3024 := by bv_omega
  rw [mem_eq, get?_writeBytes _ _ _ _ _ (by decide), ite_eq_right e', get?_writeBytes _ _ _ _ _ (by decide), e,
    ite_eq_left (by omega)]

theorem m_low {q : BitVec 64} (h1 : 0x10000 ≤ q.toNat) (h2 : q.toNat < 0x14000) : (mem.get? q).isSome := by
  rw [get_low h1 h2]; rfl

theorem m_stk {q : BitVec 64} (h1 : 0x1FDC0 ≤ q.toNat) (h2 : q.toNat < 0x20990) : (mem.get? q).isSome := by
  rw [get_stk h1 h2]; rfl

/-- **A word of the low bytes**, its bytes checked. -/
theorem word {a : BitVec 64} {n v : Nat} (h1 : 0x10000 ≤ a.toNat) (h2 : a.toNat + n ≤ 0x14000) (hv : v < 256 ^ n)
    (h : ∀ i < n, lowByte (a.toNat - 0x10000 + i) = UInt8.ofNat (v / 256 ^ i)) : WordAt mem a n v :=
  wordAt_of_digits hv fun i hi ↦ by
    have e : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by bv_omega
    rw [get_low (by omega) (by omega), e, ← h i hi, show a.toNat + i - 0x10000 = a.toNat - 0x10000 + i by omega]

/-- A word of the low bytes at a literal address. -/
macro "w_at" : tactic =>
  `(tactic| exact word (by decide) (by decide) (by decide) (by decide +kernel))

theorem wordFrame {o v : Nat} (ho : o % 8 = 0) (hlt : o + 8 ≤ 2448) (hv : frameVal o = v) (hv' : v < 2 ^ 64) :
    WordAt mem (0x20000#64 + BitVec.ofNat 64 o) 8 v :=
  wordAt_of_digits (by simpa using hv') fun i hi ↦ by
    have e : (0x20000#64 + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = 0x20000 + o + i := by bv_omega
    rw [get_stk (by omega) (by omega), e, stkByte,
      show (0x20000 + o + i - 0x1FDC0 - 576) / 8 * 8 = o by omega,
      show (0x20000 + o + i - 0x1FDC0 - 576) % 8 = i by omega, hv]

/-! ## The values -/

/-- The threads' blocks of thread-local storage; there are two threads. -/
def tls (i : Nat) : BitVec 64 := if i = 0 then 0x10300#64 else if i = 1 then 0x10400#64 else 0#64

/-- Worker `1`'s record. -/
def thr (_ : Nat) : BitVec 64 := 0x12400#64

/-- The live blocks: the outputs, their counts, chunks' `Vec`s, rows, lanes, fixups and overlays' tables; the `Pool`, its workers and worker `1`'s
record. -/
def blocks : List (BitVec 64 × Nat) :=
  [(0x11000#64, 1168), (0x11500#64, 4), (0x11540#64, 4), (0x11600#64, 24), (0x11640#64, 24), (0x11700#64, 24),
    (0x11740#64, 24), (0x11800#64, 12), (0x11860#64, 114), (0x11900#64, 12), (0x11960#64, 114), (0x12000#64, 640),
    (0x12300#64, 48), (0x12400#64, 48), (0x13800#64, 200), (0x13900#64, 200)]

/-- The runtime at `L567`: it owns worker `1`'s `CURRENT` and the `256` bytes at `0x13000`. -/
def σ : RtState where
  own q := (0x10490 ≤ q.toNat ∧ q.toNat < 0x10498) ∨ (0x13000 ≤ q.toNat ∧ q.toNat < 0x13100)
  live := blocks
  tls := tls
  thr := thr
  arg _ := 0#64

/-- The runtime when the count pass has joined: it has handed out the `16` bytes at `0x13000`, the count pass's buffer. -/
def σ2 : RtState where
  own q := (0x10490 ≤ q.toNat ∧ q.toNat < 0x10498) ∨ (0x13010 ≤ q.toNat ∧ q.toNat < 0x13100)
  live := (0x13000#64, 16) :: blocks
  tls := tls
  thr := thr
  arg _ := 0#64

/-- The runtime whose invariant says where the threads' blocks and records are, `CURRENT` at `0x90`. -/
def rt : Runtime := Witness.trivialRuntimeAt 0x90#64 tls thr

/-- No worker has scratch lines. -/
abbrev lines : Nat → BitVec 64 × Nat := fun _ ↦ (0#64, 0)

/-- What `RowSet::append` reads: an empty `RowSet`; two outputs, each with one row of `XOR` and one offset. -/
def A : ASrc where
  start _ := 0
  hc0 _ := ⟨0#64, 0#64⟩
  c0 _ := 0
  cp0 _ _ := 0#64
  op j := BitVec.ofNat 64 (0x11500 + 0x40 * j)
  ol _ := 1
  cp tb j := if tb = .xor then BitVec.ofNat 64 (0x11600 + 0x40 * j) else 0#64
  nc tb _ := if tb = .xor then 1 else 0
  cl _ _ _ := 1
  src _ j _ := BitVec.ofNat 64 (0x11700 + 0x40 * j)
  Bs := [(0x11000#64, 1168), (0x11500#64, 4), (0x11540#64, 4), (0x11600#64, 24), (0x11640#64, 24), (0x11700#64, 24),
    (0x11740#64, 24)]

/-- `L567`'s memory, and the RSP whose `3016` bytes of stack and return address are `run`'s stack and frame. -/
def m0 : MachineData where
  regs := { rsp := 0x20988 }
  dmem := mem

/-- **The witness's values.** Output `j`'s fixup adds `3 + j` to its row's first count. -/
def F : FinG where
  m0 := m0
  S0 := 3016
  R := 0x20000#64
  sv := 0x10F00#64
  h0 := ⟨0#64, 0#64⟩
  len0 := 0
  B0 := []
  base := 0x11000#64
  L := 2
  ln j := BitVec.ofNat 64 (0x13800 + 0x100 * j)
  nl _ := 1
  rows := 0x10F40#64
  A := A
  T := 2
  p := 0x12000#64
  wp := 0x12300#64
  cell := 0x10340#64
  tbs := tls
  off := 0
  lines := lines
  σ := σ
  fx j := [(BitVec.ofNat 64 (0x11708 + 0x40 * j), 3 + j)]
  tot := 0x10E00#64
  seg j := BitVec.ofNat 64 (0x11500 + 0x40 * j)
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
