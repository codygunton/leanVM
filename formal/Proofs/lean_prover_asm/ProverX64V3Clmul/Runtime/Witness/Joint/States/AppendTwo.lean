module

public import ProverX64V3Clmul.Runtime.Witness.Joint.States.Heap
public import ProverX64V3Clmul.Trace.Append.CallPre
import all ProverX64V3Clmul.Trace.Append.Tasks
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# A state at the entry of `RowSet::append`, with two threads

`append_site_two`: `AppendCallSite` holds at a state with a ready pool of two threads, whose one block of the call's own the model library gave out (`Heap.lean`).

- There are two parts. Each has one `XOR` row, at pc `0`, in one chunk, and no row of another table. The second part's offset is `1`, so its row is written with `bytecode_read = 1`.
- The caller's `RowSet` is empty.
- The parts' words, their chunks' `Vec`s, the rows and the offsets are in one heap block (`blk`). The contract asks that each is in some live block of the call's list, not that each has its own.

The state is built, not reached by a run.
-/

namespace ProverAsm.Witness.AppendTwo

open NativeRustcX64 ProverAsm.Runtime XmssAsm.Witness
open ProverAsm.Runtime.LibcWitness (HeapInv rgN)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE lines)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve ProverAsm.Witness.TwoState ProverAsm.Witness.HeapState
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Witness.Commit (Ent w usizeAt_of LayOk)
open ProverX64V3Clmul.Runtime.Witness.Joint (blocksAt nexts)
open ProverX64V3Clmul.Runtime (PubPre)
open ProverX64V3Clmul.Trace.Append

@[expose] public section

/-! ## The values -/

/-- The caller's `RowSet`. -/
abbrev aS : BitVec 64 := 0x20010000
/-- The parts' array. -/
abbrev hP : BitVec 64 := 0x10000520
/-- The block of the parts. -/
abbrev blk : BitVec 64 × Nat := (hP, 560)

/-- Part `p`'s `RowSet`, its offsets, its chunk's `Vec` and its row. -/
def rsA (p : Nat) : BitVec 64 := 0x10000560#64 + BitVec.ofNat 64 (192 * p)
def opA (p : Nat) : BitVec 64 := 0x100006E0#64 + BitVec.ofNat 64 (8 * p)
def cpA (p : Nat) : BitVec 64 := 0x100006F0#64 + BitVec.ofNat 64 (24 * p)
def srcA (p : Nat) : BitVec 64 := 0x10000720#64 + BitVec.ofNat 64 (24 * p)

/-- A part has one chunk of `XOR` and none of another table. -/
def ncA : Tbl → Nat
  | .xor => 1
  | _ => 0

/-- A table's chunks' buffer in part `p`; a table with none has the dangling pointer. -/
def cpT : Tbl → Nat → BitVec 64
  | .xor => cpA
  | _ => fun _ ↦ 8

/-- **The parts**, for a table. -/
def QA (tb : Tbl) : Parts := ⟨hP, 2, rsA, opA, fun _ ↦ 1, cpT tb, fun _ ↦ ncA tb, fun _ _ ↦ 1⟩

/-- The bytes that the call writes for row `t`: part `t`'s, with `bytecode_read = t`. -/
def bytesA (t b : Nat) : UInt8 := if b = 20 then UInt8.ofNat t else 0

/-- The words. -/
def wsA : List (BitVec 64 × Nat) :=
  (List.range 6).flatMap (fun t ↦ [(aS + BitVec.ofNat 64 (32 * t), 0), (aS + BitVec.ofNat 64 (32 * t + 8), 8), (aS + BitVec.ofNat 64 (32 * t + 16), 0), (aS + BitVec.ofNat 64 (32 * t + 24), 0)]) ++
  (List.range 2).flatMap fun p ↦
    [(hP + BitVec.ofNat 64 (24 * p), (rsA p).toNat), (hP + BitVec.ofNat 64 (24 * p + 8), (opA p).toNat), (hP + BitVec.ofNat 64 (24 * p + 16), 1),
      (rsA p, 1), (rsA p + BitVec.ofNat 64 8, (cpA p).toNat), (rsA p + BitVec.ofNat 64 16, 1), (rsA p + BitVec.ofNat 64 24, 1)] ++
    (List.range 5).flatMap (fun t ↦ [(rsA p + BitVec.ofNat 64 (32 * t + 32), 0), (rsA p + BitVec.ofNat 64 (32 * t + 40), 8), (rsA p + BitVec.ofNat 64 (32 * t + 48), 0), (rsA p + BitVec.ofNat 64 (32 * t + 56), 0)]) ++
    [(cpA p, 1), (cpA p + BitVec.ofNat 64 8, (srcA p).toNat), (cpA p + BitVec.ofNat 64 16, 1)]

/-- The offsets and the rows. -/
def osA : List Ent := (List.range 2).flatMap fun p ↦ [(opA p, 4, [UInt8.ofNat p, 0, 0, 0]), (srcA p, 24, List.replicate 24 0)]

def esA : List Ent := wsA.map (fun p ↦ (p.1, 8, w p.2)) ++ osA

/-- Their places. -/
def layA : List (BitVec 64 × Nat) := wsA.map (fun p ↦ (p.1, 8)) ++ (List.range 2).flatMap fun p ↦ [(opA p, 4), (srcA p, 24)]

/-- **The state at the entry**, in the memory `d`. -/
def mA (d : DataMem) : MachineData where
  regs := { rsp := 0x21300008, rdi := 0x20010000, rsi := 0x10000520, rdx := 2 }
  dmem := d

/-- **The caller's values.** -/
def callA [Kraken.Labels] [End] (C : Label → Nat) (σ : RtState) : CallG where
  σ := σ
  F := 0x212FFF30
  sf := aS
  pp := hP
  P := 2
  rs := rsA
  op := opA
  ol _ := 1
  start _ := 0
  hc0 _ := ⟨0, 8⟩
  c0 _ := 0
  cp0 _ _ := 8
  cp := cpT
  nc tb _ := ncA tb
  cl _ _ _ := 1
  src _ p _ := srcA p
  bytes _ := bytesA
  Bp := [blk]
  tbk := tbE 0
  cell := cellW
  T := 2
  w0 := 0
  p := pE
  wp := wE
  tbs := tbE
  off := C scratchDtpoffLabel
  lines := lines

/-- A byte that no thread gives back and the runtime does not own: in the image, of a thread's own memory, or in `Area` below the stack. -/
def Spot (q : BitVec 64) : Prop :=
  (0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000) ∨ (0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428) ∨ (0x20010000 ≤ q.toNat ∧ q.toNat < 0x200100C0) ∨
    (0x30000000 ≤ q.toNat ∧ q.toNat < 0x30000098)

end

public section

/-! ## The data -/

theorem blocks_eq : blocksAt bump0 [560] = [blk] := by decide +kernel
theorem blocks_ok : (∀ n ∈ [560], 0 < n) ∧ nexts bump0 [560] ≤ 0x1fffff00 := by decide +kernel
theorem lay_eq : esA.map (fun e ↦ (e.1, e.2.1)) = layA := by
  unfold esA layA
  rw [List.map_append, List.map_map]
  rfl
theorem lay_ok : LayOk layA := by decide +kernel
theorem lay_place : ∀ r ∈ layA, (0x20000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000) ∨ ∃ b ∈ [blk], Within r b := by
  unfold Within
  decide +kernel
theorem ws_lt : ∀ p ∈ wsA, p.2 < 2 ^ 64 := by decide +kernel

theorem es_len : ∀ e ∈ esA, e.2.2.length = e.2.1 := fun e he ↦ by
  rcases List.mem_append.mp he with he | he
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp he
    exact NativeRustc.length_wordBytes _
  · obtain ⟨p, -, he⟩ := List.mem_flatMap.mp he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rfl

/-- The slots of the six vtables are the image's. -/
theorem vt_slot : ∀ tb : Tbl, (tb.vtLabel, vtableCall, tb.kind.trampoline) ∈ proveImageAll.slots
  | .xor | .mul | .set | .deref | .jump | .kec => by decide +kernel

theorem two {p : Nat} (h : p < 2) : p = 0 ∨ p = 1 := by omega

theorem nc_one {tb : Tbl} {c : Nat} (h : c < ncA tb) : tb = .xor ∧ c = 0 := by
  cases tb <;> simp_all [ncA]

theorem rows_before : ∀ p < 2, (QA .xor).rowsBefore p 0 = p := by decide
theorem bytes_read : ∀ p < 2, ∀ b < 24, 20 ≤ b → bytesA p b = u32Byte (p % 2 ^ 32) (b - 20) := by decide
theorem bytes_zero : ∀ p < 2, ∀ b < 20, bytesA p b = 0 := by decide

section
variable {d : DataMem} (hd : ∀ e ∈ esA, HoldsAt d e.1 e.2.2)
include hd

/-- A word. -/
theorem word {a : BitVec 64} {n : Nat} (h : (a, n) ∈ wsA) : ProverAsm.Runtime.WordAt d a 8 n :=
  ProverAsm.Bus.X64.wordAt_of_usizeAt (usizeAt_of (hd (a, 8, w n) (List.mem_append_left _ (List.mem_map.mpr ⟨_, h, rfl⟩))) (ws_lt _ h))

theorem self_at (tb : Tbl) : ProverAsm.Runtime.WordAt d (aS + BitVec.ofNat 64 tb.H) 8 0 ∧ ProverAsm.Runtime.WordAt d (aS + BitVec.ofNat 64 tb.H + 8#64) 8 8 ∧
    ProverAsm.Runtime.WordAt d (aS + BitVec.ofNat 64 tb.H + 16#64) 8 0 ∧ ProverAsm.Runtime.WordAt d (aS + BitVec.ofNat 64 (tb.H + 24)) 8 0 := by
  cases tb <;> exact ⟨word hd (by decide +kernel), word hd (by decide +kernel), word hd (by decide +kernel), word hd (by decide +kernel)⟩

theorem src_ptr {p : Nat} (hp : p < 2) : ProverAsm.Runtime.WordAt d ((QA .xor).vec p 0 + 8#64) 8 (srcA p).toNat := by
  obtain rfl | rfl := two hp <;> exact word hd (by decide +kernel)

/-- A row's bytes are `0`. -/
theorem row_zero {p i : Nat} (hp : p < 2) (hi : i < 24) : d.get? (srcA p + BitVec.ofNat 64 i) = some 0 := by
  have h := hd (srcA p, 24, List.replicate 24 0) (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, List.mem_range.mpr hp, List.mem_cons_of_mem _ List.mem_cons_self⟩))
  have := h i (by rw [List.length_replicate]; exact hi)
  rwa [List.getElem_replicate] at this

theorem row_word {p o : Nat} (hp : p < 2) (ho : o + 4 ≤ 24) : ProverAsm.Runtime.WordAt d (srcA p + BitVec.ofNat 64 o) 4 0 :=
  wordAt_of_digits (by decide) fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, row_zero hd hp (by omega), Nat.zero_div]
    rfl

theorem off_word {p : Nat} (hp : p < 2) : ProverAsm.Runtime.WordAt d (opA p) 4 p := by
  have h := hd (opA p, 4, [UInt8.ofNat p, 0, 0, 0]) (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, List.mem_range.mpr hp, List.mem_cons_self⟩))
  refine wordAt_of_digits (by omega) fun i hi ↦ (h i hi).trans (congrArg some ?_)
  obtain rfl | rfl := two hp
  all_goals
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    all_goals rfl

/-- **The rows**, as the dispatch reads them. -/
theorem src_row {p : Nat} (hp : p < 2) : SrcRow .drow (QA .xor) 0 (fun p _ ↦ srcA p) bytesA d p 0 0 := by
  have e : srcA p + BitVec.ofNat 64 (RowKind.drow.size * 0) = srcA p := BitVec.add_zero _
  refine ⟨0, 0, p, ?_, ?_, Nat.one_pos, ?_, fun b hb ↦ ?_⟩
  · dsimp only
    rw [e]
    exact row_word hd (o := 0) hp (by decide)
  · dsimp only
    rw [e]
    exact row_word hd (o := 20) hp (by decide)
  · show ProverAsm.Runtime.WordAt d (opA p + 0#64) 4 p
    rw [BitVec.add_zero]
    exact off_word hd hp
  · dsimp only
    rw [e, rows_before p hp, row_zero hd hp hb, Nat.zero_add, Nat.add_zero]
    have hb : b < 24 := hb
    by_cases h : 20 ≤ b
    · rw [ite_eq_left (show RowKind.drow.brOff ≤ b ∧ b < RowKind.drow.brOff + 4 from ⟨h, hb⟩)]
      exact bytes_read p hp b hb h
    · rw [ite_eq_right (show ¬ (RowKind.drow.brOff ≤ b ∧ b < RowKind.drow.brOff + 4) from fun h' ↦ h h'.1)]
      exact bytes_zero p hp b (by omega)

theorem parts_at : ∀ tb : Tbl, PartsAt tb.H (QA tb) d := fun tb ↦ by
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp c hc ↦ ?_⟩
  · obtain rfl | rfl := two hp <;> cases tb <;> exact word hd (by decide +kernel)
  · obtain rfl | rfl := two hp <;> cases tb <;> exact word hd (by decide +kernel)
  · obtain rfl | rfl := two hp <;> cases tb <;> exact word hd (by decide +kernel)
  · obtain rfl | rfl := two hp <;> cases tb <;> exact word hd (by decide +kernel)
  · obtain rfl | rfl := two hp <;> cases tb <;> exact word hd (by decide +kernel)
  · obtain ⟨rfl, rfl⟩ := nc_one hc
    obtain rfl | rfl := two hp <;> exact word hd (by decide +kernel)

end

theorem parts_fit : ∀ tb : Tbl, PartsFit tb.H (QA tb) 0 := fun tb ↦ by
  refine ⟨(by unfold NoWrap; decide : NoWrap hP 56), fun p hp ↦ ?_, fun p hp ↦ ?_, ?_, ?_⟩
  · unfold NoWrap
    obtain rfl | rfl := two hp <;> cases tb <;> decide
  · unfold NoWrap
    obtain rfl | rfl := two hp <;> cases tb <;> decide
  · cases tb <;> decide
  · cases tb <;> decide

theorem rows_lt : ∀ tb : Tbl, 0 + (QA tb).rowsBefore 2 0 < 2 ^ 62 := fun tb ↦ by cases tb <;> decide

/-- The parts' data is in the block. -/
theorem in_blk : InBlock blk hP 48 ∧ (∀ p < 2, InBlock blk ((QA .xor).ent p) 24) ∧ (∀ tb : Tbl, ∀ p < 2, InBlock blk (rsA p + BitVec.ofNat 64 (tb.H + 8)) 16) ∧ (∀ p < 2, InBlock blk ((QA .xor).vec p 0 + 8#64) 16) ∧ (∀ p < 2, InBlock blk (srcA p) 24) ∧
    ∀ p < 2, InBlock blk (opA p) 4 := by
  unfold InBlock
  refine ⟨by decide, by decide, fun tb p hp ↦ ?_, by decide, by decide, by decide⟩
  obtain rfl | rfl := two hp <;> cases tb <;> decide

theorem regs_place : ∀ r ∈ [(aS, 192), blk], ((0x20000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000) ∨ ∃ b ∈ [blk], Within r b) ∧ (r.1.toNat + r.2 ≤ 0x20020000 ∨ 0x21300008 + 8 ≤ r.1.toNat) := by
  unfold Within
  decide

theorem regs_apart : [(aS, 192), blk].Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  unfold Apart
  decide

section
variable [Kraken.Labels] {G C : Label → Nat} {σ : RtState} {d : DataMem} {q : BitVec 64} {S : Nat}

theorem regs_eq [End] : (callA C σ).regs = [(aS, 192), (itT, 1), blk] := rfl

omit [Kraken.Labels] in
/-- A byte of a region below `2 ^ 64`. -/
theorem rg {a : BitVec 64} {n : Nat} (h : InRange a n q) (ha : a.toNat + n < 2 ^ 64) : a.toNat ≤ q.toNat ∧ q.toNat < a.toNat + n :=
  (NativeRustcX64.Sym.inRange_iff (by omega)).mp h

omit [Kraken.Labels] in
theorem hdr_at {tb : Tbl} (h : InRange (aS + BitVec.ofNat 64 tb.H) 32 q) : 0x20010000 ≤ q.toNat ∧ q.toNat < 0x200100C0 := by
  cases tb <;> exact (fun h ↦ ⟨Nat.le_trans (by decide) h.1, Nat.lt_of_lt_of_le h.2 (by decide)⟩) (rg h (by decide))

omit [Kraken.Labels] in
theorem stack_at (hS : S ≤ 0x120000) : StackAt (mA d) S 0x20020000 0x21300008 := ⟨rfl, by omega, by decide, by decide⟩

omit [Kraken.Labels] in
theorem stack_rg (hS : S ≤ 0x120000) (h : scratchRet (mA d) S q) : 0x20020000 ≤ q.toNat ∧ q.toNat < 0x21300010 := by
  have h : (q - (0x21300008#64 - BitVec.ofNat 64 S)).toNat < S + 8 := h
  bv_omega

section
variable (hF : HostFacts G C)
include hF

/-- A vtable's `call` slot. -/
theorem vt_at {tb : Tbl} (h : InRange (tb.vt + BitVec.ofNat 64 vtableCall) 8 q) : Win tb.vtLabel q := win_of hF (slot_label (vt_slot tb)) (by decide) h

theorem vt_calm {tb : Tbl} (h : InRange (tb.vt + BitVec.ofNat 64 vtableCall) 8 q) : ¬ Busy q :=
  busy_win (slots_calm _ (vt_slot tb)) (vt_at hF h) (win_low hF (vt_at hF h)).2

theorem tlsld_at (h : InRange (addrOf inTaskTlsld) 16 q) : Win inTaskTlsIndexLabel q := win_of0 hF (tls_label inTask_index) (by decide) h

theorem tlsld_calm (h : InRange (addrOf inTaskTlsld) 16 q) : ¬ Busy q :=
  busy_win (tls_calm _ inTask_index) (tlsld_at hF h) (win_low hF (tlsld_at hF h)).2

theorem stat_at (h : ProverX64V3Clmul.Runtime.Statics q) : 0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000 := by
  obtain ⟨m1, m2, m3⟩ := dispatch_mem
  have key : ∃ s ∈ busyStatics, Win s.1 q := by
    rcases h with h | h | h
    · exact static_win hF m1 (Nat.lt_of_lt_of_le h (by decide))
    · exact static_win hF m2 (Nat.lt_of_lt_of_le h (by decide))
    · exact static_win hF m3 h
  obtain ⟨s, -, h⟩ := key
  exact win_low hF h

end

theorem cell_at (h : InRange cellW 8 q) : InRange (tbE 0 + addrOf workerIdDtpoffLabel) 8 q := by
  rwa [show cellW = tbE 0 + addrOf workerIdDtpoffLabel from congrArg (· + addrOf workerIdDtpoffLabel) tb_eq] at h

/-- The scratches' bytes. -/
theorem scr_at (hT : ThreadFacts C) {i : Nat} (h : InScratch (scratchCell (tbE i) (C scratchDtpoffLabel)) (lines i) q) : InRange (tbE i + addrOf scratchDtpoffLabel) scratchCellBytes q := by
  rcases h with h | h
  · rwa [cell_eq hT i] at h
  · exact absurd h (no_line (i := i))

variable [End]

/-- **The bytes in no live block of which the call speaks.** -/
theorem fixed_at (hF : HostFacts G C) (hT : ThreadFacts C) (h : (callA C σ).Fixed d q ∨ (callA C σ).Cells q) : Spot q := by
  unfold Spot
  rcases h with (⟨tb, h | h⟩ | h | h | h | h) | ⟨-, i, hi, h⟩
  · have := hdr_at h
    omega
  · have := win_low hF (vt_at hF h)
    omega
  · have := stat_at hF h
    omega
  · obtain rfl : q = itT := byte_one h
    have := it_at hT
    omega
  · have := local_block hT (i := 0) (by decide) worker_mem (cell_at h)
    omega
  · have := win_low hF (tlsld_at hF h)
    omega
  · have := local_block hT hi scratch_mem (scr_at hT (.inl h))
    omega

section
variable (H : Grown G C σ d [blk]) (hF : HostFacts G C)
include H

theorem not_live (h : Spot q ∨ (0x20000000 ≤ q.toNat ∧ q.toNat < 0x40001000)) : ¬ InLive σ q := fun ⟨b, hb, hq⟩ ↦ by
  unfold Spot at h
  rcases (H.live b).1 hb with hb | hb
  · obtain rfl := List.mem_singleton.1 hb
    have := rg hq (by decide)
    have e : blk.1.toNat = 0x10000520 := rfl
    have e' : blk.2 = 560 := rfl
    omega
  · have := live_at hb hq
    omega

theorem spot_own (h : Spot q) : ¬ σ.own q := fun ho ↦ by
  unfold Spot at h
  have := own_at (H.own (by omega) ho)
  omega

theorem spot_some (h : Spot q) : (d.get? q).isSome := H.some q (by unfold Spot at h; omega)

theorem pool_rg (h : PoolMem pE wE 2 d q) : (0x10000080 ≤ q.toNat ∧ q.toNat < 0x10000300) ∨ (0x10000310 ≤ q.toNat ∧ q.toNat < 0x10000340) := pool_at empty_data (H.pool_back h)

include hF

omit H [End] in
theorem spot_got (h : Spot q) : GotApart q 1 := got_free hF fun p hp ↦ by
  obtain rfl := byte_one hp
  unfold Spot at h
  omega

/-- **This thread.** -/
theorem pub_two (hT : ThreadFacts C) (hi : S ≤ 0x120000) : PubPre 2 itT cellW 0 σ d := by
  have hr := H.ready hF hT
  have hs := H.shared (m := mA d) (S := S) (L := []) (ts := []) hF hT rfl (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) (stack_at hi)
  have ht := it_at hT
  exact {
    topo := hr.1.1
    inTask := H.inTask hF hT
    cellW := hr.1.2.2.1
    w0 := by decide
    topoNw := hs.2.1
    poolNw := hs.2.2.1
    panicNw := by
      have := (panic_low hF).1
      unfold NoWrap
      omega
    itStatics := fun h ↦ by
      have := stat_at hF h
      omega
    itCell := fun h ↦ local_ne hT (i := 0) (j := 0) (by decide) (by decide) worker_mem inTask_mem (Ne.symm (locals_diff _ List.mem_cons_self).2) (cell_at h) (it_self (by decide))
    itOwn := spot_own H (by unfold Spot; omega)
    itGot := spot_got hF (by unfold Spot; omega) }

/-- **The pool, as each of the six dispatches asks.** -/
theorem entry_two {rt : Runtime} (hT : ThreadFacts C) (hi : rt.Inv σ d) (hS : S ≤ 0x120000) (tb : Tbl) :
    EntryOk rt S σ 2 pE wE cellW (scW C) (callA C σ).regs tb.vt (mA d) := by
  have hs : StackAt (mA d) S 0x20020000 0x21300008 := stack_at hS
  have hr : HeapRegs σ [(aS, 192), blk] 0x20020000 0x21300008 := H.regs hF regs_place regs_apart
  have hc : ∀ r ∈ (callA C σ).regs, (∀ q, InRange r.1 r.2 q → CalmAt σ q) ∨ r = (itT, 1) := fun r h ↦ by
    rw [regs_eq] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact .inl (hr.calm _ List.mem_cons_self)
    · exact .inr rfl
    · exact .inl (hr.calm _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have off : ∀ r ∈ (callA C σ).regs, ∀ q, InRange r.1 r.2 q → 0x10000000 ≤ q.toNat ∧ ¬ scratchRet (mA d) S q := fun r h q hq ↦ by
    rw [regs_eq] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · have h1 := rg hq (by decide)
      have e : aS.toNat = 0x20010000 := rfl
      dsimp only at h1
      exact ⟨by omega, fun h ↦ by have := stack_rg hS h; omega⟩
    · obtain rfl : q = itT := byte_one hq
      have h1 := it_at hT
      exact ⟨by omega, fun h ↦ by have := stack_rg hS h; omega⟩
    · have h1 := rg hq (by decide)
      have e : hP.toNat = 0x10000520 := rfl
      dsimp only at h1
      exact ⟨by omega, fun h ↦ by have := stack_rg hS h; omega⟩
  have scr : ∀ q, InRegions ((scW C).regions 2) q → ¬ scratchRet (mA d) S q := fun q ⟨r, h, hq⟩ hx ↦ by
    obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp h
    have h1 := local_block hT (List.mem_range.mp hi) scratch_mem (scr_at hT (by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact .inl hq
      · obtain rfl := List.mem_singleton.mp hr
        exact .inr hq))
    have := stack_rg hS hx
    omega
  refine ⟨H.rtPre hF hi rfl hs, H.ready hF hT, H.shared hF hT rfl (fun r h ↦ (hc r h).imp_right .inl) (fun _ h ↦ absurd h List.not_mem_nil) hs, scr, fun q ⟨r, h, hq⟩ ↦ ⟨(off r h q hq).2, ?_⟩,
    fun _ q hq ⟨r, h, hx⟩ ↦ ?_, fun q hq ↦ ?_⟩
  · refine got_free hF fun p hp ↦ ?_
    obtain rfl := byte_one hp
    have := (off r h _ hq).1
    omega
  · obtain ⟨r0, h0, h1⟩ := ro_fixed hq
    have := (fixed_off hF h0 h1).1
    have := (off r h q hx).1
    omega
  · have h1 := win_low hF (vt_at hF hq)
    have hsp : Spot q := .inl h1
    refine ⟨spot_some H hsp, spot_own H hsp, fun h ↦ by have := stack_rg hS h; omega, fun ⟨r, h, hx⟩ ↦ ?_⟩
    rcases List.mem_append.mp h with h | h
    · exact vt_calm hF hq (scratch_busy hT ⟨r, h, hx⟩)
    · have := (off r h q hx).1
      omega

/-- **`AppendCallSite` holds at this state**, with two threads, for each runtime whose invariant holds there. -/
theorem append_site_at {rt : Runtime} {Sw Sd : Nat} (hd : ∀ e ∈ esA, HoldsAt d e.1 e.2.2) (hT : ThreadFacts C) (hi : rt.Inv σ d) (hS : S ≤ 0x100000) (hw : Sw ≤ S) (hsd : Sd + drainFrame ≤ S) :
    AppendCallSite rt S Sw Sd (callA C σ) (mA d) := by
  have hS' : S + 224 ≤ 0x120000 := by omega
  have E := fun tb ↦ entry_two H hF hT hi hS' tb
  have hr := (E .xor).ready
  have low : ∀ {q}, InRange blk.1 blk.2 q → 0x10000520 ≤ q.toNat ∧ q.toNat < 0x10000750 := fun h ↦ rg h (by decide)
  have sub : ∀ {a : BitVec 64} {n : Nat} {q : BitVec 64}, InBlock blk a n → InRange a n q → 4744 ≤ q.toNat := fun {a n q} h hq ↦ by
    have h1 : 0x10000520 ≤ a.toNat := h.1
    have h2 : a.toNat + n ≤ 0x10000750 := h.2
    have := rg hq (by omega)
    omega
  have got : ∀ {q : BitVec 64}, 4744 ≤ q.toNat → GotApart q 1 := fun h ↦ got_free hF fun p hp ↦ by
    obtain rfl := byte_one hp
    exact h
  obtain ⟨b0, b5, b1, b2, b3, b4⟩ := in_blk
  have late : ∀ {q}, LateMem σ 2 tbE q → Busy q := fun h ↦ late_busy hF hT (lateMem_same H.threads h)
  refine { toAppendCallPre := ?_, entry := fun _ tb ↦ E tb, tb0 := fun _ ↦ rfl, lateVt := fun _ tb i hi h ↦ vt_calm hF (ProverAsm.Runtime.inRange_add hi) (late h),
           lateTls := fun _ i hi h ↦ tlsld_calm hF (ProverAsm.Runtime.inRange_add hi) (late h) }
  exact {
    rsp := rfl
    rdi := rfl
    rsi := rfl
    rdx := rfl
    df := ⟨(by decide : (0x21300008#64).toNat % 16 = 8), rfl⟩
    P64 := (by decide : 2 < 2 ^ 64)
    frameLo := Nat.le_trans (Nat.add_le_add_right hS 8) (by decide : 0x100000 + 8 ≤ (0x212FFF30#64).toNat)
    frameHi := (by decide : (0x212FFF30#64).toNat + 224 ≤ 2 ^ 64)
    align := (by decide : (0x212FFF30#64).toNat % 16 = 0)
    got := got_free hF fun q h ↦ by
      have h : (q - (0x212FFF30#64 - BitVec.ofNat 64 (S + 8))).toNat < S + 184 := h
      bv_omega
    sw := hw
    sd := hsd
    pre := (E .xor).rt
    stackLive := fun q hq ↦ not_live H (.inr (by have := stack_rg hS' hq; omega))
    sfNw := (by unfold NoWrap; decide : NoWrap aS 192)
    vec := fun tb ↦ ⟨(self_at hd tb).1, (self_at hd tb).2.1⟩
    clen := fun tb ↦ (self_at hd tb).2.2.1
    len := fun tb ↦ (self_at hd tb).2.2.2
    c0cap := fun _ ↦ Nat.zero_le _
    cap63 := fun _ ↦ (by decide : 24 * (0#64).toNat < 2 ^ 63)
    c0le := fun _ ↦ Nat.zero_le _
    ptrs := fun _ c hc ↦ absurd hc (Nat.not_lt_zero c)
    parts := parts_at hd
    fit := parts_fit
    rowsLt := rows_lt
    srcW := fun tb p hp c hc ↦ by
      obtain ⟨rfl, rfl⟩ := nc_one hc
      exact src_ptr hd hp
    rows := fun tb p hp c hc j hj ↦ by
      obtain ⟨rfl, rfl⟩ := nc_one hc
      obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
      exact src_row hd hp
    live := fun b hb ↦ by
      obtain rfl : b = blk := List.mem_singleton.1 hb
      exact ⟨(H.live _).2 (.inl List.mem_cons_self), by decide⟩
    sfApart := fun _ _ _ b hb ↦ absurd hb List.not_mem_nil
    chunkNe := fun _ c hc ↦ absurd hc (Nat.not_lt_zero c)
    bpOther := fun _ _ h ↦ absurd h List.not_mem_nil
    entB := fun _ ↦ ⟨blk, List.mem_cons_self, b0⟩
    rsB := fun tb p hp ↦ ⟨blk, List.mem_cons_self, b1 tb p hp⟩
    vecB := fun tb p hp c hc ↦ by
      obtain ⟨rfl, rfl⟩ := nc_one hc
      exact ⟨blk, List.mem_cons_self, b2 p hp⟩
    srcB := fun tb p hp c hc ↦ by
      obtain ⟨rfl, rfl⟩ := nc_one hc
      exact ⟨blk, List.mem_cons_self, b3 p hp⟩
    offsB := fun tb p hp c hc ↦ ⟨blk, List.mem_cons_self, b4 p hp⟩
    fixed := fun q h ↦ by
      have h := fixed_at hF hT h
      refine ⟨spot_some H h, spot_own H h, not_live H (.inl h), fun hx ↦ ?_, spot_got hF h⟩
      have := stack_rg hS' hx
      unfold Spot at h
      omega
    hdrApart := fun tb q h ↦ by
      have h := hdr_at h
      refine ⟨fun ⟨t, hx⟩ ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_⟩
      · have := win_low hF (vt_at hF hx)
        omega
      · have := stat_at hF hx
        omega
      · obtain rfl : q = itT := byte_one hx
        have := it_at hT
        omega
      · have := local_block hT (i := 0) (by decide) worker_mem (cell_at hx)
        omega
      · have := win_low hF (tlsld_at hF hx)
        omega
      · have := pool_rg H hx.2
        omega
    scrApart := fun q ⟨_, i, hi, h⟩ hx ↦ by
      have h := scr_at hT h
      have h1 := local_block hT hi scratch_mem h
      rcases hx with ⟨tb, hx | hx⟩ | hx | hx | hx | hx
      · have := hdr_at hx
        omega
      · have := win_low hF (vt_at hF hx)
        omega
      · have := stat_at hF hx
        omega
      · obtain rfl : q = itT := byte_one hx
        exact local_ne hT hi (j := 0) (by decide) scratch_mem inTask_mem (Ne.symm (locals_diff _ List.mem_cons_self).1) h (it_self (by decide))
      · exact local_ne hT hi (j := 0) (by decide) scratch_mem worker_mem (by decide) h (cell_at hx)
      · have := win_low hF (tlsld_at hF hx)
        omega
    scrPool := fun q ⟨_, i, hi, h⟩ hx ↦ by
      have h1 := local_block hT hi scratch_mem (scr_at hT h)
      have := pool_rg H hx.2
      omega
    linesB := fun _ i _ h ↦ by
      have h : ((0x40#64, 0) : BitVec 64 × Nat) ∈ [blk] := h
      exact absurd h (by decide)
    pub := pub_two H hF hT hS'
    tlt := (by decide : 2 < 2 ^ 64)
    vt := fun tb ↦ (H.slot hF (vt_slot tb)).1
    vtNw := fun tb ↦ by
      have h : (addrOf tb.vtLabel).toNat + (vtableCall + 8) ≤ 0x5000000 := (read_obj hF (slot_label (vt_slot tb)) (slots_calm _ (vt_slot tb)) (n := vtableCall + 8) (by decide)).2.1
      exact Nat.le_trans h (by decide)
    vtIt := fun tb i hi h ↦ by
      have h1 := win_low hF (vt_at hF (tb := tb) (ProverAsm.Runtime.inRange_add hi))
      have h : tb.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i = itT := byte_one h
      rw [h] at h1
      have := it_at hT
      omega
    xtlsNw := by
      have h : (addrOf inTaskTlsIndexLabel).toNat + 16 ≤ 0x5000000 := (read_obj hF (tls_label inTask_index) (tls_calm _ inTask_index) (n := 16) (by decide)).2.1
      exact Nat.le_trans h (by decide)
    xtlsOff := (H.index hF inTask_index).2.2
    pool := hr.1.2.1
    poolVt := fun _ tb i hi h ↦ by
      have := pool_rg H h
      have := win_low hF (vt_at hF (tb := tb) (ProverAsm.Runtime.inRange_add hi))
      omega
    poolBlk := fun _ q hq ↦ by
      have h0 := pool_rg H hq
      obtain ⟨l1, l2, l3, -⟩ := hr.1.2.2.2.2.2.2.1 (Nat.le_refl 2)
      have key : ∀ {b : BitVec 64 × Nat}, b ∈ σ.live → InRange b.1 b.2 q → ∃ b ∈ σ.live, InRange b.1 b.2 q ∧ b ∉ [blk] := fun {b} hb h ↦ ⟨b, hb, h, fun hm ↦ by
        obtain rfl := List.mem_singleton.1 hm
        have := low h
        omega⟩
      obtain ⟨-, h | h | ⟨i, hi, ho, h⟩⟩ := hq
      · exact key l1 h
      · exact key l2 h
      · exact key (l3 i hi ho).1 (BarFix.sub h (show threadParker + 4 ≤ threadBytes by decide) (show threadBytes ≤ 2 ^ 32 by decide))
    scratch := fun _ ↦ hr.1.2.2.2.1
    fpGot := fun tb q h ↦ by
      rcases h with (⟨p, hp, h⟩ | ⟨p, hp, h⟩ | ⟨p, hp, c, hc, h⟩) | h | ⟨c, hc, -⟩ | ⟨p, hp, c, hc, h⟩ | h | h | h
      · exact got (sub (b5 p hp) h)
      · exact got (sub (b1 tb p hp) h)
      · obtain ⟨rfl, rfl⟩ := nc_one hc
        refine got (sub (b2 p hp) ?_)
        have h : InRange (cpA p + BitVec.ofNat 64 (24 * 0) + 16#64) 8 q := h
        show InRange (cpA p + BitVec.ofNat 64 (24 * 0) + 8#64) 16 q
        unfold InRange at h ⊢
        bv_omega
      · have := hdr_at h
        exact got (by omega)
      · exact absurd hc (Nat.not_lt_zero c)
      · obtain ⟨rfl, rfl⟩ := nc_one hc
        rcases h with h | h | h
        · exact got (sub (b2 p hp) h)
        · exact got (sub (b3 p hp) h)
        · exact got (sub (b4 p hp) h)
      · have := stat_at hF h
        exact got (by omega)
      · have := local_block hT (i := 0) (by decide) worker_mem (cell_at h)
        exact got (by omega)
      · have := win_low hF (vt_at hF h)
        exact got (by omega)
    chunkInj := fun _ c _ hc ↦ absurd hc (Nat.not_lt_zero c) }

omit H in
/-- **The state exists**, and the library's invariant holds there. -/
theorem state_two : ∃ σ d h, Grown G C σ d [blk] ∧ HeapInv σ d h ∧ ∀ e ∈ esA, HoldsAt d e.1 e.2.2 := by
  obtain ⟨σ, d, H, hi, hd⟩ := grown hF blocks_ok.1 blocks_ok.2 (es := esA) es_len (by rw [lay_eq]; exact lay_ok) fun e he ↦ by
    rw [blocks_eq]
    exact lay_place (e.1, e.2.1) (lay_eq ▸ List.mem_map.mpr ⟨e, he, rfl⟩)
  rw [blocks_eq] at H
  exact ⟨σ, d, _, H, hi, hd⟩

end

end

end

#guard_axioms append_site_at
#guard_axioms state_two

end ProverAsm.Witness.AppendTwo
