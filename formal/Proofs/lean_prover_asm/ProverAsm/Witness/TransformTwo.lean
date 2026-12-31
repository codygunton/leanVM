module

public import ProverAsm.Witness.CallState
public import ProverAsm.Witness.RetSink
public import ProverAsm.Contract.Prove.ImageTransform
public import ProverAsm.Contract.Commit.Layout
public import ProverAsm.Commit.X64.RegionsRo
import ProverAsm.Heavy

/-!
# `transform`'s preconditions with two threads, a gathered pass, a deep pass, a live heap block and a real stack

`transform_preOnce_two`: `TransformPreOnce InHole` in one state, on each host with the facts of `HostFacts` and
`ThreadFacts` whose program has a `ret`, for each stack of at most `65536` bytes. That is more than the commitment gives
`transform` (`transformStack` of 64 bytes is 38216).

- The pool has two threads, and one of them has not started. So the clauses on the workers' memory (`LateMem`,
  `ThreadRo`) speak of real bytes.
- The transform has `2 ^ 8` rows of `4096` lanes from layer `1`. The plan (`plan_two`) starts the deep pass at layer
  `3`. So a gathered pass runs the layers `1` and `2`, and a deep pass runs `3` to `7`, on eight blocks of 32 rows.
- The sink's job has the 8 bytes at `aJ`, and a heap of one live block of 64 bytes (`qT`).
- The sink's code is a `ret` of the host's program (`RetSink.lean`), so no premise on the sink is left open.

`transform_sink_two` has what `TransformSpecOnce` asks of the sink beside the precondition.
-/

namespace ProverAsm.Witness.TwoState

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime XmssAsm.Witness
open ProverAsm.Runtime.LibcWitness (wrt rgN rgN')
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.Commit (Ent w zs LayOk usizeAt_of)
open ProverAsm.Witness.RetSink
open ProverAsm.Statement (TablesAt tableRegions RodataSafe)
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit

@[expose] public section

/-! ## The call -/

/-- The arguments: `2 ^ 8` rows of `4096` lanes from layer `1`, a message of one lane, all rows in the window. -/
def aT (e : Int64) : TransformArgs :=
  ⟨8, 0x20001000#64, 0x21000000#64, 4096, 0, 256, 1, 0x20002000#64, 0x20003000#64, zs 128, 1,
    retSink 0x20005000#64 0x20006000#64 e⟩

/-- Its data: the window's record, the source's, the message, the sink's `call` slot, the table with its buffers, and
the return address with the stack argument. -/
def esT (e : Int64) : List Ent := [
  (0x20001000#64, 8, w 0x21000000), (off 0x20001000#64 8, 8, w 1048576), (off 0x20001000#64 16, 8, w 4096),
  (off 0x20001000#64 24, 8, w 0), (off 0x20001000#64 32, 8, w 0),
  (0x20002000#64, 8, w 3), (off 0x20002000#64 8, 8, w 0x20003000), (off 0x20002000#64 16, 8, w 128),
  (off 0x20002000#64 24, 8, w 1),
  (0x20003000#64, 1024, (zs 128).flatMap K.toBytes),
  (0x20006000#64 + BitVec.ofNat 64 vtableCall, 8, LeanVM.Protocol.KeccakHash.wordBytes e.toUInt64),
  (0x20010000#64, 8, w 36), (off 0x20010000#64 8, 8, w 0x20011000), (off 0x20010000#64 16, 8, w 36),
  (off 0x20010000#64 24, 8, w 8), (off (off 0x20010000#64 24) 8, 8, w 0x20020000),
  (off (off 0x20010000#64 24) 16, 8, w 8),
  (0x20011000#64, 288, (nttEvals 8).flatMap K.toBytes), (0x20020000#64, 49152, (nttTables 8).flatMap K.toBytes),
  (0x20100008#64, 8, w 0), (off 0x20100008#64 8, 8, w 0x20006000)]

/-- Their places. -/
def layT : List (BitVec 64 × Nat) := [
  (0x20001000#64, 8), (off 0x20001000#64 8, 8), (off 0x20001000#64 16, 8), (off 0x20001000#64 24, 8),
  (off 0x20001000#64 32, 8), (0x20002000#64, 8), (off 0x20002000#64 8, 8), (off 0x20002000#64 16, 8),
  (off 0x20002000#64 24, 8), (0x20003000#64, 1024), (0x20006000#64 + BitVec.ofNat 64 vtableCall, 8),
  (0x20010000#64, 8), (off 0x20010000#64 8, 8), (off 0x20010000#64 16, 8), (off 0x20010000#64 24, 8),
  (off (off 0x20010000#64 24) 8, 8), (off (off 0x20010000#64 24) 16, 8), (0x20011000#64, 288),
  (0x20020000#64, 49152), (0x20100008#64, 8), (off 0x20100008#64 8, 8)]

/-- The regions of the arguments. -/
def rsT : List (BitVec 64 × Nat) := [
  (0x20004000#64, 48), (0x20001000#64, 40), (0x21000000#64, 8388608), (0x20002000#64, 32), (0x20003000#64, 1024),
  (0x20010000#64, 48), (0x20011000#64, 288), (0x20020000#64, 49152)]

/-- The tables as parts of the image. -/
def tabParts (ts : List (Label × List UInt8)) : List (Label × Nat × Nat) := ts.map fun t ↦ (t.1, 0, t.2.length)

/-- The sink's 8 bytes. -/
abbrev aJ : BitVec 64 := 0x20007000#64

section
variable [Kraken.Labels] [End]

/-- **The entry.** -/
def mT (G C : Label → Nat) (e : Int64) : MachineData where
  regs := { rsp := 0x20100008, rdi := 0x20004000, rsi := 0x20010000, rdx := 0x20001000, rcx := 1, r8 := 0x20002000,
            r9 := 0x20005000 }
  dmem := dT G C (esT e)

/-- The memory that the runtime could hand out at the entry: the job's `Fresh`. -/
def FT (C : Label → Nat) (d : DataMem) (q : BitVec 64) : Prop := RtMem sT 2 (scW C).lines d q

/-- **The sink's job.** -/
abbrev jT (G C : Label → Nat) (e : Int64) : SinkJob := retJob aJ (FT C (dT G C (esT e)))

/-- Its heap: one live block. -/
abbrev HT : DataMem → List (BitVec 64 × Nat) := retH (qT, 64)

end

end

public section

/-! ## The plan -/

/-- **The plan has a gathered pass and a deep pass**, with two threads: the transform starts at layer `1`, the deep pass
at `3`, and there are `8` layers. -/
theorem plan_two (e : Int64) : (aT e).start < planDeepStart 2 (aT e).N (aT e).numNtts (aT e).start ∧
    planDeepStart 2 (aT e).N (aT e).numNtts (aT e).start < (aT e).N ∧ (aT e).blockLog 2 = 5 := by
  have h : planDeepStart 2 8 4096 1 = 3 := by decide +kernel
  have h' : chosenLog 2 8 4096 1 = 5 := by decide +kernel
  refine ⟨?_, ?_, h'⟩
  · show 1 < planDeepStart 2 8 4096 1
    omega
  · show planDeepStart 2 8 4096 1 < 8
    omega

theorem length_evals : (nttEvals 8).length = 36 := by
  simp only [nttEvals, evalRow, List.length_flatMap, List.length_map, List.length_range]
  decide

theorem lay_eq (e : Int64) : (esT e).map (fun e ↦ (e.1, e.2.1)) = layT := rfl

theorem data_two (e : Int64) : Data (esT e) where
  len := by
    unfold esT
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, NativeRustc.length_wordBytes,
      ProverAsm.Contract.Commit.length_flatMap_toBytes, ProverAsm.Contract.Commit.length_nttTables, length_evals,
      List.length_replicate]
    decide
  lay := by
    rw [lay_eq]
    decide +kernel
  area x hx := by
    have h : ∀ r ∈ layT, 0x20000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000 := by decide +kernel
    exact h (x.1, x.2.1) (lay_eq e ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)

/-- The window's bytes: 8 MiB. -/
theorem win_bytes (e : Int64) : 8 * ((aT e).windowRows * (aT e).numNtts) = 8388608 := by
  show 8 * (256 * 4096) = 8388608
  decide

/-- A byte of the window's words. -/
theorem win_rg {e : Int64} {q : BitVec 64} (h : InRange (aT e).w (8 * ((aT e).windowRows * (aT e).numNtts)) q) :
    0x21000000 ≤ q.toNat ∧ q.toNat < 0x21800000 := by
  rw [win_bytes] at h
  exact rgN (A := 0x21000000) (n := 8388608) h (by decide)

theorem msg_len (e : Int64) : (aT e).msg.length = 128 := List.length_replicate

theorem regions_two (e : Int64) :
    (aT e).regions 0x20004000#64 0x20010000#64 0x20011000#64 0x20020000#64 = rsT := by
  unfold TransformArgs.regions nttRegions
  rw [show (aT e).N = 8 from rfl, length_evals, win_bytes, msg_len]
  rfl

theorem tab_parts [Kraken.Labels] (ts : List (Label × List UInt8)) :
    tableRegions ts = (tabParts ts).map partOf := by
  unfold tableRegions tabParts
  rw [List.map_map]
  exact List.map_congr_left fun t _ => Prod.ext (BitVec.add_zero _).symm rfl

theorem tables_quiet : (∀ l ∈ transformTables.map (·.1), (∀ s ∈ busyStatics, s.1 ≠ l) ∧ l ∉ roLabels) ∧
    (transformTables.map (·.1)).Nodup := by decide +kernel

theorem vts_quiet : ∀ l ∈ transformVtables.map (·.1), (∀ s ∈ busyStatics, s.1 ≠ l) ∧ l ∉ roLabels := by
  decide +kernel

theorem index_quiet : ∀ l ∈ [inTaskTlsIndexLabel, scratchTlsIndexLabel, passTable], ∀ s ∈ busyStatics, s.1 ≠ l := by
  decide +kernel

/-- The parts of `transform`'s tables are regions of a call. -/
theorem parts_quiet : ∀ p ∈ tabParts transformTables, Quiet p.1 ∧ p.2.1 + p.2.2 ≤ 0x4000 := fun p hp => by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
  have h := tables_quiet.1 t.1 (List.mem_map.mpr ⟨t, ht, rfl⟩)
  have hs : t.2.length ≤ 0x4000 := prove_fits.tables t (transform_mem ht)
  exact ⟨⟨table_label (transform_mem ht), h⟩, by dsimp only; omega⟩

section
variable [Kraken.Labels] {G C : Label → Nat} {e : Int64} {S : Nat}

theorem regs_two (hF : HostFacts G C) : CallRegs (rsT ++ (tabParts transformTables).map partOf) 0x200F0008 0x20100008 :=
  .append hF (area_regs (by decide +kernel) (by unfold Apart; decide +kernel)) (by decide +kernel)
    (parts_regs hF (fun p hp => (parts_quiet p hp).1) (fun p hp => (parts_quiet p hp).2) (by
      unfold tabParts
      rw [List.map_map]
      exact tables_quiet.2) (by decide)) parts_quiet

/-- The `call` slots of `transform`'s vtables. -/
theorem vt_win (hF : HostFacts G C) {v : Label × Label} (hv : v ∈ transformVtables) {q : BitVec 64}
    (h : InRange (addrOf v.1 + BitVec.ofNat 64 vtableCall) 8 q) : Quiet v.1 ∧ Win v.1 q := by
  have hl : v.1 ∈ proveLabels := slot_label (transform_slot hv)
  exact ⟨⟨hl, vts_quiet v.1 (List.mem_map.mpr ⟨v, hv, rfl⟩)⟩, win_of hF hl (prove_fits.slots _ (transform_slot hv)) h⟩

variable [End]

theorem stack_two (hS : S ≤ 65536) : StackAt (mT G C e) S 0x200F0008 0x20100008 where
  rsp := rfl
  room := by omega
  low := by decide
  top := by decide

/-! ## The job's bytes and `Fresh` -/

/-- A byte that is data memory and not the runtime's is not in `Fresh`. -/
theorem not_fresh {q : BitVec 64} (hq : q.toNat < 0x40001000) (ho : ¬ sT.own q) : ¬ FT C (dT G C (esT e)) q := by
  rintro (h | h | ⟨i, -, h⟩)
  · exact ho h
  · have := dT_some (G := G) (C := C) (data_two e) hq
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this
  · exact no_line (i := i) h

theorem area_fresh {q : BitVec 64} (h : Area q) : ¬ FT C (dT G C (esT e)) q := by
  unfold Area at h
  exact not_fresh (by omega) fun ho => by
    have := own_at ho
    omega

theorem low_fresh {q : BitVec 64} (h : q.toNat < 0x5000000) : ¬ FT C (dT G C (esT e)) q :=
  not_fresh (by omega) fun ho => by
    have := own_at ho
    omega

theorem busy_fresh (hF : HostFacts G C) {q : BitVec 64} (h : Busy q) : ¬ FT C (dT G C (esT e)) q := by
  refine not_fresh ?_ (busy_own h fun l h => (win_low hF h).2)
  rcases h with h | h | ⟨s, -, h⟩
  · omega
  · omega
  · have := win_low hF h
    omega

omit [Kraken.Labels] [End] in
theorem job_area {q : BitVec 64} (h : retJ aJ q) : 0x20007000 ≤ q.toNat ∧ q.toNat < 0x20007008 :=
  rgN (A := 0x20007000) (n := 8) h (by decide)

omit [Kraken.Labels] [End] in
theorem heap_block {d : DataMem} {q : BitVec 64} (h : HeapAt HT d q) : 0x100004D0 ≤ q.toNat ∧ q.toNat < 0x10000510 := by
  obtain ⟨b, hb, h⟩ := h
  obtain rfl := List.mem_singleton.mp hb
  exact rgN (A := 0x100004D0) (n := 64) h (by decide)

omit [Kraken.Labels] [End] in
/-- The job's bytes, its heap's with them, by address. -/
theorem job_at {d : DataMem} {q : BitVec 64} (h : JobByte (retJ aJ) HT d q) :
    (0x20007000 ≤ q.toNat ∧ q.toNat < 0x20007008) ∨ (0x100004D0 ≤ q.toNat ∧ q.toNat < 0x10000510) :=
  h.imp job_area heap_block

omit [End] in
theorem job_busy (hF : HostFacts G C) {d : DataMem} {q : BitVec 64} (h : JobByte (retJ aJ) HT d q) : ¬ Busy q :=
  fun hb => by
    have h1 := job_at h
    rcases hb with hb | hb | ⟨s, -, hb⟩
    · omega
    · omega
    · have := win_low hF hb
      omega

theorem job_fresh : ∀ q, retJ aJ q → ¬ FT C (dT G C (esT e)) q := fun q h => by
  have := job_area h
  exact area_fresh (by unfold Area; omega)

omit [End] in
/-- The read-only bytes of the pool's threads and of the vtables are in the windows or in GOT slots. -/
theorem ro_low (hF : HostFacts G C) {q : BitVec 64} (h : dispatchRo 2 q) : q.toNat < 0x5000000 := by
  rcases h with ⟨-, h⟩ | ⟨v, hv, h⟩
  · obtain ⟨r, hr, h⟩ := ro_fixed h
    exact (fixed_off hF hr h).1
  · exact (win_low hF (vt_win hF hv h).2).2

/-! ## The words of the data -/

theorem hold_two (i : Nat) (h : i < 21) : HoldsAt (dT G C (esT e)) ((esT e)[i]'h).1 ((esT e)[i]'h).2.2 :=
  dT_holds (data_two e) _ (List.getElem_mem h)

theorem ntt_two : NttAt (dT G C (esT e)) 0x20010000#64 0x20011000#64 0x20020000#64 8 := by
  refine ⟨⟨⟨36, usizeAt_of (hold_two 11 (by decide)) (by decide), usizeAt_of (hold_two 12 (by decide)) (by decide), ?_,
    ?_, by decide, by decide, by decide⟩, ?_, hold_two 17 (by decide)⟩,
    ⟨8, usizeAt_of (hold_two 14 (by decide)) (by decide), usizeAt_of (hold_two 15 (by decide)) (by decide),
      usizeAt_of (hold_two 16 (by decide)) (by decide), Nat.le_refl _, by decide, by decide, by decide⟩, ?_,
    hold_two 18 (by decide)⟩
  · rw [length_evals]
    exact usizeAt_of (hold_two 13 (by decide)) (by decide)
  · rw [length_evals]
  · unfold NoWrap
    rw [length_evals]
    decide
  · unfold NoWrap
    rw [ProverAsm.Contract.Commit.length_nttTables]
    decide

omit [Kraken.Labels] [End] in
theorem usize_eq {d : DataMem} {a : BitVec 64} {n k : Nat} (h : UsizeAt d a n) (h' : UsizeAt d a k) : n = k := by
  have h1 := ProverAsm.Witness.TranscriptTier.wordAt8 h.2
  have h2 := ProverAsm.Witness.TranscriptTier.wordAt8 h'.2
  have e1 : n.toUInt64.toNat = n := Nat.mod_eq_of_lt h.1
  have e2 : k.toUInt64.toNat = k := Nat.mod_eq_of_lt h'.1
  rw [← e1, ← e2]
  exact h1.2.symm.trans h2.2

/-- The table's buffers are the data's. -/
theorem ntt_one {ev tb : BitVec 64} (h : NttAt (dT G C (esT e)) 0x20010000#64 ev tb 8) :
    ev = 0x20011000#64 ∧ tb = 0x20020000#64 := by
  obtain ⟨⟨⟨_, -, h1, -⟩, -⟩, ⟨_, -, h2, -⟩, -⟩ := h
  obtain ⟨⟨⟨_, -, h1', -⟩, -⟩, ⟨_, -, h2', -⟩, -⟩ := ntt_two (G := G) (C := C) (e := e)
  exact ⟨BitVec.eq_of_toNat_eq (usize_eq h1 h1'), BitVec.eq_of_toNat_eq (usize_eq h2 h2')⟩

/-! ## `TransformPre` -/

theorem map_two {A n : Nat} (h : A + n ≤ 0x40001000) : Mapped (dT G C (esT e)) (BitVec.ofNat 64 A) n :=
  dT_mapped (data_two e) h

/-- The window's record. -/
theorem window_two (e : Int64) : WindowAt (dT G C (esT e)) (aT e).win (aT e).w ((aT e).windowRows * (aT e).numNtts)
    (aT e).numNtts (aT e).firstRow :=
  ⟨usizeAt_of (n := 0x21000000) (hold_two 0 (by decide)) (by decide),
    usizeAt_of (n := 256 * 4096) (hold_two 1 (by decide)) (by decide),
    usizeAt_of (n := 4096) (hold_two 2 (by decide)) (by decide),
    usizeAt_of (n := 0) (hold_two 3 (by decide)) (by decide), map_two (A := 0x20001020) (by decide),
    show 0x21000000 + 8 * (256 * 4096) ≤ 2 ^ 64 by decide, show 0x21000000 % 8 = 0 by decide,
    map_two (A := 0x21000000) (n := 8 * (256 * 4096)) (by decide)⟩

omit [Kraken.Labels] [End] in
theorem retJ_mem {i : Nat} (hi : i < 8) : retJ aJ (aJ + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_add hi

/-- **The trusted precondition**, for each program and each stack of the sink. -/
theorem transform_pre_two (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) (exe : Executable) (Ss : Nat) :
    TransformPre exe (wrt 64) S Ss sT 2 pE wE cellW (scW C) (aT e) (jT G C e) (retJ aJ) HT (mT G C e) := by
  have hD := data_two e
  have hs : StackAt (mT G C e) S 0x200F0008 0x20100008 := stack_two hS
  have hR := regs_two hF
  have hjm : Mapped (dT G C (esT e)) aJ 8 := map_two (A := 0x20007000) (by decide)
  have hwin : ∀ i < 8 * ((aT e).windowRows * (aT e).numNtts), 0x21000000 ≤ (off (aT e).w i).toNat ∧
      (off (aT e).w i).toNat < 0x21800000 := fun i hi => by
    rw [win_bytes] at hi
    have : (off (aT e).w i).toNat = 0x21000000 + i := nat_add (A := 0x21000000) (by omega)
    omega
  have hready : (jT G C e).Ready (aT e).firstRow (aT e).windowRows ((aT e).blockLog 2)
      (blockRows (aT e).N (aT e).start (aT e).numNtts ((aT e).blockLog 2) (aT e).lane) (mT G C e).dmem :=
    ⟨hjm, fun _ _ _ h => h, fun _ _ => hjm⟩
  refine ⟨rfl, show (0x20100008#64).toNat % 16 = 8 by decide, hs.rtPre hF hD rfl, pool_readyT hF hT hD, hready,
    fun q hq hj => ?_, fun i hi hj => ?_, fun _ _ => trivial, hs.tables hF hD rfl fun t ht => transform_mem ht,
    fun v hv => vtables_at hF hD (fun v hv => transform_slot hv) hv, 0x20011000#64, 0x20020000#64, ntt_two, rfl,
    window_two e, rfl, show 1 ≤ 1 by decide, show 1 ≤ 8 by decide, show 8 ≤ 63 by decide, .inl rfl, rfl,
    show 0 + 256 ≤ 2 ^ 8 by decide, rfl, usizeAt_of (n := 3) (hold_two 5 (by decide)) (by decide),
    usizeAt_of (n := 0x20003000) (hold_two 6 (by decide)) (by decide),
    (msg_len e).symm ▸ usizeAt_of (n := 128) (hold_two 7 (by decide)) (by decide),
    usizeAt_of (n := 1) (hold_two 8 (by decide)) (by decide),
    ⟨by rw [msg_len]; exact (show 0x20003000 + 8 * 128 ≤ 2 ^ 64 by decide), hold_two 9 (by decide)⟩, msg_len e,
    show 0 < 1 by decide, show 1 ≤ 4096 by decide, rfl, show (0x20005000#64 : BitVec 64) ≠ 0 by decide,
    map_two (A := 0x20100010) (by decide), ?_, ⟨?_, show 0x20006000 + (vtableCall + 8) ≤ 2 ^ 64 by decide⟩,
    map_two (A := 0x20004000) (by decide),
    ?_, ?_, ?_, rodata_safe hD ?_, ?_, fun q hq hj => job_busy hF (d := (mT G C e).dmem) (.inl hj)
      (reads_busy hF hT hD hq), ?_, fun _ _ _ => rfl, ⟨fun b hb => ?_, fun b hb q hq hsq => ?_⟩, fun i hi b hb hq => ?_,
    fun _ h => h⟩
  · have h1 := hs.inside hq
    have h2 := job_area hj
    omega
  · have h1 := hwin i hi
    have h2 := job_area hj
    omega
  · exact (ProverAsm.Witness.TranscriptTier.wordAt8 (hold_two (G := G) (C := C) (e := e) 20 (by decide))).2
  · exact ProverAsm.Witness.TranscriptTier.wordAt8 (hold_two (G := G) (C := C) (e := e) 10 (by decide))
  · refine ProverAsm.Statement.Commit.X64.RegionsRo.of_regions ?_
    rw [show reg (mT G C e) .rdi = 0x20004000#64 from rfl, show reg (mT G C e) .rsi = 0x20010000#64 from rfl,
      regions_two, tab_parts]
    exact hR.regions hF hs
  · rw [show reg (mT G C e) .rdi = 0x20004000#64 from rfl, show reg (mT G C e) .rsi = 0x20010000#64 from rfl,
      regions_two, tab_parts]
    exact hR.free.scratch hF hT
  · rw [show reg (mT G C e) .rdi = 0x20004000#64 from rfl, show reg (mT G C e) .rsi = 0x20010000#64 from rfl,
      regions_two, tab_parts]
    exact hR.free.panic hF hT hs
  · intro r hr q hq
    rcases List.mem_append.mp hr with hr | hr
    · rw [tab_parts] at hr
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      have := win_low hF (win_of hF (parts_quiet p hp).1.1 (parts_quiet p hp).2 hq)
      omega
    · obtain rfl := List.mem_singleton.mp hr
      have := panic_at hF hq
      omega
  · rw [show reg (mT G C e) .rdi = 0x20004000#64 from rfl, show reg (mT G C e) .rsi = 0x20010000#64 from rfl,
      regions_two, tab_parts]
    exact (hR.free.shared hF hT hD rfl hs).of_none
  · refine ret_admissible (fun _ _ => rfl) job_fresh (fun q hq ⟨i, hi, hc⟩ => ?_)
      (fun q hq => ⟨?_, ?_, fun i hi hc => ?_⟩)
      fun c d d' h hk i h1 h2 => ⟨(h i h1 h2).1, (h i h1 h2).2.1, hk (h i h1 h2).2.2⟩
    · exact job_busy hF (d := (mT G C e).dmem) (.inl hq) (scratch_busy hT ⟨_, List.mem_flatMap.mpr
        ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hc⟩)
    · have := job_area hq
      exact free_own hF (.inl (by unfold Area; omega))
    · have := job_area hq
      exact got_byte hF (by omega)
    · exact job_busy hF (d := (mT G C e).dmem) (.inl hq) (scratch_busy hT (hc.elim
        (fun hc => ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hc⟩)
        fun hc => absurd hc (no_line (i := i))))
  · obtain rfl := List.mem_singleton.mp hb
    refine ⟨block_live, fun q hq => ?_⟩
    have h1 := rgN (A := 0x100004D0) (n := 64) hq (by decide)
    refine ⟨fun ho => ?_, got_byte hF (by omega), fun i hi hc => ?_⟩
    · have := own_at ho
      omega
    · have hc := hc.resolve_right (no_line (i := i))
      have hc : InRange (scratchCell (tbE i) (C scratchDtpoffLabel)) scratchCellBytes q := hc
      rw [cell_eq hT i] at hc
      have := local_block hT hi scratch_mem hc
      omega
  · have h1 := heap_block (d := (mT G C e).dmem) ⟨b, hb, hq⟩
    have h2 := hs.inside hsq
    omega
  · have h1 := heap_block (d := (mT G C e).dmem) ⟨b, hb, hq⟩
    have h2 := hwin i hi
    omega

end

end

#guard_axioms plan_two
#guard_axioms transform_pre_two

end ProverAsm.Witness.TwoState
