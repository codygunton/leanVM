module

public import ProverX64V3Clmul.Ntt.DeepMsg.Site
public import ProverAsm.Witness.TransformTwo
import ProverAsm.Heavy

/-!
# `DeepPass::with_message`'s job: an example of its data

`msg_state`: one memory has all that `MsgAt` asks of the job's data, on each host with the facts of `HostFacts` and `ThreadFacts`. It is the memory of the examples for `transform`, with a pool of two threads, a live heap
block, and the sink's 8 bytes. The transform has `2 ^ 8` rows of 4 lanes, in two tasks of `2 ^ 7` rows.

- `lm = 7`: a task is one replica of the message. The deep pass starts at layer 1.
- `lm = 6`: a task is two replicas. It starts at layer 2.

So the clauses on the job's words and regions contradict neither each other, nor the runtime's state, nor the sink's bytes. The example has no dispatch: the placed code, the pool's facts and the contracts stay premises.
-/

namespace ProverX64V3Clmul.Ntt.DeepMsg

open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open XmssAsm.Witness
open ProverAsm.Statement (TablesAt tableRegions tableAlign)
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs
open ProverAsm.Runtime.LibcWitness (rgN)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve ProverAsm.Witness.WarmProve
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.Commit (Ent w zs LayOk usizeAt_of)
open ProverAsm.Witness.RetSink ProverAsm.Witness.TwoState

set_option Elab.async false

@[expose] public section

/-- The words of the message. -/
def lenX (lm : Nat) : Nat := 2 ^ lm * 4

/-- **The arguments**, for a message of `2 ^ lm` rows and a sink with the code at `e`. -/
def xM (lm : Nat) (e : Int64) : MsgArgs where
  p := ⟨8, 4, 8 - lm, 8 - lm, 1⟩
  lt := 7
  lm := lm
  msg := zs (lenX lm)
  env := 0x20001000#64
  a0 := 0x20002000#64
  out := 0x20002100#64
  a2 := 0x20002200#64
  mp := 0x20003000#64
  ntt := 0x20010000#64
  ev := 0x20011000#64
  tb := 0x20020000#64
  a6 := 0x20002300#64
  a7 := 0x20002400#64
  a8 := 0x20002500#64
  a9 := 0x20002600#64
  a10 := 0x20002700#64
  a11 := 0x20002800#64
  s := retSink 0x20005000#64 0x20006000#64 e

/-- The data: the environment, the words it points to, the message, the sink's `call` slot, the table with its buffers. -/
def esM (lm : Nat) (e : Int64) : List Ent := [
  (0x20001000#64, 8, w 0x20002000), (off 0x20001000#64 8, 8, w 0x20002100), (off 0x20001000#64 16, 8, w 0x20002200),
  (off 0x20001000#64 24, 8, w 0x20003000), (off 0x20001000#64 32, 8, w (lenX lm)), (off 0x20001000#64 40, 8, w 0x20010000),
  (off 0x20001000#64 48, 8, w 0x20002300), (off 0x20001000#64 56, 8, w 0x20002400), (off 0x20001000#64 64, 8, w 0x20002500),
  (off 0x20001000#64 72, 8, w 0x20002600), (off 0x20001000#64 80, 8, w 0x20002700), (off 0x20001000#64 88, 8, w 0x20002800),
  (0x20002000#64, 8, w 512), (off 0x20002100#64 8, 1, [2]), (0x20002200#64, 8, w (lenX lm)),
  (0x20003000#64, 8 * lenX lm, (zs (lenX lm)).flatMap K.toBytes), (0x20002300#64, 8, w 8), (0x20002400#64, 8, w 4),
  (0x20002500#64, 8, w (8 - lm)), (0x20002600#64, 8, w 1), (0x20002700#64, 8, w 0x20005000),
  (off 0x20002700#64 8, 8, w 0x20006000), (0x20002800#64, 8, w 7),
  (0x20006000#64 + BitVec.ofNat 64 vtableCall, 8, LeanVM.Protocol.KeccakHash.wordBytes e.toUInt64),
  (0x20010000#64, 8, w 36), (off 0x20010000#64 8, 8, w 0x20011000), (off 0x20010000#64 16, 8, w 36),
  (off 0x20010000#64 24, 8, w 8), (off (off 0x20010000#64 24) 8, 8, w 0x20020000), (off (off 0x20010000#64 24) 16, 8, w 8),
  (0x20011000#64, 288, (nttEvals 8).flatMap K.toBytes), (0x20020000#64, 49152, (nttTables 8).flatMap K.toBytes)]

/-- Their places. -/
def layM (lm : Nat) : List (BitVec 64 × Nat) := [
  (0x20001000#64, 8), (off 0x20001000#64 8, 8), (off 0x20001000#64 16, 8), (off 0x20001000#64 24, 8), (off 0x20001000#64 32, 8),
  (off 0x20001000#64 40, 8), (off 0x20001000#64 48, 8), (off 0x20001000#64 56, 8), (off 0x20001000#64 64, 8),
  (off 0x20001000#64 72, 8), (off 0x20001000#64 80, 8), (off 0x20001000#64 88, 8), (0x20002000#64, 8), (off 0x20002100#64 8, 1),
  (0x20002200#64, 8), (0x20003000#64, 8 * lenX lm), (0x20002300#64, 8), (0x20002400#64, 8), (0x20002500#64, 8), (0x20002600#64, 8),
  (0x20002700#64, 8), (off 0x20002700#64 8, 8), (0x20002800#64, 8), (0x20006000#64 + BitVec.ofNat 64 vtableCall, 8),
  (0x20010000#64, 8), (off 0x20010000#64 8, 8), (off 0x20010000#64 16, 8), (off 0x20010000#64 24, 8),
  (off (off 0x20010000#64 24) 8, 8), (off (off 0x20010000#64 24) 16, 8), (0x20011000#64, 288), (0x20020000#64, 49152)]

/-- The regions of the data that the claims read. -/
def rsM (lm : Nat) : List (BitVec 64 × Nat) := [
  (0x20001000#64, 96), (0x20002000#64, 8), (0x20002100#64, 16), (0x20002200#64, 8), (0x20003000#64, 8 * lenX lm), (0x20002300#64, 8),
  (0x20002400#64, 8), (0x20002500#64, 8), (0x20002600#64, 8), (0x20002700#64, 16), (0x20002800#64, 8),
  (0x20006000#64 + BitVec.ofNat 64 vtableCall, 8), (0x20010000#64, 48), (0x20011000#64, 288), (0x20020000#64, 49152)]

/-- **What `MsgAt` asks of the job's data** in the memory `d`, where `own`, `cells` and `job` are the runtime's bytes, the scratches' cells and the sink's bytes. -/
structure MsgData [Kraken.Labels] (x : MsgArgs) (d : DataMem) (own cells job : BitVec 64 → Prop) : Prop where
  shape : x.Shape
  words : x.Words d
  nw : ∀ r ∈ x.rs, NoWrap r.1 r.2
  aligned : ∀ t ∈ runLayersTables, (addrOf t.1).toNat % tableAlign t.1 = 0
  dataNe : x.s.data ≠ 0
  msgNe : x.mp ≠ 0
  small : x.need < 2 ^ 55
  rs : ∀ q, x.R q → (d.get? q).isSome ∧ ¬ own q ∧ ¬ cells q ∧ ¬ job q

end

public section

section
variable {lm : Nat} {e : Int64}

theorem lenX_le (h : lm = 6 ∨ lm = 7) : lenX lm ≤ 512 := by rcases h with rfl | rfl <;> decide

theorem shape_msg (h : lm = 6 ∨ lm = 7) : (xM lm e).Shape ∧ (xM lm e).tasks = 2 := by
  have hl : (xM lm e).msg.length = lenX lm := List.length_replicate
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hl, ?_, ?_⟩,
    show 2 ^ (8 - 7) = 2 by decide⟩ <;> rcases h with rfl | rfl <;> simp only [xM] <;> decide

theorem layM_eq : (esM lm e).map (fun e ↦ (e.1, e.2.1)) = layM lm := rfl

theorem data_msg (h : lm = 6 ∨ lm = 7) : Data (esM lm e) where
  len := by
    unfold esM
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, NativeRustc.length_wordBytes,
      ProverAsm.Contract.Commit.length_flatMap_toBytes, ProverAsm.Contract.Commit.length_nttTables, length_evals,
      List.length_replicate, List.length_cons, List.length_nil]
    decide
  lay := by
    rw [layM_eq]
    rcases h with rfl | rfl <;> decide +kernel
  area x hx := by
    have h' : ∀ r ∈ layM lm, 0x20000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000 := by
      rcases h with rfl | rfl <;> decide +kernel
    exact h' (x.1, x.2.1) (layM_eq (e := e) ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)

/-- The regions of the data are in the area for a call's data, off the sink's bytes. -/
theorem rsM_at (h : lm = 6 ∨ lm = 7) : ∀ r ∈ rsM lm, 0x20000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000 ∧
    (r.1.toNat + r.2 ≤ 0x20007000 ∨ 0x20007008 ≤ r.1.toNat) := by
  rcases h with rfl | rfl <;> decide +kernel

/-- `run_layers`' tables are parts of the image. -/
theorem layers_tables : ∀ t ∈ runLayersTables, t ∈ transformTables := by decide +kernel

theorem scratch_index : scratchTlsIndexLabel ∈ proveLabels := by decide +kernel

variable [Kraken.Labels]

/-- The regions of the job: the data's, the index of the scratch's module, and the tables. -/
theorem rs_msg {r : BitVec 64 × Nat} (hr : r ∈ (xM lm e).rs) : r ∈ rsM lm ∨ r = (addrOf scratchTlsIndexLabel, 16) ∨
    ∃ t ∈ runLayersTables, r = (addrOf t.1, t.2.length) := by
  have hl : (xM lm e).msg.length = lenX lm := List.length_replicate
  unfold MsgArgs.rs at hr
  rcases List.mem_append.mp hr with hr | hr
  · rw [hl] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    iterate 12 exact .inl (by simp [rsM, xM, retSink])
    exact .inr (.inl rfl)
  rcases List.mem_append.mp hr with hr | hr
  · refine .inl ?_
    unfold nttRegions at hr
    rw [show (xM lm e).p.logD = 8 from rfl, length_evals] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp [rsM, xM, nttBytes, tableBytes]
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact .inr (.inr ⟨t, ht, rfl⟩)

variable [End] {G C : Label → Nat}

theorem hold_msg (h : lm = 6 ∨ lm = 7) (i : Nat) (hi : i < 32) :
    HoldsAt (dT G C (esM lm e)) ((esM lm e)[i]'hi).1 ((esM lm e)[i]'hi).2.2 :=
  dT_holds (data_msg h) _ (List.getElem_mem hi)

theorem ntt_msg (h : lm = 6 ∨ lm = 7) : NttAt (dT G C (esM lm e)) 0x20010000#64 0x20011000#64 0x20020000#64 8 := by
  refine ⟨⟨⟨36, usizeAt_of (hold_msg h 24 (by decide)) (by decide), usizeAt_of (hold_msg h 25 (by decide)) (by decide), ?_,
    ?_, by decide, by decide, by decide⟩, ?_, hold_msg h 30 (by decide)⟩,
    ⟨8, usizeAt_of (hold_msg h 27 (by decide)) (by decide), usizeAt_of (hold_msg h 28 (by decide)) (by decide),
      usizeAt_of (hold_msg h 29 (by decide)) (by decide), Nat.le_refl _, by decide, by decide, by decide⟩, ?_,
    hold_msg h 31 (by decide)⟩
  · rw [length_evals]
    exact usizeAt_of (hold_msg h 26 (by decide)) (by decide)
  · rw [length_evals]
  · unfold NoWrap
    rw [length_evals]
    decide
  · unfold NoWrap
    rw [ProverAsm.Contract.Commit.length_nttTables]
    decide

/-- The job's words. -/
theorem words_msg (hF : HostFacts G C) (h : lm = 6 ∨ lm = 7) : (xM lm e).Words (dT G C (esM lm e)) := by
  have hle := lenX_le h
  have hl : (xM lm e).msg.length = lenX lm := List.length_replicate
  have u : ∀ (i : Nat) (hi : i < 32) (a : BitVec 64) (n : Nat), ((esM lm e)[i]'hi).1 = a → ((esM lm e)[i]'hi).2.2 = w n →
      n < 2 ^ 64 → UsizeAt (dT G C (esM lm e)) a n := fun i hi a n h1 h2 h3 => by
    have g := hold_msg (G := G) (C := C) (e := e) h i hi
    rw [h1, h2] at g
    exact usizeAt_of g h3
  refine ⟨fun v hv => ?_, u 12 (by decide) _ 512 rfl rfl (by decide), hold_msg h 13 (by decide), ?_, ⟨?_, hold_msg h 15 (by decide)⟩,
    u 16 (by decide) _ 8 rfl rfl (by decide), u 17 (by decide) _ 4 rfl rfl (by decide),
    u 18 (by decide) _ (8 - lm) rfl rfl (by omega), u 19 (by decide) _ 1 rfl rfl (by decide),
    u 20 (by decide) _ 0x20005000 rfl rfl (by decide), u 21 (by decide) _ 0x20006000 rfl rfl (by decide),
    u 22 (by decide) _ 7 rfl rfl (by decide), ⟨?_, show 0x20006000 + (vtableCall + 8) ≤ 2 ^ 64 by decide⟩, ntt_msg h, fun t ht => ?_⟩
  · rw [hl] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact u 0 (by decide) _ 0x20002000 (by simp [esM, xM]) rfl (by decide)
    · exact u 1 (by decide) _ 0x20002100 rfl rfl (by decide)
    · exact u 2 (by decide) _ 0x20002200 rfl rfl (by decide)
    · exact u 3 (by decide) _ 0x20003000 rfl rfl (by decide)
    · exact u 4 (by decide) _ (lenX lm) rfl rfl (by omega)
    · exact u 5 (by decide) _ 0x20010000 rfl rfl (by decide)
    · exact u 6 (by decide) _ 0x20002300 rfl rfl (by decide)
    · exact u 7 (by decide) _ 0x20002400 rfl rfl (by decide)
    · exact u 8 (by decide) _ 0x20002500 rfl rfl (by decide)
    · exact u 9 (by decide) _ 0x20002600 rfl rfl (by decide)
    · exact u 10 (by decide) _ 0x20002700 rfl rfl (by decide)
    · exact u 11 (by decide) _ 0x20002800 rfl rfl (by decide)
  · rw [hl]
    exact u 14 (by decide) _ (lenX lm) rfl rfl (by omega)
  · rw [hl]
    show 0x20003000 + 8 * lenX lm ≤ 2 ^ 64
    omega
  · exact ProverAsm.Witness.TranscriptTier.wordAt8 (hold_msg h 23 (by decide))
  · exact ((file_at hF (data_msg h)).table t (transform_mem (layers_tables t ht))).1

omit [End] in
/-- A byte that the claims read is in the image or in the area for a call's data, off the sink's bytes. -/
theorem msg_low (hF : HostFacts G C) (h : lm = 6 ∨ lm = 7) {q : BitVec 64} (hq : (xM lm e).R q) : q.toNat < 0x5000000 ∨
    (0x20000000 ≤ q.toNat ∧ q.toNat < 0x28000000 ∧ (q.toNat < 0x20007000 ∨ 0x20007008 ≤ q.toNat)) := by
  rcases hq with ⟨r, hr, hq⟩ | ⟨l, hl, hq⟩
  · rcases rs_msg hr with hr | rfl | ⟨t, ht, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := rsM_at h r hr
      have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
      exact .inr (by omega)
    · exact .inl (win_low hF (win_of0 hF scratch_index (n := 16) (by decide) hq)).2
    · exact .inl (win_low hF (win_of0 hF (table_label (transform_mem (layers_tables t ht)))
        (prove_fits.tables t (transform_mem (layers_tables t ht))) hq)).2
  · have hs : ∀ l ∈ ProverX64V3Clmul.Ntt.GatheredRun.GJob.gotSyms, l ∈ slotLabels := by decide +kernel
    obtain ⟨g1, -, g2⟩ := hF.slot l (hs l hl)
    rw [g1] at hq
    have := rgN hq (by omega)
    exact .inl (by omega)

/-- **The job's data in the example's state**, for both forms of a task. -/
theorem msg_state (hF : HostFacts G C) (hT : ThreadFacts C) (h : lm = 6 ∨ lm = 7) (e : Int64) :
    MsgData (xM lm e) (dT G C (esM lm e)) (RtMem sT 2 (scW C).lines (dT G C (esM lm e)))
      (fun q => ∃ i < 2, InRange (scratchCell (tbE i) (C scratchDtpoffLabel)) scratchCellBytes q)
      (JobByte (retJ aJ) HT (dT G C (esM lm e))) ∧ (xM lm e).tasks = 2 := by
  have hD := data_msg (e := e) h
  have hm : ∀ q, (xM lm e).R q → ((dT G C (esM lm e)).get? q).isSome := fun q hq => by
    have := msg_low hF h hq
    exact dT_some hD (by omega)
  refine ⟨⟨(shape_msg h).1, words_msg hF h, fun r hr => ?_, fun t ht =>
      ((file_at hF hD).table t (transform_mem (layers_tables t ht))).2, show (0x20005000#64 : BitVec 64) ≠ 0 by decide,
    show (0x20003000#64 : BitVec 64) ≠ 0 by decide, show (4 * 2 ^ 7 + 7) / 8 < 2 ^ 55 by decide, fun q hq => ?_⟩, (shape_msg h).2⟩
  · rcases rs_msg hr with hr | rfl | ⟨t, ht, rfl⟩
    · obtain ⟨-, h2, -⟩ := rsM_at h r hr
      unfold NoWrap
      omega
    · have := part_at hF scratch_index (o := 0) (n := 16) (by decide)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      unfold NoWrap
      simp only
      omega
    · have := part_at hF (table_label (transform_mem (layers_tables t ht))) (o := 0) (n := t.2.length)
        (by rw [Nat.zero_add]; exact prove_fits.tables t (transform_mem (layers_tables t ht)))
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      unfold NoWrap
      simp only
      omega
  · have hlow := msg_low hF h hq
    have hs := hm q hq
    refine ⟨hs, ?_, ?_, fun hj => ?_⟩
    · rintro (ho | ho | ⟨i, -, ho⟩)
      · have := own_at ho
        omega
      · rw [Option.isNone_iff_eq_none.mp ho] at hs
        cases hs
      · exact no_line (i := i) ho
    · rintro ⟨i, hi, hc⟩
      rw [cell_eq hT i] at hc
      have := local_block hT hi scratch_mem hc
      omega
    · have := job_at hj
      omega

end

end

#guard_axioms shape_msg
#guard_axioms msg_state

end ProverX64V3Clmul.Ntt.DeepMsg
