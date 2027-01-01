module

public import ProverX64V3Clmul.Ntt.WithMessage.Whole
public import ProverAsm.Witness.TransformTwoOnce
import ProverAsm.Heavy

/-!
# `DeepPass::with_message`: an example of its precondition

`with_message_pre_two`: one state has all that `WithMessagePre` asks, on each host with the facts of `HostFacts` and
`ThreadFacts` and with a `ret` in its code, for each stack of at most `65536` bytes. The state is that of the examples
for `transform`: two threads, one of them not started, and a live block in the sink's heap.

The encode has `2 ^ 8` rows of 1024 lanes from layer 7, so the message has 2 rows. Each of the two tasks has `2 ^ 7`
rows, which are `2 ^ 6` replicas of the message. The message is any list `xs` of 2048 words. With two tasks and two threads the code takes the pool's path.

`with_message_premises_two`: the same state has what `WithMessageSpecTo` asks beside the precondition, for that sink.
-/

namespace ProverX64V3Clmul.Ntt.WithMessage

open NativeRustcX64 LeanVM.Parameters XmssAsm.Witness
open ProverAsm.Runtime hiding Buf
open ProverAsm.Runtime.LibcWitness (wrt rgN)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve ProverAsm.Witness.WarmProve
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.Commit (Ent w usizeAt_of)
open ProverAsm.Witness.RetSink ProverAsm.Witness.TwoState
open ProverAsm.Statement (TablesAt tableRegions RodataSafe)
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs

set_option Elab.async false

@[expose] public section

/-- The arguments. -/
def aW (xs : List K) (e : Int64) : WithMessageArgs :=
  ⟨8, 1024, 7, 0x20001000#64, 0x21000000#64, xs, retSink 0x20005000#64 0x20006000#64 e⟩

/-- The data: the pass's record, the message, the sink's `call` slot, the table with its buffers. -/
def esW (xs : List K) (e : Int64) : List Ent := [
  (0x20001000#64, 8, w 8), (off 0x20001000#64 8, 8, w 1024), (off 0x20001000#64 16, 8, w 7), (off 0x20001000#64 24, 8, w 7),
  (off 0x20001000#64 40, 8, w 7), (off 0x20001000#64 48, 8, w 131072), (off 0x20001000#64 56, 8, w 1),
  (off 0x20001000#64 64, 8, w 0x20005000), (off 0x20001000#64 72, 8, w 0x20006000),
  (0x21000000#64, 16384, (xs).flatMap K.toBytes),
  (0x20006000#64 + BitVec.ofNat 64 vtableCall, 8, LeanVM.Protocol.KeccakHash.wordBytes e.toUInt64),
  (0x20010000#64, 8, w 36), (off 0x20010000#64 8, 8, w 0x20011000), (off 0x20010000#64 16, 8, w 36),
  (off 0x20010000#64 24, 8, w 8), (off (off 0x20010000#64 24) 8, 8, w 0x20020000),
  (off (off 0x20010000#64 24) 16, 8, w 8),
  (0x20011000#64, 288, (nttEvals 8).flatMap K.toBytes), (0x20020000#64, 49152, (nttTables 8).flatMap K.toBytes)]

/-- Their places. -/
def layW : List (BitVec 64 × Nat) := [
  (0x20001000#64, 8), (off 0x20001000#64 8, 8), (off 0x20001000#64 16, 8), (off 0x20001000#64 24, 8),
  (off 0x20001000#64 40, 8), (off 0x20001000#64 48, 8), (off 0x20001000#64 56, 8), (off 0x20001000#64 64, 8),
  (off 0x20001000#64 72, 8), (0x21000000#64, 16384), (0x20006000#64 + BitVec.ofNat 64 vtableCall, 8),
  (0x20010000#64, 8), (off 0x20010000#64 8, 8), (off 0x20010000#64 16, 8), (off 0x20010000#64 24, 8),
  (off (off 0x20010000#64 24) 8, 8), (off (off 0x20010000#64 24) 16, 8), (0x20011000#64, 288), (0x20020000#64, 49152)]

/-- The regions of the arguments, and the sink's `call` slot. -/
def rsW : List (BitVec 64 × Nat) :=
  [(0x20001000#64, 80), (0x21000000#64, 16384), (0x20010000#64, 48), (0x20011000#64, 288), (0x20020000#64, 49152)]
def slW : BitVec 64 × Nat := (0x20006000#64 + BitVec.ofNat 64 vtableCall, 8)

/-- The parts of the image that the call reads. -/
def partsW : List (Label × Nat × Nat) := tabParts runLayersTables ++
  [(inTaskTlsIndexLabel, 0, 16), (scratchTlsIndexLabel, 0, 16), (withMessageVtableLabel, vtableCall, 8)]

section
variable [Kraken.Labels] [End]

/-- **The entry.** -/
def mW (G C : Label → Nat) (xs : List K) (e : Int64) : MachineData where
  regs := { rsp := 0x20100008, rdi := 0x20001000, rsi := 0x20010000, rdx := 0, rcx := 0x21000000, r8 := 2048 }
  dmem := dT G C (esW xs e)

/-- The memory that the runtime could hand out at the entry: the job's `Fresh`. -/
def FW (C : Label → Nat) (d : DataMem) (q : BitVec 64) : Prop := RtMem sT 2 (scW C).lines d q

/-- **The sink's job.** -/
abbrev jW (G C : Label → Nat) (xs : List K) (e : Int64) : SinkJob := retJob aJ (FW C (dT G C (esW xs e)))

end

end

public section

variable {xs : List K}

/-- **The plan**: the one layer is deep, and a task has `2 ^ 7` of the `2 ^ 8` rows. -/
theorem plan_w (xs : List K) (e : Int64) : planDeepStart 2 (aW xs e).N (aW xs e).numNtts (aW xs e).start = (aW xs e).start ∧ (aW xs e).enc.blockLog 2 = 7 := by
  have h : planDeepStart 2 8 1024 7 = 7 := by decide +kernel
  have h' : chosenLog 2 8 1024 7 = 7 := by decide +kernel
  exact ⟨h, h'⟩

theorem lay_w (xs : List K) (e : Int64) : (esW xs e).map (fun e ↦ (e.1, e.2.1)) = layW := rfl

theorem data_w (hx : xs.length = 2048) (e : Int64) : Data (esW xs e) where
  len := by
    unfold esW
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, NativeRustc.length_wordBytes,
      ProverAsm.Contract.Commit.length_flatMap_toBytes, ProverAsm.Contract.Commit.length_nttTables, length_evals,
      hx]
    decide
  lay := by
    rw [lay_w]
    decide +kernel
  area x hx := by
    have h : ∀ r ∈ layW, 0x20000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000 := by decide +kernel
    exact h (x.1, x.2.1) (lay_w xs e ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)

theorem labels_w : (∀ l ∈ partsW.map (·.1), (∀ s ∈ busyStatics, s.1 ≠ l) ∧ l ∉ roLabels) ∧ (partsW.map (·.1)).Nodup := by
  decide +kernel

theorem layers_tables_w : ∀ t ∈ runLayersTables, t ∈ transformTables := by decide +kernel

theorem parts_w : ∀ p ∈ partsW, Quiet p.1 ∧ p.2.1 + p.2.2 ≤ 0x4000 := fun p hp => by
  have h := labels_w.1 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
  suffices hs : p.1 ∈ proveLabels ∧ p.2.1 + p.2.2 ≤ 0x4000 from ⟨⟨hs.1, h⟩, hs.2⟩
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    have ht := transform_mem (layers_tables_w t ht)
    have hs : t.2.length ≤ 0x4000 := prove_fits.tables t ht
    exact ⟨table_label ht, by dsimp only; omega⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨tls_label inTask_index, by decide⟩
    · exact ⟨tls_label ProverAsm.Contract.Prove.EntryImage.scratch_mem, by decide⟩
    · have hv : (withMessageVtableLabel, closureLabel) ∈ transformVtables := by decide +kernel
      exact ⟨slot_label (transform_slot hv), by decide⟩

section
variable [Kraken.Labels] {G C : Label → Nat} {e : Int64} {S : Nat} {q : BitVec 64}

omit [Kraken.Labels] in
theorem args_w (hx : xs.length = 2048) (e : Int64) : (aW xs e).regions 0x20010000#64 0x20011000#64 0x20020000#64 = rsW := by
  unfold WithMessageArgs.regions nttRegions
  rw [show (aW xs e).N = 8 from rfl, length_evals]
  show [_, (_, 8 * xs.length), _, _, _] = rsW
  rw [hx]
  rfl

theorem ro_w (e : Int64) : tableRegions runLayersTables ++ withMessageRo (aW xs e) = partsW.map partOf ++ [slW] := by
  rw [tab_parts]
  unfold partsW withMessageRo
  rw [List.map_append, List.append_assoc]
  refine congrArg _ ?_
  show [(addrOf inTaskTlsIndexLabel, 16), _, _, _] = [(addrOf inTaskTlsIndexLabel + 0#64, 16), (addrOf scratchTlsIndexLabel + 0#64, 16), _, _]
  rw [BitVec.add_zero, BitVec.add_zero]
  rfl

theorem regs_w (hF : HostFacts G C) : CallRegs ((rsW ++ [slW]) ++ partsW.map partOf) 0x200F0008 0x20100008 :=
  .append hF (area_regs (by decide +kernel) (by unfold Apart; decide +kernel)) (by decide +kernel)
    (parts_regs hF (fun p hp => (parts_w p hp).1) (fun p hp => (parts_w p hp).2) labels_w.2 (by decide)) parts_w

/-- All the regions that the call reads. -/
theorem all_mem (hx : xs.length = 2048) (e : Int64) {r : BitVec 64 × Nat} (h : r ∈ (aW xs e).regions 0x20010000#64 0x20011000#64 0x20020000#64 ++
    tableRegions runLayersTables ++ withMessageRo (aW xs e)) : r ∈ (rsW ++ [slW]) ++ partsW.map partOf := by
  rw [List.append_assoc, args_w hx, ro_w] at h
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ (List.mem_append_left _ h)
  · rcases List.mem_append.mp h with h | h
    · exact List.mem_append_right _ h
    · exact List.mem_append_left _ (List.mem_append_right _ h)

theorem free_w (hx : xs.length = 2048) (hF : HostFacts G C) (e : Int64) : FreeRegs ((aW xs e).regions 0x20010000#64 0x20011000#64 0x20020000#64 ++
    tableRegions runLayersTables ++ withMessageRo (aW xs e)) := fun r hr => (regs_w hF).free r (all_mem hx e hr)

/-- Where a byte that the call reads is. -/
theorem read_at (hx : xs.length = 2048) (hF : HostFacts G C) (h : InRegions ((aW xs e).regions 0x20010000#64 0x20011000#64 0x20020000#64 ++
    tableRegions runLayersTables ++ withMessageRo (aW xs e)) q) : q.toNat < 0x5000000 ∨
      (0x20000000 ≤ q.toNat ∧ q.toNat < 0x28000000 ∧ (q.toNat < 0x20007000 ∨ 0x20007008 ≤ q.toNat)) := by
  obtain ⟨r, hr, hq⟩ := h
  rcases List.mem_append.mp (all_mem hx e hr) with hr | hr
  · have h : ∀ r ∈ rsW ++ [slW], 0x20000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000 ∧
        (r.1.toNat + r.2 ≤ 0x20007000 ∨ 0x20007008 ≤ r.1.toNat) := by decide +kernel
    obtain ⟨h1, h2, h3⟩ := h r hr
    have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
    exact .inr (by omega)
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    exact .inl (win_low hF (win_of hF (parts_w p hp).1.1 (parts_w p hp).2 hq)).2

variable [End]

theorem stack_w (xs : List K) (hS : S ≤ 65536) : StackAt (mW G C xs e) S 0x200F0008 0x20100008 where
  rsp := rfl
  room := by omega
  low := by decide
  top := by decide

/-- **`RodataSafe`**: the sink's `call` slot is data of the call, and the other regions are in the image. -/
theorem rodata_w (hx : xs.length = 2048) (hF : HostFacts G C) : RodataSafe sT pE wE 2 (dT G C (esW xs e))
    (tableRegions runLayersTables ++ withMessageRo (aW xs e) ++ [(ProverAsm.Statement.TranscriptTier.panicCountAddr, 8)]) := by
  have hD := data_w hx e
  have at_ : ∀ r ∈ tableRegions runLayersTables ++ withMessageRo (aW xs e) ++ [(ProverAsm.Statement.TranscriptTier.panicCountAddr, 8)],
      ∀ i < r.2, (r.1 + BitVec.ofNat 64 i).toNat < 0x5000000 ∨
        (0x20000000 ≤ (r.1 + BitVec.ofNat 64 i).toNat ∧ (r.1 + BitVec.ofNat 64 i).toNat < 0x28000000) := fun r hr i hi => by
    have hq := ProverAsm.Runtime.inRange_ofLt (a := r.1) hi
    rcases List.mem_append.mp hr with hr | hr
    · have := read_at (e := e) hx hF ⟨r, by rw [List.append_assoc]; exact List.mem_append_right _ hr, hq⟩
      omega
    · obtain rfl := List.mem_singleton.mp hr
      have := panic_at hF hq
      omega
  exact fun r hr => ⟨fun i hi => dT_some hD (by have := at_ r hr i hi; omega), fun i hi =>
    ⟨fun ho => by
      have h1 := at_ r hr i hi
      have h2 := own_at ho
      omega, fun hp => by
      have h1 := at_ r hr i hi
      have h2 := pool_at hD hp
      omega⟩⟩

theorem mem_w : (mW G C xs e).dmem = dT G C (esW xs e) := by
  simp only [mW]

/-- A byte that is data memory and not the runtime's is not in `Fresh`. -/
theorem not_fresh_w (hx : xs.length = 2048) (hq : q.toNat < 0x40001000) (ho : ¬ sT.own q) : ¬ FW C (dT G C (esW xs e)) q := by
  rintro (h | h | ⟨i, -, h⟩)
  · exact ho h
  · have := dT_some (G := G) (C := C) (data_w hx e) hq
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this
  · exact no_line (i := i) h

theorem area_fresh_w (hx : xs.length = 2048) (h : 0x20000000 ≤ q.toNat ∧ q.toNat < 0x40001000) : ¬ FW C (dT G C (esW xs e)) q :=
  not_fresh_w hx h.2 fun ho => by
    have := own_at ho
    omega

theorem low_fresh_w (hx : xs.length = 2048) (h : q.toNat < 0x5000000) : ¬ FW C (dT G C (esW xs e)) q :=
  not_fresh_w hx (by omega) fun ho => by
    have := own_at ho
    omega

theorem busy_fresh_w (hx : xs.length = 2048) (hF : HostFacts G C) (h : Busy q) : ¬ FW C (dT G C (esW xs e)) q := by
  refine not_fresh_w hx ?_ (busy_own h fun l h => (win_low hF h).2)
  rcases h with h | h | ⟨s, -, h⟩
  · omega
  · omega
  · have := win_low hF h
    omega

theorem job_fresh_w (hx : xs.length = 2048) : ∀ q, retJ aJ q → ¬ FW C (dT G C (esW xs e)) q := fun q h => by
  have := job_area h
  exact area_fresh_w hx (by omega)

theorem hold_w (hx : xs.length = 2048) (i : Nat) (h : i < 19) : HoldsAt (dT G C (esW xs e)) ((esW xs e)[i]'h).1 ((esW xs e)[i]'h).2.2 :=
  dT_holds (data_w hx e) _ (List.getElem_mem h)

theorem ntt_w (hx : xs.length = 2048) : NttAt (dT G C (esW xs e)) 0x20010000#64 0x20011000#64 0x20020000#64 8 := by
  refine ⟨⟨⟨36, usizeAt_of (hold_w hx 11 (by decide)) (by decide), usizeAt_of (hold_w hx 12 (by decide)) (by decide), ?_,
    ?_, by decide, by decide, by decide⟩, ?_, hold_w hx 17 (by decide)⟩,
    ⟨8, usizeAt_of (hold_w hx 14 (by decide)) (by decide), usizeAt_of (hold_w hx 15 (by decide)) (by decide),
      usizeAt_of (hold_w hx 16 (by decide)) (by decide), Nat.le_refl _, by decide, by decide, by decide⟩, ?_,
    hold_w hx 18 (by decide)⟩
  · rw [length_evals]
    exact usizeAt_of (hold_w hx 13 (by decide)) (by decide)
  · rw [length_evals]
  · unfold NoWrap
    rw [length_evals]
    decide
  · unfold NoWrap
    rw [ProverAsm.Contract.Commit.length_nttTables]
    decide

theorem record_w (hx : xs.length = 2048) : (aW xs e).SelfAt ((aW xs e).enc.blockLog 2) (dT G C (esW xs e)) := by
  rw [(plan_w xs e).2]
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := usizeAt_of (n := 8) (hold_w (G := G) (C := C) (e := e) hx 0 (by decide)) (by decide)
    show UsizeAt _ (0x20001000#64 + BitVec.ofNat 64 0) 8
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact h
  · exact usizeAt_of (n := 1024) (hold_w hx 1 (by decide)) (by decide)
  · exact usizeAt_of (n := 7) (hold_w hx 2 (by decide)) (by decide)
  · exact usizeAt_of (n := 7) (hold_w hx 3 (by decide)) (by decide)
  · exact usizeAt_of (n := 7) (hold_w hx 4 (by decide)) (by decide)
  · show UsizeAt _ _ ((aW xs e).numNtts * 2 ^ 7)
    rw [show (aW xs e).numNtts * 2 ^ 7 = 131072 from (by decide : 1024 * 2 ^ 7 = 131072)]
    exact usizeAt_of (n := 131072) (hold_w hx 5 (by decide)) (by decide)
  · exact usizeAt_of (n := 1) (hold_w hx 6 (by decide)) (by decide)
  · exact usizeAt_of (n := 0x20005000) (hold_w hx 7 (by decide)) (by decide)
  · exact usizeAt_of (n := 0x20006000) (hold_w hx 8 (by decide)) (by decide)

end

-- The labels are the host's, not those of the model states that this file imports.
attribute [local instance high] instLabelsOfHost

section
variable [Host] [End] {G C : Label → Nat} {k S : Nat}

/-- **The precondition of `with_message` holds in one state**, for each stack `Ss` of the sink. -/
theorem with_message_pre_two (hx : xs.length = 2048) (hF : HostFacts G C) (hT : ThreadFacts C) (hk : Host.prog[k]? = some retD)
    (hS : S ≤ 65536) (Ss : Nat) :
    WithMessagePre AtStop InHole Host.exe (wrt 64) S Ss sT 2 pE wE cellW (scW C) (aW xs (Host.addrOf k)) 0x20011000#64
      0x20020000#64 (jW G C xs (Host.addrOf k)) (retJ aJ) HT (mW G C xs (Host.addrOf k)) := by
  generalize he : Host.addrOf k = e
  have hD := data_w hx e
  have hs : StackAt (mW G C xs e) S 0x200F0008 0x20100008 := stack_w xs hS
  have hm : (mW G C xs e).dmem = dT G C (esW xs e) := mem_w
  have hdf : (mW G C xs e).df = false := rfl
  have hsp : reg (mW G C xs e) .rsp = 0x20100008#64 := rfl
  have hdi : reg (mW G C xs e) .rdi = 0x20001000#64 := rfl
  have hsi : reg (mW G C xs e) .rsi = 0x20010000#64 := rfl
  have hdx : reg (mW G C xs e) .rdx = 0 := rfl
  have hcx : reg (mW G C xs e) .rcx = 0x21000000#64 := rfl
  have h8 : reg (mW G C xs e) .r8 = 2048#64 := rfl
  generalize mW G C xs e = m at *
  have hR := regs_w hF
  have hf := free_w hx hF e
  have hit : 0x30000000 ≤ ((scW C).tbs 0 + addrOf inTaskDtpoffLabel).toNat ∧ ((scW C).tbs 0 + addrOf inTaskDtpoffLabel).toNat < 0x30000098 := it_at hT
  have itO : ¬ sT.own itT := fun ho => by have := own_at ho; have := it_at hT; omega
  have hjm : Mapped (dT G C (esW xs e)) aJ 8 := dT_mapped hD (A := 0x20007000) (by decide)
  have jb : ∀ {q}, JobByte (retJ aJ) HT m.dmem q → ¬ Busy q := fun h => job_busy hF h
  refine {
    df := hdf
    align := by rw [show rspOf m = 0x20100008#64 from hsp]; decide
    runtime := hs.rtPre hF hD hm
    poolReady := by rw [hm]; exact pool_readyT hF hT hD
    self := hdi
    record := by rw [hm]; exact record_w hx
    recordPad := by rw [hm]; exact dT_mapped hD (A := 0x20001020) (by decide)
    ntt := by rw [hm, hsi]; exact ntt_w hx
    noOut := hdx
    msgPtr := hcx
    msgLen := by rw [h8]; exact (show (2048#64).toNat = 2048 by decide).trans hx.symm
    msg := by
      rw [hm]
      exact ⟨by rw [show (aW xs e).rows.length = 2048 from hx]; exact (show 0x21000000 + 8 * 2048 ≤ 2 ^ 64 by decide), hold_w hx 9 (by decide)⟩
    msgNe := show (0x21000000#64 : BitVec 64) ≠ 0 by decide
    len := hx.trans (show 2048 = 2 ^ (8 - 7) * 1024 by decide)
    lanes := ⟨show 0 < 1024 by decide, show 1024 ≤ 4096 by decide⟩
    rate := ⟨show 1 ≤ 7 by decide, show 7 < 8 by decide, show 8 ≤ 48 by decide⟩
    plan := (plan_w xs e).1
    tables := hs.tables hF hD hm fun t ht => transform_mem (layers_tables_w t ht)
    vtable := by rw [hm]; exact vtables_at hF hD (fun v hv => transform_slot hv) (v := (withMessageVtableLabel, closureLabel)) (by decide +kernel)
    sinkSlot := by
      rw [hm]
      exact ⟨ProverAsm.Witness.TranscriptTier.wordAt8 (hold_w (G := G) (C := C) (e := e) hx 10 (by decide)),
      show 0x20006000 + (vtableCall + 8) ≤ 2 ^ 64 by decide⟩
    sinkNe := show (0x20005000#64 : BitVec 64) ≠ 0 by decide
    inTaskIndex := by rw [hm]; exact index_at hF hD inTask_index
    scratchIndex := by rw [hm]; exact index_at hF hD ProverAsm.Contract.Prove.EntryImage.scratch_mem
    dtpoff := (ProverAsm.Witness.TwoState.loader_at hF hD hm).scratch
    cxa := (ProverAsm.Witness.TwoState.loader_at hF hD hm).cxa
    regions := by
      rw [hsi]
      obtain ⟨r1, r2⟩ := hR.regions hF hs
      obtain ⟨r3, -, r4⟩ := List.pairwise_append.mp r2
      obtain ⟨r5, -, r6⟩ := List.pairwise_append.mp r3
      refine ⟨⟨fun r hr => r1 r (all_mem hx e (List.mem_append_left _ (List.mem_append_left _ hr))), ?_⟩,
        fun t ht => r1 t (all_mem hx e (by rw [List.append_assoc]; exact List.mem_append_right _ ht)), fun t ht r hr => ?_⟩
      · rw [args_w hx]
        exact r5
      · rw [args_w hx] at hr
        rw [ro_w] at ht
        refine ProverAsm.Commit.X64.Apart.symm ?_
        rcases List.mem_append.mp ht with ht | ht
        · exact r4 r (List.mem_append_left _ hr) t ht
        · exact r6 r hr t ht
    scratch := by rw [hsi]; exact hf.scratch hF hT
    scrStack := fun q hq => hs.scratch hF hT hq
    panic := by rw [hsi]; exact hf.panic hF hT hs
    rodata := by rw [hm]; exact rodata_w hx hF
    shared := by rw [hsi]; exact (hf.shared hF hT hD hm hs).of_none
    inTask := by rw [hm]; exact it_clear hF hT hD
    inTaskOff := by
     rw [hsi]
     exact ⟨itO, got_byte hF (by omega), fun h => by have := hs.inside h; omega, fun h => by
      rw [List.append_assoc, List.append_assoc] at h
      obtain ⟨r, hr, hq⟩ := h
      rcases List.mem_append.mp hr with hr | hr
      · exact it_scratch hT ⟨r, hr, hq⟩
      · rw [← List.append_assoc] at hr
        rcases read_at hx hF ⟨r, hr, hq⟩ with h | h <;> omega⟩
    inTaskPool := by
      rw [hm]
      exact ⟨it_used hF hT hD, fun _ h => by have := ro_low hF (.inl ⟨Nat.le_refl 2, h⟩); omega⟩
    inTaskJob := ⟨fun h => by have := job_at h; omega, not_fresh_w hx (by omega) itO⟩
    ready := by rw [hm]; exact ⟨hjm, fun _ _ _ h => h, fun _ _ => hjm⟩
    fits := fun _ _ => trivial
    stack := fun q hq => by
      have h1 := hs.inside hq
      refine ⟨fun h => by have := job_at h; omega, fun h => ?_, area_fresh_w hx (by omega)⟩
      unfold InHole at h
      omega
    job := fun q hq => by
      rw [hm] at hq ⊢
      exact hq.elim (fun hq => ⟨fun h => job_busy hF hq (reads_busy hF hT hD h), fun h => job_busy hF hq (late_busy hF hT h.2)⟩)
        fun hq => ⟨fun h => busy_fresh_w hx hF (reads_busy hF hT hD h) hq, fun h => busy_fresh_w hx hF (late_busy hF hT h.2) hq⟩
    heapRo := fun q hq h => hq.elim (fun hq => by
      have h1 := heap_block hq
      have h2 := ro_low hF h
      omega) fun hq => low_fresh_w hx (ro_low hF h) hq
    inputs := fun q hq => by
      rw [hsi] at hq
      rcases read_at hx hF hq with h | h
      · exact ⟨fun hj => by have := job_at hj; omega, low_fresh_w hx h⟩
      · exact ⟨fun hj => by have := job_at hj; omega, area_fresh_w hx (by omega)⟩
    cells := fun i hi q hq => by
      have hb := scratch_busy hT ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hq⟩
      exact ⟨fun h => jb h hb, busy_fresh_w hx hF hb⟩
    got := fun l hl q h => by
      obtain ⟨e1, h1, h2⟩ := hF.slot l (List.mem_append_right _ hl)
      rw [e1] at h
      have := rgN h (by omega)
      exact low_fresh_w hx (by omega)
    jobGot := fun q h => by
      have h1 := job_area h
      exact ⟨got_byte hF (by omega), fun ho => by have := own_at ho; omega, fun i _ hx => no_line (i := i) hx⟩
    fresh := by rw [hm]; exact fun _ h => h
    same := fun d d' h q _ hq _ => h q hq
    trans := fun _ _ _ h h' q hq => (h q hq).trans (h' q hq)
    heap := ⟨fun _ _ _ => rfl, ⟨fun b hb => ?_, fun b hb q hq hsq => by
      have h1 := heap_block (d := m.dmem) ⟨b, hb, hq⟩
      have h2 := hs.inside hsq
      omega⟩⟩
    admissible := by
      subst he
      exact ret_admissibleOnce (A := (aW xs (Host.addrOf k)).enc) rfl hk }
  obtain rfl := List.mem_singleton.mp hb
  refine ⟨block_live, fun q hq => ?_⟩
  have h1 := rgN (A := 0x100004D0) (n := 64) hq (by decide)
  refine ⟨fun ho => by have := own_at ho; omega, got_byte hF (by omega), fun i hi hc => ?_⟩
  have hc := hc.resolve_right (no_line (i := i))
  have hc : InRange (scratchCell (tbE i) (C scratchDtpoffLabel)) scratchCellBytes q := hc
  rw [cell_eq hT i] at hc
  have := local_block hT hi scratch_mem hc
  omega

/-- **All premises of `WithMessageSpecTo` hold together in one state**: two tasks, two threads, the sink's contract, its
steps, and that its calls compose. -/
theorem with_message_premises_two (hx : xs.length = 2048) (hF : HostFacts G C) (hT : ThreadFacts C) (hk : Host.prog[k]? = some retD)
    (hS : S ≤ 65536) (Ss : Nat) : ∃ a j J H m, a.rows = xs ∧ 2 ≤ 2 ^ (a.N - a.enc.blockLog 2) ∧
      ProverAsm.Commit.X64.Keep.Sink.SinkSpecTo AtStop (wrt 64) Ss a.sink j J H ∧ j.Steps ∧ j.Composes J H ∧
      WithMessagePre AtStop InHole Host.exe (wrt 64) S Ss sT 2 pE wE cellW (scW C) a 0x20011000#64 0x20020000#64 j J H m :=
  ⟨aW xs (Host.addrOf k), jW G C xs (Host.addrOf k), retJ aJ, HT, mW G C xs (Host.addrOf k), rfl, by
    rw [(plan_w _ _).2]
    exact (show 2 ≤ 2 ^ (8 - 7) by decide), ProverAsm.Commit.X64.Keep.Sink.sinkSpecTo_atStop.mpr (ret_spec hk), retJob_steps,
    retJob_composes (job_fresh_w hx), with_message_pre_two hx hF hT hk hS Ss⟩

end

end

#guard_axioms with_message_pre_two
#guard_axioms with_message_premises_two

end ProverX64V3Clmul.Ntt.WithMessage
