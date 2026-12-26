module

public import ProverX64V3Clmul.Pool.FinishCall.App
import ProverAsm.Heavy
meta import ProverX64V3Clmul.Pool.FinishCall.App

/-!
# `FinishPre` can hold

`finishPre_inhabited`: one memory, one runtime and one placement of the program's labels meet
`FinishPre` (`formal-statements`' vacuity check). The witness has no output (`L = 0`), no count
(`P = 0`), one thread (`T = 1`, so no pool), an empty `steps` (`h0` of capacity `0`), no live block,
a runtime whose invariant always holds and that owns nothing; the frame at `0x20000` with a stack of
`256` bytes, the statics, `IN_TASK`, `WORKER_ID`, the thread's scratch, `steps`' header, the
`RowSet`, the vtables' slots, the jump table, `IN_TASK`'s TLS descriptor and the runtime's GOT in
`[0x10000, 0x11000)`, all zero but `TOPOLOGY`'s count of performance workers (`1`).

The labels are this file's (`witLabels`), not a placed program's: the witness shows the hypotheses
consistent, not that the pinned binary's addresses meet them. The runtime is not the witness C
library's (`LibcWitness.wrt`), whose invariant has the runtime own `TOPOLOGY` and `POOL`, which
every dispatch's precondition needs off the runtime.
-/

namespace ProverX64V3Clmul.Pool.FinishCall.Witness

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Pool.FinishCall
open ProverX64V3Clmul.Trace.Append (Tbl inTaskDtpoff xorIt InLive)

@[expose] public section

/-! ## The labels -/

/-- The jump table's six targets. -/
def armLabels : List Label := (List.range 6).map fixupsArm

/-- The runtime's GOT slots' labels. -/
def gotLabels : List Label := runtimeSyms.map gotLabel

/-- The witness's addresses: the statics, the jump table and its targets, the vtables, `IN_TASK`'s
TLS descriptor and the GOT (the `j`-th slot at `0x10D00 + 8 j`); every other label at `0`. -/
def witAddr (l : Label) : Int64 :=
  if l = topologyLabel then 0x10600 else if l = poolLabel then 0x10620
  else if l = globalPanicCountLabel then 0x10640
  else if l = fixupsJT ∨ l ∈ armLabels then 0x10700
  else if l = fixVt then 0x10800 else if l = cntVt then 0x10900
  else if l = Tbl.xor.vtLabel then 0x10A00 else if l = Tbl.mul.vtLabel then 0x10A40
  else if l = Tbl.set.vtLabel then 0x10A80 else if l = Tbl.deref.vtLabel then 0x10AC0
  else if l = Tbl.jump.vtLabel then 0x10B00 else if l = Tbl.kec.vtLabel then 0x10B40
  else if l = inTaskTlsld then 0x10C00
  else if l ∈ gotLabels then Int64.ofNat (0x10D00 + 8 * gotLabels.idxOf l) else 0

/-- The witness's placement of the labels. -/
abbrev witLabels : Kraken.Labels := ⟨fun l ↦ some (witAddr l)⟩

attribute [local instance] witLabels

theorem label!_eq (l : Label) : Kraken.label! l = witAddr l :=
  Kraken.Labels.label!_of_label? (a := witAddr l) rfl

theorem addrOf_eq (l : Label) : addrOf l = (witAddr l).toBitVec := by rw [addrOf, label!_eq]

theorem a_topo : addrOf topologyLabel = 0x10600#64 := by rw [addrOf_eq]; decide +kernel
theorem a_pool : addrOf poolLabel = 0x10620#64 := by rw [addrOf_eq]; decide +kernel
theorem a_panic : addrOf globalPanicCountLabel = 0x10640#64 := by rw [addrOf_eq]; decide +kernel
theorem a_jt : addrOf fixupsJT = 0x10700#64 := by rw [addrOf_eq]; decide +kernel
theorem a_arm : ∀ i < 6, addrOf (fixupsArm i) = 0x10700#64 := by
  intro i hi; rw [addrOf_eq]; revert i; decide +kernel
theorem a_fixVt : fixVtA = 0x10800#64 := by
  show (Kraken.label! fixVt).toBitVec = _; rw [label!_eq]; decide +kernel
theorem a_cntVt : vtA cntVt = 0x10900#64 := by
  show (Kraken.label! cntVt).toBitVec = _; rw [label!_eq]; decide +kernel
theorem a_tlsld : addrOf inTaskTlsld = 0x10C00#64 := by rw [addrOf_eq]; decide +kernel
theorem a_dtpoff : addrOf inTaskDtpoff = 0#64 := by rw [addrOf_eq]; decide +kernel
theorem a_tbl : ∀ tb : Tbl, tb.vt = BitVec.ofNat 64 (0x10A00 + 0x40 * tb.idx) := by
  intro tb; show (Kraken.label! tb.vtLabel).toBitVec = _; rw [label!_eq]; cases tb <;> decide +kernel
theorem l_fixTr : Kraken.label! finishFixupsTrampoline = 0 := by rw [label!_eq]; decide +kernel
theorem l_cntTr : Kraken.label! finishCountsTrampoline = 0 := by rw [label!_eq]; decide +kernel
theorem l_tblTr : ∀ tb : Tbl, Kraken.label! tb.kind.trampoline = 0 := by
  intro tb; rw [label!_eq]; cases tb <;> decide +kernel
theorem l_syms : ∀ l ∈ runtimeSyms, Kraken.label! l = 0 := by
  intro l hl; rw [label!_eq]; revert l; decide +kernel

theorem got_labels : ∀ l ∈ runtimeSyms,
    (witAddr (gotLabel l)).toBitVec = BitVec.ofNat 64 (0x10D00 + 8 * runtimeSyms.idxOf l) ∧
      runtimeSyms.idxOf l < 13 := by
  decide +kernel

theorem gotAddr_add {l : Label} (h : l ∈ runtimeSyms) (i : Nat) (hi : i < 8) :
    (gotAddr l + BitVec.ofNat 64 i).toNat = 0x10D00 + 8 * runtimeSyms.idxOf l + i := by
  have := got_labels l h
  rw [gotAddr, label!_eq, this.1]
  have := this.2
  bv_omega

/-- A run of bytes off the GOT, `[0x10D00, 0x10D68)`. -/
theorem gotApart {a : BitVec 64} {n : Nat} (hn : a.toNat + n ≤ 2 ^ 64)
    (h : a.toNat + n ≤ 0x10D00 ∨ 0x10D68 ≤ a.toNat) : GotApart a n := by
  intro l hl i hi hin
  have e := gotAddr_add hl i hi
  have := (got_labels l hl).2
  rw [ProverX64V3Clmul.Runtime.inRange_iff hn] at hin
  omega

theorem gotApart1 {q : BitVec 64} (h : q.toNat < 0x10D00 ∨ 0x10D68 ≤ q.toNat) : GotApart q 1 :=
  gotApart (by have := q.isLt; omega) (by omega)

/-! ## The memory -/

/-- The frame's words, by offset from `R`: `IN_TASK`'s address (`64`), the run's state (`120`),
`steps` (`272`), the pair mask (`984`), the `RowSet` (`992`); every other word `0`. -/
def frameVal (o : Nat) : Nat :=
  if o = 64 then 0x10100 else if o = 120 then 0x10200 else if o = 272 then 0x10400
  else if o = 984 then 2 ^ 55 - 2 else if o = 992 then 0x10500 else 0

/-- The stack's byte `k`, from `R - 376`. -/
def stkByte (k : Nat) : UInt8 := UInt8.ofNat (frameVal ((k - 376) / 8 * 8) / 256 ^ ((k - 376) % 8))

/-- The low bytes' byte `k`, from `0x10000`: `TOPOLOGY`'s first byte `1`. -/
def lowByte (k : Nat) : UInt8 := if k = 0x600 then 1 else 0

/-- The memory: the low bytes and the stack. -/
def wmem : DataMem := writeBytes (writeBytes ∅ 0x10000#64 lowByte 0x1000) 0x1FE88#64 stkByte 2824

theorem get_stk {q : BitVec 64} (h1 : 0x1FE88 ≤ q.toNat) (h2 : q.toNat < 0x20990) :
    wmem.get? q = some (stkByte (q.toNat - 0x1FE88)) := by
  have e : (q - 0x1FE88#64).toNat = q.toNat - 0x1FE88 := by bv_omega
  rw [wmem, get?_writeBytes _ _ _ _ _ (by decide), e, ite_eq_left (by omega)]

theorem get_low {q : BitVec 64} (h1 : 0x10000 ≤ q.toNat) (h2 : q.toNat < 0x11000) :
    wmem.get? q = some (lowByte (q.toNat - 0x10000)) := by
  have e : (q - 0x10000#64).toNat = q.toNat - 0x10000 := by bv_omega
  have e' : ¬ (q - 0x1FE88#64).toNat < 2824 := by bv_omega
  rw [wmem, get?_writeBytes _ _ _ _ _ (by decide), ite_eq_right e', get?_writeBytes _ _ _ _ _ (by decide), e,
    ite_eq_left (by omega)]

theorem m_low {q : BitVec 64} (h1 : 0x10000 ≤ q.toNat) (h2 : q.toNat < 0x11000) :
    (wmem.get? q).isSome := by rw [get_low h1 h2]; rfl

theorem m_stk {q : BitVec 64} (h1 : 0x1FE88 ≤ q.toNat) (h2 : q.toNat < 0x20990) :
    (wmem.get? q).isSome := by rw [get_stk h1 h2]; rfl

/-- A zero word in the low bytes, off `TOPOLOGY`'s first byte. -/
theorem word0 {a : BitVec 64} {n : Nat} (h : ∀ i < n, 0x10000 ≤ (a + BitVec.ofNat 64 i).toNat ∧
    (a + BitVec.ofNat 64 i).toNat < 0x11000 ∧ (a + BitVec.ofNat 64 i).toNat ≠ 0x10600) :
    WordAt wmem a n 0 :=
  wordAt_of_digits (Nat.pow_pos (by decide)) fun i hi ↦ by
    obtain ⟨h1, h2, h3⟩ := h i hi
    rw [get_low h1 h2, lowByte, ite_eq_right (by omega), Nat.zero_div]
    rfl

/-- A word of the low bytes at a literal address. -/
macro "word0_at" : tactic => `(tactic| (refine word0 fun i hi ↦ ?_; bv_omega))

/-- A frame word at `R + o`. -/
theorem wordFrame {o v : Nat} (ho : o % 8 = 0) (hlt : o + 8 ≤ 2448) (hv : frameVal o = v) (hv' : v < 2 ^ 64) :
    WordAt wmem (0x20000#64 + BitVec.ofNat 64 o) 8 v :=
  wordAt_of_digits (by simpa using hv') fun i hi ↦ by
    have e : (0x20000#64 + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = 0x20000 + o + i := by bv_omega
    rw [get_stk (by omega) (by omega), e, stkByte,
      show (0x20000 + o + i - 0x1FE88 - 376) / 8 * 8 = o by omega,
      show (0x20000 + o + i - 0x1FE88 - 376) % 8 = i by omega, hv]

/-! ## The witness's values -/

abbrev wR : BitVec 64 := 0x20000#64
abbrev wIt : BitVec 64 := 0x10100#64
abbrev wCell : BitVec 64 := 0x10110#64
abbrev wRs : BitVec 64 := 0x10200#64
abbrev wSv : BitVec 64 := 0x10400#64
abbrev wRows : BitVec 64 := 0x10500#64

/-- The runtime whose invariant always holds. -/
def wrt : Runtime := ⟨fun _ _ ↦ True, fun _ _ _ _ _ ↦ trivial⟩

/-- The runtime owns nothing, nothing is live. -/
abbrev wσ : RtState := ⟨fun _ ↦ False, [], fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩

/-- The thread's scratch at `0x10300`, no lines. -/
abbrev wTbs : Nat → BitVec 64 := fun _ ↦ 0x10300#64
abbrev wLines : Nat → BitVec 64 × Nat := fun _ ↦ (0#64, 0)

/-- No caller's value: an empty `RowSet`, no parts. -/
def wA : ASrc :=
  ⟨fun _ ↦ 0, fun _ ↦ ⟨0#64, 0#64⟩, fun _ ↦ 0, fun _ _ ↦ 0#64, fun _ ↦ 0#64, fun _ ↦ 0, fun _ _ ↦ 0#64,
    fun _ _ ↦ 0, fun _ _ _ ↦ 0, fun _ _ _ ↦ 0#64, fun _ _ _ ↦ 0, []⟩

theorem wA_blks : wA.sfBlks ++ wA.Bs = [] := by
  simp [ASrc.sfBlks, ASrc.sfBlk, wA, VecHdr.block, Trace.Append.Tbl.all]

/-! ## The bytes, by place -/

/-- A byte off the runtime's state: not in the GOT, not the scratch's cell. -/
theorem offRt {q : BitVec 64} (hg : q.toNat < 0x10D00 ∨ 0x10D68 ≤ q.toNat)
    (hc : q.toNat < 0x10300 ∨ 0x10328 ≤ q.toNat) : OffRt wσ 1 wTbs 0 wLines q := by
  refine ⟨fun h ↦ h, gotApart1 hg, fun i hi hs ↦ ?_⟩
  rcases hs with hs | hs
  · simp only [scratchCell, scratchCellBytes] at hs
    unfold InRange at hs
    bv_omega
  · simp [lineBlock, InRange] at hs

theorem not_stk {q : BitVec 64} (h : q.toNat < 0x1FE88 ∨ 0x20990 ≤ q.toNat) : ¬ stk wR 368 q := by
  unfold stk InRange; bv_omega

theorem stk_iff {q : BitVec 64} (h : stk wR 368 q) : 0x1FE88 ≤ q.toNat ∧ q.toNat < 0x20990 := by
  unfold stk InRange at h; bv_omega

theorem not_it {q : BitVec 64} (h : q.toNat ≠ 0x10100) : ¬ InRange wIt 1 q := by
  unfold InRange; bv_omega

/-- **A quiet byte** in the low bytes: off the GOT, the scratch's cell and `IN_TASK`. -/
theorem quiet {q : BitVec 64} (h1 : 0x10000 ≤ q.toNat) (h2 : q.toNat < 0x11000)
    (hg : q.toNat < 0x10D00 ∨ 0x10D68 ≤ q.toNat) (hc : q.toNat < 0x10300 ∨ 0x10328 ≤ q.toNat)
    (hi : q.toNat ≠ 0x10100) :
    Quiet wR 368 wIt 1 wσ wTbs 0 wLines (fun _ ↦ []) 0 0#64 (fun _ ↦ 0#64) 0 wmem q :=
  ⟨m_low h1 h2, offRt hg hc, not_stk (by omega), not_it hi, fun h ↦ absurd h (by decide),
    fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩

theorem statics_iff {q : BitVec 64} (h : Statics q) : 0x10600 ≤ q.toNat ∧ q.toNat < 0x10648 := by
  rcases h with h | h | h <;> simp only [a_topo, a_pool, a_panic, topoBytes, poolStaticBytes] at h <;>
    unfold InRange at h <;> bv_omega

/-- The bytes `RowSet::append` reads lie in `[0x10110, 0x10C10)`, off the GOT, the scratch's cell,
`IN_TASK` and `steps`' header. -/
theorem reads_iff {q : BitVec 64} (h : wA.Reads wRows 0#64 0 wCell q) :
    0x10110 ≤ q.toNat ∧ q.toNat < 0x10C10 ∧ (q.toNat < 0x10300 ∨ 0x10328 ≤ q.toNat) ∧
      (q.toNat < 0x10400 ∨ 0x10418 ≤ q.toNat) ∧ q.toNat ≠ 0x10100 := by
  rcases h with h | ⟨tb, c, hc, -⟩ | ⟨tb, h⟩ | h | h | h | ⟨tb, p, hp, -⟩ | ⟨tb, j, hj, -⟩
  · unfold InRange at h; bv_omega
  · exact absurd hc (Nat.not_lt_zero _)
  · rw [a_tbl] at h
    have := Trace.Append.Tbl.idx_le tb
    unfold InRange at h
    simp only [vtableCall] at h
    bv_omega
  · rw [a_tlsld] at h; unfold InRange at h; bv_omega
  · have := statics_iff h; omega
  · unfold InRange at h; bv_omega
  · exact absurd hp (Nat.not_lt_zero _)
  · exact absurd hj (Nat.not_lt_zero _)

/-! ## `FinishPre` -/

/-- **`FinishPre` holds** of the witness. -/
theorem finishPre_inhabited :
    FinishPre wrt 368 0 0 0 0 0 128 0 wR wIt wCell 0#64 wRs 0#64 (fun _ ↦ 0#64) 0 0 1 0 wσ wTbs 0 wLines
      (fun _ ↦ []) (fun _ ↦ False) wSv ⟨0#64, 0#64⟩ 0 [] (fun _ ↦ 0#64) (fun _ ↦ 0) wIt wRows wmem := by
  have nil0 : ∀ {p : Nat → Prop}, ∀ k < 0, p k := fun _ h ↦ absurd h (Nat.not_lt_zero _)
  have blk0 : (⟨0#64, 0#64⟩ : VecHdr).block 200 = [] := rfl
  have noReg : ∀ q, ¬ InRegions ((⟨0#64, 0#64⟩ : VecHdr).block 200) q := fun q ⟨b, hb, _⟩ ↦ by
    rw [blk0] at hb; cases hb
  have noLive : ∀ q, ¬ InLive wσ q := fun q ⟨b, hb, _⟩ ↦ by cases hb
  have noBase : ∀ q, ¬ InRange (0#64) (584 * 0) q := fun q h ↦ by unfold InRange at h; omega
  -- The runtime.
  have hgot : GotSlots wσ wmem := by
    refine ⟨fun l hl ↦ ?_, ⟨(fun b hb ↦ by cases hb), gotPairwise_of (base := 0x10D00) fun l hl ↦ ?_⟩⟩
    · have hj := (got_labels l hl).2
      rw [l_syms l hl]
      refine ⟨word0 fun i hi ↦ ?_, ?_, fun i _ h ↦ h⟩
      · rw [gotAddr_add hl i hi]; omega
      · unfold NoWrap
        have := gotAddr_add hl 0 (by decide)
        rw [BitVec.add_zero] at this
        omega
    · have := gotAddr_add hl 0 (by decide)
      rwa [BitVec.add_zero] at this
  have hrt : RtAt wrt wσ wmem :=
    ⟨trivial, ⟨⟨(fun b hb ↦ by cases hb), ⟨List.Pairwise.nil, (fun b hb ↦ by cases hb)⟩⟩, hgot⟩⟩
  -- The thread's scratch.
  have htls : TlsScratch wσ 1 wTbs 0 wLines wmem := by
    intro i hi
    have hcell : scratchCell (wTbs i) 0 = 0x10300#64 := by simp [scratchCell]
    refine ⟨?_, fun h ↦ absurd h (by simp), fun j hj hij ↦ absurd (by omega) hij,
      fun p _ ↦ ⟨fun h ↦ h, by simp [lineBlock, InRange]⟩⟩
    rw [hcell]
    refine ⟨by word0_at, by word0_at, by word0_at, ⟨0, by word0_at, le_rfl⟩, ⟨0, by word0_at, .inl rfl⟩,
      rfl, by unfold NoWrap; simp, fun i hi ↦ absurd hi (by simp),
      fun i hi ↦ by simp only [scratchCellBytes] at hi; exact m_low (by bv_omega) (by bv_omega),
      by unfold NoWrap scratchCellBytes; simp⟩
  -- `TOPOLOGY`: one thread.
  have htopo : TopologyAt 1 wmem := by
    refine ⟨1, 0, ?_, ?_, ?_, rfl, le_rfl⟩ <;> rw [a_topo]
    · refine wordAt_of_digits (by decide) fun i hi ↦ ?_
      have e : (0x10600#64 + BitVec.ofNat 64 i).toNat = 0x10600 + i := by bv_omega
      rw [get_low (by omega) (by omega), e]
      revert i; decide
    · word0_at
    · word0_at
  have hpub : PubPre 1 wIt wCell 0 wσ wmem :=
    { topo := htopo, inTask := by word0_at, cellW := by word0_at, w0 := by decide
      topoNw := by rw [a_topo]; unfold NoWrap; decide, poolNw := by rw [a_pool]; unfold NoWrap; decide
      panicNw := by rw [a_panic]; unfold NoWrap; decide
      itStatics := fun h ↦ by have := statics_iff h; simp at this
      itCell := by unfold InRange; decide, itOwn := fun h ↦ h, itGot := gotApart1 (by decide) }
  have hmStk : ∀ q, stk wR 368 q → (wmem.get? q).isSome ∧ ¬ wσ.own q := fun q hq ↦
    ⟨m_stk (stk_iff hq).1 (stk_iff hq).2, fun h ↦ h⟩
  have hfgot : GotApart (wR - BitVec.ofNat 64 (368 + 8)) (368 + 2456) := gotApart (by decide) (by decide)
  have hcntVt : ∀ i < 8, (cntVtSlot + BitVec.ofNat 64 i).toNat = 0x10928 + i := fun i hi ↦ by
    simp only [cntVtSlot, a_cntVt, vtableCall]; bv_omega
  have hfixVt : ∀ i < 8, (fixVtA + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i).toNat = 0x10828 + i :=
    fun i hi ↦ by rw [a_fixVt]; simp only [vtableCall]; bv_omega
  -- The statics.
  have hstat : ∀ q, Statics q → (wmem.get? q).isSome ∧ OffRt wσ 1 wTbs 0 wLines q ∧ ¬ stk wR 368 q := by
    intro q hq
    have := statics_iff hq
    exact ⟨m_low (by omega) (by omega), offRt (by omega) (by omega), not_stk (by omega)⟩
  have hjt : ∀ q, InRange (addrOf fixupsJT) 24 q → 0x10700 ≤ q.toNat ∧ q.toNat < 0x10718 := by
    intro q h; rw [a_jt] at h; unfold InRange at h; bv_omega
  have hfar : ∀ q, FixFar (fun _ ↦ []) 0#64 0 (fun _ ↦ False) q → 0x10700 ≤ q.toNat ∧ q.toNat < 0x10718 := by
    rintro q (h | h | h | ⟨k, hk, -⟩)
    · exact h.elim
    · exact absurd h (noBase q)
    · exact hjt q h
    · exact absurd hk (Nat.not_lt_zero _)
  have hcfar : ∀ q, CntFar 0#64 wRs 0#64 (fun _ ↦ 0#64) 0 0 q → 0x10220 ≤ q.toNat ∧ q.toNat < 0x10230 := by
    rintro q (h | h | ⟨j, hj, -⟩)
    · exact absurd h (noBase q)
    · unfold InRange at h; bv_omega
    · exact absurd hj (Nat.not_lt_zero _)
  have hstkOff : ∀ q, stk wR 368 q → OffRt wσ 1 wTbs 0 wLines q := fun q hq ↦ by
    have := stk_iff hq; exact offRt (by omega) (by omega)
  have hitOff : ∀ q, InRange wIt 1 q → OffRt wσ 1 wTbs 0 wLines q := fun q hq ↦ by
    unfold InRange at hq; exact offRt (by bv_omega) (by bv_omega)
  have hfix : FixSite wrt 368 0 0 wR wIt wCell 0#64 0 1 0 wσ wTbs 0 wLines (fun _ ↦ []) (fun _ ↦ False) wmem :=
    { head :=
        { frame := fun i hi ↦ m_stk (by bv_omega) (by bv_omega)
          frameNw := by unfold NoWrap; decide
          frameTopo := by rw [a_topo]; unfold Apart; decide
          frameIt := by unfold Apart; decide
          topo := htopo, topoNw := by rw [a_topo]; unfold NoWrap; decide
          T32 := by decide, itW := by word0_at, itNw := by unfold NoWrap; decide
          itTopo := by rw [a_topo]; unfold Apart; decide
          wL := wordFrame (o := 16) (by decide) (by decide) rfl (by decide)
          wBase := wordFrame (o := 24) (by decide) (by decide) rfl (by decide)
          wIt := wordFrame (o := 64) (by decide) (by decide) rfl (by decide)
          L63 := by decide }
      pub := hpub, frame := ⟨by decide, by decide⟩, align := by decide
      sw := by decide, sd := by decide, lowOk := hmStk, got := hfgot, rt := hrt
      statLow := fun q hq ↦ (hstat q hq).2.2
      cellLow := fun i hi ↦ not_stk (by bv_omega)
      itLow := not_stk (by decide)
      vt := by rw [l_fixTr]; exact word0 fun i hi ↦ by rw [hfixVt i hi]; omega
      vtNw := by rw [a_fixVt]; unfold NoWrap; decide
      vtOff := fun i hi ↦ ⟨not_stk (by rw [hfixVt i hi]; omega), not_it (by rw [hfixVt i hi]; omega)⟩
      outs :=
        { segs := nil0, mapped := nil0, apart := fun _ _ ↦ nil0
          outs := fun i hi ↦ absurd hi (by omega), outLow := by decide
          low := fun p h ↦ by rcases h with h | ⟨k, hk, -⟩; exact h.elim; exact absurd hk (Nat.not_lt_zero _) }
      jt := fun i hi ↦ ⟨0, by rw [a_jt]; exact word0 fun j hj ↦ by bv_omega, by
        rw [a_jt, a_arm i hi]; decide⟩
      jtNw := by rw [a_jt]; unfold NoWrap; decide
      jtSeg := fun _ _ ↦ nil0
      frameSeg := fun _ _ ↦ nil0
      far := fun q hq ↦ by have := hfar q hq; exact ⟨not_stk (by omega), not_it (by omega)⟩
      tls := htls
      rtOff := fun q hq ↦ by
        rcases hq with hq | hq | hq
        · exact hstkOff q hq
        · exact hitOff q hq
        · have := hfar q hq; exact offRt (by omega) (by omega)
      statOff := fun q hq ↦ (hstat q hq).2.1
      statSeg := fun _ _ ↦ nil0
      pool := fun h ↦ absurd h (by decide) }
  have hcnt : CntSite wrt 368 0 0 0 wR wIt wCell 0#64 wRs 0#64 (fun _ ↦ 0#64) 0 0 1 0 wσ wTbs 0 wLines wmem :=
    { frame := ⟨by decide, by decide⟩, align := by decide, sw := by decide, sd := by decide
      sa := by decide, lowOk := hmStk, got := hfgot, rt := hrt, topo := htopo
      topoNw := hpub.topoNw, poolNw := hpub.poolNw
      panicNw := hpub.panicNw, tlt := by decide, cellW := by word0_at, w0 := by decide
      itm := fun i hi ↦ m_low (by bv_omega) (by bv_omega), itNw := BitVec.isLt _
      itStatics := hpub.itStatics, itCell := hpub.itCell, itOwn := fun h ↦ h
      itGot := gotApart1 (by decide)
      statLow := fun q hq ↦ (hstat q hq).2.2
      cellLow := fun i hi ↦ not_stk (by bv_omega)
      cellOwn := fun _ _ h ↦ h, itLow := not_stk (by decide)
      vt := by rw [l_cntTr]; exact word0 fun i hi ↦ by rw [hcntVt i hi]; omega
      vtNw := by rw [a_cntVt]; unfold NoWrap; decide
      vtOff := fun i hi ↦ ⟨not_stk (by rw [hcntVt i hi]; omega), not_it (by rw [hcntVt i hi]; omega),
        fun h ↦ h⟩
      wL := wordFrame (o := 16) (by decide) (by decide) rfl (by decide)
      wBase := wordFrame (o := 24) (by decide) (by decide) rfl (by decide)
      wEnd := wordFrame (o := 104) (by decide) (by decide) rfl (by decide)
      wIt := wordFrame (o := 64) (by decide) (by decide) rfl (by decide)
      wRs := wordFrame (o := 120) (by decide) (by decide) rfl (by decide)
      rsTot := by word0_at, rsP := by word0_at, rsNw := by unfold NoWrap; decide
      outs := fun i hi ↦ absurd hi (by omega), outNw := by decide, o64 := by decide
      segW := nil0
      cnt := ⟨fun _ _ _ _ h ↦ absurd h (Nat.not_lt_zero _), nil0⟩
      cntM := nil0, cntNw := nil0, totNw := by decide
      far := fun q hq ↦ by
        have := hcfar q hq
        exact ⟨not_stk (by omega), not_it (by omega), fun hs ↦ by have := statics_iff hs; omega⟩
      frameCnt := fun _ _ ↦ nil0, farCnt := fun _ _ ↦ nil0, tls := htls
      rtOff := fun q hq ↦ by
        rcases hq with hq | hq | hq
        · exact hstkOff q hq
        · exact hitOff q hq
        · have := hcfar q hq; exact offRt (by omega) (by omega)
      statOff := fun q hq ↦ (hstat q hq).2.1
      statCnt := fun _ _ ↦ nil0
      pool := fun h ↦ absurd h (by decide) }
  -- `RowSet::append`'s precondition.
  have hrows : ∀ (tb : Tbl) {o : Nat}, o + 8 ≤ 32 → WordAt wmem (wRows + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 o) 8 0 := by
    intro tb o ho
    have := Trace.Append.Tbl.idx_le tb
    rw [Trace.Append.Tbl.H_eq]
    exact word0 fun i hi ↦ by bv_omega
  have happ : AppSite wA wR 368 wIt wCell 0#64 1 wσ wTbs 0 wLines (fun _ ↦ []) 0 0#64 (fun _ ↦ 0#64) 0 wmem
      wSv ⟨0#64, 0#64⟩ wRows wIt 128 0 0 :=
    { itTbk := by rw [xorIt, a_dtpoff, BitVec.add_zero]
      sw := by decide, sd := by decide, sfNw := by unfold NoWrap; decide
      vec := fun tb ↦ ⟨by have := hrows tb (o := 0) (by decide); rwa [BitVec.add_zero] at this,
        hrows tb (o := 8) (by decide)⟩
      clen := fun tb ↦ hrows tb (o := 16) (by decide)
      len := fun tb ↦ by have := hrows tb (o := 24) (by decide); rwa [add_ofNat_add_ofNat] at this
      c0cap := fun _ ↦ le_rfl, cap63 := fun _ ↦ by simp [wA], c0le := fun _ ↦ Nat.zero_le _
      ptrs := fun _ ↦ nil0, op := nil0, ol := nil0, cp := fun _ ↦ nil0, nc := fun _ ↦ nil0
      cl := fun _ ↦ nil0, rsNw := fun _ ↦ nil0, vecNw := fun _ ↦ nil0
      tasks := fun _ ↦ by simp [Trace.Append.Parts.chunksBefore]
      rowsLt := fun _ ↦ by simp [Trace.Append.Parts.rowsBefore, wA]
      srcW := fun _ ↦ nil0, srcRows := fun _ _ _ ↦ nil0
      srcStill := fun _ ⟨_, _, hj, _⟩ ↦ absurd hj (Nat.not_lt_zero _)
      live := fun b hb ↦ by rw [wA_blks] at hb; cases hb
      blkSteps := fun b hb ↦ by rw [wA_blks] at hb; cases hb
      blkLines := fun b hb ↦ by rw [wA_blks] at hb; cases hb
      sfApart := fun tb _ _ b hb ↦ by simp [ASrc.sfBlk, wA, VecHdr.block] at hb
      chunkNe := fun _ ↦ nil0, chunkInj := fun _ _ _ h ↦ absurd h (Nat.not_lt_zero _)
      bsOther := fun b hb ↦ by cases hb
      rsB := fun _ ↦ nil0, vecB := fun _ ↦ nil0, srcB := fun _ ↦ nil0, offsB := fun _ ↦ nil0
      calm := fun q hq ↦ by
        have := reads_iff hq
        exact ⟨quiet (by omega) (by omega) (by omega) this.2.2.1 this.2.2.2.2, noReg q,
          fun h ↦ by unfold InRange at h; bv_omega⟩
      noLive := fun q _ ↦ noLive q
      poolBlk := fun hT ↦ absurd hT (by decide)
      cellGot := fun i hi q hq ↦ by
        simp only [scratchCell, scratchCellBytes] at hq; unfold InRange at hq
        exact gotApart1 (by bv_omega)
      hdrApart := fun tb q hq ↦ by
        have := Trace.Append.Tbl.idx_le tb
        rw [Trace.Append.Tbl.H_eq] at hq
        unfold InRange at hq
        refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun hs ↦ by have := statics_iff hs; bv_omega, fun h ↦ ?_, fun h ↦ ?_⟩
        · rw [a_tbl] at ht; have := Trace.Append.Tbl.idx_le t; simp only [vtableCall] at ht
          unfold InRange at ht; bv_omega
        · unfold InRange at h; bv_omega
        · rw [a_tlsld] at h; unfold InRange at h; bv_omega
      vt := fun tb ↦ by
        rw [l_tblTr, a_tbl]
        have := Trace.Append.Tbl.idx_le tb
        exact word0 fun i hi ↦ by simp only [vtableCall]; bv_omega
      vtNw := fun tb ↦ by
        rw [a_tbl]; have := Trace.Append.Tbl.idx_le tb; unfold NoWrap; simp only [vtableCall]; bv_omega
      xtlsNw := by rw [a_tlsld]; unfold NoWrap; decide
      xtlsOff := by rw [a_tlsld]; word0_at }
  exact
    { fix := hfix, cnt := hcnt
      apart := ⟨fun _ _ h ↦ absurd h (Nat.not_lt_zero _), nil0⟩
      cntSeg := fun _ _ ↦ nil0
      cellOff := fun i hi ↦ offRt (by bv_omega) (by bv_omega)
      vtOff := fun i hi ↦ offRt (by rw [hcntVt i hi]; omega) (by rw [hcntVt i hi]; omega)
      statM := fun q hq ↦ (hstat q hq).1
      sr := by decide, sm := by decide, sap := by decide, sf := by decide, L55 := by decide
      wSv := wordFrame (o := 272) (by decide) (by decide) rfl (by decide)
      wMask := wordFrame (o := 984) (by decide) (by decide) rfl (by decide)
      wRows := wordFrame (o := 992) (by decide) (by decide) rfl (by decide)
      hdr := ⟨by word0_at, by word0_at, by word0_at, le_rfl⟩
      cap63 := by decide, bytes := fun i hi ↦ absurd hi (Nat.not_lt_zero _), B0len := rfl
      blk := fun b hb ↦ by rw [blk0] at hb; cases hb
      blkLine := fun b hb ↦ by rw [blk0] at hb; cases hb
      outLn := nil0, outNl := nil0, srcNw := nil0
      quiet := fun q hq ↦ by
        rcases hq with hq | hq | ⟨j, hj, -⟩
        · unfold InRange at hq; exact quiet (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega)
        · exact absurd hq (noReg q)
        · exact absurd hj (Nat.not_lt_zero _)
      svNw := by unfold NoWrap; decide, svGot := gotApart (by decide) (by decide)
      svBlk := fun q _ ↦ noReg q
      outSteps := fun q hq ↦ absurd hq (noBase q)
      srcSteps := nil0
      stkLive := fun q _ ↦ noLive q
      app := ⟨wA, happ⟩ }

end

#guard_axioms ProverX64V3Clmul.Pool.FinishCall.Witness.finishPre_inhabited

end ProverX64V3Clmul.Pool.FinishCall.Witness
