module

public import ProverX64V3Clmul.Ntt.Transform.ValTpOut

/-!
# The kit's context at a dispatch's head

A dispatch of `transform` the kit runs does so in the kit's context `Call.kctx w0`: `transform`'s runtime and pool,
the dispatcher's `IN_TASK` and `WORKER_ID` (holding `w0`), the workers' scratches; the kit's frame from `8` bytes below
`transform`'s frame (RSP `- 16` in the body) to the entry's return address (`640` bytes); the callees' stack the
`S - fsz` bytes below it. The kit's call's stack is then `transform`'s (`Call.kstk_iff`).

`Call.headInv`: the kit's facts at the head (`HeadInv`) from the dispatches' so far (`Call.DoneAt`), `IN_TASK` clear,
the read-only bytes the dispatches read as at the entry (`Call.RoAt`) and `TransformPre`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Runtime (Statics PubPre PubBytes poolMem_congr)

/-- `omega` with `2^64` an atom. -/
local macro "omega64" : tactic => `(tactic| (generalize (2 : Nat) ^ 64 = M at *; omega))

@[expose] public section

namespace Call
variable [Kraken.Labels] (c : Call)

/-- **The kit's context of `transform`'s dispatches**, `WORKER_ID` holding `w0`: the frame's base `8` below the
frame's (`kbase`), the callees' stack the `S - fsz` bytes from the stack's lowest. -/
def kctx (w0 : Nat) : DispCtx :=
  ⟨c.rt, ⟨c.T, c.pool, c.wp, c.itA, c.cell, w0, c.sc.tbs, c.sc.off⟩,
    rspOf c.m0 - BitVec.ofNat 64 fsz - 8#64, rspOf c.m0 - BitVec.ofNat 64 c.S, c.S - fsz⟩

end Call

section
variable [Host] {c : Call}

/-- The kit's frame base: `632` below the entry's RSP. -/
theorem Pre.kbase_toNat (h : Pre c) (w0 : Nat) : (c.kctx w0).base.toNat = (rspOf c.m0).toNat - 632 := by
  obtain ⟨-, hal, hRt, -⟩ := h.pre
  have hS := h.stack
  have h0 := hRt.1.1
  unfold fsz at hS
  have e1 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf c.m0) (n := 624) (by omega)
  show (rspOf c.m0 - BitVec.ofNat 64 624 - BitVec.ofNat 64 8).toNat = _
  rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by rw [e1]; omega), e1]
  omega

/-- **`transform`'s frame is the kit's.** -/
theorem Pre.kframeOk (h : Pre c) (hS : fsz + 8 ≤ c.S) {K : DispSite} (hK : K.fsz = 640) (w0 : Nat) :
    FrameOk K (c.kctx w0) := by
  obtain ⟨-, hal, hRt, -⟩ := h.pre
  have h0 := hRt.1.1
  have h1 := hRt.1.2.1
  have eb := h.kbase_toNat w0
  have e3 : (rspOf c.m0 - BitVec.ofNat 64 c.S).toNat = (rspOf c.m0).toNat - c.S :=
    ProverAsm.Commit.X64.toNat_sub_ofNat h0
  unfold fsz at hS
  refine ⟨show 8 ≤ c.S - fsz by unfold fsz; omega, ?_, ?_, by rw [hK]; decide, ?_⟩
  · show (rspOf c.m0 - BitVec.ofNat 64 c.S).toNat + (c.S - fsz - 8) = (c.kctx w0).base.toNat
    rw [eb, e3]
    unfold fsz
    omega64
  · rw [eb, hK]
    omega64
  · rw [eb]
    omega64

/-- **The kit's call's stack is `transform`'s.** -/
theorem Pre.kstk_iff (hS : fsz + 8 ≤ c.S) {K : DispSite} (hK : K.fsz = 640) (w0 : Nat) {q : BitVec 64} :
    K.Stk (c.kctx w0) q ↔ scratchRet c.m0 c.S q := by
  show InRange (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S - fsz - 8 + K.fsz) q ↔ _
  rw [hK, show c.S - fsz - 8 + 640 = c.S + 8 by unfold fsz at hS ⊢; omega]
  rfl

/-- `TransformPre`'s regions. -/
abbrev Call.rs (c : Call) (ev tb : BitVec 64) : List (BitVec 64 × Nat) :=
  (off (rspOf c.m0) 8, 8) :: (c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++
    tableRegions transformTables ++ trInl c.sc)

/-- `TransformPre`'s writable regions: `Call.rs` but the read-only ones (`trRo`), which `RegionsRo` lets share
bytes. -/
abbrev Call.rw (c : Call) (ev tb : BitVec 64) : List (BitVec 64 × Nat) :=
  (off (rspOf c.m0) 8, 8) :: (c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++ trIt c.sc)

/-- **A region of `TransformPre`'s**: its bytes off the stack, none of the runtime's, no GOT slot's, no scratch's, none
a dispatch reads and none of the threads' memory. -/
theorem Pre.rs_off (h : Pre c) {ev tb : BitVec 64}
    (hR : RegionsRo c.σ c.m0 c.S (c.rw ev tb) trRo)
    (hSP : ScratchPre c.T c.sc (c.rs ev tb))
    (hSA : SharedApart c.σ c.S c.pool c.wp c.T c.cell c.sc (c.rs ev tb) c.m0 (tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf scratchTlsIndexLabel]))
    {r : BitVec 64 × Nat} (hr : r ∈ c.rs ev tb) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    ¬ scratchRet c.m0 c.S q ∧ ¬ c.σ.own q ∧ GotApart q 1 ∧ ¬ InRegions (c.sc.regions c.T) q ∧
      ¬ c.Rd0 q := by
  obtain ⟨-, -, hRt, -⟩ := h.pre
  have hnw : NoWrap (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) := by
    have := hRt.1.2.1
    have := hRt.1.1
    have := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf c.m0) (n := c.S) hRt.1.1
    unfold NoWrap
    omega
  have hreg := hR.entry (mem_rw_tables hr)
  refine ⟨fun hs ↦ not_both_of_apart hreg.1.2 hreg.1.1 hnw hq hs, fun ho ↦ ?_, gotApart_one hreg.2.2 hq,
    fun hs ↦ hSP _ hs ⟨r, hr, hq⟩, fun hd ↦ (hSA.2.2.2.1 _ hd).2.2.2 ⟨_, List.mem_append_right _ hr, hq⟩⟩
  obtain ⟨i, hi, he⟩ := inRange_off hq
  rw [he] at ho
  exact hreg.2.1 i hi ho

/-- **What a worker's start only reads** (`ThreadRo`), with two threads or more: data memory at the entry, off the stack, none
the runtime could change, no scratch's, none the pool's threads write, and none `transform` writes. -/
theorem Pre.threadRo_off (h : Pre c) (h2 : 2 ≤ c.T) {q : BitVec 64} (hq : ThreadRo q) :
    (c.m0.dmem.get? q).isSome ∧ ¬ scratchRet c.m0 c.S q ∧ ¬ RtMem c.σ c.T c.sc.lines c.m0.dmem q ∧
      ¬ InRegions (c.sc.regions c.T) q ∧ ¬ PoolOrLate c.σ c.pool c.wp c.T c.sc.tbs c.m0.dmem q ∧
      ¬ c.Wr q ∧ q ≠ c.sc.tbs 0 + addrOf inTaskDtpoffLabel := by
  obtain ⟨-, -, -, hPR, -, -, -, -, -, -, ev, tb, -, hrdx, -, -, -, -, -, -, -, -, hr8, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, hR, -, -, -, -, -, -, -, hSA, -⟩ := h.pre
  have hm : (c.m0.dmem.get? q).isSome := (hSA.2.2.2.2.2 h2).1 q (.inr hq)
  -- a byte of a writable region of `transform`'s is none of these
  have nrw : ∀ r ∈ c.rw ev tb, ¬ InRange r.1 r.2 q := fun r hr hin ↦ by
    have hrs : r ∈ c.rs ev tb := by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact List.mem_cons_self
      rcases List.mem_append.mp hr with hr | hr
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hr))
      · rw [List.mem_singleton] at hr
        subst hr
        exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
    rcases hq with hg | ⟨l, hl, hl'⟩
    · exact (hSA.2.2.2.1 q (.inr (.inr ⟨h2, .inr hg⟩))).2.2.2 ⟨r, List.mem_append_right _ hrs, hin⟩
    · obtain ⟨-, hix⟩ := (hSA.2.2.2.2.1 h2 l hl q hl').2.2.2.2 r hrs hin
      have ha := hR.cross (List.mem_append_right _ hix) hr
      have hnw := (hR.entry (mem_rw_tables hrs)).1.1
      exact not_both_of_apart ha hnw hnw hin hin
  have hoff : ¬ scratchRet c.m0 c.S q ∧ ¬ c.σ.own q ∧ ¬ InRegions (c.sc.regions c.T) q := by
    rcases hq with hg | ⟨l, hl, hl'⟩
    · obtain ⟨a1, a2, -, a4⟩ := hSA.2.2.2.1 q (.inr (.inr ⟨h2, .inr hg⟩))
      exact ⟨a1, a2, fun ⟨r, hr, hin⟩ ↦ a4 ⟨r, List.mem_append_left _ hr, hin⟩⟩
    · obtain ⟨a1, a2, -, a4, -⟩ := hSA.2.2.2.2.1 h2 l hl q hl'
      exact ⟨a1, a2, a4⟩
  have mA : ∀ r ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb, r ∈ c.rw ev tb := fun r hr ↦
    List.mem_cons_of_mem _ (List.mem_append_left _ hr)
  refine ⟨hm, hoff.1, ?_, hoff.2.2, ?_, ?_, fun he ↦ ?_⟩
  · rintro (h5 | h5 | ⟨i, hi, h5⟩)
    · exact hoff.2.1 h5
    · rw [Option.isNone_iff_eq_none] at h5
      rw [h5] at hm
      exact absurd hm (by decide)
    · exact hoff.2.2 ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, h5⟩
  · obtain ⟨n1, n2⟩ := (hPR.2.2.2 h2).2.2 q hq
    exact fun h ↦ h.elim n1 fun h ↦ n2 h.2
  · rintro (h5 | h5 | h5)
    · exact nrw _ (mA (reg c.m0 .rdi, 48) (by simp [TransformArgs.regions])) h5
    · exact nrw _ (mA (c.a.w, 8 * (c.a.windowRows * c.a.numNtts)) (by simp [TransformArgs.regions])) h5
    · exact nrw _ (mA (c.a.src, 32) (by simp [TransformArgs.regions])) h5
  · exact nrw _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)))
      (he ▸ ProverX64V3Clmul.DispKit.inRange_self _)

/-- **The threads stay ready to start** across the dispatches before the sink's first call. -/
theorem Call.DoneAt.startReady (h : Pre c) {σc : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hd : c.DoneAt [] σc lines d) : StartReady σc c.T c.sc.tbs d.dmem := fun h2 ↦ by
  obtain ⟨e, hD, ⟨-, he⟩, hSO, hK⟩ := hd
  obtain rfl := he rfl
  have hth : SameThreads c.σ σc := hD.2.2.2.2.2.2.2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, hSA, -⟩ := h.pre
  have hS := hSA.2.2.2.2.2
  have ro : ∀ q, ThreadRo q → d.dmem.get? q = c.m0.dmem.get? q := fun q hq ↦ by
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h.threadRo_off h2 hq
    refine hSO q ?_
    rintro (⟨h5 | h5 | h5 | h5 | (⟨i, hi, h5 | h5⟩ | h5 | h5), -⟩ | h5 | h5)
    · exact b2 (scratch_ret h5)
    · exact b3 (.inl h5)
    · exact b3 (.inr (.inl h5))
    · exact b5 h5
    · exact b4 ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, h5⟩
    · exact b3 (.inr (.inr ⟨i, hi, h5⟩))
    · exact b3 (.inl h5)
    · exact b3 (.inr (.inl h5))
    · exact b6 h5
    · exact b7 h5
  have hS' : StartReady c.σ c.T c.sc.tbs d.dmem := by
    refine hS.of_agree_on (fun q hq ↦ ?_) fun _ ↦ ro
    rcases hq with hq | hq
    · exact hK q (h.wm_off (.inr (.inr ⟨h2, .inl hq⟩))).2.2.2.2.2 ((hS h2).1 q (.inl hq))
    · rw [ro q hq]
      exact (hS h2).1 q (.inr hq)
  have hσ : StartReady σc c.T c.sc.tbs d.dmem = StartReady c.σ c.T c.sc.tbs d.dmem := by
    unfold StartReady StartApart StartMem
    rw [hth.2]
  exact hσ.mpr hS' h2

/-- **The kit's context at the head**, after the dispatches so far (the runtime at `σc`, the scratches holding
`lines`), `IN_TASK` clear, the read-only bytes the dispatches read as at the entry, `WORKER_ID` holding `w0`, for a
site whose vtable is one of `transform`'s. -/
theorem Pre.headInv (h : Pre c) (hS : fsz + 8 ≤ c.S) {K : DispSite} (hK : K.fsz = 640)
    (hvt : (K.vt, K.tramp) ∈ transformVtables) {bs : List Nat} {σc : RtState} {lines : Nat → BitVec 64 × Nat}
    {d : MachineData} (hd : c.DoneAt bs σc lines d) (hit : WordAt d.dmem c.itA 1 0) (hro : c.RoAt d.dmem)
    {w0 : Nat} (hw0 : WordAt d.dmem c.cell 8 w0) (hlt : w0 < c.T) : HeadInv K (c.kctx w0) σc lines d := by
  obtain ⟨-, -, hRt, hPR0, -, -, -, -, -, hVts, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, hR, hSP, hPF, -, hIDP, -, -, -, hSA, -⟩ := h.pre
  obtain ⟨e, hD, -, -, hK0⟩ := hd
  have hst : ∀ {q}, K.Stk (c.kctx w0) q → scratchRet c.m0 c.S q := (Pre.kstk_iff hS hK w0).mp
  have hPR := hD.2.2.1
  have hTls : TlsScratch σc c.T c.sc.tbs c.sc.off lines d.dmem := hPR.1.2.2.2.1
  have hnw : NoWrap (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) := by
    have := hRt.1.2.1
    have := hRt.1.1
    have := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf c.m0) (n := c.S) hRt.1.1
    unfold NoWrap
    omega
  -- `IN_TASK`'s byte: one of `TransformPre`'s regions, data memory at the entry
  have mI : (c.itA, 1) ∈ c.rs ev tb := List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
  have itOff := fun {q} (hq : InRange c.itA 1 q) ↦ h.rs_off hR hSP hSA mI hq
  have itMap : ∀ {q}, InRange c.itA 1 q → (c.m0.dmem.get? q).isSome := fun hq ↦ by
    have := hIDP.2.2.2.2.1 0 (by decide)
    obtain ⟨j, hj, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    obtain rfl : j = 0 := by omega
    exact this
  -- the runtime's bytes at the head were the runtime's, unmapped or an old line at the entry
  have ownc : ∀ q, ¬ c.σ.own q → (c.m0.dmem.get? q).isSome → ¬ InRegions (c.sc.regions c.T) q → ¬ σc.own q := by
    intro q h1 h2 h3 ho
    rcases hD.2.2.2.2.2.2.1 q ho with h4 | h4 | ⟨r, hr, hin⟩
    · exact h1 h4
    · exact not_isNone_of_isSome h2 h4
    · have hr' : r ∈ c.sc.blocks c.T := by simpa using hr
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr'
      exact h3 ⟨_, List.mem_flatMap.mpr ⟨i, hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hin⟩
  -- a line at the head: live, so none of the runtime's, off the GOT slots, mapped; at the entry the runtime's,
  -- unmapped or an old line, so off the stack, `IN_TASK` and the bytes a dispatch reads
  have lineLive : ∀ i < c.T, ∀ q, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q →
      lineBlock (lines i) ∈ σc.live := fun i hi q hq ↦ by
    have hpos : 0 < (lines i).2 := by
      have : 0 < (lineBlock (lines i)).2 := Nat.lt_of_le_of_lt (Nat.zero_le _) hq
      exact Nat.pos_of_mul_pos_left this
    exact (hTls i hi).2.1 hpos
  have lineRt : ∀ i < c.T, ∀ q, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q →
      RtMem c.σ c.T c.sc.lines c.m0.dmem q := fun i hi q hq ↦ by
    rcases hD.2.2.2.2.1 i hi q hq with h1 | ⟨_, hr, _⟩
    · exact h1
    · exact absurd hr List.not_mem_nil
  have rtStk : ∀ q, RtMem c.σ c.T c.sc.lines c.m0.dmem q → ¬ scratchRet c.m0 c.S q := by
    rintro q (h1 | h1 | ⟨i, hi, h1⟩) hs
    · exact hRt.2.2.2.1 q hs h1
    · obtain ⟨j, hj, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hs
      exact not_isNone_of_isSome (hRt.1.2.2 j hj) h1
    · exact hIDP.2.1 q ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
        List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩ hs
  have rtIt : ∀ q, RtMem c.σ c.T c.sc.lines c.m0.dmem q → ¬ InRange c.itA 1 q := by
    rintro q (h1 | h1 | ⟨i, hi, h1⟩) hq
    · exact (itOff hq).2.1 h1
    · exact not_isNone_of_isSome (itMap hq) h1
    · exact (itOff hq).2.2.2.1 ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
        List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩
  have rtReads : ∀ q, RtMem c.σ c.T c.sc.lines c.m0.dmem q →
      ¬ c.Rd0 q :=
    fun q h1 hq ↦ (h.wm_off hq).2.2.2.2.2 h1
  -- the shared bytes at the head: a dispatch's reads at the entry, `IN_TASK`, the lines
  have hsh : ∀ q, (c.kctx w0).X.Shared lines d.dmem q →
      c.Rd0 q ∨ InRange c.itA 1 q ∨
        ∃ i < c.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q := by
    rintro q ((⟨-, hq⟩ | hq | hq) | (hq | hq | hq) | hq | hq)
    · exact .inl (hD.poolLate (.inl hq)).work
    · exact .inr (.inl hq)
    · exact .inr (.inr hq)
    · exact .inl (.inl (.inr (.inl hq)))
    · exact .inl (.inl (.inr (.inr (.inl hq))))
    · exact .inl (.inl (.inr (.inr (.inr (.inr hq)))))
    · exact .inr (.inl hq)
    · exact .inl (.inl (.inr (.inr (.inr (.inl hq)))))
  have hfix : ∀ q, (c.kctx w0).X.Fixed d.dmem q →
      c.Rd0 q ∨ InRange c.itA 1 q := by
    intro q hq
    rcases hsh q (DispPool.shared_of_fixed hq) with h1 | h1 | ⟨i, hi, h1⟩
    · exact .inl h1
    · exact .inr h1
    · rcases hq with ⟨-, h2⟩ | h2 | (h2 | h2 | h2) | h2 | h2
      · exact .inl (hD.poolLate (.inl h2)).work
      · exact .inr h2
      · exact .inl (.inl (.inr (.inl h2)))
      · exact .inl (.inl (.inr (.inr (.inl h2))))
      · exact .inl (.inl (.inr (.inr (.inr (.inr h2)))))
      · exact .inr h2
      · exact .inl (.inl (.inr (.inr (.inr (.inl h2)))))
  -- the closure's vtable: one of `TransformPre`'s regions, as at the entry
  have hvr0 : (addrOf K.vt, vtableCall + 8) ∈ vtableRegions (dispatchVtables transformVtables) :=
    List.mem_map.mpr ⟨(K.vt, vtableCall + 8), List.mem_map.mpr ⟨_, hvt, rfl⟩, rfl⟩
  have hvr : (addrOf K.vt, vtableCall + 8) ∈ roRs := List.mem_append_left _ (List.mem_append_left _ hvr0)
  have hvrs : (addrOf K.vt, vtableCall + 8) ∈ c.rs ev tb := List.mem_cons_of_mem _ (List.mem_append_right _ (mem_ro hvr))
  have hin : ∀ i < 8, InRange (addrOf K.vt) (vtableCall + 8)
      (addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [add_add_ofNat]
    exact ProverAsm.Commit.X64.inRange_add _ (by unfold vtableCall; omega)
  have hvs := hVts _ hvt
  refine ⟨h.kframeOk hS hK w0, fun q hq ↦ ?_, fun q hq hs ↦ ?_,
    fun q hq ↦ ownc q (hRt.2.2.2.1 q (hst hq)) ?_ fun hr ↦ hIDP.2.1 q hr (hst hq),
    fun l hl i hi hq ↦ hRt.2.2.2.2.2 l hl i hi (hst hq), hD.1, ?_, hPR.1.2.1, hTls, fun q hs ↦ ?_,
    fun q hs ↦ ?_, fun i hi q hq hf ↦ ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := ProverAsm.Commit.X64.InRange.exists (hst hq)
    exact hK0 _ (fun h' ↦ rtStk _ h' (hst hq)) (hRt.1.2.2 j hj)
  · rcases hsh q hs with h1 | h1 | ⟨i, hi, h1⟩
    · exact (h.wm_off h1).2.1 (hst hq)
    · exact (itOff h1).1 (hst hq)
    · exact rtStk q (lineRt i hi q h1) (hst hq)
  · obtain ⟨j, hj, rfl⟩ := ProverAsm.Commit.X64.InRange.exists (hst hq)
    exact hRt.1.2.2 j hj
  · -- the dispatcher's statics
    have itSelf : InRange c.itA 1 c.itA := ProverX64V3Clmul.DispKit.inRange_self _
    have itRs : InRegions (c.sc.regions c.T ++ c.rs ev tb) c.itA := ⟨_, List.mem_append_right _ mI, itSelf⟩
    refine ⟨hPR.1.1, hit, hw0, hlt, hSA.2.1, hSA.2.2.1, hPF.1.1, fun hs ↦ ?_,
      fun hs ↦ (hSA.2.2.2.1 _ (.inl (.inr (.inr (.inr (.inl hs)))))).2.2.2 itRs,
      ownc _ (itOff itSelf).2.1 (itMap itSelf) (itOff itSelf).2.2.2.1, (itOff itSelf).2.2.1⟩
    have hd' : DispatchReads c.pool c.wp c.T c.cell c.m0.dmem c.itA := by
      rcases hs with hs | hs | hs
      · exact .inr (.inl hs)
      · exact .inr (.inr (.inl hs))
      · exact .inr (.inr (.inr (.inr hs)))
    exact (hSA.2.2.2.1 _ (.inl hd')).2.2.2 itRs
  · rcases hsh q hs with h1 | h1 | ⟨i, hi, h1⟩
    · have ho := h.wm_off h1
      exact ⟨ownc q ho.2.2.1 ho.1 ho.2.2.2.2.1, fun _ ↦ ho.2.2.2.1⟩
    · exact ⟨ownc q (itOff h1).2.1 (itMap h1) (itOff h1).2.2.2.1, fun _ ↦ (itOff h1).2.2.1⟩
    · have hb := lineLive i hi q h1
      refine ⟨fun ho ↦ ?_, fun _ ↦ gotApart_one (hD.1.2.2.2.1 _ hb) h1⟩
      obtain ⟨j, hj, he⟩ := ProverAsm.Commit.X64.InRange.exists h1
      rw [he] at ho
      exact hD.1.2.1.1 _ hb j hj ho
  · rcases hsh q hs with h1 | h1 | ⟨i, hi, h1⟩
    · exact hK0 _ (fun h' ↦ rtReads _ h' h1) (h.wm_off h1).1
    · exact hK0 _ (fun h' ↦ rtIt _ h' h1) (itMap h1)
    · have hb := lineLive i hi q h1
      obtain ⟨j, hj, he⟩ := ProverAsm.Commit.X64.InRange.exists h1
      rw [he]
      exact (hD.1.2.1.2.2 _ hb).1 j hj
  · rcases hfix q hf with h1 | h1
    · exact rtReads q (lineRt i hi q hq) h1
    · exact rtIt q (lineRt i hi q hq) h1
  · -- the closure's vtable
    have hoff := fun i (hi : i < 8) ↦ h.rs_off hR hSP hSA hvrs (hin i hi)
    have hreg := (hR.entry (mem_rw_tables hvrs)).1
    have hIt := (hR.entry (mem_rw_tables mI)).1
    have hapI : Apart c.itA 1 (addrOf K.vt) (vtableCall + 8) :=
      hR.cross' (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)) (mem_trRo hvr)
    refine ⟨⟨hvs.1.of_agree fun i hi ↦ ?_, hvs.2⟩, fun i hi ↦ ⟨fun hs ↦ (hoff i hi).1 (hst hs), fun hs ↦ ?_⟩⟩
    · dsimp only
      exact hro _ ⟨(addrOf K.vt, vtableCall + 8), hvr, hin i hi⟩
    rcases hsh _ hs with h1 | h1 | ⟨j, hj, h1⟩
    · exact (hoff i hi).2.2.2.2 h1
    · exact not_both_of_apart hapI hIt.1 hreg.1 h1 (hin i hi)
    · have hmap : (c.m0.dmem.get? (addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)).isSome := by
        have := (hIDP.1 _ (List.mem_append_left _ hvr0)).1 (vtableCall + i) (by unfold vtableCall; omega)
        rwa [← add_add_ofNat] at this
      rcases lineRt j hj _ h1 with h2 | h2 | ⟨l, hl, h2⟩
      · exact (hoff i hi).2.1 h2
      · exact not_isNone_of_isSome hmap h2
      · exact (hoff i hi).2.2.2.1 ⟨_, List.mem_flatMap.mpr ⟨l, List.mem_range.mpr hl,
          List.mem_cons_of_mem _ List.mem_cons_self⟩, h2⟩

theorem Call.kitCtx_kctx (w0 : Nat) : c.KitCtx (c.kctx w0) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The pool's bytes that the site's facts except** (`Call.HoRun`: the `Pool`, and what the threads write late) are the pool's or the
threads' memory at the head. -/
theorem Call.own_poolLate {K : DispSite} {w0 : Nat} {σc : RtState} {lines : Nat → BitVec 64 × Nat} {d0 : MachineData}
    (hI : HeadInv K (c.kctx w0) σc lines d0) {q : BitVec 64}
    (hq : 2 ≤ c.T ∧ (InRange c.pool poolBytes q ∨ LateFree c.σ c.wp c.T c.sc.tbs q)) :
    PoolOrLate c.σ c.pool c.wp c.T c.sc.tbs d0.dmem q :=
  hq.2.elim (fun h ↦ .inl ⟨hq.1, .inl h⟩) fun h ↦ lateFree_poolLate hq.1 (hI.pool (show 2 ≤ (c.kctx w0).X.T from hq.1)).pool h

end

end

end ProverX64V3Clmul.Ntt.Transform
