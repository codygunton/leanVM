module

public import ProverX64V3Clmul.Trace.Append.Contract
public import ProverX64V3Clmul.Trace.Append.Links
public import ProverAsm.Heavy

/-!
# After `RowSet::append`: ready for the next dispatch (x86-64)

`append_ready`: from the precondition (`AppendPre`) and the postcondition's clauses (`RowSetAppendPost`), with two
threads at least, what a caller's next call that dispatches asks: the pool ready (`PoolReady`: `TOPOLOGY`, the pool
between two dispatches, `NoPanic`, `WORKER_ID` clear, the workers' scratches in place), `IN_TASK` clear, and the statics
a dispatch reads and `WORKER_ID` as at the entry.

The call may write what a worker that starts late writes (`AppW`, `AGhost.PoolX`). None of that is a static
(`AppendPre.pub_not_may`) or `IN_TASK` (`AppendPre.it_not_w`), and none of it may be unmapped: the postcondition's first
clause lets only `FreshN` go, which holds none of it (`AppendPre.x_fresh`).
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Commit.X64

public section

variable [Kraken.Labels] {rt : Runtime} {S Sw Sd : Nat} {A : AGhost} {m m' : MachineData}

/-- **The run leaves `IN_TASK` as it was**: it is none of the bytes that the postcondition lets change. -/
theorem AppendPre.it_not_w (hpre : AppendPre rt S Sw Sd A m) :
    ¬ (A.σ0.own A.it ∨ ProverAsm.Runtime.scratch m (S + 224) A.it ∨ AppW A m A.it ∨ (m.dmem.get? A.it).isNone) := by
  obtain ⟨eF, hF224, hlo, hrsp0⟩ := hpre.pro.nums
  have hFF : FrameFit S A.F := (hpre.thyp .xor).frame
  have hself : InRange A.it 1 A.it := by simp [InRange]
  have hkr : A.Krd .xor A.it := (hpre.pub .xor).pubK _ (.inr (.inl hself))
  have hkd : A.Kd .xor A.it := hpre.kd_of_krd hkr
  obtain ⟨hf, ho⟩ := hpre.k_off hkd
  -- `IN_TASK` is in no live block.
  have hnl : ∀ {t : Tbl} {b : BitVec 64 × Nat}, b ∈ A.Bd t → ¬ InRange b.1 b.2 A.it := fun hb hin ↦ by
    obtain ⟨t', -, hz⟩ := (hpre.rtab .xor).zKr A.it hkr
    obtain ⟨t2, -, hbt⟩ := A.of_mem_Bd hb
    exact hpre.pro.zLive A.it ⟨t', Nat.zero_le _, hz⟩
      ⟨_, hpre.pro.bLive _ (A.mem_Bd (Nat.zero_le _) hbt), hin⟩
  rintro (h | h | (⟨t, h | ⟨b, hb, h⟩ | ⟨c, hc, h⟩⟩ | ⟨h2, h⟩ | ⟨h2, i, hi, h⟩) | h)
  · exact ho h
  · rw [KeccakGkr.scratch_iff (by omega)] at h
    by_cases hq : A.it.toNat < A.F.toNat + 168
    · refine (hpre.thyp .xor).keepLow _ hkd ?_
      have := hFF.lowBase
      have := hFF.hi
      unfold low
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
      omega
    · exact hf ((ProverX64V3Clmul.Runtime.inRange_iff (by omega)).mpr (by omega))
  · exact hpre.fpIt t _ (hpre.fpHdr t _ h) hself
  · exact hnl ((hpre.rtab t).bBuf b hb) h
  · exact hnl ((hpre.rtab t).bChunks c hc) h
  · exact hpre.x_it h2 h hself
  · exact (hpre.scratch h2 i hi _ h).2.2.2.2.1 hself
  · rw [hpre.it0] at h
    cases h

/-- **After `RowSet::append`, ready for the next dispatch.** The hypotheses are clauses of `RowSetAppendPost`. -/
theorem append_ready (hpre : AppendPre rt S Sw Sd A m) (h2 : 2 ≤ A.T) {σ' : RtState}
    {lines' : Nat → BitVec 64 × Nat} (hsv : SavedRel (Sym.Cfg.rtRel (A.FreshN (Tbl.kec.idx + 1) m)) m m')
    (hrt : Sym.Cfg.RtPostFree rt (S + 224) A.σ0 σ' (AppW A m) m m')
    (hown : ∀ q, σ'.own q → A.FreshN (Tbl.kec.idx + 1) m q)
    (hts : TlsScratch σ' A.T A.tbs A.off lines' m'.dmem)
    (hlive : ∀ b ∈ A.σ0.live, A.KeepBlk b → b ∈ σ'.live)
    (hpool : PoolAt A.p A.wp A.T m'.dmem ∧
      (∃ v, entryClosed ≤ v ∧ WordAt m'.dmem (A.p + BitVec.ofNat 64 poolEntry) 8 v) ∧
      ProverAsm.Runtime.Woken A.T A.wp A.σ0.thr m.dmem m'.dmem ∧
      ∀ q, InRange A.wp workerBytes q → m'.dmem.get? q = m.dmem.get? q)
    (hln : ∀ i < A.T, ∀ q, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q →
      A.FreshN (Tbl.kec.idx + 1) m q) :
    PoolReady σ' A.T A.p A.wp A.cell ⟨A.tbs, A.off, lines'⟩ m'.dmem ∧ m'.dmem.get? A.it = some 0 ∧
      ∀ q, Statics q ∨ InRange A.cell 8 q → m'.dmem.get? q = m.dmem.get? q := by
  obtain ⟨hp, hcl, hw, ha0⟩ := hpool
  have hstat : ∀ q, Statics q ∨ InRange A.cell 8 q → m'.dmem.get? q = m.dmem.get? q := fun q hq ↦
    hrt.frame q fun h ↦ hpre.pub_not_may h2 hq (by
      rcases h with h | h | h | h
      · exact .inl h
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inl h))
  refine ⟨poolReady_of_since (hpre.entry h2 .xor) (fun _ ↦ ?_) hrt.threads (fun b hb h1 h3 ↦ ?_) hts (fun _ ↦ ?_)
    fun q hq _ ↦ hstat q ?_, (hrt.frame _ hpre.it_not_w).trans hpre.it0, hstat⟩
  · exact
      { kept := fun q hn hm ↦ (savedRel_kept hsv).off q (fun h ↦ hn (hpre.loose h)) hm
        own := fun q h ↦ hpre.loose (hown q h)
        lines := fun i hi q h ↦ hpre.loose (hln i hi q h)
        threads := hrt.threads
        workers := hp.2.2.2.2.2.2.2.1.2.trans (hpre.pool h2).pool.2.2.2.2.2.2.2.1.2.symm
        started := fun _ hi ho ↦ hw.started ha0 hi ho }
  · exact hlive b hb ⟨(hpre.pro.pre.2.2.1.2.2 b hb).2.2.2.2.1, fun tb h ↦ h3 (hpre.rsBuf tb b h), fun _ ↦ h1⟩
  · obtain ⟨-, -, -, -, a, b, c, e, f, -⟩ := hp
    exact ⟨a, b, c, hcl, e, f⟩
  · rcases hq with h | h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inr h
    · exact .inl (.inr (.inr h))

end

#guard_axioms append_ready

end ProverX64V3Clmul.Trace.Append
