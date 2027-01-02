module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Done
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.InlWalk
public import ProverAsm.Runtime.X64.AllocLone
public import ProverAsm.Contract.Prove.HistReady
import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure.Facts
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): `Plan::new`'s job on the caller's thread (371 to 378)

With fewer than two tasks or two threads the closure runs all tasks itself. Its confined walk (`ClosFn`) is here a run of the program (`AllocGo.lone`).

- `one_pre`: the closure's precondition at its entry; `one_lone`: the same for a run alone (`LonePre`);
- `none_done`, **`one_done`**: the state after it, `IN_TASK` cleared (`JobDone`): no shared block is freed, the parts' blocks are new.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Topo
open ProverAsm.Contract.Prove (RtMove Source)
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Hints (GPowHdr TableMem)
open ProverAsm.Model.Execute (RHint numberTask)
open ProverAsm.Model.End (HeapBlock)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next (word_agree inRange_sub)

open ProverX64V3Clmul.DispKit (isNone_of_kept)

public section

section
variable [Kraken.Labels] {rt : Runtime} {c : Call} {tb cell : BitVec 64} {off Sc : Nat} {σs : RtState} {ms : MachineData} {r1 : RtState}
  {H1 M : BitVec 64 → Prop} {d1 m : MachineData} {t : Option GPowHdr} {q : BitVec 64} {Sh : Shared} {d : DataMem} {e : PlanEnv}
  {ls : List (List RHint × Nat)} {hp : Nat → BitVec 64}

/-- **The closure's precondition on all tasks**, from the job's memory in `m`. -/
theorem one_pre (hM : PlanMem m.dmem e ls hp) (hst : StackOk m Sc) (hal : (rspOf m).toNat % 16 = 8) (hdf : m.df = false) (hrdi : reg m .rdi = e.env)
    (hrsi : reg m .rsi = 0#64) (hrdx : reg m .rdx = BitVec.ofNat 64 e.tasks) (hgot : ∀ q, scratchRet m Sc q → GotApart q 1)
    (h0 : LonePre rt Sc r1 (JobRd m.dmem e ls hp) (e.Slots 0 e.tasks) [] r1.live m) (hown : ∀ q, JobRd m.dmem e ls hp q ∨ e.Slots 0 e.tasks q → ¬ scratchRet m Sc q) :
    ClosPre Sc ⟨e, ls, hp, 0, e.tasks⟩ (JobRd m.dmem e ls hp) (e.Slots 0 e.tasks) [] m := by
  refine ⟨⟨hst, hal, hdf, h0.seen, fun q hq ↦ ⟨(h0.use q hq).1, hown q hq⟩, fun q hq ↦ hM.sep q hq, h0.held⟩, hgot, rfl, hrdi, hrsi, hrdx, Nat.le_refl _, (show 0 < 2 ^ 64 by decide),
    fun w hw ↦ ?_, hM.lists, fun i hi ↦ ⟨fun o ho ↦ .inr (.inl (.inr ⟨i, hi, .inl (ProverAsm.Runtime.inRange_add ho)⟩)), fun o ho ↦ ?_⟩, fun q hq ↦ .inr (.inl hq.reads), hM.few, hM.consts,
    fun b hb ↦ ⟨hM.constsNW b hb, fun q hq ↦ .inr (.inr ⟨b, hb, hq⟩)⟩, ?_, fun q hq ↦ hq⟩
  · obtain ⟨h1, h2⟩ := hM.words w hw
    exact ⟨h1, h2, fun i hi ↦ .inl ⟨w, hw, ProverAsm.Runtime.inRange_add hi⟩⟩
  · have h1 := hM.lists.2.1
    have h2 : e.n = ls.length := hM.lists.1
    have h3 : i < ls.length := hi
    unfold NoWrap at h1
    exact .inr (.inl (.inl (inRange_sub (o := 32 * i) (ProverAsm.Runtime.inRange_add ho) (by omega) (by omega))))
  · show NoWrap (e.slots + BitVec.ofNat 64 (56 * 0)) (56 * (e.tasks - 0))
    rw [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
    exact hM.slotsNW

end

/-! ## The state after the inline path -/

section
variable [Kraken.Labels] {rt : Runtime} {c : Call} {tb cell : BitVec 64} {off Sc : Nat} {σs : RtState} {ms : MachineData} {r1 σ' : RtState}
  {H1 M : BitVec 64 → Prop} {d1 s m1 m : MachineData} {t : Option GPowHdr} {bs : List Region} {W Nm : BitVec 64 → Prop} {tasks : Nat} {slot : Nat → BitVec 64}
  {part : Nat → List (String × Nat) × List Nat × Bool} {ph : Nat → PartHdr}

/-- **After code that ran alone** from `m0`, whose memory is the head's walk's (`HeadS`), to `m1`: `Lone`'s state with the parts, `IN_TASK` cleared after it. -/
theorem lone_done {m0 : MachineData} (he : Entry c) (R : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r1 H1 d1.dmem) (hS : HeadS c tb d1 s) (hms : m0.dmem = s.dmem)
    (hmr : ∀ q, scratchRet m0 Sc q → OnStk c q ∧ q.toNat < c.fr.base.toNat + 48) (L : LoneAt rt Sc r1 W [] r1.live m0 σ' bs m1)
    (hWH : ∀ q, W q → ¬ H1 q ∧ (m0.dmem.get? q).isSome ∧ ¬ r1.own q) (hNH : ∀ q, Nm q → ¬ H1 q) (hperm : bs.Perm (prevBlocks ph 0 tasks))
    (hparts : ∀ t < tasks, PartIn Nm m1.dmem (slot t) (ph t) (part t)) (hslot : ∀ t < tasks, ∀ q, InRange (slot t) 56 q → W q)
    (hc : ∀ q, q ≠ tb + addrOf inTaskDtpoffLabel → m.dmem.get? q = m1.dmem.get? q) (hc0 : m.dmem.get? (tb + addrOf inTaskDtpoffLabel) = some 0) :
    JobDone rt c (readyVocab tb cell off σs ms) (fun _ ↦ False) W Nm tasks slot part r1 H1 d1 σ' H1 bs ph m := by
  obtain ⟨M, t, hv, hm⟩ := vocab_iff.1 R.sh
  obtain ⟨i1, i2, i3⟩ := it_img R
  have hB := L.body
  have H1it : H1 (tb + addrOf inTaskDtpoffLabel) := (hm _).2 (.inl (obj_held hv R.img.loader.scratch inTask_obj (ProverAsm.Runtime.inRange_self Nat.one_pos)))
  have h1off : ∀ q, H1 q → (d1.dmem.get? q).isSome ∧ ¬ r1.own q := fun q hq ↦ by
    rcases (hm q).1 hq with hq | hq
    · exact ⟨(hv.off q hq).1, (hv.off q hq).2.1⟩
    · exact ⟨(hv.tableOff q hq).1, (hv.tableOff q hq).2.1⟩
  have zone : ∀ {q}, Zone r1 [] m0 q → r1.own q ∨ (d1.dmem.get? q).isNone := fun hz ↦ by
    rcases hz with hz | hz | ⟨_, hb, -⟩
    · exact .inl hz
    · rw [hms] at hz
      exact .inr (isNone_of_kept hS.kept hz)
    · exact absurd hb List.not_mem_nil
  have nzone : ∀ {q}, (d1.dmem.get? q).isSome → ¬ r1.own q → ¬ Zone r1 [] m0 q := fun h1 h2 hz ↦ (zone hz).elim h2 (isNone_absurd h1)
  have sm : ∀ q, ¬ OnStk c q → q ≠ tb + addrOf inTaskDtpoffLabel → m0.dmem.get? q = d1.dmem.get? q := fun q h1 h2 ↦ by rw [hms]; exact hS.same q h1 h2
  have hkm : Kept m1.dmem m.dmem := fun q hq ↦ by
    by_cases e : q = tb + addrOf inTaskDtpoffLabel
    · rw [e, hc0]
      rfl
    · rw [hc q e]
      exact hq
  have own1 : ¬ σ'.own (tb + addrOf inTaskDtpoffLabel) := fun hx ↦ nzone i1 i2 (hB.own _ hx)
  have hrt2 : RtAt rt σ' m.dmem := by
    refine ProverX64V3Clmul.Runtime.RtAt.of_same (W := (· = tb + addrOf inTaskDtpoffLabel)) hB.at_ hkm hc (fun q hq ↦ by subst hq; exact own1) fun l hl i hi hq ↦ ?_
    exact i3 l hl i hi (by rw [hq]; exact ProverAsm.Runtime.inRange_self Nat.one_pos)
  have offit : ∀ q, H1 q → q ≠ tb + addrOf inTaskDtpoffLabel → m.dmem.get? q = d1.dmem.get? q := fun q hq hne ↦ by
    have hs : ¬ OnStk c q := fun hs ↦ (R.stk q hs).2.2.1 hq
    refine (hc q hne).trans ((hB.same q fun hx ↦ ?_).trans (sm q hs hne))
    rcases hx with hx | hx | hx
    · exact nzone (h1off q hq).1 (h1off q hq).2 hx
    · exact (hWH q hx).1 hq
    · exact hs (hmr q hx).1
  have same : ∀ q, H1 q → m.dmem.get? q = d1.dmem.get? q := fun q hq ↦ by
    by_cases e : q = tb + addrOf inTaskDtpoffLabel
    · subst e
      rw [hc0, zero_byte hv.ready.inTask]
    · exact offit q hq e
  have keep : ∀ b ∈ r1.live, b ∈ σ'.live := fun b hb ↦ L.live.mem_iff.mpr (List.mem_append_right _ hb)
  have new : ∀ b ∈ σ'.live, b ∉ r1.live → ∀ q, InRange b.1 b.2 q → r1.own q ∨ (d1.dmem.get? q).isNone := fun b hb hl q hq ↦
    zone (((hB.new b hb).resolve_left hl) q hq)
  have fresh : ∀ b ∈ bs, b ∈ σ'.live ∧ b ∉ r1.live := fun b hb ↦ by
    have hl : b ∈ σ'.live := L.live.mem_iff.mpr (List.mem_append_left _ hb)
    refine ⟨hl, fun hb0 ↦ ?_⟩
    have hx := ProverAsm.Runtime.inRange_self (a := b.1) (hrt2.2.1.2.2 b hl).2.2.2.2.1
    have hz := zone (hB.zone b.1 ⟨b, hb, hx⟩)
    have hy := live_off R.rt hb0 hx
    exact hz.elim hy.2.1 (isNone_absurd hy.1)
  have nomeet : ∀ b ∈ σ'.live, b ∉ r1.live → ¬ Meets H1 b := fun b hb hl ⟨q, hq, hin⟩ ↦ (new b hb hl q hin).elim (h1off q hq).2 (isNone_absurd (h1off q hq).1)
  have hsh : (readyVocab tb cell off σs ms).Sh.At σ' m.dmem H1 := (readyVocab tb cell off σs ms).Sh.step R.sh hB.thr hrt2.2.1 same
    (fun q hq ho ↦ nzone (h1off q hq).1 (h1off q hq).2 (hB.own q ho)) (fun b hb _ ↦ keep b hb) fun b hb ↦ by
      by_cases hl : b ∈ r1.live
      · exact .inl hl
      · exact .inr (nomeet b hb hl)
  have hsets := readyVocab_stable.sets R.sh R.rt.2.1 hB.thr hrt2.2.1 same (fun q hq ho ↦ nzone (h1off q hq).1 (h1off q hq).2 (hB.own q ho)) (fun b hb _ ↦ keep b hb)
    fun b hb ↦ by
      by_cases hl : b ∈ r1.live
      · exact .inl hl
      · exact .inr (nomeet b hb hl)
  let W' : BitVec 64 → Prop := fun q ↦ OnStk c q ∨ q = tb + addrOf inTaskDtpoffLabel ∨ W q
  have mv : RtMove W' (fun _ ↦ False) r1 d1 σ' m := by
    refine ⟨fun q hq hs ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ (zone (hB.own q hq)).imp_right .inl, fun b hb hl q hq ↦ (new b hb hl q hq).imp_right .inl,
      fun b hb _ ↦ keep b hb, ?_⟩
    · refine hkm q (hB.kept q (fun hz ↦ hq ((zone hz).imp_right .inl)) (by rw [hms]; exact hS.kept q hs))
    · have n1 : ¬ OnStk c q := fun hx ↦ hq (.inr (.inl hx))
      have n2 : q ≠ tb + addrOf inTaskDtpoffLabel := fun hx ↦ hq (.inr (.inr (.inl hx)))
      refine (hc q n2).trans ((hB.same q fun hx ↦ ?_).trans (sm q n1 n2))
      rcases hx with hx | hx | hx
      · exact hq (.inl ((zone hx).imp_right .inl))
      · exact hq (.inr (.inr (.inr hx)))
      · exact n1 (hmr q hx).1
    · refine (HoleKept.of_sameOutside (m' := m0) (R := fun q ↦ OnStk c q ∨ q = tb + addrOf inTaskDtpoffLabel) (fun q hq ↦ sm q (fun hx ↦ hq (.inl hx)) fun hx ↦ hq (.inr hx))
        fun q hq ↦ hq.elim (fun hq ↦ (R.stk q hq).1) fun hq ↦ hq ▸ i1).trans (hB.hole.trans ?_)
      refine HoleKept.of_sameOutside (R := (· = tb + addrOf inTaskDtpoffLabel)) hc fun q hq ↦ ?_
      subst hq
      exact hB.kept _ (nzone i1 i2) (by rw [hms]; exact hS.kept _ i1)
  refine
    { freed := fun _ hf ↦ hf.elim
      mv := ⟨W', mv⟩
      freesV := fun _ hf ↦ hf.elim
      wr := fun q h1 h2 h3 _ ↦ by
        by_cases e : q = tb + addrOf inTaskDtpoffLabel
        · exact same q (e ▸ H1it)
        · exact mv.same q fun hx ↦ hx.elim h1 fun hx ↦ hx.elim h2 fun hx ↦ hx.elim e h3
      next := fun q hq ↦ .inl (hsets.1 q hq)
      nextF := fun b hb ↦ .inl (hsets.2 b hb)
      rt := hrt2
      sh := hsh
      up := fun _ hq _ ↦ hq
      grow := fun _ ↦ .inl
      acct := fun b hb ↦ ?_
      nodup := ?_
      new := fun b hb ↦ ⟨(fresh b hb).1, nomeet b (fresh b hb).1 (fresh b hb).2, .inl (fresh b hb).2⟩
      perm := hperm
      parts := fun t ht ↦ ?_
      same := fun q h1 h2 h3 h4 h5 ↦ ?_
      topo := fun q hq ↦ same q ((hm q).2 (.inl (.inr (.inl ⟨(topologyLabel, 24), by decide +kernel, hq⟩))))
      pool := fun q hq ↦ same q ((hm q).2 (.inl (.inr (.inl ⟨(poolLabel, 16), by decide +kernel, hq⟩))))
      workers := (hv.ready.wordsStay fun q hq ↦ same q ((hm q).2 (.inl hq))).workers }
  · by_cases hl : b ∈ r1.live
    · by_cases hx : Meets H1 b
      · exact .inr (.inr hx)
      · exact .inl ⟨hl, hx⟩
    · rcases List.mem_append.1 (L.live.mem_iff.1 hb) with hb | hb
      · exact .inr (.inl hb)
      · exact absurd hb hl
  · have hp : (bs ++ r1.live).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := (L.live.pairwise_iff fun {_ _} h ↦ Or.symm h).mp hB.at_.2.1.2.1
    exact nodup_of_apart (List.pairwise_append.mp hp).1 fun b hb ↦ ⟨(hrt2.2.1.2.2 b (fresh b hb).1).2.2.2.2.1, (hrt2.2.1.2.2 b (fresh b hb).1).2.1⟩
  · have hbs : ∀ b ∈ (ph t).blocks, b ∈ bs := fun b hb ↦ hperm.symm.subset (List.mem_flatMap.2 ⟨t, by simpa [List.mem_range'] using ht, hb⟩)
    refine Closure.PartIn.agree (hparts t ht) (fun b hb ↦ (hrt2.2.1.2.2 b (fresh b (hbs b hb)).1).2.1) (fun q hq ↦ hc q fun e ↦ (hWH q (hslot t ht q hq)).1 (e ▸ H1it))
      (fun q hq ↦ hc q fun e ↦ hNH q hq (e ▸ H1it)) fun q ⟨b, hb, hq⟩ ↦ hc q fun e ↦ nomeet b (fresh b (hbs b hb)).1 (fresh b (hbs b hb)).2 ⟨q, e ▸ H1it, hq⟩
  · have ne : q ≠ tb + addrOf inTaskDtpoffLabel := fun e ↦ h3 (e ▸ H1it)
    have h0 : m0.dmem.get? q = d1.dmem.get? q := by
      by_cases hs : OnStk c q
      · have h6 := h5 hs
        obtain ⟨o, ho, rfl, e1⟩ := stk_frame he hs (by omega)
        rw [hms]
        exact hS.frame o (by omega) ho
      · exact sm q hs ne
    refine (hc q ne).trans ((hB.same q fun hx ↦ ?_).trans h0)
    rcases hx with hx | hx | hx
    · exact nzone h1 h2 hx
    · exact h4 hx
    · have := h5 (hmr q hx).1
      have := (hmr q hx).2
      omega

/-! ## The stack -/

/-- The bytes of a callee's stack, called near the frame's base. -/
theorem callee_stk {m0 : MachineData} {x : Nat} (he : Entry c) (hr : rspOf m0 = c.fr.base + BitVec.ofNat 64 x) (hx : x ≤ 8) (hSc : Sc ≤ c.S) :
    Sc ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 ∧ (rspOf m0).toNat = c.fr.base.toNat + x ∧
      ∀ q, scratchRet m0 Sc q → OnStk c q ∧ q.toNat < c.fr.base.toNat + x + 8 := by
  obtain ⟨b1, n2, n3⟩ := base_nums he
  have e : (rspOf m0).toNat = c.fr.base.toNat + x := by rw [hr, toNat_add_ofNat _ _ (by omega)]
  refine ⟨by omega, by omega, e, fun q hq ↦ ?_⟩
  have e2 : (rspOf m0 - BitVec.ofNat 64 Sc).toNat = (rspOf m0).toNat - Sc := by
    have := (rspOf m0).isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  unfold scratchRet at hq
  rw [Sym.inRange_iff (by rw [e2]; omega), e2] at hq
  have hF : frameSize = 2896 := rfl
  exact ⟨(onStk_iff he).2 (by omega), by omega⟩

/-- **What the closure asks of the bytes and of the runtime**, alone: `R` and `W` are data memory, not the runtime's. -/
theorem lone_pre {m0 : MachineData} {x : Nat} {Rb Wb : BitVec 64 → Prop} (he : Entry c) (R : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r1 H1 d1.dmem)
    (hS : HeadS c tb d1 s) (hms : m0.dmem = s.dmem) (hr : rspOf m0 = c.fr.base + BitVec.ofNat 64 x) (hx : x ≤ 8) (hSc : Sc ≤ c.S)
    (huse : ∀ q, Rb q ∨ Wb q → (s.dmem.get? q).isSome ∧ ¬ r1.own q) (hgot : ∀ q, Wb q → GotApart q 1) : LonePre rt Sc r1 Rb Wb [] r1.live m0 := by
  obtain ⟨a1, a2, -, a4⟩ := callee_stk he hr hx hSc
  have ha := hS.rtAt R
  have nz : ∀ {q}, (m0.dmem.get? q).isSome → ¬ r1.own q → ¬ Zone r1 [] m0 q := fun h1 h2 hz ↦
    hz.elim h2 fun hz ↦ hz.elim (isNone_absurd h1) fun ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil
  refine ⟨⟨⟨a1, a2, fun i hi ↦ ?_⟩, by rw [hms]; exact ha.1, by rw [hms]; exact ha.2.1, fun q hq ↦ (R.stk q (a4 q hq).1).2.1, by rw [hms]; exact ha.2.2,
    fun l hl i hi hq ↦ (R.stk _ (a4 _ hq).1).2.2.2 l hl i hi (ProverAsm.Runtime.inRange_self Nat.one_pos)⟩, .refl _, fun q ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil,
    fun q hq ↦ ?_, fun l hl i hi hq ↦ hgot _ hq l hl i hi (ProverAsm.Runtime.inRange_self Nat.one_pos), by rw [hms]; exact (hS.img R).hole⟩
  · rw [hms]
    exact hS.kept _ (R.stk _ (a4 _ (inRange_of_lt _ (n := Sc + 8) hi)).1).1
  · obtain ⟨h1, h2⟩ := huse q hq
    rw [← hms] at h1
    exact ⟨h1, nz h1 h2⟩

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
