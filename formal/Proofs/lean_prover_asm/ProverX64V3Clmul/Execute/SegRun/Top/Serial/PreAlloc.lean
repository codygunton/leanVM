module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Back
public import ProverX64V3Clmul.Execute.SegRun.Top.AllocCall

/-!
# `segments::run` (x86-64): its precondition across a call that leaves its data alone

- `SegRunPre.quiet`: the precondition after a callee that keeps every byte the runtime does not own off
  the stack, the function's own blocks changed (`Back` with the objects' blocks unchanged);
- `SegRunPre.malloc`: after `malloc`, with `Sofar`: a block handed out joins the function's own;
- `SegRunPre.streams_le`: the streams' block bounds their count.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt tableNew)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce
open ProverAsm.Commit.X64 (InRange.exists)

public section

variable [Host] {c : Ctx} {σ σ' : RtState} {bl own own' : List Region} {tb : Option GPowHdr}
  {d d' : DataMem} {x : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}

/-- **`segments::run`'s precondition after a call that leaves its data alone**: the runtime from `σ` to
`σ'`, every safe byte kept (`hsame`), what the runtime came to own and every new live block from where
new memory comes from (`hgift`, `hnew`). -/
theorem _root_.ProverX64V3Clmul.Execute.ExecOnce.SegRunPre.quiet (hL : Layout c)
    (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0)
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt d))
    (hso : Sofar c σ (bl ++ own) tb d) (hso' : Sofar c σ' (own' ++ bl) tb d') (hk : Kept d d')
    (hthr : SameThreads σ σ') (hsame : ∀ p, Safe c σ d p → d'.get? p = d.get? p)
    (hgift : ∀ p, σ'.own p → σ.own p ∨ (d.get? p).isNone)
    (hnew : ∀ b ∈ σ'.live, b ∈ σ.live ∨ ∀ p, InRange b.1 b.2 p → σ.own p ∨ (d.get? p).isNone) :
    SegRunPre c.K c.E c.rt c.S σ' c.plan c.prog c.threads x es bl tb (c.virt d') := by
  have h0 : tableNew tb tb = [] := by cases tb <;> rfl
  have hdisj := h.disj
  have hB : Back c σ σ' bl own own' bl tb tb d d' :=
    { before := hso
      after := hso'
      kept := hk
      thr := hthr
      same := fun p hg hs _ _ ↦ hsame p ⟨hg, hs⟩
      gift := fun p hp ↦ (hgift p hp).imp_right .inl
      step := fun _ ↦ rfl
      table := (hso'.table _ htb0).1
      src := fun b hb ↦ .inl (by rwa [h0, List.append_nil] at hb)
      live := fun b hb ↦ by
        rcases hnew b hb with h1 | h1
        · by_cases hbl : b ∈ bl
          · exact .inr (.inl (List.mem_append_left _ hbl))
          · exact .inl ⟨h1, hbl⟩
        · exact .inr (.inr fun p hp ↦ (h1 p hp).imp_right .inl)
      disj := by
        rw [h0, List.append_nil]
        exact ⟨fun r hr ↦ hdisj.1 r (List.mem_append_right _ hr),
          (List.pairwise_append.mp hdisj.2).2.1⟩ }
  -- the objects, their blocks, the shared reads
  have hma : ∀ q, InRange c.ma memBytes q → d'.get? q = d.get? q := fun q hq ↦
    hsame q (hso.obj_safe hL (r := (c.ma, memBytes))
      (List.mem_cons_of_mem _ List.mem_cons_self) hq)
  have hra : ∀ q, InRange c.ra runBytes q → d'.get? q = d.get? q := fun q hq ↦
    hsame q (hso.obj_safe hL (r := (c.ra, runBytes)) (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)) hq)
  have hla : ∀ q, InRange c.la 24 q → d'.get? q = d.get? q := fun q hq ↦
    hsame q (hso.obj_safe hL (r := (c.la, 24)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))) hq)
  have hbl : ∀ q, InRegions bl q → d'.get? q = d.get? q := fun q ⟨b, hb, hq⟩ ↦
    hsame q (hso.live_safe (h.live b hb).1 hq)
  have st : ∀ {q}, St c σ bl tb d q → d'.get? q = d.get? q := fun hq ↦ hsame _ ⟨hq.1, hq.2.1⟩
  have wma : ∀ {o v : Nat}, o + 8 ≤ 768 → WordAt d' (c.ma + BitVec.ofNat 64 o) 8 v →
      WordAt d (c.ma + BitVec.ofNat 64 o) 8 v := fun ho hw ↦ hw.of_agree fun i hi ↦
    (hma _ (ProverX64V3Clmul.Hints.inRange_off (by show _ + i < 768; omega))).symm
  refine h.back hL hB ?_ h.counts h.cnts
    (fun ctrl h1 h2 ↦ ⟨wma (o := 696) (by decide) h1, wma (o := 704) (by decide) h2⟩)
    (fun v hv ↦ hv.of_agree fun i hi ↦
      hma _ (ProverX64V3Clmul.Hints.inRange_off (o := 728) (by show 728 + i < 768; omega)))
    (h.countsLen.of_agree fun i hi ↦
      hra _ (ProverX64V3Clmul.Hints.inRange_off (o := 40) (by show 40 + i < 288; omega)))
    rfl h.fpLt
  refine objsAt_agree h.objs ⟨fun r hr ↦ hdisj.1 r ?_, hdisj.2.sublist ?_⟩
    (fun ctrl h1 h2 ↦ ?_) hma hra hla hbl fun q hq ↦ st (reads_static h hq)
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact List.mem_append_right _ hr
  · exact List.Sublist.cons _ (List.Sublist.cons_cons _
      (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.refl _))))
  · obtain ⟨a1, a2, -, -, a5⟩ := h.empty.1 ctrl h1 h2
    refine ⟨a1, a2, fun r hr ↦ a5 r ?_, fun q hq ↦ st (group_static hso h h1 h2 hq)⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact List.mem_append_right _ hr

/-- **`segments::run`'s precondition after `malloc`** at a call leaf (RSP `R - 8`, machine `m`): a block
handed out joins the function's own; a failure leaves them. -/
theorem _root_.ProverX64V3Clmul.Execute.ExecOnce.SegRunPre.malloc (hL : Layout c)
    (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0) {m m' : MachineData}
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt m.dmem))
    (hso : Sofar c σ (bl ++ own) tb m.dmem) (hrsp : rspOf m = c.R - 8#64) {q : BitVec 64} {n : Nat}
    {al : BitVec 64 → Prop}
    (ha : Allocated c.rt (c.S + walkFrame) σ σ' m m' q n al) :
    ∃ own', ((q = 0#64 ∧ own' = own) ∨ (q ≠ 0#64 ∧ own' = (q, n) :: own)) ∧
      Sofar c σ' (bl ++ own') tb m'.dmem ∧
      SegRunPre c.K c.E c.rt c.S σ' c.plan c.prog c.threads x es bl tb (c.virt m'.dmem) := by
  have hall := hso.alloc hrsp h.table.1 ha
  obtain ⟨hpost, hcase, -⟩ := ha
  have hsame : ∀ p, Safe c σ m.dmem p → m'.dmem.get? p = m.dmem.get? p := fun p hs ↦
    hpost.2.2.2.1 p fun h' ↦ by
      rcases h' with h' | h' | h' | h'
      · exact hs.1.1 h'
      · exact hs.2 (scratchRet_of_scratch (scratch_callee hrsp h'))
      · exact h'
      · exact isSome_isNone hs.1.2 h'
  have hgift : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone := fun p hp ↦
    (hpost.2.2.2.2.1 p hp).elim .inl fun h' ↦ h'.elim .inr False.elim
  rcases hcase with ⟨hq, hl⟩ | ⟨hq, hH, -, hl⟩
  · have h1 : Sofar c σ' (bl ++ own) tb m'.dmem := hall.elim (·.2) fun h' ↦ absurd hq h'.1
    exact ⟨own, .inl ⟨hq, rfl⟩, h1, h.quiet hL htb0 hso
      (h1.of_mem (lv' := own ++ bl) fun b ↦ by simp only [List.mem_append]; exact or_comm)
      hpost.1.2 hpost.2.2.2.2.2.2 hsame hgift fun b hb ↦ .inl (hl ▸ hb)⟩
  · have h1 : Sofar c σ' ((q, n) :: (bl ++ own)) tb m'.dmem :=
      hall.elim (fun h' ↦ absurd h'.1 hq) (·.2)
    refine ⟨(q, n) :: own, .inr ⟨hq, rfl⟩,
      h1.of_mem fun b ↦ by simp only [List.mem_append, List.mem_cons]; exact or_left_comm,
      h.quiet hL htb0 hso
        (h1.of_mem (lv' := ((q, n) :: own) ++ bl) fun b ↦ by
          simp only [List.mem_append, List.mem_cons]
          rw [or_assoc, or_comm (a := b ∈ own)])
        hpost.1.2 hpost.2.2.2.2.2.2 hsame hgift fun b hb ↦ ?_⟩
    rw [hl] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · refine .inr fun p hp ↦ ?_
      obtain ⟨i, hi, rfl⟩ := InRange.exists hp
      exact (hH.2.2 i hi).1.imp_right fun h' ↦ h'.elim id False.elim
    · exact .inl hb

omit [Host] in
/-- `40` bytes each in a block below `2 ^ 64`. -/
theorem forty_le {p k n : Nat} (h1 : n ≤ k) (h2 : p + 40 * k ≤ 2 ^ 64) : 40 * n ≤ 2 ^ 64 := by
  omega

/-- **The streams' block bounds their count.** -/
theorem _root_.ProverX64V3Clmul.Execute.ExecOnce.SegRunPre.streams_le
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt d)) :
    40 * x.2.1.streams.size ≤ 2 ^ 64 := by
  obtain ⟨_, hs, _, _, _, _, _, -, hR, -, -, -, -, -, rfl⟩ := h.objs
  have hle : x.2.1.streams.size ≤ hs.cap.toNat := hR.streams.2.2.2
  by_cases h0 : hs.cap = 0
  · rw [h0] at hle
    exact forty_le (p := 0) hle (by decide)
  · have hmem : (hs.ptr, 40 * hs.cap.toNat) ∈ hs.block 40 := by
      unfold VecHdr.block
      rw [ite_eq_right h0]
      exact List.mem_singleton_self _
    exact forty_le hle (h.live _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ hmem))))).2.2

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
