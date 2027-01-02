module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Join
public import ProverX64V3Clmul.Execute.ExecOnce.SharedBack
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): `Plan::new`'s dispatch as one step of the shared memory (244 to 381)

- `Moved.step`: the setups and the job together are one `SharedStep` from 244, with the shared memory's own names of what may be written and freed;
- `HeldLinkOf Q`, `HeldLink`: what the walk's shared memory `Sh'` owes for such a step (to a memory with `Q`): it holds the state of `V`, and takes a step of `V`;
- **`Moved.back`**: the walk's runtime after the dispatch (`rtNow_back`), the parts' blocks among the function's.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.End (HeapBlock)

@[expose] public section

/-- The blocks of the shared memory that the dispatch may free. -/
def FdOf [Kraken.Labels] (V : ExecVocab) (r : RtState) (d : MachineData) (H : BitVec 64 → Prop) (b : HeapBlock) : Prop := V.frees r d.dmem H b ∧ 0 < b.2

/-- What the dispatch writes of the function's bytes: the stack and the parts' slots. -/
def WrOf (c : Call) (Wr : BitVec 64 → Prop) (q : BitVec 64) : Prop := OnStk c q ∨ Wr q

/-- **The walk's shared memory `Sh'` at a dispatch**, where it holds the bytes `Hq`: a state of `V` with some bytes `H`, each held byte of it in `Hq`; the image's bytes `X` are
of `Hq` and in no live block; and after a step of `V` to a memory with `Q` that writes none of `Hq` beside what `V` names, `Sh'` holds again with bytes `Hq'`: the held bytes of `V` and old ones that the
step could not take. The step leaves the workers' address in a pool that is set up (`WorkersStay`), which `V`'s names do not say. -/
def HeldLinkOf [Kraken.Labels] (Q : DataMem → Prop) (Sh' : Shared) (V : ExecVocab) (rt : Runtime) (X : BitVec 64 → Prop) (r : RtState) (d : MachineData) (Hq : BitVec 64 → Prop) : Prop :=
  (∀ q, X q → Hq q ∧ ∀ b ∈ r.live, ¬ InRange b.1 b.2 q) ∧ ∃ H, V.Sh.At r d.dmem H ∧ (∀ q, HeldMem r H q → Hq q) ∧ ∀ r' d' H' W, Q d'.dmem → WorkersStay d.dmem d'.dmem → (∀ p, W p → ¬ Hq p) →
    SharedStep V rt 0 r r' H H' W (fun b ↦ b ∈ ([] : List HeapBlock) ∨ V.frees r d.dmem H b) d d' → ∃ Hq', Sh'.At r' d'.dmem Hq' ∧ (∀ q, HeldMem r' H' q → Hq' q) ∧
      (∀ q, Hq' q → HeldMem r' H' q ∨ Hq q ∧ ¬ Source r d (FdOf V r d H) q) ∧ ∀ q, Hq q → HeldMem r H q ∨ Hq' q

/-- **`HeldLinkOf` for a step to each memory.** -/
def HeldLink [Kraken.Labels] (Sh' : Shared) (V : ExecVocab) (rt : Runtime) (X : BitVec 64 → Prop) (r : RtState) (d : MachineData) (Hq : BitVec 64 → Prop) : Prop :=
  (∀ q, X q → Hq q ∧ ∀ b ∈ r.live, ¬ InRange b.1 b.2 q) ∧ ∃ H, V.Sh.At r d.dmem H ∧ (∀ q, HeldMem r H q → Hq q) ∧ ∀ r' d' H' W, WorkersStay d.dmem d'.dmem → (∀ p, W p → ¬ Hq p) →
    SharedStep V rt 0 r r' H H' W (fun b ↦ b ∈ ([] : List HeapBlock) ∨ V.frees r d.dmem H b) d d' → ∃ Hq', Sh'.At r' d'.dmem Hq' ∧ (∀ q, HeldMem r' H' q → Hq' q) ∧
      (∀ q, Hq' q → HeldMem r' H' q ∨ Hq q ∧ ¬ Source r d (FdOf V r d H) q) ∧ ∀ q, Hq q → HeldMem r H q ∨ Hq' q

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {c : Call} {tb : BitVec 64} {off T : Nat} {V : ExecVocab} {r r1 r2 : RtState} {H H1 H2 : BitVec 64 → Prop} {d0 d1 m : MachineData}
  {Fd : HeapBlock → Prop} {Wr Nm : BitVec 64 → Prop} {tasks : Nat} {slot : Nat → BitVec 64} {part : Nat → List (String × Nat) × List Nat × Bool} {bs : List Region} {ph : Nat → PartHdr}

theorem HeldLink.of {Q : DataMem → Prop} {Sh' : Shared} {X Hq : BitVec 64 → Prop} (h : HeldLink Sh' V rt X r d0 Hq) : HeldLinkOf Q Sh' V rt X r d0 Hq :=
  ⟨h.1, h.2.imp fun _ h ↦ ⟨h.1, h.2.1, fun r' d' H' W _ ↦ h.2.2 r' d' H' W⟩⟩

/-- A block that the job may free is one of `V` at 244, or is of memory that the setups took. -/
theorem fd_back (E : Entered rt c tb off V r H d0 r1 H1 d1 T) (J : JobDone rt c V Fd Wr Nm tasks slot part r1 H1 d1 r2 H2 bs ph m) :
    ∀ b, Fd b → FdOf V r d0 H b ∨ ∀ q, InRange b.1 b.2 q → Source r d0 (FdOf V r d0 H) q := fun b hb ↦ by
  rcases E.names.nextF b (J.freesV b hb) with h | h
  · exact .inl ⟨h, (E.real.rt.2.1.2.2 b (J.freed b hb).1).2.2.2.2.1⟩
  · refine .inr fun q hq ↦ ?_
    obtain ⟨i, hi, rfl⟩ := range_exists hq
    exact (h i hi).more fun _ hf ↦ hf.elim

theorem fdOf_live (hs : V.Sh.At r d0.dmem H) : ∀ b, FdOf V r d0 H b → b ∈ r.live ∧ Meets H b := fun _ hb ↦ V.frees_held hs hb.1 hb.2

/-- What the job may take, the dispatch may. -/
theorem src_back (E : Entered rt c tb off V r H d0 r1 H1 d1 T) (J : JobDone rt c V Fd Wr Nm tasks slot part r1 H1 d1 r2 H2 bs ph m) {q : BitVec 64} (h : Source r1 d1 Fd q) :
    Source r d0 (FdOf V r d0 H) q := (E.mv.more fun _ hf ↦ hf.elim).source (fd_back E J) h

/-- **The setups and the job at the real runtime.** -/
theorem moved_mv (hla : LiveApart r d0.dmem) (hs : V.Sh.At r d0.dmem H) (E : Entered rt c tb off V r H d0 r1 H1 d1 T)
    (J : JobDone rt c V Fd Wr Nm tasks slot part r1 H1 d1 r2 H2 bs ph m) : ∃ W, RtMove W (FdOf V r d0 H) r d0 r2 m := by
  obtain ⟨W, mv⟩ := J.mv
  exact ⟨_, (E.mv.more fun _ hf ↦ hf.elim).trans mv (fd_back E J) hla fun b hb ↦ (fdOf_live hs b hb).1⟩

/-- **One step of the shared memory.** The registers are none of its matter. -/
theorem moved_step (hla : LiveApart r d0.dmem) (hs : V.Sh.At r d0.dmem H) (hdf : d0.df = false) (E : Entered rt c tb off V r H d0 r1 H1 d1 T)
    (J : JobDone rt c V Fd Wr Nm tasks slot part r1 H1 d1 r2 H2 bs ph m) :
    SharedStep V rt 0 r r2 H H2 (WrOf c Wr) (fun b ↦ b ∈ ([] : List HeapBlock) ∨ V.frees r d0.dmem H b) d0 { d0 with dmem := m.dmem } := by
  obtain ⟨W, mv⟩ := moved_mv hla hs E J
  have hl := fun b hb ↦ (fdOf_live hs b hb).1
  have wide : ∀ {q}, Source r d0 (FdOf V r d0 H) q → Source r d0 (fun b ↦ b ∈ ([] : List HeapBlock) ∨ V.frees r d0.dmem H b) q := fun h ↦ h.more fun _ hb ↦ .inr hb.1
  have thin : ∀ b, (b ∈ ([] : List HeapBlock) ∨ V.frees r d0.dmem H b) → 0 < b.2 → FdOf V r d0 H b := fun b hb h0 ↦ ⟨hb.resolve_left List.not_mem_nil, h0⟩
  have src0 : ∀ {q}, Source r d0 (fun _ ↦ False) q → Source r d0 (FdOf V r d0 H) q := fun h ↦ h.more fun _ hf ↦ hf.elim
  exact
    { post := by
        refine ⟨⟨fun _ _ ↦ rfl, fun q hq hm ↦ mv.kept q (fun hx ↦ ?_) hm⟩, J.rt.1, J.rt.2.1, fun q hq ↦ ?_, fun q hq ↦ ?_, J.rt.2.2⟩
        · exact hx.elim (fun hx ↦ hq (.inl hx)) fun hx ↦ hx.elim (isNone_absurd hm) fun ⟨b, hb, hin⟩ ↦ hq (.inr ⟨b, .inr hb.1, hin⟩)
        · have ns : ¬ Source r d0 (FdOf V r d0 H) q := fun hx ↦
            hx.elim (fun hx ↦ hq (.inl hx)) fun hx ↦ hx.elim (fun hx ↦ hq (.inr (.inr (.inr hx)))) fun ⟨b, hb, hin⟩ ↦ hq (.inr (.inr (.inl (.inr (.inr ⟨b, .inr hb.1, hin⟩)))))
          have nk : ¬ OnStk c q := fun hx ↦ hq (.inr (.inr (.inl (.inl (.inl hx)))))
          have nw : ¬ V.writes r d0.dmem H q := fun hx ↦ hq (.inr (.inr (.inl (.inr (.inl hx)))))
          exact (J.wr q (fun hx ↦ ns (src_back E J hx)) nk (fun hx ↦ hq (.inr (.inr (.inl (.inl (.inr hx)))))) fun hx ↦ (E.names.next q hx).elim nw fun hx ↦ ns (src0 hx)).trans
            (E.names.wr q (fun hx ↦ ns (src0 hx)) nk nw)
        · exact (mv.own q hq).imp_right (·.imp_right fun ⟨b, hb, hin⟩ ↦ .inr (.inr ⟨b, .inr hb.1, hin⟩))
      own := fun q hq ↦ wide (mv.own q hq)
      live := fun b hb ↦ by
        by_cases h : b ∈ r.live
        · exact .inl h
        · exact .inr fun i hi ↦ wide (mv.new b hb h _ (inRange_add hi))
      keeps := fun b hb hn ↦ mv.live b hb fun hx ↦ hn (.inr hx.1)
      df := hdf
      hole := mv.hole
      state := J.sh
      grow := fun p hp ↦ by
        have back : ∀ q, H2 q → H q ∨ Source r d0 (FdOf V r d0 H) q := fun q hq ↦
          (J.grow q hq).elim (fun hx ↦ (E.grow q hx).imp_right src0) fun hx ↦ .inr (src_back E J hx)
        rcases hp with hp | ⟨b, hb, ⟨q, hq, hqb⟩, hin⟩
        · exact (back p hp).imp .inl wide
        · by_cases h : b ∈ r.live
          · by_cases hf : FdOf V r d0 H b
            · exact .inr (wide (.inr (.inr ⟨b, hf, hin⟩)))
            · exact .inl (.inr ⟨b, h, ⟨q, (back q hq).resolve_right (source_not_live hla h hl hf hqb), hqb⟩, hin⟩)
          · exact .inr (wide (mv.new b hb h p hin))
      next := fun q hq ↦ (J.next q hq).elim (fun hx ↦ (E.names.next q hx).imp_right fun hx ↦ wide (src0 hx)) fun hx ↦ .inr (wide (src_back E J hx))
      nextFrees := fun b hb ↦ by
        rcases J.nextF b hb with hx | hx
        · exact (E.names.nextF b hx).imp .inr fun hx i hi ↦ wide (src0 (hx i hi))
        · exact .inr fun i hi ↦ wide (src_back E J (hx i hi)) }

/-- **The walk's runtime after the dispatch**, for a memory with `Q` after it. -/
theorem moved_back_of {Sh' : Shared} {Hq : BitVec 64 → Prop} {L : List Region} {Q : DataMem → Prop} (hQ : Q m.dmem) (he : Entry c) (hf : c.fr.rt = plainRt rt Sh') (hrt : c.fr.RtNow (plainView r Hq) L d0)
    (hk : c.fr.Keeps d0) (hrt0 : RtAt rt r d0.dmem) (hs : V.Sh.At r d0.dmem H) (hdf : d0.df = false) (hsub : ∀ q, HeldMem r H q → Hq q)
    (hstep : ∀ r' d' H' W, Q d'.dmem → WorkersStay d0.dmem d'.dmem → (∀ p, W p → ¬ Hq p) → SharedStep V rt 0 r r' H H' W (fun b ↦ b ∈ ([] : List HeapBlock) ∨ V.frees r d0.dmem H b) d0 d' →
      ∃ Hq', Sh'.At r' d'.dmem Hq' ∧ (∀ q, HeldMem r' H' q → Hq' q) ∧ (∀ q, Hq' q → HeldMem r' H' q ∨ Hq q ∧ ¬ Source r d0 (FdOf V r d0 H) q) ∧ ∀ q, Hq q → HeldMem r H q ∨ Hq' q)
    (hW : ∀ q, Wr q → ¬ Hq q) (E : Entered rt c tb off V r H d0 r1 H1 d1 T)
    (J : JobDone rt c V Fd Wr Nm tasks slot part r1 H1 d1 r2 H2 bs ph m) : ∃ Hq', c.fr.RtNow (plainView r2 Hq') (L ++ bs) m := by
  have hla := hrt0.2.1
  have hla1 := E.real.rt.2.1
  have hla2 := J.rt.2.1
  have hl := fdOf_live hs
  obtain ⟨W, mv⟩ := moved_mv hla hs E J
  have heap : ∀ q, Hq q → ¬ OnStk c q := fun q hq hx ↦ he.ok.not_scratchRet_of_heapish (hrt.own q (.inr (.inl (.inl hq)))) hx
  obtain ⟨Hq', s1, s2, s3, s4⟩ := hstep r2 { d0 with dmem := m.dmem } H2 (WrOf c Wr) hQ (WorkersStay.trans E.words J.workers) (fun p hp hx ↦ hp.elim (heap p hx) fun hp ↦ hW p hp hx) (moved_step hla hs hdf E J)
  -- a block of the job's that had a shared byte was freed
  have freed : ∀ b ∈ bs, b ∈ r1.live → Meets H1 b → Fd b := fun b hb h1 ⟨q, hq, hin⟩ ↦ by
    refine Classical.byContradiction fun hn ↦ (J.new b hb).2.1 ⟨q, J.up q hq fun b' hb' hx ↦ hn ?_, hin⟩
    exact liveApart_eq hla1 h1 (J.freed b' hb').1 hin hx ▸ hb'
  refine ⟨Hq', rtNow_back hf hrt hk hla mv (fun b hb ↦ ⟨(hl b hb).1, ?_⟩) J.rt s1 (fun q hq ↦ ?_) (fun b hb ↦ ?_) (fun b hb ↦ ?_) fun q hq ↦ he.ok.not_scratchRet_of_heapish hq⟩
  · obtain ⟨q, hq, hin⟩ := (hl b hb).2
    exact ⟨q, hsub q (.inl hq), hin⟩
  · rcases s3 q hq with hx | hx
    · refine ((moved_step hla hs hdf E J).grow q hx).imp (hsub q) fun hx ↦ hx.imp_right (·.imp_right fun ⟨b, hb, hin⟩ ↦ ⟨b, ⟨hb.resolve_left List.not_mem_nil, ?_⟩, hin⟩)
      exact Nat.zero_lt_of_lt hin
    · exact .inl hx.1
  · rcases J.acct b hb with ⟨h1, h2⟩ | hx | ⟨q, hq, hin⟩
    · have h3 : b ∈ r.live := (E.acct b h1).resolve_right fun hx ↦ h2 ⟨b.1, hx _ (live_first hla1 h1), live_first hla1 h1⟩
      by_cases h4 : Meets Hq b
      · obtain ⟨q, hq, hin⟩ := h4
        refine .inr (.inr ⟨q, (s4 q hq).resolve_left fun hx ↦ h2 ?_, hin⟩)
        rcases hx with hx | ⟨b', hb', ⟨q', hq', hin'⟩, hx⟩
        · exact ⟨q, E.up q hx, hin⟩
        · obtain rfl := liveApart_eq hla h3 hb' hin hx
          exact ⟨q', E.up q' hq', hin'⟩
      · exact .inl ⟨h3, h4⟩
    · exact .inr (.inl hx)
    · exact .inr (.inr ⟨q, s2 q (.inl hq), hin⟩)
  · obtain ⟨n1, n2, n3⟩ := J.new b hb
    refine ⟨n1, fun ⟨q, hq, hin⟩ ↦ ?_, ?_⟩
    · rcases s3 q hq with (hx | ⟨b', hb', hm, hx⟩) | ⟨-, hx⟩
      · exact n2 ⟨q, hx, hin⟩
      · exact n2 (liveApart_eq hla2 n1 hb' hin hx ▸ hm)
      · refine hx (src_back E J ?_)
        by_cases h1 : b ∈ r1.live
        · exact .inr (.inr ⟨b, freed b hb h1 (n3.resolve_left fun h ↦ h h1), hin⟩)
        · obtain ⟨W', mv'⟩ := J.mv
          exact mv'.new b n1 h1 q hin
    · by_cases h0 : b ∈ r.live
      · have h1 := E.mv.live b h0 id
        have hin := live_first hla h0
        refine .inr ((E.names.nextF b (J.freesV b (freed b hb h1 (n3.resolve_left fun h ↦ h h1)))).elim (fun hx ↦ ?_) fun hx ↦ ?_)
        · obtain ⟨q, hq, hin⟩ := (V.frees_held hs hx (hla.2.2 b h0).2.2.2.2.1).2
          exact ⟨q, hsub q (.inl hq), hin⟩
        · have := hx 0 (hla.2.2 b h0).2.2.2.2.1
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
          exact absurd this (source_not_live hla h0 (fun _ hf ↦ hf.elim) id hin)
      · exact .inl h0

/-- **The walk's runtime after the dispatch.** -/
theorem moved_back {Sh' : Shared} {Hq : BitVec 64 → Prop} {L : List Region} (he : Entry c) (hf : c.fr.rt = plainRt rt Sh') (hrt : c.fr.RtNow (plainView r Hq) L d0)
    (hk : c.fr.Keeps d0) (hrt0 : RtAt rt r d0.dmem) (hs : V.Sh.At r d0.dmem H) (hdf : d0.df = false) (hsub : ∀ q, HeldMem r H q → Hq q)
    (hstep : ∀ r' d' H' W, WorkersStay d0.dmem d'.dmem → (∀ p, W p → ¬ Hq p) → SharedStep V rt 0 r r' H H' W (fun b ↦ b ∈ ([] : List HeapBlock) ∨ V.frees r d0.dmem H b) d0 d' →
      ∃ Hq', Sh'.At r' d'.dmem Hq' ∧ (∀ q, HeldMem r' H' q → Hq' q) ∧ (∀ q, Hq' q → HeldMem r' H' q ∨ Hq q ∧ ¬ Source r d0 (FdOf V r d0 H) q) ∧ ∀ q, Hq q → HeldMem r H q ∨ Hq' q)
    (hW : ∀ q, Wr q → ¬ Hq q) (E : Entered rt c tb off V r H d0 r1 H1 d1 T)
    (J : JobDone rt c V Fd Wr Nm tasks slot part r1 H1 d1 r2 H2 bs ph m) : ∃ Hq', c.fr.RtNow (plainView r2 Hq') (L ++ bs) m :=
  moved_back_of (Q := fun _ ↦ True) trivial he hf hrt hk hrt0 hs hdf hsub (fun r' d' H' W _ ↦ hstep r' d' H' W) hW E J

end

end

#guard_axioms moved_step
#guard_axioms moved_back

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
