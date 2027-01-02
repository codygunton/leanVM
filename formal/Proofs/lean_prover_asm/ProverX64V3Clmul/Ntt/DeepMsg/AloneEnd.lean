module

public import ProverX64V3Clmul.Ntt.DeepMsg.Alone
public import ProverAsm.Runtime.X64.LoneDisp
import ProverAsm.Heavy

/-!
# `DeepPass::with_message`'s closure on one thread: the runtime's step for the caller

The run's dispatch has one worker. Its caller has `T` workers: the others are at rest, and the claim writes none of
their scratches.

- `Alone.runtime`: the runtime's step, the workers' lines, and the job's heap, at the closure's return.
-/

namespace ProverX64V3Clmul.Ntt.DeepMsg

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.Deep (aloneParts AloneFree aloneS)
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc

set_option Elab.async false

public section

section
variable [Host] {Loc : Type} {D : Disp} {x : MsgArgs} {k ka kf : Nat} {P : SinkParts Loc} {c : Claim} {m0 : MachineData}
  {i : Nat} {γ : Ghost} {M B : DataMem}

/-- **At the closure's return**, for the caller's `T` workers: the runtime made a step from the entry, each new block is
in the job's heap or is a worker's line, and the heap's blocks are live and off the runtime's state. -/
theorem Alone.runtime (A : Alone D x k ka kf P B c m0 i γ M) (hT : D.T = 1) (hw : c.worker = 0) {T : Nat} (h0 : 0 < T)
    (ht : TlsScratch D.σ T D.tbs D.off D.lines D.mem) (hr : AtRest D.tbs D.off γ M 0)
    (hoff : ∀ w < T, w ≠ 0 → ∀ q, InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q →
      ¬ JobByte P.J P.H D.mem q ∧ ¬ scratchRet m0 D.S q)
    (hheap : JobHeap D.σ T D.tbs D.off D.lines P.H D.mem) (hm : m0.dmem = D.mem) (d : MachineData)
    (hd : d.dmem = M) : ∃ σ' lines', RtStep D.rt T D.tbs D.off D.σ D.lines σ' lines' m0 d ∧
      NewLiveIn D.σ σ' T D.lines lines' (P.H M) ∧ HoleKept m0 d ∧ KeptOff (RtMem D.σ T D.lines m0.dmem) m0.dmem M ∧
      JobHeap σ' T D.tbs D.off lines' P.H M := by
  have g : MsgGlob D x (aloneParts D P) M γ := A.rep.2.2.2
  have hG : GhostOk D.rt D.T γ M := A.rep.1.1
  -- each new block is in the heap or in the worker's hands
  have hs : Since D.T (loneGhost D) γ (P.H M) D.mem M := since_blocks g.pool.since fun b hb hn => by
    by_cases h : ∃ w < D.T, b ∈ γ.tok w
    · exact .inr h
    · refine .inl ((A.known b ⟨hb, fun v hv hx => h ⟨v, hv, hx⟩⟩).resolve_left fun h' => ?_)
      exact hn.elim (fun hn => hn h'.1) fun ⟨w, hw, hx⟩ => h'.2 w hw hx
  have L : Lone D (fun _ => JobByte P.J P.H D.mem) c m0 (P.H M) γ M := by
    refine ⟨hG, hs, fun q hq => src_iff.1 (g.pool.gone q hq), fun q hq => A.same q ?_⟩
    rintro (h | h | h | h)
    · exact hq (.inl h)
    · exact hq (.inr (.inl h))
    · exact hq (.inr (.inr (.inl h)))
    · exact hq (.inr (.inr (.inr (src_iff.1 h))))
  obtain ⟨h1, h2, h3⟩ := L.up hT hw h0 ht hr hoff
  rw [← hm] at h1
  obtain ⟨lines', e0, e1, e2, e3, e4⟩ := end_runtime (m := m0) (by rw [hm]; exact ht) h1 h2 h3
  subst hd
  refine ⟨γ.rt, lines', e1, e2, e3, e4, fun b hb => ?_⟩
  obtain ⟨hl, hn⟩ := A.rep.2.1 b hb
  refine ⟨hl, fun q hq => ⟨(SlotJob.live_plain hG hl hq).2.1, fun l hl' i hi hx => ?_, fun w hwT hx => ?_⟩⟩
  · rw [← lone_one hx] at hq
    exact hG.1.2.2.2.1 b hl l hl' i hi hq
  -- a block that was not in the heap at the entry comes from the runtime
  have src : JobByte P.J P.H D.mem q ∧ b ∈ P.H D.mem ∨ LocalJob.S0 D q ∧
      (b ∉ D.σ.live ∨ ∃ w < D.T, b ∈ lineTok (D.lines w)) := by
    rcases A.new b hb with h | h
    · exact .inl ⟨.inr ⟨b, h, hq⟩, h⟩
    · refine .inr ⟨?_, h⟩
      rcases h with h | ⟨w, hw, h⟩
      · exact g.pool.since.born b hl h q hq
      · exact .inr (.inr ⟨w, hw, b, h, hq⟩)
  rcases hx with hx | hx
  · rcases src with ⟨-, h⟩ | ⟨h, -⟩
    · exact ((hheap b h).2 q hq).2.2 w hwT (.inl hx)
    · refine cell_off (g := fun _ => False) ht hwT hx (h.imp_right fun h => h.imp_right fun ⟨v, hv, h⟩ => ⟨v, ?_, h⟩)
      omega
  · have hpos : 0 < (lines' w).2 := line_pos hx
    have hmem : lineBlock (lines' w) ∈ (γ.up D).tok w := by
      rw [e0 w hwT]
      exact mem_lineTok.2 ⟨rfl, hpos⟩
    have e : b = lineBlock (lines' w) := live_eq h2 hl (h2.2.1 w hwT _ hmem) hq hx
    rw [← e] at hmem
    by_cases h : w = 0
    · subst h
      refine hn 0 (by omega) ?_
      have : (γ.up D).tok 0 = γ.tok 0 := by
        show (if (0 : Nat) = 0 then γ.tok 0 else lineTok (D.lines 0)) = _
        exact ite_eq_left rfl
      rw [← this]
      exact hmem
    · have hw' : (γ.up D).tok w = lineTok (D.lines w) := ite_eq_right h
      rw [hw'] at hmem
      obtain ⟨eb, hp⟩ := mem_lineTok.1 hmem
      have hq' : InRange (lineBlock (D.lines w)).1 (lineBlock (D.lines w)).2 q := by
        rw [← eb]
        exact hq
      rcases src with ⟨-, h'⟩ | ⟨-, h' | ⟨v, hv, h'⟩⟩
      · exact ((hheap b h').2 q hq).2.2 w hwT (.inr hq')
      · refine h' ?_
        rw [eb]
        exact (ht w hwT).2.1 hp
      · obtain rfl : v = 0 := by omega
        obtain ⟨eb', -⟩ := mem_lineTok.1 h'
        refine (ht w hwT).2.2.1 0 h0 h q (.inr hq') (.inr ?_)
        rw [← eb']
        exact hq

end

end

#guard_axioms Alone.runtime

end ProverX64V3Clmul.Ntt.DeepMsg
