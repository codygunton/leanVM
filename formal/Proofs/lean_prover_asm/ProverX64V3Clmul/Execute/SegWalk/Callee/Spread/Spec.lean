module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Spread.Unlink
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Spread.Push

/-!
# `Segment::spread` (x86-64): its contract

`spread_E`: `Segment::spread` meets `SpreadE` under a run that keeps its memory (`RunCfg.Full`), on `S + 160` bytes of stack, given its callees'
contracts on `S`: `Segment::over`, `grow_one` of the events and of the stack; `malloc` and `free` are the run's. The run stops where a callee may, or at an
allocation failure (`handle_alloc_error` after its first `malloc`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Spread

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegmentSpread (code entryLabel entryOffset entry_at)
open ProverX64V3Clmul.Execute.WalkMem (u32GrowOneLabel)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

theorem entry_zero : entryOffset = 0 := by decide +kernel

variable [Host] {k : Nat}

/-- **One linked cell**: the model's `store`, the cell pushed when it was linked. -/
theorem cell_step {c : SCtx} (P : c.Pre) (hE : c.E.Ok) (hp : Placed code k) (hO : OverE c.E c.rt c.S)
    (hG : GrowOneE c.E eventGrowOneSym 32 8 c.rt c.S) (hU : GrowOneE c.E u32GrowOneLabel 4 4 c.rt c.S)
    {s : SegMem GPow} {todo rest : List Nat} {p : Nat} {st : MachineState} (hJ : Fine c.E s todo (p :: rest))
    (h : AtElem c k s todo (p :: rest) st) :
    Eventually c.E.tr (fun st' ↦ AtElem c k (s.store p c.v).2
      (if (s.store p c.v).1 then p :: todo else todo) rest st' ∨ c.E.Stp st') st := by
  have next : ∀ {s' : SegMem GPow} {todo' : List Nat} st1, AtNext c k s' todo' rest st1 →
      Eventually c.E.tr (fun st' ↦ AtElem c k s' todo' rest st' ∨ c.E.Stp st') st1 :=
    fun _ h ↦ (next_step P hE hp h).monoR fun _ h ↦ .inl h
  have link : ∀ {s' : SegMem GPow} {z} st1, AtLink c k s' todo rest p z st1 →
      Eventually c.E.tr (fun st' ↦ AtElem c k s'
        (if decide (z = .linked) then p :: todo else todo) rest st' ∨ c.E.Stp st') st1 := fun _ h ↦
    (link_step P hE hp hU hJ.stack_fit h).bindR fun st2 h2 ↦ h2.elim (next st2) fun h ↦ .done _ (.inr h)
  refine (elem_step P hE hp hO h).bindR fun st1 h1 ↦ h1.elim (fun h1 ↦ ?_) fun h ↦ .done _ (.inr h)
  refine (store_step P hE hp h1).bindR fun st2 h2 ↦ ?_
  rcases h2 with ⟨hf, h2⟩ | ⟨z, hz, h2 | ⟨s2, hs2, h2⟩⟩
  · rw [hf]; exact next st2 h2
  · rw [hz]; exact link st2 h2
  · rw [hz, ← hs2]
    have hle : s2.seg.events.size ≤ (s.store p c.v).2.seg.events.size := by
      rw [← hs2]
      exact (Nat.le_succ _).trans_eq (Array.size_push _).symm
    exact (event_step P hE hp hG ((hJ.store c.v).events_fit hle) h2).bindR fun st3 h3 ↦ h3.elim (link st3) fun h ↦ .done _ (.inr h)

/-- **`Segment::spread` meets its contract** under the run `E`. -/
theorem spread_E {E : RunCfg} {S : Nat} (hE : E.Ok) (hF : E.Full) (hp : Placed code k) (hS : E.rt.budget ≤ S) (hO : OverE E E.rt S)
    (hG : GrowOneE E eventGrowOneSym 32 8 E.rt S) (hU : GrowOneE E u32GrowOneLabel 4 4 E.rt S) :
    SpreadE E E.rt (S + 160) := by
  intro σ h s pg pgt ga n gh tb v m ⟨⟨hcall, hargs⟩, hin, hv, hroom⟩
  let c : SCtx := ⟨E, S, σ, h, s, pg, pgt, ga, n, gh, tb, v, m⟩
  have P : c.Pre := ⟨⟨hin, hv, hE.stk, hE.live, hE.got, hF⟩, hcall, hargs⟩
  have pieces : Pieces c k c.E.Stp (Fin c (s.spread (u32Arg m .rsi) v))
      (s.spread (u32Arg m .rsi) v) := {
    top := fun _ _ _ _ h ↦ (top_step P hE hp h).monoR fun _ h ↦ .inl h
    done := fun _ h ↦ (done_step P hE hp hS h).monoR fun _ h ↦ .inl h
    pop := fun _ _ _ _ h ↦ (pop_probe P hE hp h).bindR fun _ h1 ↦ h1.elim
      (fun h1 ↦ (hit_step P hE hp h1).monoR fun _ h ↦ .inl h)
      fun h1 ↦ (miss_step P hE hp h1).monoR fun _ h ↦ .inl h
    store := fun _ _ _ _ _ hJ h ↦ cell_step P hE hp hO hG hU hJ h
    free := fun _ _ _ h ↦ (free_step P hE hp hS h).monoR fun _ h ↦ .inl h }
  have hlinks : ∀ q, ∀ r ∈ s.seg.links q, r < 2 ^ 32 := by
    have HF := P.sinv0.held.full
    refine links_lt HF.seg.links fun i hi hf ↦ ?_
    obtain ⟨g, -, hgm, -, hgc, -, -, mp, hgr, -⟩ := HF.linksGen
    have := hgr.shape.ctrl_full (pos := min i g.mask) (j := i - min i g.mask) (by omega)
      (by omega) (by
        show (g.ctrl _).toNat < 0x80
        rw [show min i g.mask + (i - min i g.mask) = i by omega, hgc]; exact hf)
    rw [show min i g.mask + (i - min i g.mask) = i by omega] at this
    simp only [hgc, hgm] at this
    rw [← this]; exact hf
  have hs := spread_spreadsTo hlinks (u32Arg m .rsi) v
  change Eventually _ _ ({ data := m, pc := Kraken.label! entryLabel } : MachineState)
  rw [hp.label entry_at, entry_zero]
  exact (entry_step P hE hp hS).bindR fun st h ↦
    h.elim (fun h ↦ loop_run pieces hs (.start hroom hlinks _) st h) fun h ↦ .done _ (.inr (hE.stop st h.1 h.2))

#guard_axioms spread_E

end

end ProverX64V3Clmul.Execute.SegWalk.Spread
