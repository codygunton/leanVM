module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Spread.Unlink
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Spread.Push

/-!
# `Segment::spread` (x86-64): its contract

`spread_specIn`: `Segment::spread` meets `SpreadSpecIn Stp` for an arbitrary runtime, on `S + 160`
bytes of stack, given its callees' contracts on `S`: `malloc`, `free`, `Segment::over`, `grow_one` of the
events and of the stack. `Stp` is where a callee may stop; it holds every allocation failure, which is
the only stop of `spread`'s own (`handle_alloc_error` after its first `malloc`). `spread_spec` is the
instance `SpreadSpec`, `Stp` any stop.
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

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {Stp : MachineState → Prop}

/-- **One linked cell**: the model's `store`, the cell pushed when it was linked. -/
theorem cell_step {c : SCtx} (P : c.Pre) (hp : Placed code k) (hO : OverSpecTo Stp c.rt c.S)
    (hE : GrowTo Stp eventGrowOneSym 32 8 c.rt c.S) (hU : GrowTo Stp u32GrowOneLabel 4 4 c.rt c.S)
    {s : SegMem GPow} {todo rest : List Nat} {p : Nat} {st : MachineState}
    (h : AtElem c k s todo (p :: rest) st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtElem c k (s.store p c.v).2
      (if (s.store p c.v).1 then p :: todo else todo) rest st' ∨ Stp st') st := by
  have next : ∀ {s' : SegMem GPow} {todo' : List Nat} st1, AtNext c k s' todo' rest st1 →
      Eventually (step1 Host.exe) (fun st' ↦ AtElem c k s' todo' rest st' ∨ Stp st') st1 :=
    fun _ h ↦ (next_step P hp h).mono fun _ h ↦ .inl h
  have link : ∀ {s' : SegMem GPow} {z} st1, AtLink c k s' todo rest p z st1 →
      Eventually (step1 Host.exe) (fun st' ↦ AtElem c k s'
        (if decide (z = .linked) then p :: todo else todo) rest st' ∨ Stp st') st1 := fun _ h ↦
    (link_step P hp hU h).bind fun st2 h2 ↦ h2.elim (next st2) fun h ↦ .done _ (.inr h)
  refine (elem_step P hp hO h).bind fun st1 h1 ↦ h1.elim (fun h1 ↦ ?_) fun h ↦ .done _ (.inr h)
  refine (store_step P hp h1).bind fun st2 h2 ↦ ?_
  rcases h2 with ⟨hf, h2⟩ | ⟨z, hz, h2 | ⟨s2, hs2, h2⟩⟩
  · rw [hf]; exact next st2 h2
  · rw [hz]; exact link st2 h2
  · rw [hz, ← hs2]
    exact (event_step P hp hE h2).bind fun st3 h3 ↦ h3.elim (link st3) fun h ↦ .done _ (.inr h)

/-- **`Segment::spread` meets its contract**, for an arbitrary runtime. -/
theorem spread_specIn (hp : Placed code k) (halloc : ∀ st, AtAllocFailure st → Stp st)
    (hmal : MallocSpec rt S) (hfree : FreeSpec rt S) (hO : OverSpecTo Stp rt S)
    (hE : GrowTo Stp eventGrowOneSym 32 8 rt S) (hU : GrowTo Stp u32GrowOneLabel 4 4 rt S) :
    SpreadSpecIn Stp rt (S + 160) := by
  intro σ h s pg pgt ga n gh tb v m ⟨hcall, hargs⟩
  let c : SCtx := ⟨rt, S, σ, h, s, pg, pgt, ga, n, gh, tb, v, m⟩
  have P : c.Pre := ⟨hcall, hargs⟩
  have pieces : Pieces c k Stp (Fin c (s.spread (u32Arg m .rsi) v))
      (s.spread (u32Arg m .rsi) v) := {
    top := fun _ _ _ _ h ↦ (top_step P hp h).mono fun _ h ↦ .inl h
    done := fun _ h ↦ (done_step P hp hfree h).mono fun _ h ↦ .inl h
    pop := fun _ _ _ _ h ↦ (pop_probe P hp h).bind fun _ h1 ↦ h1.elim
      (fun h1 ↦ (hit_step P hp h1).mono fun _ h ↦ .inl h)
      fun h1 ↦ (miss_step P hp h1).mono fun _ h ↦ .inl h
    store := fun _ _ _ _ _ h ↦ cell_step P hp hO hE hU h
    free := fun _ _ _ h ↦ (free_step P hp hfree h).mono fun _ h ↦ .inl h }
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
  exact (entry_step P hp hmal).bind fun st h ↦
    h.elim (fun h ↦ loop_run pieces hs st h) fun h ↦ .done _ (.inr (halloc st h))

/-- **`SpreadSpec`**, from the callees' contracts as `SpecOrStop`s. -/
theorem spread_spec (hp : Placed code k) (hmal : MallocSpec rt S) (hfree : FreeSpec rt S)
    (hO : OverSpec rt S) (hE : GrowOneSpecFor eventGrowOneSym 32 8 rt S)
    (hU : GrowOneSpecFor u32GrowOneLabel 4 4 rt S) : SpreadSpec rt (S + 160) :=
  spread_specIn hp (fun _ ↦ ProverX64V3Clmul.Shim.atStop_of_atAllocFailure) hmal hfree hO hE hU

#guard_axioms spread_specIn
#guard_axioms spread_spec

end

end ProverX64V3Clmul.Execute.SegWalk.Spread
