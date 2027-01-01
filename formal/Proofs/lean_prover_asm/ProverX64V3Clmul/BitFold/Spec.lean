module

public import ProverX64V3Clmul.BitFold.NibFin
import Elf.X64.Sym.Cfg.RtPost

/-!
# `BitFold::new` on x86v3clmul meets its contract

- `tabs_run`, `nibs_run`: the runs between the calls of `malloc`, by the steps of any `Conf` that has the function's bytes: from the first
  `malloc`'s return to the cut `tabDone`, and from the second's to the function's return.
- `new_spec`: placed anywhere, with the runtime's `malloc`, `memset` and `memcpy` meeting their contracts, `BitFold::new` returns as `NewPost`
  says or stops (`NewSpec`): the two runs, with the calls taken by their contract (`MalAt.run`).
-/

namespace ProverX64V3Clmul.BitFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Field.BitFoldNew (code)

public section

variable [Host] {k : Nat} {c : Call} {K : X64.Conf} {B : BitVec 64 → Prop}

/-- **From the first `malloc`'s return to the end of the tables.** -/
theorem tabs_run (hp : Placed code k) (he : Entry c) (hI : InK K B c) (hset : X64.MemsetR K c.S) (hcpy : X64.MemcpyR K c.S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 frameSize (Out c) NoH alloc1 (Pa1 B c) g st (rtRel c.σ.own)) :
    Eventually K.tr (fun st' ↦ AtStop st' ∨ ∃ g', At2 k c.m0 frameSize (Out c) NoH tabDone (Pd c) g' st' (rtRel c.σ.own)) st := by
  refine loop (fun n st ↦ ∃ j g, j ≠ 0 ∧ j ≤ 5 ∧ n = μ c j g st.data ∧
      At2 k c.m0 frameSize (Out c) (heap c j) (node j) (fact B c j) g st (rtRel c.σ.own))
    (fun _ st ⟨j, g, h0, h5, hn, h⟩ ↦ ?_) ⟨1, g, by decide, by decide, rfl, hA⟩
  by_cases e : j = 5
  · subst e
    exact .done _ (.inl (.inr ⟨g, h⟩))
  suffices hG : Goal K B k AtStop c j g st from Eventually.monoR hG fun st' h' ↦
    h'.imp .inl fun ⟨j', g', ⟨h1, h2⟩, hA', hlt⟩ ↦ ⟨_, hn ▸ hlt, j', g', h1, h2.2 h5, rfl, hA'⟩
  obtain rfl | rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  · exact alloc1_step hp he hI hset h
  · exact zeroed_step hp he hI h
  · exact tab_step hp he hI hcpy h
  · exact copied_step hp he hI hset h

/-- **From the second `malloc`'s return to the function's.** -/
theorem nibs_run (hp : Placed code k) (he : Entry c) (hI : InK K B c)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 frameSize (Out c) NoH alloc2 (Pa2 B c) g st (rtRel c.σ.own)) :
    Eventually K.tr (Q c) st := by
  refine eventually_trans _ _ _ _ (alloc2_step hp he hI hA) fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨j, g1, ⟨-, h1⟩, hA1, -⟩
  · exact .done _ (.inr h1)
  have h6 : ¬ j ≤ 5 := fun h ↦ absurd (h1.1 h) (by decide)
  refine loop (fun n st ↦ ∃ j g, ¬ j ≤ 5 ∧ n = μ c j g st.data ∧
      At2 k c.m0 frameSize (Out c) (heap c j) (node j) (fact B c j) g st (rtRel c.σ.own))
    (fun _ st ⟨j, g, h6, hn, h⟩ ↦ ?_) ⟨j, g1, h6, rfl, hA1⟩
  suffices hG : Goal K B k (Q c) c j g st from Eventually.monoR hG fun st' h' ↦
    h'.imp_right fun ⟨j', g', ⟨_, h2⟩, hA', hlt⟩ ↦ ⟨_, hn ▸ hlt, j', g', fun h ↦ h6 (h2.1 h), rfl, hA'⟩
  obtain rfl | ⟨i, rfl⟩ : j = 6 ∨ ∃ i, j = i + 7 := by
    rcases Nat.lt_or_ge j 7 with h | h
    · exact .inl (by omega)
    · exact .inr ⟨j - 7, by omega⟩
  · exact Eventually.monoR (alloc2_step hp he hI h) fun _ h ↦ h.imp_left .inr
  · refine Eventually.monoR (nib_step hp he hI (B := B) h) fun st' h' ↦ h'.imp .inl fun ⟨j', g', ⟨h1, h2⟩, h3⟩ ↦ ⟨j', g', ⟨h1, fun h ↦ ?_, fun h ↦ ?_⟩, h3⟩
    · exact absurd (h2.1 h) (by decide)
    · omega

/-- **`malloc` runs by its contract**, the runtime's state being the real one. -/
theorem MalAt.run (he : Entry c) (hr : c.real) (ht : ∀ σ bl, c.tie σ bl) (hmal : MallocSpec c.rt c.S) {σ' : RtState} {bl : List (BitVec 64 × Nat)} {n : Nat} {st : MachineState}
    (h : MalAt c σ' bl n st) : Eventually (step1 Host.exe) (MalRet c σ' bl n st) st := by
  obtain ⟨m, pc⟩ := st
  obtain ⟨hpc, hsp, hn, hpos, hdf, hrt, hk⟩ := h
  simp only at hpc
  subst hpc
  refine (hmal σ' m ⟨he.rtPre_call hr hrt hsp hk, by rw [hn]; exact hpos, hdf⟩).mono fun st2 ⟨h1, h2, ⟨σ'', hal⟩, hdf2⟩ ↦ ?_
  rw [hn] at hal
  refine ⟨h1, h2, hdf2, .of hal.1, σ'', ?_⟩
  rcases hal.2 with ⟨h0, hlive⟩ | ⟨h0, hH, -, hlive⟩
  · exact .inl ⟨h0, RtNow.same hrt hk hal.1 hlive (ht _ _)⟩
  · exact .inr ⟨h0, RtNow.alloc he hrt hk hal.1 hH hlive (ht _ _)⟩

/-- **`BitFold::new` meets its contract**, the runtime's `malloc`, `memset` and `memcpy` meeting
theirs. -/
theorem new_spec (hp : Placed code k) {rt : Runtime} {S : Nat} (hmal : MallocSpec rt S)
    (hset : MemsetSpec rt S) (hcpy : MemcpySpec rt S) : NewSpec rt S := by
  intro σ ws m0 hpre
  let c : Call := ⟨True, fun _ _ ↦ True, rt, S, σ, ws, m0⟩
  have he : Entry c := Entry.of hpre
  have hI : InK X64.Conf.all (fun _ ↦ True) c :=
    ⟨fun _ _ ↦ ⟨trivial, trivial⟩, fun _ _ ↦ ⟨trivial, trivial⟩, fun _ _ ↦ trivial, fun _ _ _ _ ↦ trivial, fun _ _ ↦ ⟨trivial, trivial⟩⟩
  rw [hp.label (j := 0) (by rfl), Nat.add_zero]
  refine eventually_trans _ _ _ _ (entry_call hp he hI (entry_at he trivial)) fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨hM, hB⟩
  · exact .done _ (.inr h1)
  refine eventually_trans _ _ _ _ (hM.run he trivial (fun _ _ ↦ trivial) hmal) fun st2 h2 ↦ ?_
  obtain ⟨g2, hA2⟩ := hB (fun _ ↦ True) st2 h2 fun _ _ _ ↦ trivial
  refine eventually_trans _ _ _ _ (tabs_run hp he hI hset.toCallR hcpy.toCallR hA2) fun st3 h3 ↦ ?_
  rcases h3 with h3 | ⟨g3, hA3⟩
  · exact .done _ (.inr h3)
  refine eventually_trans _ _ _ _ (tabDone_call hp he hI hA3) fun st4 ⟨σ', hM4, hB4⟩ ↦ ?_
  refine eventually_trans _ _ _ _ (hM4.run he trivial (fun _ _ ↦ trivial) hmal) fun st5 h5 ↦ ?_
  obtain ⟨g5, hA5⟩ := hB4 (fun _ ↦ True) st5 h5 fun _ _ _ ↦ trivial
  exact Eventually.monoR (nibs_run hp he hI hA5) fun st h ↦ h.imp_left fun h ↦ h.post trivial

end

end ProverX64V3Clmul.BitFold
