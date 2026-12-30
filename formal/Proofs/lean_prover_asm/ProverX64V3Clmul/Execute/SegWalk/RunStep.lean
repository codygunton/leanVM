module

public import ProverX64V3Clmul.Execute.SegWalk.ErrStep
public import ProverX64V3Clmul.Execute.SegWalk.RunNext
public import ProverX64V3Clmul.Execute.SegWalk.Ranges
public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.Confined

/-!
# A handler's bytes after a step (x86-64)

- `HIn.of_step`: the bytes that the run holds at a handler's entry (`HIn`) are those at a later state of the handler, a step of the segment's machine after it
  (`OpStep`; `HIn.of_segStep` for a `SegStep`), whose ranges are the same (`SegMem.SameRanges`);
- `CacheSound.core`, `CacheSound.gLogBelow`: the segment's operations keep the cache sound.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem SharedGPowTable)
open ProverAsm.Model.Hints (GPow)

public section

/-- An operation that keeps the cache keeps it sound. -/
theorem CacheSound.core {s s' : SegMem GPow} (h : CacheSound s) (hs : SegMem.SameCore s s') : CacheSound s' := fun x k hx ↦ h x k (hs.2.1 ▸ hx)

/-- `g_log_below`'s machine: the same, or with the found logarithm in the cache. The table is any, so that no check of the proof unfolds `GPow`'s reads. -/
theorem gLogBelow_cases {T : Type} [ProverAsm.Model.Execute.GPowTable T] [SharedGPowTable T] (s : SegMem T) (x : LeanVM.Parameters.K) (b : Nat) :
    (s.gLogBelow x b).2 = s ∨ ∃ k, SharedGPowTable.find s.mem.g x b = some k ∧
      (s.gLogBelow x b).2 = { s with seg.cache := fun y ↦ if y = x then some k else s.seg.cache y } := by
  unfold SegMem.gLogBelow
  split
  · exact .inl rfl
  · split
    · exact .inl rfl
    · next k hk => exact .inr ⟨k, hk, rfl⟩

/-- **`g_log_below` keeps the cache sound**: the table's logarithm that it caches is the key's. -/
theorem CacheSound.gLogBelow {s : SegMem GPow} (h : CacheSound s) (hg : s.mem.g.Inv) (x : LeanVM.Parameters.K) {b : Nat} (hb : b ≤ ProverAsm.Model.Hints.maxIndex) :
    CacheSound (s.gLogBelow x b).2 := by
  rcases gLogBelow_cases s x b with e | ⟨k, hk, e⟩ <;> rw [e]
  · exact h
  · have hf : LeanVM.Parameters.g ^ k = x := ((ProverAsm.Model.Segments.LawfulSharedGPowTable.find_iff hg hb).1 hk).2
    intro y j hj
    dsimp only at hj
    split at hj
    · next he =>
      cases hj
      rw [he]
      exact hf
    · exact h y j hj

variable [Host] {E : RunCfg} {c : HCtx}

/-- **The bytes that the run holds for a handler, at a later state of it** (see the module's docstring). -/
theorem HIn.of_step (hI : HIn E c) (H : PieceCore c) {S : Nat} {σ' : RtState} {h' : SegHdrs} {s' : SegMem GPow} {tb' : Option GPowHdr} {ef : List Region}
    {m : MachineData} (hs : OpStep c.rt S c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W [] σ' h' s' tb' ef c.m0 m) (hr : SegMem.SameRanges c.s s') (hroom : Room E s' 1 1) :
    HIn E { c with σ := σ', h := h', s := s', tb := tb', m0 := m } := by
  obtain ⟨P, hP⟩ := H.sites
  have hsi : ∀ d : DataMem, (∀ q, ¬ InRange (frameReg c.R).1 (frameReg c.R).2 q → d.get? q = m.dmem.get? q) → ∀ q, sitesFoot d (BitVec.ofNat 64 c.prog) q →
      sitesFoot c.m0.dmem (BitVec.ofNat 64 c.prog) q := fun d hd q hq ↦ sitesFoot_of_agree (fun q hq ↦ by
    have hp := hP.foot _ (fun _ _ ↦ rfl) q hq
    exact (hd q fun hin ↦ hP.w q hp (.inr hin)).trans
      (hs.keeps0 (hP.mapped q hp) (hP.notOwned q hp) (hP.seg q hp) (hP.table q hp) (hP.w q hp))) hq
  exact HIn.next (z' := { c with σ := σ', h := h', s := s', tb := tb', m0 := m }) hI rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hs.g hr.1 hr.reads hs.empty hsi hroom

/-- `HIn.of_step` after a step without new blocks of the handler. -/
theorem HIn.of_segStep (hI : HIn E c) (H : PieceCore c) {S : Nat} {σ' : RtState} {h' : SegHdrs} {s' : SegMem GPow} {tb' : Option GPowHdr} {m : MachineData}
    (hs : SegStep c.rt S c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ' h' s' tb' c.m0 m) (hr : SegMem.SameRanges c.s s') (hroom : Room E s' 1 1) :
    HIn E { c with σ := σ', h := h', s := s', tb := tb', m0 := m } := hI.of_step H hs.toOpStep hr hroom

end

end ProverX64V3Clmul.Execute.SegWalk
