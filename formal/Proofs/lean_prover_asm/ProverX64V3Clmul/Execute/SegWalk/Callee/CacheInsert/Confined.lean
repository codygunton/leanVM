module

public import ProverX64V3Clmul.Execute.SegWalk.RunIn
public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.Contract

/-!
# The segment cache's insert under a run (x86-64)

`cacheInsert_segE`: `cacheInsert_seg` under the run `E`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegMem SharedGPowTable)
open ProverAsm.Model.Execute (GPowTable)

@[expose] public section

/-- **The cache is sound**: a cached exponent is its key's. -/
def CacheSound (s : SegMem GPow) : Prop := ∀ x k, s.seg.cache x = some k → LeanVM.Parameters.g ^ k = x

end

public section

/-- A segment starts with an empty cache. -/
theorem CacheSound.empty {s : SegMem GPow} (h : s.seg.cache = fun _ ↦ none) : CacheSound s := fun x k hx ↦ by simp [h] at hx

/-- `g_note` keeps the cache sound. -/
theorem CacheSound.gNote {s : SegMem GPow} (h : CacheSound s) (hg : s.mem.g.Inv) (k : Nat) : CacheSound (s.gNote k) := by
  intro x j hj
  by_cases hc : SharedGPowTable.covers s.mem.g k = true
  · have e : s.gNote k = { s with seg.cache := fun y ↦ if y = GPowTable.pow s.mem.g k then some k else s.seg.cache y } := ite_eq_left hc
    rw [e] at hj
    dsimp only at hj
    split at hj
    · next he => cases hj; rw [he]; exact (hg.pow_eq hc).symm
    · exact h x j hj
  · have e : s.gNote k = s.abandon := ite_eq_right hc
    rw [e] at hj
    exact h x j hj

/-- No two keys of a sound cache's map have the same value. -/
theorem CacheSound.inj {s : SegMem GPow} (h : CacheSound s) {mp : UInt64 → Option UInt32} (hmp : ∀ k, (mp k).map UInt32.toNat = s.seg.cache ⟨k⟩)
    (k k' : UInt64) (v : UInt32) (h1 : mp k = some v) (h2 : mp k' = some v) : k = k' := by
  have e1 := h ⟨k⟩ v.toNat (by rw [← hmp, h1]; rfl)
  have e2 := h ⟨k'⟩ v.toNat (by rw [← hmp, h2]; rfl)
  have e := e1.symm.trans e2
  cases e
  rfl

/-- **The cache insert on the segment's machine, under the run `E`** (`cacheInsert_seg`). -/
theorem cacheInsert_segE [Host] {E : RunCfg} {rt : Runtime} {S : Nat} (hI : CacheInsertE E rt S) :
    ∀ σ sa h (s : SegMem GPow) pg pgt ga n gh tb, E.SpecStop (Kraken.label! cacheInsertLabel)
      (fun m ↦ (SegCallPre rt S σ sa h s pg pgt ga n gh tb m ∧ reg m .rdi = sa + 192#64) ∧ TableIn E σ S 16 cachePools h.cx.ctrl h.cx.t.mask m ∧ CacheSound s)
      (fun m m' ↦ SegCallPost rt S σ sa h s pg pgt ga n gh tb
        (cacheNote s (cacheArgs m).1 (cacheArgs m).2) (fun _ ↦ False) (fun _ _ ↦ True) m m') := by
  intro σ sa h s pg pgt ga n gh tb m ⟨⟨O, hrdi⟩, hin, hcs⟩
  obtain ⟨mp, hRep, hmp⟩ := O.held.full.cache.2
  refine (hI σ h.cx.ctrl h.cx.t mp m ⟨O.tablePre (.of O.align O.df) hrdi hRep, hin, hcs.inj hmp⟩).monoR fun st hst ↦ ?_
  rcases hst with ⟨hpc, hrsp, hpost, hhk⟩ | hstop
  · exact .inl ⟨hpc, hrsp, O.cacheInsert_post hrdi hmp hpost hhk⟩
  · exact .inr hstop

end

end ProverX64V3Clmul.Execute.SegWalk
