module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Model
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Observe
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Model

/-!
# `walk::<Segment>`'s `Deref` handler, `a2`: the model by the code's paths

`a2Res`, `gLogRes` on any machine (one matcher each, proved over `[Machine M]`, so that a proof on
`SegMem` only rewrites with them): the first logarithm's sum below `MAX_CELLS` (`a2Res_lt`), past
it (`a2Res_ge`) or a miss (`a2Res_none`); the second's hit or miss (`gLogRes_some`,
`gLogRes_none`).

On a segment's machine, `g_log_below` keeps what the handler's later pieces read of the machine
(`keeps_gLogBelow`: the own ranges, the rows, `nbump`, the counts) and gives a logarithm below its
bound (`gLogBelow_lt`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.A2

open LeanVM LeanVM.Parameters
open ProverAsm.Model.Execute (Machine maxCells Fault)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

section Generic

variable {M : Type} [Machine M] {pAddr : K} {o2 : Nat} {p : E}

theorem a2Res_lt {b : Nat} (s' : M) (h : b + o2 < maxCells) :
    a2Res (some b, s') pAddr o2 p = .ok (b + o2, s') := by
  simp only [a2Res, h, ↓reduceIte]

theorem a2Res_ge {b : Nat} (s' : M) (h : ¬ b + o2 < maxCells) :
    a2Res (some b, s') pAddr o2 p =
      gLogRes (Machine.gLogBelow s' (pAddr * g ^ o2) maxCells) (.wildPointer p) := by
  simp only [a2Res, h, ↓reduceIte]

theorem a2Res_none {q : Option Nat × M} (h : q.1 = none) :
    a2Res q pAddr o2 p =
      gLogRes (Machine.gLogBelow q.2 (pAddr * g ^ o2) maxCells) (.wildPointer p) := by
  obtain ⟨_ | b, s'⟩ := q
  · rfl
  · cases h

omit [Machine M] in
theorem gLogRes_some {e : Nat} (s' : M) (f : Fault) : gLogRes (some e, s') f = .ok (e, s') := rfl

omit [Machine M] in
theorem gLogRes_none {q : Option Nat × M} (h : q.1 = none) (f : Fault) : gLogRes q f = .error f := by
  obtain ⟨_ | b, s'⟩ := q
  · rfl
  · cases h

end Generic

section Seg

variable {T : Type} [ProverAsm.Model.Segments.SharedGPowTable T]

/-! Over any table `T`, so that the kernel never unfolds `GPow`'s instances (it did: 10 GB, out of
memory, on these proofs stated on `SegMem GPow`). -/

/-- **`g_log_below`'s machine**: the input's, or its cache updated. -/
theorem gLogBelow_snd (s : SegMem T) (x : K) (b : Nat) :
    (s.gLogBelow x b).2 = s ∨ ∃ f, (s.gLogBelow x b).2 = { s with seg.cache := f } := by
  unfold SegMem.gLogBelow
  split
  · exact .inl rfl
  · split
    · exact .inl rfl
    · exact .inr ⟨_, rfl⟩

/-- **`g_log_below`'s logarithm is below its bound.** -/
theorem gLogBelow_lt {s : SegMem T} {x : K} {b e : Nat} (h : (s.gLogBelow x b).1 = some e) :
    e < b := by
  unfold SegMem.gLogBelow at h
  split at h
  · dsimp only at h
    split at h
    · cases h; assumption
    · cases h
  · split at h
    · cases h
    · dsimp only at h
      split at h
      · cases h; assumption
      · cases h

omit [ProverAsm.Model.Segments.SharedGPowTable T] in
/-- A cache's update keeps every slot's cell. -/
theorem cache_slot (s : SegMem T) (f : K → Option Nat) (k : Nat) :
    (({ s with seg.cache := f } : SegMem T).slot k).1 = (s.slot k).1 :=
  Arith.Reads.slot_fst_congr rfl rfl rfl rfl rfl rfl rfl

end Seg

/-- **`g_log_below` keeps the handler's fields of the machine**: it writes only the cache. -/
theorem keeps_gLogBelow (s : SegMem GPow) (x : K) (b : Nat) :
    Arith.Back.Keeps s (s.gLogBelow x b).2 := by
  rcases gLogBelow_snd s x b with h | ⟨f, h⟩
  · rw [h]; exact Arith.Back.Keeps.refl s
  · rw [h]
    exact ⟨rfl, rfl, rfl, fun k ↦ by rw [cache_slot]⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.A2
