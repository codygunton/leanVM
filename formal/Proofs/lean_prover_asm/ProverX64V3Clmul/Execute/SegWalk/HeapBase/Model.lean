module

public import ProverX64V3Clmul.Execute.SegWalk.GLog.Model

/-!
# `heap_base::<Segment>`'s model, by the code's paths

`heapBaseS` on a segment's machine (`heapBaseS_seg`): `observe`'s word of the cell (`obsW`), its
machine `obsS`; `in_k`; then `g_log_below` of the key below `MAX_CELLS` (`gLogE`, GLog's one
matcher on its result). The code's ends:

- `heapBase_notK`: the word outside `K`, the fault `NotInK`, the machine `observe`'s;
- `heapBase_lookup`, `heapBase_cache`: the key in the shared index or the segment's cache with
  exponent `e`: `Ok e` below `MAX_CELLS`, else `NotAGPower`, the machine `observe`'s;
- `heapBase_find_none`, `heapBase_find_some`: both miss, `GPow::find`'s `None` (`NotAGPower`, the
  machine `observe`'s) or `Some e` (the cache noting `e`, `cacheNote`'s form).

None of the lemmas writes a `match` on a `g_log_below` result: the paths are `GLog.Model`'s
equations, instantiated.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.HeapBase

open LeanVM LeanVM.Parameters
open ProverAsm.Model.Execute (Machine MachineM Fault heapBaseS inK maxCells)
open ProverAsm.Model.Execute.MachineM (bind_apply lift_apply)
open ProverAsm.Model.Execute.Except (ok_bind' error_bind')
open ProverAsm.Model.Segments (SegMem SharedGPowTable)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- The word `observe` reads at cell `c`. -/
abbrev obsW (s : SegMem GPow) (c : Nat) : E := (s.observe c).1.word

/-- The machine after `observe` of cell `c`. -/
abbrev obsS (s : SegMem GPow) (c : Nat) : SegMem GPow := (s.observe c).2

/-- The cache noting `x`'s exponent `e`. -/
abbrev noteCache (s : SegMem GPow) (x : K) (e : Nat) : SegMem GPow :=
  { s with seg.cache := fun y ↦ if y = x then some e else s.seg.cache y }

end

public section

/-- **`heap_base` on a segment's machine**: `observe`, `in_k`, then `g_log_below` below
`MAX_CELLS` or `NotAGPower`. -/
theorem heapBaseS_seg (c : Nat) (s : SegMem GPow) :
    heapBaseS (M := SegMem GPow) c s =
      (inK (obsW s c)).bind fun p ↦ gLogE (obsS s c) p maxCells (.notAGPower p) := by
  rw [heapBaseS, bind_apply, show Machine.getS c s = .ok (Machine.get s c) from rfl, get_seg,
    ok_bind', bind_apply, lift_apply]
  rcases inK (obsW s c) with f | p
  · rfl
  · rw [ok_bind', ok_bind', ok_bind']
    exact gLogOrS_seg _ _ _ _

variable {c : Nat} {s : SegMem GPow}

/-- **The word outside `K`**: its fault. -/
theorem heapBase_notK {f : Fault} (h : inK (obsW s c) = .error f) :
    heapBaseS (M := SegMem GPow) c s = .error f := by
  rw [heapBaseS_seg, h, error_bind']

/-- **The word in `K`**: `g_log_below` of its key. -/
theorem heapBase_inK {p : K} (h : inK (obsW s c) = .ok p) :
    heapBaseS (M := SegMem GPow) c s = gLogE (obsS s c) p maxCells (.notAGPower p) := by
  rw [heapBaseS_seg, h, ok_bind']

/-- **The key in the shared index** with exponent `e`. -/
theorem heapBase_lookup {p : K} {e : Nat} (h : inK (obsW s c) = .ok p)
    (hl : SharedGPowTable.lookup (obsS s c).mem.g p = some e) :
    heapBaseS (M := SegMem GPow) c s =
      if e < maxCells then .ok (e, obsS s c) else .error (.notAGPower p) := by
  rw [heapBase_inK h, gLogE, gLogBelow_lookup hl]
  split <;> rfl

/-- **The key in the segment's cache** with exponent `e`, not in the index. -/
theorem heapBase_cache {p : K} {e : Nat} (h : inK (obsW s c) = .ok p)
    (hl : SharedGPowTable.lookup (obsS s c).mem.g p = none) (hc : (obsS s c).seg.cache p = some e) :
    heapBaseS (M := SegMem GPow) c s =
      if e < maxCells then .ok (e, obsS s c) else .error (.notAGPower p) := by
  rw [heapBase_inK h, gLogE, gLogBelow_cache hl hc]
  split <;> rfl

/-- **Both miss, `GPow::find` finds nothing**: `NotAGPower`. -/
theorem heapBase_find_none {p : K} (h : inK (obsW s c) = .ok p)
    (hl : SharedGPowTable.lookup (obsS s c).mem.g p = none) (hc : (obsS s c).seg.cache p = none)
    (hf : SharedGPowTable.find (obsS s c).mem.g p maxCells = none) :
    heapBaseS (M := SegMem GPow) c s = .error (.notAGPower p) := by
  rw [heapBase_inK h, gLogE, gLogBelow_find_none hl hc hf]
  rfl

/-- **Both miss, `GPow::find` finds `e`**: the cache notes it; `Ok e` below `MAX_CELLS`. -/
theorem heapBase_find_some {p : K} {e : Nat} (h : inK (obsW s c) = .ok p)
    (hl : SharedGPowTable.lookup (obsS s c).mem.g p = none) (hc : (obsS s c).seg.cache p = none)
    (hf : SharedGPowTable.find (obsS s c).mem.g p maxCells = some e) :
    heapBaseS (M := SegMem GPow) c s =
      if e < maxCells then .ok (e, noteCache (obsS s c) p e) else .error (.notAGPower p) := by
  rw [heapBase_inK h, gLogE, gLogBelow_find_some hl hc hf]
  split <;> rfl

/-! ## `observe` keeps the rows and the table -/

/-- `observe` keeps the rows and memory's table. -/
theorem observe_rows (s : SegMem GPow) (c : Nat) :
    (obsS s c).seg.rows = s.seg.rows ∧ (obsS s c).mem.g = s.mem.g := by
  have hslot : (s.slot c).2.seg.rows = s.seg.rows ∧ (s.slot c).2.mem = s.mem := by
    unfold SegMem.slot
    split
    · exact ⟨rfl, rfl⟩
    · by_cases hf : s.foreign c = true <;> cases ho : s.seg.overlay c <;>
        simp [SegMem.over, hf, ho, SegMem.abandon]
  unfold obsS SegMem.observe
  obtain ⟨⟨x, t⟩, ht⟩ : ∃ p, s.slot c = p := ⟨_, rfl⟩
  rw [ht] at hslot ⊢
  obtain ⟨h1, h2⟩ := hslot
  dsimp only at h1 h2 ⊢
  split <;> (try split) <;> simp [SegMem.abandon, SegMem.event, h1, h2]

end

end ProverX64V3Clmul.Execute.SegWalk.HeapBase
