module

public import ProverX64V3Clmul.Execute.SegWalk.RunStep
public import ProverAsm.Model.Hints.Equiv
import ProverAsm.Model.Execute.Dlog

/-!
# A segment's operations keep its cache sound

`cache_preserves`: from a machine whose g-power table is sound, every operation of the segment's machine keeps the ranges, the g-power table and the soundness of the
cache (`CacheSound`). `g_log_below` caches what the table's coarse logarithm finds, which is a logarithm of the key for any bound (`findBelow_sound`):
`bounded_dlog` returns the first exponent that it meets, so one below `2 ^ 64`, and the cast of its `u128` result to `usize` loses nothing.
-/

namespace ProverAsm.Model.Hints

open LeanVM LeanVM.Parameters LeanVM.Prover

public section

/-- More giant steps find the same exponent. -/
private theorem bsgs_mono : ∀ (n k a : Nat) (y : K) {r : Nat}, Exec.bsgs n a y = some r → Exec.bsgs (n + k) a y = some r
  | 0, _, _, _, _, h => by rw [Exec.bsgs.eq_1] at h; cases h
  | n + 1, k, a, y, r, h => by
    rw [Nat.add_right_comm, Exec.bsgs.eq_2]
    rw [Exec.bsgs.eq_2] at h
    cases hj : Exec.baby[y.lane]? with
    | some j => rw [hj] at h; exact h
    | none => rw [hj] at h; exact bsgs_mono n k (a + 1) _ h

/-- **What baby-step giant-step finds is a logarithm below `2 ^ 64`**, for any count of giant steps. -/
private theorem bsgs_lt {x : K} {n r : Nat} (h : Exec.bsgs n 0 x = some r) : g ^ r = x ∧ r < 2 ^ 64 := by
  have hs := Execute.bsgs_sound (x := x) n 0 x (by rw [Nat.mul_zero, pow_zero, mul_one]) r h
  refine ⟨hs.1, ?_⟩
  -- A name for `2 ^ 47`: the kernel must not count to it.
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ 47 := ⟨_, rfl⟩
  rcases Nat.le_total n N with hn | hn
  · have := hs.2; omega
  have ho : orderOf g = 2 ^ 64 - 1 := gOrder
  have hr : g ^ (r % (2 ^ 64 - 1)) = x := by rw [← ho, pow_mod_orderOf]; exact hs.1
  have hlt : r % (2 ^ 64 - 1) < 2 ^ 64 - 1 := Nat.mod_lt _ (by decide)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (Execute.bsgs_complete gpow_injOn hr N 0 x (by rw [Nat.mul_zero, pow_zero, mul_one]) (by omega) (by omega))
  have hm := bsgs_mono N (n - N) 0 x hv
  rw [Nat.add_sub_cancel' hn, h] at hm
  cases hm
  have := (Execute.bsgs_sound (x := x) N 0 x (by rw [Nat.mul_zero, pow_zero, mul_one]) r hv).2
  omega

/-- **What `GPow::find` returns is a logarithm of its key**, for any bound. -/
theorem GPow.Inv.findBelow_sound {t : GPow} (ht : t.Inv) {x : K} {bound k : Nat} (h : t.findBelow x bound = some k) : g ^ k = x := by
  have hB : ∀ r, boundedDlog x (log2CeilUsize bound) = some r → g ^ r = x ∧ r < 2 ^ 64 := fun r hr ↦ by
    rw [boundedDlog, giantStep_eq, bsgsLoop_eq babyTable_lookup_eq] at hr
    exact bsgs_lt hr
  have hR : ∀ r, t.resolve x = some r → g ^ r = x := fun _ h ↦ (ht.resolve_sound h).1
  rw [GPow.findBelow.eq_1] at h
  generalize t.resolve x = R at hR h
  generalize boundedDlog x (log2CeilUsize bound) = B at hB h
  replace h := (Option.filter_eq_some_iff.1 h).1
  cases R with
  | some r => exact hR _ h
  | none =>
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h1, h2⟩ := hB r hr
    rw [Nat.mod_eq_of_lt h2]
    exact h1

end

end ProverAsm.Model.Hints

namespace ProverX64V3Clmul.Execute.SegWalk

open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **What a segment's operations keep** from `s0` on: its ranges, its g-power table, a sound cache. -/
def CacheKept (s0 s : SegMem GPow) : Prop := SegMem.SameRanges s0 s ∧ s.mem.g = s0.mem.g ∧ CacheSound s

end

public section

variable {s0 : SegMem GPow}

theorem CacheKept.core {s s' : SegMem GPow} (h : CacheKept s0 s) (hs : SegMem.SameCore s s') : CacheKept s0 s' :=
  ⟨h.1.trans hs.1, hs.2.2.trans h.2.1, h.2.2.core hs⟩

private theorem gNote_g (s : SegMem GPow) (k : Nat) : (s.gNote k).mem.g = s.mem.g := by unfold SegMem.gNote; split <;> rfl

private theorem gLogBelow_g (s : SegMem GPow) (x : LeanVM.Parameters.K) (b : Nat) : (s.gLogBelow x b).2.mem.g = s.mem.g := by
  rcases gLogBelow_cases s x b with e | ⟨_, _, e⟩ <;> rw [e]

private theorem gLogBelow_sound {s : SegMem GPow} (h : CacheSound s) (hg : s.mem.g.Inv) (x : LeanVM.Parameters.K) (b : Nat) : CacheSound (s.gLogBelow x b).2 := by
  rcases gLogBelow_cases s x b with e | ⟨k, hk, e⟩ <;> rw [e]
  · exact h
  · have hf : LeanVM.Parameters.g ^ k = x := hg.findBelow_sound hk
    intro y j hj
    dsimp only at hj
    split at hj
    · next he =>
      cases hj
      rw [he]
      exact hf
    · exact h y j hj

/-- **Every operation of the segment's machine keeps its ranges, its g-power table and a sound cache** (see the module's docstring). -/
theorem cache_preserves (hg : s0.mem.g.Inv) : ProverAsm.Model.Execute.Preserves (M := SegMem GPow) (CacheKept s0) where
  ensure s c h := h.core (SegMem.ensure_core s c)
  written s c h := by
    show CacheKept s0 (match s.observe c with | (x, s) => (x.state == ProverAsm.Model.Execute.CellState.written, s)).2
    have := h.core (SegMem.observe_core s c)
    revert this
    rcases s.observe c with ⟨x, s1⟩
    exact id
  get s c h := by
    show CacheKept s0 (match s.observe c with | (x, s) => (x.word, s)).2
    have := h.core (SegMem.observe_core s c)
    revert this
    rcases s.observe c with ⟨x, s1⟩
    exact id
  read s c h := h.core (SegMem.read_core s c)
  put s c v m' h e := by cases e; exact h.core (SegMem.put_core s c v)
  bump s c h := h.core (SegMem.bump_core s c)
  derefCell s a b m' h e := by cases e; exact h.core (SegMem.derefCell_core s a b)
  row s t h := h.core (SegMem.row_core s t)
  gNote s k h := ⟨h.1.trans (SegMem.gNote_ranges s k), (gNote_g s k).trans h.2.1, h.2.2.gNote (h.2.1 ▸ hg) k⟩
  gGrow s k h := h.core (by
    show SegMem.SameCore s (s.gGrow k)
    unfold SegMem.gGrow; split
    · exact .refl s
    · exact SegMem.abandon_core s)
  gPow s k h := h.core (SegMem.gPow_core s k)
  gLogBelow s x b h := ⟨h.1.trans (SegMem.gLogBelow_ranges s x b), (gLogBelow_g s x b).trans h.2.1, gLogBelow_sound h.2.2 (h.2.1 ▸ hg) x b⟩

end

end ProverX64V3Clmul.Execute.SegWalk
