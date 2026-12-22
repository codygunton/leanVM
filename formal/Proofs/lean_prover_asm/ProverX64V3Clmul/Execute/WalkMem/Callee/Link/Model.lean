module

public import ProverAsm.Runtime.HashTableInsert

/-!
# `Mem::link`: a found entry's value replaced

`Mem::link` pushes onto the `Vec<u32>` of an entry it finds (`entry(x).or_default().push(y)`); the
push rewrites the entry's value (the `Vec`'s header) in place.

- `RawTable.setVal t i v`: bucket `i`'s value replaced by `v`.
- `Rep.setVal`: on a table holding `m`, a full bucket's value replaced gives a table holding `m`
  with its key's value replaced.
-/

namespace ProverAsm.Runtime.HashTable

@[expose] public section

namespace RawTable

variable {K V : Type}

/-- Bucket `i`'s value replaced by `v`. -/
def setVal (t : RawTable K V) (i : Nat) (v : V) : RawTable K V :=
  { t with val := fun j ↦ if j = i then v else t.val j }

@[simp] theorem setVal_mask (t : RawTable K V) (i : Nat) (v : V) : (t.setVal i v).mask = t.mask :=
  rfl
@[simp] theorem setVal_items (t : RawTable K V) (i : Nat) (v : V) :
    (t.setVal i v).items = t.items := rfl
@[simp] theorem setVal_growth (t : RawTable K V) (i : Nat) (v : V) :
    (t.setVal i v).growth = t.growth := rfl
@[simp] theorem setVal_ctrl (t : RawTable K V) (i : Nat) (v : V) : (t.setVal i v).ctrl = t.ctrl :=
  rfl
@[simp] theorem setVal_key (t : RawTable K V) (i : Nat) (v : V) : (t.setVal i v).key = t.key := rfl

theorem probeAt_setVal (t : RawTable K V) (i : Nat) (v : V) (h : Nat) :
    ∀ n, (t.setVal i v).probeAt h n = t.probeAt h n
  | 0 => rfl
  | n + 1 => by
    show ((t.setVal i v).probeAt h n + 16 * n + 16) &&& t.mask = _
    rw [probeAt_setVal t i v h n]; rfl

theorem count_setVal (t : RawTable K V) (i : Nat) (v : V) (c : Option UInt8) :
    (t.setVal i v).count c = t.count c := rfl

variable [DecidableEq K] {hash : K → Nat} {t : RawTable K V} {m : K → Option V}

/-- **A full bucket's value replaced**: the table holds the map with its key's value replaced. -/
theorem Rep.setVal (hr : t.Rep hash m) {i : Nat} (hi : i ≤ t.mask) (hf : t.Full i) (v : V) :
    (t.setVal i v).Rep hash (fun k ↦ if k = t.key i then some v else m k) := by
  refine ⟨hr.pow2, hr.small, hr.empty, hr.ctrlOk, fun j hj ↦ ?_, fun j hj hfj ↦ ?_, hr.h2Ok,
    hr.uniq, fun k v' hk ↦ ?_, hr.items, hr.growth⟩
  · -- The trailing group depends on the control bytes only.
    exact hr.mirror j hj
  · -- A full bucket: bucket `i` holds `v`; another holds a different key, with its value.
    show (if t.key j = t.key i then some v else m (t.key j)) =
      some (if j = i then v else t.val j)
    by_cases hji : j = i
    · subst hji; simp
    · have hne : t.key j ≠ t.key i := fun he ↦ hji (hr.uniq j hj i hi hfj hf he)
      simp only [hne, hji, ↓reduceIte]
      exact hr.full j hj hfj
  · -- The keys' places are unchanged.
    have hk' : ∃ v'', m k = some v'' := by
      by_cases hki : k = t.key i
      · subst hki; exact ⟨t.val i, hr.full i hi hf⟩
      · simp only [hki, ↓reduceIte] at hk; exact ⟨v', hk⟩
    obtain ⟨v'', hv''⟩ := hk'
    obtain ⟨n, hn, j, hj, hfj, hkey, hne⟩ := hr.reach k v'' hv''
    refine ⟨n, hn, j, hj, ?_, ?_, ?_⟩ <;> simp only [probeAt_setVal, setVal_mask, setVal_ctrl,
      setVal_key, Full] at * <;> assumption

end RawTable

end

end ProverAsm.Runtime.HashTable
