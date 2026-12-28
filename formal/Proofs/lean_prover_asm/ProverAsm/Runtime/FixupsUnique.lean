module

public import ProverAsm.Runtime.FixupsTable
import ProverAsm.Heavy

/-!
# An output's fixups are fixed by its memory

`SegFixupsAt.list_unique`: `finish`'s fixups list (each count's address and its delta) is the same for each segment that one output's memory holds: the
fixups' words give the fixups, the rows' headers the addresses, and the overlay's table the deltas (`RawTableAt.delta_eq`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64
open ProverAsm.Model.Segments (RawTable Fixup Over Segment foldHash h2)

public section

variable {d : DataMem}

/-- **A delta is fixed by the table's memory.** -/
theorem RawTableAt.delta_eq {a ctrl : BitVec 64} {t t' : RawTable Over} {m m' : Nat → Option Over} (h : RawTableAt d a ctrl t)
    (h' : RawTableAt d a ctrl t') (r : t.Rep m) (r' : t'.Rep m') {k : Nat} {v : Over} (hk : m k = some v) :
    ∃ v', m' k = some v' ∧ v'.delta % 2 ^ 32 = v.delta % 2 ^ 32 := by
  obtain ⟨n, -, j, hj, hc, hkey, -⟩ := r.reach k v hk
  have hp : t.probeAt (foldHash k) n + j < t.mask + 16 := by
    have := t.probeAt_le (foldHash k) n
    omega
  generalize t.probeAt (foldHash k) n + j = p at hc hkey hp
  have hf : (t.ctrl p).toNat < 0x80 := by rw [hc]; exact RawTable.h2_lt k
  have em : t'.mask = t.mask := h'.mask.2.symm.trans h.mask.2
  have hp' : p < t'.mask + 16 := by rw [em]; exact hp
  have hm := h.mask_pos hp hf
  have ec : t'.ctrl p = t.ctrl p :=
    Option.some.inj ((h'.ctrlBytes (by rw [em]; exact hm) p hp').symm.trans (h.ctrlBytes hm p hp))
  have hf' : (t'.ctrl p).toNat < 0x80 := by rw [ec]; exact hf
  have k2 := h'.key p hp' hf'
  have d1 := h.delta p hp hf
  have d2 := h'.delta p hp' hf'
  have f := r.full p hp hf
  have f' := r'.full p hp' hf'
  rw [em] at k2 d2 f'
  rw [k2.2.symm.trans (h.key p hp hf).2, hkey] at f'
  rw [hkey, hk] at f
  rw [Option.some.inj f]
  exact ⟨_, f', d2.2.symm.trans d1.2⟩

/-- **The fixups' list is fixed by the output's memory.** -/
theorem SegFixupsAt.list_unique {o : BitVec 64} {s s' : Segment} {fp fp' ctrl ctrl' : BitVec 64} {t t' : RawTable Over} {cp cp' : Nat → BitVec 64}
    {nch nch' : Nat → Nat} {addr addr' : Nat → BitVec 64} {l l' : List (BitVec 64 × Nat)} (h : SegFixupsAt d o s fp ctrl t cp nch addr l)
    (h' : SegFixupsAt d o s' fp' ctrl' t' cp' nch' addr' l') : l = l' := by
  obtain rfl : fp = fp' := BitVec.eq_of_toNat_eq (h.vecPtr.2.symm.trans h'.vecPtr.2)
  obtain rfl : ctrl = ctrl' := BitVec.eq_of_toNat_eq (h.table.ptr.2.symm.trans h'.table.ptr.2)
  have hn : s.fixups.size = s'.fixups.size := h.vecLen.2.symm.trans h'.vecLen.2
  have hf : s.fixups = s'.fixups := Array.ext hn fun i hi hi' ↦ by
    have a := h.fixup i hi
    have b := h'.fixup i hi'
    generalize s.fixups[i] = f at a ⊢
    generalize s'.fixups[i] = f' at b ⊢
    have e1 : f.row = f'.row := a.row.2.symm.trans b.row.2
    have e2 : f.cell = f'.cell := a.cell.2.symm.trans b.cell.2
    have e3 : f.field = f'.field := a.field.2.symm.trans b.field.2
    have e4 : f.table = f'.table := a.table.2.symm.trans b.table.2
    cases f
    cases f'
    dsimp only at e1 e2 e3 e4
    subst e1 e2 e3 e4
    rfl
  rw [h.list, h'.list]
  refine List.ext_getElem (by simp [hn]) fun i h1 h2 ↦ ?_
  have hi : i < s.fixups.size := by simpa using h1
  have hi' : i < s'.fixups.size := hn ▸ hi
  simp only [List.getElem_ofFn, Fin.getElem_fin]
  have e : s'.fixups[i] = s.fixups[i] := by simp only [hf]
  have c := h.count i hi
  have c' := h'.count i hi'
  have ht := (h.fixup i hi).tableLt
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h.cell i hi)
  rw [e] at c' ⊢
  generalize s.fixups[i] = f at c c' ht hv ⊢
  obtain ⟨w1, w2⟩ := h.chunks _ ht
  obtain ⟨w1', w2'⟩ := h'.chunks _ ht
  have ecp : cp' f.table = cp f.table := BitVec.eq_of_toNat_eq (w1'.2.symm.trans w1.2)
  rw [ecp, w2'.2.symm.trans w2.2] at c'
  obtain ⟨-, -, dp, len, g1, -, -, ha⟩ := c
  obtain ⟨-, -, dp', len', g1', -, -, ha'⟩ := c'
  obtain ⟨v', hv', ed⟩ := h.table.delta_eq h'.table h.rep h'.rep hv
  rw [ha, ha', g1'.2.symm.trans g1.2, hv, hv']
  exact congrArg _ ed.symm

end

end ProverAsm.Runtime

#guard_axioms ProverAsm.Runtime.SegFixupsAt.list_unique
