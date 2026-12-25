module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.Leaf

/-!
# `next` (x86-64): the entry

- `entry_at`: at the call, the machine is at the entry's cut (`At2.entry2b`): the frame, the
  iterator, `.LCPI557_0` and `bcmp`'s GOT slot clean and apart, their words in memory;
- `iterAt_words`: the iterator's words at the entry, as the entry's walk reads them.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Kit (RtNow Heapish Clean Within)

@[expose] public section

/-- The entry's ghosts. -/
abbrev gE [Kraken.Labels] (c : NC) : Nat → BitVec 64 := entryG c.m0 frameSize labs

end

public section

section
variable [Kraken.Labels] {c : NC}

theorem entry_regions (c : NC) :
    entry.regions (gE c) =
      [(c.base, frameSize + 8), (c.it, 72), (poolAddr, 16), (gotAddr "bcmp", 8)] := rfl

omit [Kraken.Labels] in
theorem mem_objs_it : (c.it, 72) ∈ c.objs := by simp [NC.objs, nextObjs]

theorem mem_pool : (poolAddr, 16) ∈ poolsR := by
  simp [poolsR, HashTable.poolRegions, nextPools]

/-- **The entry's regions apart**: the frame and the iterator from each other and from the label
regions. -/
theorem entry_apart (he : c.Entry) :
    Apart c.base (frameSize + 8) c.it 72 ∧ Apart c.base (frameSize + 8) poolAddr 16 ∧
      Apart c.base (frameSize + 8) (gotAddr "bcmp") 8 ∧ Apart c.it 72 poolAddr 16 ∧
      Apart c.it 72 (gotAddr "bcmp") 8 := by
  have ha := NC.aparts he
  have hk := NC.kit he
  have hb : "bcmp" ∈ runtimeSyms := by decide
  refine ⟨hk.clean_frame (n := 72) (by decide) fun i hi =>
      not_stack_of_ap ha (ha.nw_obj _ mem_objs_it) (ha.stk_obj _ mem_objs_it) hi,
    hk.clean_frame (n := 16) (by decide) fun i hi =>
      not_stack_of_ap ha (ha.nw_pool _ mem_pool) (ha.stk_pool _ mem_pool) hi,
    hk.clean_frame (n := 8) (by decide) fun i hi => he.rt.2.2.2.2.2 "bcmp" hb i hi,
    ha.obj_pool _ mem_objs_it _ mem_pool,
    apart_of_bytes (by decide) (by decide) fun i hi h => he.got _ mem_objs_it "bcmp" hb i hi h⟩

/-- The entry's regions are clean, none empty. -/
theorem entry_clean (he : c.Entry) {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : (entry.regions (gE c))[r]? = some (b, n)) : Clean c.call b n ∧ 0 < n := by
  rw [entry_regions] at hr
  have h : (baseList c)[r]? = some (b, n) := by
    match r, hr with
    | 0, hr => exact hr
    | 1, hr => exact hr
    | 2, hr => exact hr
    | 3, hr => exact hr
  have hr7 : r < 7 := by
    rcases Nat.lt_or_ge r 4 with h4 | h4
    · omega
    · rw [List.getElem?_eq_none (by simp; omega)] at hr; cases hr
  exact base_clean he r hr7 b n h

end

section
variable [Host] {k : Nat} {c : NC}

/-- The pool's bytes: eight `0`, eight `0xff`. -/
theorem pool_bytes (he : c.Entry) :
    ∀ i < 16, c.m0.dmem.get? (poolAddr + BitVec.ofNat 64 i) =
      some (if i < 8 then 0 else 0xff) := fun i hi => by
  have hp := (he.pools _ (List.mem_cons_self ..)).1 i (by simpa using hi)
  rw [hp]
  congr 1
  interval_cases i <;> rfl

omit [Host] in
theorem byteOf_zero (i : Nat) : Sym.byteOf (BitVec.ofNat 64 0) i = 0 := by
  simp [Sym.byteOf]

omit [Host] in
theorem byteOf_ones {i : Nat} (hi : i < 8) : Sym.byteOf (BitVec.ofNat 64 18446744073709551615) i = 0xff := by
  interval_cases i <;> rfl

/-- **The entry's cut holds at the entry.** -/
theorem entry_at (he : c.Entry) :
    At2 k c.m0 frameSize (Kit.Out c.call) (heap c 0) entry (fact c 0) (gE c) ⟨c.m0, Host.addrOf k⟩ := by
  obtain ⟨fi, fp, fg, ip, ig⟩ := entry_apart he
  have hit := he.it
  have hb : "bcmp" ∈ runtimeSyms := by decide
  let E := entry.envAt k (gE c) c.m0
  have hreg : E.regions = [(c.base, frameSize + 8), (c.it, 72), (poolAddr, 16),
      (gotAddr "bcmp", 8)] := entry_regions c
  have b1 : E.base 1 = c.it := by rw [Env.base, hreg]; rfl
  have b2 : E.base 2 = poolAddr := by rw [Env.base, hreg]; rfl
  have b3 : E.base 3 = gotAddr "bcmp" := by rw [Env.base, hreg]; rfl
  refine At2.entry2b (bd := baseBounds) ⟨fun r b n hr => (entry_clean he hr).1.1,
      fun r b n hr => (entry_clean he hr).1.2.1, fun r r' b b' n n' hro hne hr hr' => ?_⟩
    (fun w hw i hi => ?_) (fun r b n hr i hi => (entry_clean he hr).1.2.2 i hi)
    (align_ok he (by show (entry.regions (gE c))[0]? = _; rw [entry_regions]; rfl)
      (by show (entry.regions (gE c))[2]? = _; rw [entry_regions]; rfl)) rfl
  · change E.regions[r]? = _ at hr
    change E.regions[r']? = _ at hr'
    have hro' : r ∉ ([2, 3] : List Nat) := hro
    rw [hreg] at hr hr'
    unfold Apart at fi fp fg ip ig
    match r, r', hr, hr' with
    | 0, 0, _, _ => exact absurd rfl hne
    | 0, 1, hr, hr' => cases hr; cases hr'; exact fi
    | 0, 2, hr, hr' => cases hr; cases hr'; exact fp
    | 0, 3, hr, hr' => cases hr; cases hr'; exact fg
    | 1, 0, hr, hr' => cases hr; cases hr'; exact fi.symm
    | 1, 1, _, _ => exact absurd rfl hne
    | 1, 2, hr, hr' => cases hr; cases hr'; exact ip
    | 1, 3, hr, hr' => cases hr; cases hr'; exact ig
    | 2, _, _, _ => exact absurd (by simp) hro'
    | 3, _, _, _ => exact absurd (by simp) hro'
    | 0, _ + 4, _, hr' => simp at hr'
    | 1, _ + 4, _, hr' => simp at hr'
    | _ + 4, _, hr, _ => simp at hr
  · change c.m0.dmem.get? (E.base w.r + BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (w.v.eval E) i)
    simp only [labWords, iterWords, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    have hmapIt : ∀ j < 72, (c.m0.dmem.get? (c.it + BitVec.ofNat 64 j)).isSome := hit.1
    have ld : ∀ off, off + i < 72 → i < 8 →
        c.m0.dmem.get? (E.base 1 + BitVec.ofNat 64 (off + i)) =
          some (Sym.byteOf (E.load 1 off 8) i) := fun off ho hi8 => by
      rw [Sym.byteOf_load hi8 (le_refl 8), b1]
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hmapIt (off + i) ho)
      show c.m0.dmem.get? _ = some ((c.m0.dmem.get? _).getD 0)
      rw [hx]; rfl
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only at hi ⊢
      rw [b2, pool_bytes he (0 + i) (by omega)]
      simp only [show 0 + i < 8 from by omega, ↓reduceIte]
      exact congrArg some (byteOf_zero i).symm
    · simp only at hi ⊢
      rw [b2, pool_bytes he (8 + i) (by omega)]
      simp only [show ¬ (8 + i < 8) from by omega, ↓reduceIte]
      exact congrArg some (byteOf_ones hi).symm
    · simp only at hi ⊢
      rw [b3, Nat.zero_add]
      exact bytes_of_wordAt (he.rt.2.2.2.2.1.1 "bcmp" hb).1 i hi
    · simp only at hi ⊢
      rw [b1]
      have := bytes_of_wordAt (x := 0#64) (by simpa using hit.2.2.2.2.2.2.2.2.2) i hi
      rw [addr_add] at this
      exact this
    all_goals
      simp only at hi ⊢
      exact ld _ (by omega) hi

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next
