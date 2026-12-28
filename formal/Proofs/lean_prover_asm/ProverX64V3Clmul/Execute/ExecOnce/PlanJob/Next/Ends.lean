module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.StoreStep
public import ProverAsm.Runtime.AllocWalk

/-!
# `next` (x86-64): the walk of the claim, at its ends

- `Ret.agree`, `Ret.perm`: the return in a memory that agrees on the claim's bytes, and with the blocks in another order.
- `GO`: `next`'s walk with `k` segment ends left. `go_ret`: from its return. `go_perm`: the order of the blocks. `go_goal`: from a step.
- `items_le`: a table of names has no more entries than there are names.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint)
open ProverAsm.Model.End (StrRefAt ReadsIn)
open ProverAsm.Runtime.HashTable (RawTable RawTableAtBy bucketAt)
open ProverX64V3Clmul.Execute.ExecutePlanNext (code)

@[expose] public section

/-- **`next`'s walk** from `st`, which holds the blocks `cur`, with `k` segment ends left. -/
abbrev GO [Host] (rt : Runtime) (tb : BitVec 64) (stop : MachineState → Prop) (c : NC) (k : Nat) (cur : List Region) (st : MachineState) :
    Prop :=
  AllocGo rt (c.S + frameSize) tb c.R c.W c.m0 (fun _ _ ↦ True) stop (fun cs st ↦ Ret c cs st) k cur st

end

public section

/-! ## The return -/

theorem iterAt_agree {d d' : DataMem} {it : BitVec 64} {a : NumHdr} {e : PlanEnv} {ls : List (List RHint × Nat)} {hp : Nat → BitVec 64}
    {p : IterPos} (h : IterAt d it a e ls hp p) (hd : ∀ q, InRange it 72 q → d'.get? q = d.get? q) : IterAt d' it a e ls hp p := by
  obtain ⟨i, hi, front⟩ := p
  obtain ⟨m, w0, w8, w16, w24, w32, h1, h2, hf, w56⟩ := h
  have w : ∀ {o v : Nat}, o + 8 ≤ 72 → WordAt d (it + BitVec.ofNat 64 o) 8 v → WordAt d' (it + BitVec.ofNat 64 o) 8 v :=
    fun ho hw ↦ word_agree hw fun q hq ↦ hd q (inRange_sub hq ho (by decide))
  refine ⟨fun o ho ↦ by rw [hd _ (inRange_base_add ho)]; exact m o ho, ?_, w (o := 8) (by decide) w8, w (o := 16) (by decide) w16,
    w (o := 24) (by decide) w24, w (o := 32) (by decide) w32, h1, h2, ?_, w (o := 56) (by decide) w56⟩
  · have := w (o := 0) (by decide) (by rw [BitVec.add_zero]; exact w0)
    rwa [BitVec.add_zero] at this
  · cases front with
    | none => exact w (o := 40) (by decide) hf
    | some j => exact ⟨hf.1, hf.2.1, w (o := 40) (by decide) hf.2.2.1, w (o := 48) (by decide) hf.2.2.2⟩

section
variable [Kraken.Labels] {c : NC} {cur cur' : List Region} {st : MachineState}

/-- **The return in a memory that agrees** on the claim's own bytes and its blocks. -/
theorem Ret.agree (he : c.Entry) (h : Ret c cur st) {d' : DataMem} (hd : ∀ q, c.x.Own q ∨ InWords cur q → d'.get? q = st.data.dmem.get? q) :
    Ret c cur ⟨{ st.data with dmem := d' }, st.pc⟩ := by
  obtain ⟨h1, h2, h3, hdf, p', h', hp, hb, hap, h0, hit, hrem, hn⟩ := h
  have hR : ∀ q, c.R q → d'.get? q = st.data.dmem.get? q := fun q hq ↦ hd q (.inl (.inl hq))
  have ho : ∀ b ∈ nextObjs c.it c.a, ∀ q, InRange b.1 b.2 q → d'.get? q = st.data.dmem.get? q := fun b hb q hq ↦
    hd q (.inl (.inr (.inl (he.wr b hb q hq))))
  have hbl : ∀ q, InWords h'.blocks q → d'.get? q = st.data.dmem.get? q := fun q hq ↦ hd q (.inr (hq.perm hp.symm))
  have hnw : ∀ b ∈ h'.blocks, NoWrap b.1 b.2 := fun b hb' ↦ (hb b (hp.mem_iff.mpr hb')).2.2.2.1
  have hN : ∀ {names pr}, NumAt c.N st.data.dmem c.a h' names pr → NumAt c.N d' c.a h' names pr := fun {names pr} ⟨n1, n2, n3, n4, n5, n6, n7⟩ ↦ by
    obtain ⟨v1, v2, v3⟩ := VecP.agree (c := c) (vn := names) ⟨n1, n2, n3⟩ (fun b hb ↦ hnw b (List.mem_append_left _ hb))
      (ho (c.a.names, 24) (by simp [nextObjs])) (fun q hq ↦ hR q (he.names q hq)) fun q hq ↦ hbl q hq.left
    refine ⟨v1, v2, v3, tbl_agree n4 n5 (fun b hb ↦ hnw b (List.mem_append_right _ hb)) (ho (c.a.map, 32) (by simp [nextObjs]))
      (fun q hq ↦ hR q (he.names q hq)) (fun q hq ↦ hbl q hq.right) (fun hm q hq ↦ ?_), n5,
      word_agree n6 (ho (c.a.pr, 1) (by simp [nextObjs])), n7⟩
    obtain ⟨e1, e2⟩ := h0 hm
    exact hR q ((he.empty e2).2 q (e1 ▸ hq))
  refine ⟨h1, h2, h3, hdf, p', h', hp, fun b hb' ↦ ?_, hap, h0, iterAt_agree hit (ho (c.it, 72) (by simp [nextObjs])), hrem, ?_⟩
  · obtain ⟨b1, b2, b3, b4⟩ := hb b hb'
    exact ⟨b1, b2, fun i hi ↦ by rw [hd _ (.inr ⟨b, hb', inRange_base_add hi⟩)]; exact b3 i hi, b4⟩
  · generalize c.toNextArgs.rem = r at hn ⊢
    cases r with
    | nil => exact ⟨hn.1, hN hn.2⟩
    | cons x l => exact ⟨hn.1, hn.2.1, hN hn.2.2⟩

/-- **The order of the blocks at the return does not matter.** -/
theorem Ret.perm (h : Ret c cur st) (hp : cur.Perm cur') : Ret c cur' st := by
  obtain ⟨h1, h2, h3, hdf, p', h', hp', hb, hap, h0⟩ := h
  exact ⟨h1, h2, h3, hdf, p', h', hp.symm.trans hp', fun b hb' ↦ hb b (hp.mem_iff.mpr hb'),
    (hp.pairwise_iff fun h ↦ h.symm).mp hap, h0⟩

end

section
variable [Host] {rt : Runtime} {tb : BitVec 64} {stop : MachineState → Prop} {c : NC} {cur cur' : List Region} {st : MachineState}

theorem go_ret (he : c.Entry) (h : Ret c cur st) (k : Nat) : GO rt tb stop c k cur st :=
  AllocGo.wait (fun _ _ h hd ↦ h.agree he fun q hq ↦ hd q (hq.elim AllocRd.nil fun h ↦ .inr (.inr (.inr (.inr h))))) k st h

theorem go_perm {k : Nat} (hp : cur.Perm cur') (h : GO rt tb stop c k cur st) : GO rt tb stop c k cur' st :=
  AllocGo.mono (fun _ _ h ↦ h) (fun _ _ ⟨_, hp, h⟩ ↦ h.perm hp) k _ _ (AllocGo.perm k _ _ _ hp h)

/-- **From a step** of the machine code: the rest of the walk from each cut that it can reach. -/
theorem go_goal (he : c.Entry) {K k j : Nat} {g : Nat → BitVec 64} (h : Goal rt K c cur j g st)
    (hn : ∀ j' g' st', c.x.At K cur (node j') (fact c cur j') g' st' → μ j' g' st'.data < μ j g st.data → GO rt tb stop c k cur st') :
    GO rt tb stop c k cur st :=
  .runs (h.monoR fun st' h ↦ .inr (h.elim (go_ret he · k) fun ⟨j', g', h1, h2⟩ ↦ hn j' g' st' h1 h2))

end

/-! ## The names' table's size -/

theorem length_le_of_lt : ∀ (n : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, x < n) → l.length ≤ n
  | 0, l, _, h => by
    cases l with
    | nil => exact Nat.le_refl 0
    | cons a l => exact absurd (h a List.mem_cons_self) (Nat.not_lt_zero _)
  | n + 1, l, hl, h => by
    by_cases hn : n ∈ l
    · have := length_le_of_lt n (l.erase n) (hl.erase n) fun x hx ↦ by
        have h1 := h x (List.mem_of_mem_erase hx)
        have h2 := (hl.mem_erase_iff.mp hx).1
        omega
      rw [List.length_erase_of_mem hn] at this
      omega
    · have := length_le_of_lt n l hl fun x hx ↦ by
        have h1 := h x hx
        have h2 : x ≠ n := fun h ↦ hn (h ▸ hx)
        omega
      omega

/-- **The names' table has at most one entry for each name.** -/
theorem items_le {t : RawTable String Nat} {names : List (String × Nat)} (hr : t.Rep strFoldHash (nameMap names)) :
    t.items ≤ names.length := by
  rw [hr.items]
  unfold RawTable.count
  rw [← List.length_map (f := t.val)]
  have hmem : ∀ i, i ∈ (List.range (t.mask + 1)).filter (fun i ↦ decide (t.Full i)) → i ≤ t.mask ∧ t.Full i := fun i hi ↦ by
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hi
    exact ⟨by omega, hi.2⟩
  refine length_le_of_lt _ _ ?_ fun x hx ↦ ?_
  · refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem (R := (· ≠ ·)) (fun {i j} hi hj hne hv ↦ hne ?_) (List.nodup_range.filter _))
    obtain ⟨i1, i2⟩ := hmem i hi
    obtain ⟨j1, j2⟩ := hmem j hj
    obtain ⟨u1, u2⟩ := nameMap_some (hr.full i i1 i2)
    obtain ⟨v1, v2⟩ := nameMap_some (hr.full j j1 j2)
    refine hr.uniq i i1 j j1 i2 j2 (u2.symm.trans (Eq.trans ?_ v2))
    simp only [hv]
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i1, i2⟩ := hmem i hi
    exact (nameMap_some (hr.full i i1 i2)).1

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next
