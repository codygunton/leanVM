module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.Glue

/-!
# `next` (x86-64): the edge rule

`At2.stepN`: a leaf at a cut `B` past the entry, from a cut `A` past the entry (both with the base
regions first and the dirty ranges `dirtyRs`), under ghosts `σ` from 25 on: `At2.next` with the
base ghosts kept, the alignment facts, the windows fresh (`fresh_tail`) and the writes covered (the
frame's and the objects' by `B`'s dirty ranges, a block's window's by the heap part). The step
proofs give the windows' facts, the aliases and the cut's facts.

- `BaseG.of`: the base ghosts at a cut;
- `align_ok`: the cuts' alignment facts;
- `writes_safe`, `RtNow.leafN`: the runtime after a leaf whose writes are in the frame, the
  objects and windows of the current blocks.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Kit (RtNow Heapish Clean Within)

@[expose] public section

variable [Kraken.Labels]

/-- The base regions a leaf may write: the frame and the caller's objects. -/
def baseW (c : NC) : List Region :=
  [(c.base, frameSize + 8), (c.it, 72), (c.a.map, 32), (c.a.names, 24), (c.a.pr, 1)]

/-- **A window's kind**: clean, read-only, not born and apart from the base regions a leaf
writes; or in the heap (the allocator's or the state's old blocks') and born. -/
def WinKind (c : NC) (B : Cut2) (r : Nat) (b : BitVec 64) (n : Nat) : Prop :=
  (Clean c.call b n ∧ (∀ q ∈ baseW c, Apart b n q.1 q.2) ∧ r ∈ B.ro ∧ r ∉ B.born) ∨
    ((∀ i < n, Heapish c.call (b + BitVec.ofNat 64 i)) ∧ r ∈ B.born)

end

public section

theorem edgeOk2_within {σ : List (Nat × Sym)} {A0 B : Cut2} {p : Nat} {S : SState}
    {lim : List (Nat × Nat × Nat)} (h : edgeOk2 σ A0 B p S lim = true) :
    writesWithin S lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact h.1.1.2

section
variable [Kraken.Labels] {c : NC}

/-! ## Alignment -/

/-- **The cuts' alignment facts**: the pool 16-aligned, the frame's 16-byte spills aligned. -/
theorem align_ok (he : c.Entry) {env : Env} {n : Nat} (h0 : env.regions[0]? = some (c.base, n))
    (h2 : env.regions[2]? = some (poolAddr, 16)) :
    ∀ q ∈ baseBounds, (q.1.eval env).toNat < q.2 := by
  obtain ⟨h1, h2', -, h4⟩ := (NC.kit he).rsp_toNat
  have hr0 : c.S + 144 ≤ (rspOf c.m0).toNat := h1
  have hr1 : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 := h2'
  have h4' : c.base.toNat = (rspOf c.m0).toNat - 144 := h4
  have hal : (rspOf c.m0).toNat % 16 = 8 := he.align
  have ap : poolAddr.toNat % 16 = 0 := (he.pools _ (List.mem_cons_self ..)).2
  intro q hq
  simp only [baseBounds, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · simp only [alignFact, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
    rw [Env.base_eq h2, BitVec.ofInt_ofNat, BitVec.add_zero,
      show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [Nat.reducePow]; omega
  all_goals
  · simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
    rw [Env.base_eq h0, BitVec.ofInt_natCast, toNat_add_ofNat c.base _ (by rw [h4']; omega), h4',
      show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [Nat.reducePow]; omega

/-! ## Writes and the runtime -/

/-- The base regions a leaf writes are base regions. -/
theorem baseW_sub {q : Region} (hq : q ∈ baseW c) : q ∈ baseList c := by
  simp only [baseW, baseList, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
  rcases hq with h | h | h | h | h <;> simp [h]

/-- A base region is clean, not empty. -/
theorem baseList_clean (he : c.Entry) {q : Region} (hq : q ∈ baseList c) :
    Clean c.call q.1 q.2 ∧ 0 < q.2 := by
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hq
  exact base_clean he r (by simpa [baseList] using hr) _ _ (List.getElem?_eq_getElem hr)

/-- **The base regions a leaf writes are safe** while the runtime's memory is heapish. -/
theorem baseW_safe (he : c.Entry) {σ' : RtState} (hown : ∀ p, σ'.own p → Heapish c.call p)
    {q : Region} (hq : q ∈ baseW c) {i : Nat} (hi : i < q.2) : ByteSafe σ' (q.1 + BitVec.ofNat 64 i) := by
  simp only [baseW, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | h
  · exact (NC.kit he).safe_frame hown hi
  · have hob : q ∈ nextObjs c.it c.a := by
      simp only [nextObjs, List.mem_cons, List.not_mem_nil, or_false]; exact h
    have hcl := (baseList_clean he (baseW_sub (by simp [baseW, h]) : q ∈ baseList c)).1
    exact Kit.Entry.safe_clean_got hown hcl (he.got q hob) hi


omit [Kraken.Labels] in
/-- The base regions that are not read-only are those a leaf writes. -/
theorem base_rw {B : Cut2} (hro : ∀ r < 7, r ∈ B.ro ↔ r ∈ baseRo) {r : Nat} (hr : r < 7)
    (hn : r ∉ B.ro) : r = 0 ∨ r = 1 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by
  rw [hro r hr] at hn
  simp only [baseRo, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  omega

/-- **The windows are fresh** at an edge: each data memory, not wrapping, not empty, of its kind;
two of them apart unless both are read-only. -/
theorem fresh_tail (he : c.Entry) {B : Cut2} {more : List (Nat × Nat)}
    (hrs : B.rs = baseRs ++ more) (hro : ∀ r < 7, r ∈ B.ro ↔ r ∈ baseRo) {g' : Nat → BitVec 64}
    (hb : BaseG c g') {d : MachineData}
    (hW : ∀ r, 7 ≤ r → ∀ b n, (B.regions g')[r]? = some (b, n) →
      Mapped d.dmem b n ∧ NoWrap b n ∧ 0 < n ∧ WinKind c B r b n)
    (hpair : ∀ r r2, 7 ≤ r → 7 ≤ r2 → r ≠ r2 → ∀ b n b2 n2, (B.regions g')[r]? = some (b, n) →
      (B.regions g')[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) → Apart b n b2 n2) :
    Fresh2 c.m0 d (Kit.Out c.call) B g' 7 := by
  have hreg := cut_regions hrs hb
  intro r hr b n hbn
  obtain ⟨hmap, hnw, hpos, hk⟩ := hW r hr b n hbn
  refine ⟨hmap, hnw, fun r2 b2 n2 hne hb2 hro2 => ?_, fun hnb i hi => ?_, fun hbn' i hi => ?_⟩
  · by_cases h7 : 7 ≤ r2
    · exact hpair r r2 hr h7 (Ne.symm hne) b n b2 n2 hbn hb2 hro2
    · have hb2' : (baseList c)[r2]? = some (b2, n2) := by
        rw [hreg, List.getElem?_append_left (by rw [baseList_len]; omega)] at hb2; exact hb2
      obtain ⟨hc2, hn2⟩ := base_clean he r2 (by omega) b2 n2 hb2'
      rcases hk with ⟨hcl, hf, hrro, -⟩ | ⟨hh, -⟩
      · have hn2' : r2 ∉ B.ro := hro2.resolve_left (not_not.mpr hrro)
        have hmem : (b2, n2) ∈ baseW c := by
          rcases base_rw hro (by omega) hn2' with rfl | rfl | rfl | rfl | rfl <;>
            simp [baseList] at hb2' <;> simp [baseW, ← hb2'.1, ← hb2'.2]
        exact hf _ hmem
      · exact Kit.apart_of_heapish hpos hn2 hh hc2
  · rcases hk with ⟨hcl, -⟩ | ⟨-, hbr⟩
    · exact hcl.2.2 i hi
    · exact absurd hbr hnb
  · rcases hk with ⟨-, -, -, hnbr⟩ | ⟨hh, -⟩
    · exact absurd hbn' hnbr
    · rcases hh i hi with h | h | h
      · exact .inl (.inl h)
      · exact .inr (Option.isNone_iff_eq_none.mp h)
      · exact .inl (.inr (.inr h))

end

section
variable [Host] {k : Nat} {c : NC}

/-! ## The base ghosts -/

omit [Host] in
theorem labels_base {B : Cut2} (hlab : B.labels = baseLabels) :
    B.S.labels = baseLabels := by
  simp only [Cut2.S, init, hlab]

/-- **The base regions' ghosts** at a cut past the entry. -/
theorem BaseG.of {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    (hlab : B.labels = baseLabels) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Kit.Out c.call) H B P g st) {d : MachineData} (hb : Base c g d) :
    BaseG c g := by
  have h2 : (B.envAt k g st.data).regions[2]? = some (g 18, 16) := by
    show (B.regions g)[2]? = _
    rw [Cut.regions_get, hrs]
    rfl
  have h3 : (B.envAt k g st.data).regions[3]? = some (g 19, 8) := by
    show (B.regions g)[3]? = _
    rw [Cut.regions_get, hrs]
    rfl
  have l2 := hA.m.labels nextPoolLabel 2 (by rw [labels_base hlab]; rfl)
  have l3 := hA.m.labels (gotLabel "bcmp") 3 (by rw [labels_base hlab]; rfl)
  rw [Env.base_eq h2] at l2
  rw [Env.base_eq h3] at l3
  exact ⟨hA.fixed.base_eq, hA.fixed.regs .rdi, l2, l3, hb.g22, hb.g23, hb.g24⟩

/-! ## The edge rule -/

/-- **The runtime after a leaf** whose writes are in the frame, the objects and windows of the
current blocks. -/
theorem RtNow.leafN (he : c.Entry) {B : Cut2} {more : List (Nat × Nat)}
    (hrs : B.rs = baseRs ++ more) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Kit.Out c.call) H B P g st) (hbg : BaseG c g) {σ' : RtState}
    {bl : List Region} (hrt : RtNow c.call σ' bl st.data) {S : SState} {d' : MachineData}
    (hm : Match (B.envAt k g st.data) S d') {lim : List (Nat × Nat × Nat)}
    (hW : writesWithin S lim = true)
    (hl : ∀ q ∈ lim, q ∈ dirtyRs ∨ ∀ b n, (B.envAt k g st.data).regions[q.1]? = some (b, n) →
      q.2.2 ≤ n ∧ ∃ p ∈ bl, Within b n p) : RtNow c.call σ' bl d' := by
  refine Kit.RtNow.keepW hrt (hm.sameOutside_within hA.wf hW) (hm.kept_ro hA.wf)
    fun a ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_
  have hnw := hA.wf.noWrap q.1 b sz hb
  rcases hl q hq with hd | h
  · have hq7 : q.1 < 7 := by
      simp only [dirtyRs, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide
    have hb' : (baseList c)[q.1]? = some (b, sz) := by
      have : (B.regions g)[q.1]? = some (b, sz) := hb
      rwa [cut_regions hrs hbg, List.getElem?_append_left (by rw [baseList_len]; exact hq7)] at this
    obtain ⟨hmem, hle⟩ : (b, sz) ∈ baseW c ∧ q.2.2 ≤ sz := by
      simp only [dirtyRs, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl <;> simp [baseList] at hb' <;>
        simp [baseW, ← hb'.1, ← hb'.2]
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
    exact baseW_safe he hrt.own hmem hi
  · obtain ⟨hle, p, hp, hw⟩ := h b sz hb
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
    exact (Kit.RtNow.within hrt hp hw i hi).2.1

/-- **A leaf at a cut past the entry**: `At2.next` with the base ghosts, the alignment facts, the
windows fresh and the writes covered: `A`'s dirty ranges and the ranges `L` by `B`'s
(`covered`), the leaf's other writes in the heap. -/
theorem At2.stepN (he : c.Entry) {A B : Cut2} {mB : List (Nat × Nat)}
    (hrsB : B.rs = baseRs ++ mB)
    (hroB : ∀ r < 7, r ∈ B.ro ↔ r ∈ baseRo) {ext : List (Sym × Nat)}
    (hbdB : B.bounds = baseBounds ++ ext) {j j' : Nat} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k c.m0 frameSize (Kit.Out c.call) (heap c j) A P g st)
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B 7 S lim = true) (hbB : BaseG c (gOf σ (A.envAt k g st.data)))
    {L : List (Nat × Nat × Nat)} (hcv : (A.dirty ++ L).all (covered σ [] A B) = true)
    (hl : ∀ q ∈ lim, q ∈ L ∨ ∀ b n, (A.envAt k g st.data).regions[q.1]? = some (b, n) →
      q.2.2 ≤ n ∧ ∀ i < n, Heapish c.call (b + BitVec.ofNat 64 i))
    (hW : ∀ r, 7 ≤ r → ∀ b n, (B.regions (gOf σ (A.envAt k g st.data)))[r]? = some (b, n) →
      Mapped st'.data.dmem b n ∧ NoWrap b n ∧ 0 < n ∧ WinKind c B r b n)
    (hpair : ∀ r r2, 7 ≤ r → 7 ≤ r2 → r ≠ r2 → ∀ b n b2 n2,
      (B.regions (gOf σ (A.envAt k g st.data)))[r]? = some (b, n) →
      (B.regions (gOf σ (A.envAt k g st.data)))[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) →
      Apart b n b2 n2)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hext : ∀ q ∈ ext,
      (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k c.m0 frameSize (Kit.Out c.call) (heap c j') B P' (gOf σ (A.envAt k g st.data)) st' := by
  have hv : GOk σ [] (A.envAt k g st.data) (gOf σ (A.envAt k g st.data)) := fun _ _ => rfl
  have h0 : (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).regions[0]? =
      some (c.base, frameSize + 8) := by
    show (B.regions _)[0]? = _
    rw [cut_regions hrsB hbB]; rfl
  have h2 : (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).regions[2]? =
      some (poolAddr, 16) := by
    show (B.regions _)[2]? = _
    rw [cut_regions hrsB hbB]; rfl
  refine At2.next hA hm hpc hok (fresh_tail he hrsB hroB hbB hW hpair) hal ?_ ?_ hP
  · intro q hq
    rw [hbdB] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact align_ok he h0 h2 q hq
    · exact hext q hq
  · intro a h
    rcases h with h | h
    · obtain ⟨q, hq, hrest⟩ := h
      rcases List.mem_append.mp hq with hq | hq
      · exact .inl (covered_all hv hcv ⟨q, List.mem_append_left _ hq, hrest⟩)
      · rcases hl q hq with hd | hh
        · exact .inl (covered_all hv hcv ⟨q, List.mem_append_right _ hd, hrest⟩)
        · obtain ⟨b, sz, hb, h1, h2⟩ := hrest
          obtain ⟨hle, hh⟩ := hh b sz hb
          obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
          exact .inr (hh i hi)
    · exact .inr h

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next
