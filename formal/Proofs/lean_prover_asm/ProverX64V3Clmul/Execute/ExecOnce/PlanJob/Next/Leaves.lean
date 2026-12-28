module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.IterStep

/-!
# `next` (x86-64): the memory after a leaf

- `word_write`: a word that a leaf wrote. `leafX`: the bytes that a leaf did not write.
- `iter_next`: the iterator at a return, past the hint.
- `NextPost` of a hint (`ret_some`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint)
open ProverAsm.Model.End (StrRefAt ReadsIn)
open ProverAsm.Runtime.HashTable (RawTable)
open ProverX64V3Clmul.Execute.ExecutePlanNext (code)

public section

section
variable [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}

/-- **A word written** by a leaf: its value `v`'s low `n` bytes. -/
theorem word_write (hm : Match env S m) {r o n : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) (hle : o + n ≤ sz)
    {v : Sym} (hw : ∀ i < n, findWrite r (o + i) S.mem = some (v, i)) {x : Nat} (hx : (v.eval env).toNat = x) (hlt : x < 256 ^ n) :
    WordAt m.dmem (b + BitVec.ofNat 64 o) n x :=
  wordAt_of_digits hlt fun i hi ↦ by
    have := hm.bytesAt_write hb hle hw i (by simpa using hi)
    simp only [List.getElem_map, List.getElem_range] at this
    rw [this, Sym.byteOf, hx, Nat.pow_mul]

end

section
variable [Host] {c : NC} {k : Nat} {cur : List Region} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **What a leaf leaves**: every byte off the frame, the iterator and the ranges `ex` that it writes besides. -/
theorem leafX (hA : c.x.At k cur A P g st) {mA : List (Nat × Nat)} (hrs : A.rs = baseRs ++ mA) (hb : BaseG c g) {S : SState}
    {d' : MachineData} (hm : Match (A.envAt k g st.data) S d') {ex : List (Nat × Nat × Nat)} (hw : writesWithin S (lim0 ++ ex) = true)
    {q : BitVec 64} (h1 : ¬ InRange c.base (frameSize + 8) q) (h2 : ¬ InRange c.it 72 q) (h3 : ¬ InLim (A.envAt k g st.data) ex q) :
    d'.dmem.get? q = st.data.dmem.get? q := by
  refine hm.sameOutside_within hA.at2.wf hw q ?_
  rintro ⟨r, hr, b, sz, hb', h4, h5⟩
  rcases List.mem_append.mp hr with hr | hr
  · simp only [lim0, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [base_at hrs hb k st.data (r := 0) (by decide) rfl] at hb'
      cases hb'
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := c.base) (n := frameSize) h4 h5
      exact h1 (inRange_base_add (Nat.lt_of_lt_of_le hi (by decide)))
    · rw [base_at hrs hb k st.data (r := 1) (by decide) rfl] at hb'
      cases hb'
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := c.it) (n := 72) h4 h5
      exact h2 (inRange_base_add hi)
  · exact h3 ⟨r, hr, b, sz, hb', h4, h5⟩

omit [Host] in
/-- A byte in the range `ex` of a region `(b, sz)`. -/
theorem inLim_one [Kraken.Labels] {env : Env} {r lo hi : Nat} {b : BitVec 64} {sz : Nat} {q : BitVec 64}
    (hb : env.regions[r]? = some (b, sz)) (hle : hi ≤ sz) (h : InLim env [(r, lo, hi)] q) : InRange b sz q := by
  obtain ⟨e, he, b', sz', hb', h1, h2⟩ := h
  rw [List.mem_singleton] at he
  subst he
  cases hb.symm.trans hb'
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (n := sz) (Nat.le_trans (Nat.le_add_right _ _) h1)
    (Nat.lt_of_lt_of_le h2 (Nat.add_le_add_left hle _))
  exact inRange_base_add hi

omit [Host] in
/-- Two of the objects have no common byte, nor has an object one of what is read, of the frame or of a block. -/
theorem obj_off [Kraken.Labels] (he : c.Entry) {j j' : Nat} {b b' : BitVec 64} {n n' : Nat} (hb : (baseList c)[j]? = some (b, n))
    (hb' : (baseList c)[j']? = some (b', n')) (hne : j ≠ j') (hro : j ∉ baseRo ∨ j' ∉ baseRo) {q : BitVec 64} (h : InRange b n q) :
    ¬ InRange b' n' q := fun h' ↦ by
  have hap := base_apart he hb hb' hne hro
  have n1 := (base_clean he j b n hb).1.1
  have n2 := (base_clean he j' b' n' hb').1.1
  unfold NoWrap at n1 n2
  unfold Apart at hap
  rw [inRange_iff n1] at h
  rw [inRange_iff n2] at h'
  omega

/-- **The iterator past the hint**, at a return. -/
theorem iter_next (hA : c.x.At k cur A P g st) {mA : List (Nat × Nat)} (hrs : A.rs = baseRs ++ mA)
    (hwd : ∀ w ∈ labWords ++ capWords ++ hintWords, w ∈ A.words) (hb : BaseG c g) {i j : Nat} {x : RHint} (hh : HintP c g i j x)
    {d' : DataMem} (hit : ∀ q, InRange c.it 72 q → d'.get? q = st.data.dmem.get? q) :
    IterAt d' c.it c.a c.e c.ls c.hp ⟨i, c.p.hi, some (j + 1)⟩ := by
  have hw : ∀ {w : Write}, w ∈ labWords ++ capWords ++ hintWords → w.r = 1 → w.n = 8 → w.off + 8 ≤ 72 →
      WordAt d' (c.it + BitVec.ofNat 64 w.off) 8 (w.v.eval (A.envAt k g st.data)).toNat := fun {w} hw hr h8 ho ↦ by
    have := word_of hA (hwd w hw) h8
    rw [hr, Env.base_eq (base_at hrs hb k st.data (r := 1) (by decide) rfl)] at this
    exact word_agree this fun q hq ↦ hit q (inRange_sub hq ho (by decide))
  have h0 := hw (w := ⟨1, 0, 8, .var 22⟩) (by decide) rfl rfl (by decide)
  rw [BitVec.add_zero] at h0
  refine ⟨fun o ho ↦ ?_, hb.g22 ▸ h0, hb.g23 ▸ hw (w := ⟨1, 8, 8, .var 23⟩) (by decide) rfl rfl (by decide),
    hb.g24 ▸ hw (w := ⟨1, 16, 8, .var 24⟩) (by decide) rfl rfl (by decide),
    hh.g27 ▸ hw (w := ⟨1, 24, 8, .var 27⟩) (by decide) rfl rfl (by decide),
    hh.g28 ▸ hw (w := ⟨1, 32, 8, .var 28⟩) (by decide) rfl rfl (by decide), hh.ihi, hh.hi, ⟨hh.i1, hh.jlt, ?_, ?_⟩,
    hw (w := ⟨1, 56, 8, .lit 0⟩) (by decide) rfl rfl (by decide)⟩
  · rw [hit _ (inRange_base_add ho)]
    exact hA.at2.wf.mapped 1 c.it 72 (base_at hrs hb k st.data (r := 1) (by decide) rfl) o ho
  · have := hw (w := ⟨1, 40, 8, .var 30⟩) (by decide) rfl rfl (by decide)
    rwa [show (Sym.var 30).eval (A.envAt k g st.data) = _ from hh.g30] at this
  · have := hw (w := ⟨1, 48, 8, .var 26⟩) (by decide) rfl rfl (by decide)
    rwa [show (Sym.var 26).eval (A.envAt k g st.data) = _ from hh.g26] at this

omit [Host] in
/-- **`NextPost` of a hint.** -/
theorem ret_some [Kraken.Labels] {i j : Nat} {x : RHint} (hh : HintP c g i j x) {m' : MachineData} {h' : NumHeap} {names' : List (String × Nat)}
    {pr' : Bool} {id : Nat} (hdf : m'.df = false) (heq : cur.Perm h'.blocks) (hheld : Held c cur m'.dmem)
    (hemp : h'.t.mask = 0 → h'.ctrl = c.h.ctrl ∧ c.h.t.mask = 0)
    (hit : IterAt m'.dmem c.it c.a c.e c.ls c.hp ⟨i, c.p.hi, some (j + 1)⟩)
    (hone : numberOne c.names c.printing x = ((names', pr'), id)) (hax : reg m' .rax = 1#64)
    (hdx : (reg m' .rdx).setWidth 32 = BitVec.ofNat 32 id) (hnum : NumAt c.N m'.dmem c.a h' names' pr') :
    NextPost c.toNextArgs c.m0 cur m' := by
  have e : c.toNextArgs.rem = x :: (IterPos.mk i c.p.hi (some (j + 1))).rem c.ls := hh.rem
  refine ⟨hdf, ⟨i, c.p.hi, some (j + 1)⟩, h', heq, hheld.blocksIn, hheld.apart, hemp, hit, ?_, ?_⟩
  · rw [e]; rfl
  · rw [e]
    exact ⟨by rw [hax]; rfl, by rw [hone]; exact hdx, by rw [hone]; exact hnum⟩

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next
