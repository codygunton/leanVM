module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.State
public import ProverX64V3Clmul.Pool.Basic
public import ProverAsm.Runtime.Bytes

/-!
# `next` (x86-64): the edge rule

- `BaseG.gOf`: an edge keeps the base regions' ghosts.
- `stepN`: a leaf at a cut past the entry (`Fun.At.next`) with the alignment facts and the captures' aliases; `step0`, `step1` for a cut
  with no window and with one.
- `leaf0`: a leaf that writes only the frame and the iterator; `PhA.leaf`, `InsS.leaf`: the facts after it.
- `Goal.to`, `Goal.walk`: a step's goal.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Runtime.HashTable (RawTable)
open ProverX64V3Clmul.Execute.ExecutePlanNext (code)

public section

section
variable [Kraken.Labels] {c : NC}

/-! ## The base ghosts -/

theorem BaseG.base {g : Nat → BitVec 64} (h : BaseG c g) : c.x.Base g := by
  show baseRs.map (fun p ↦ (g p.1, p.2)) = baseList c
  simp only [baseRs, List.map_cons, List.map_nil, baseList, h.g17, h.rdi, h.g18, h.g19, h.g22, h.g23, h.g24]

/-- An edge keeps the base ghosts it does not give. -/
theorem BaseG.keep {g g' : Nat → BitVec 64} (h : BaseG c g) (hk : ∀ j < 25, g' j = g j) :
    BaseG c g' :=
  ⟨by rw [hk 17 (by decide)]; exact h.g17, by rw [hk _ (by decide)]; exact h.rdi,
    by rw [hk 18 (by decide)]; exact h.g18, by rw [hk 19 (by decide)]; exact h.g19,
    by rw [hk 22 (by decide)]; exact h.g22, by rw [hk 23 (by decide)]; exact h.g23,
    by rw [hk 24 (by decide)]; exact h.g24⟩

omit [Kraken.Labels] in
/-- `σ` gives no ghost below all of its own. -/
theorem lookup_lt {σ : List (Nat × Sym)} {m : Nat} (h : ∀ q ∈ σ, m ≤ q.1) {j : Nat} (hj : j < m) :
    σ.lookup j = none := by
  induction σ with
  | nil => rfl
  | cons q t ih =>
    have hq := h q (List.mem_cons_self ..)
    simp only [List.lookup, show (j == q.1) = false from by simp only [beq_eq_false_iff_ne]; omega]
    exact ih fun q' hq' ↦ h q' (List.mem_cons_of_mem _ hq')

/-- A ghost below every one `σ` gives is kept. -/
theorem gOf_lt {σ : List (Nat × Sym)} {m : Nat} (h : ∀ q ∈ σ, m ≤ q.1) {j : Nat}
    (hj : j < m) (env : Env) : gOf σ env j = env.vars j := by
  simp only [gOf, sv, lookup_lt h hj, Option.getD_none]
  rfl

/-- An edge whose ghosts are all from `25` keeps the base ghosts. -/
theorem BaseG.gOf {g : Nat → BitVec 64} (hb : BaseG c g) {σ : List (Nat × Sym)}
    (hσ : ∀ q ∈ σ, 25 ≤ q.1) {env : Env} (henv : env.vars = g) : BaseG c (gOf σ env) :=
  hb.keep fun j hj ↦ by rw [gOf_lt hσ hj, henv]

omit [Kraken.Labels] in
/-- A cut's windows: its regions from 7 on. -/
theorem regions_tail {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more) (g : Nat → BitVec 64) {r : Nat}
    (hr : 7 ≤ r) : (B.regions g)[r]? = more[r - 7]?.map fun p ↦ (g p.1, p.2) := by
  rw [Cut.regions_get, hrs, List.getElem?_append_right (show baseRs.length ≤ r from hr)]
  rfl

/-- Its base regions. -/
theorem regions_base {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more) {g : Nat → BitVec 64} (hb : BaseG c g)
    {r : Nat} (hr : r < 7) : (B.regions g)[r]? = (baseList c)[r]? := by
  rw [Fun.Base.regions hb.base hrs, List.getElem?_append_left (show r < (baseList c).length from hr)]

/-- **The cuts' alignment facts**: the pool 16-aligned, the frame's 16-byte spills aligned. -/
theorem align_ok (he : c.Entry) {env : Env} {n : Nat} (h0 : env.regions[0]? = some (c.base, n))
    (h2 : env.regions[2]? = some (poolAddr, 16)) : ∀ q ∈ baseBounds, (q.1.eval env).toNat < q.2 := by
  obtain ⟨h1, h2', -, h4⟩ := (NC.ok he).rsp
  have hr0 : c.S + 144 ≤ (rspOf c.m0).toNat := h1
  have hr1 : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 := h2'
  have h4' : c.base.toNat = (rspOf c.m0).toNat - 144 := h4
  have hal : (rspOf c.m0).toNat % 16 = 8 := he.fn.align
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

/-! ## Words -/

end

/-- Eight bytes, the bytes of `x`, are the word `x`. -/
theorem wordAt_of_bytes {d : DataMem} {a x : BitVec 64}
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf x i)) : WordAt d a 8 x.toNat :=
  ProverAsm.Runtime.wordAt_of_digits x.isLt fun i hi ↦ by
    rw [h i hi]
    unfold Sym.byteOf
    rw [Nat.pow_mul]

/-- The bytes of a word. -/
theorem bytes_of_wordAt {d : DataMem} {a x : BitVec 64} (h : WordAt d a 8 x.toNat) :
    ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf x i) := fun i hi ↦ by
  rw [ProverAsm.Runtime.WordAt.byte h hi]
  unfold Sym.byteOf
  rw [Nat.pow_mul]

/-- A word of `n` bytes at `a` is a word at `a`'s offset `0`. -/
theorem wordAt_zero {d : DataMem} {a : BitVec 64} {n v : Nat} :
    WordAt d (a + BitVec.ofNat 64 0) n v ↔ WordAt d a n v := by
  rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a]

section
variable [Kraken.Labels]

/-- **A load of a word** memory holds. -/
theorem load_wordAt {env : Env} {r off v : Nat}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 off) 8 v) :
    env.load r off 8 = BitVec.ofNat 64 v := by
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, h.2]

/-- A load of a word `x`. -/
theorem load_wordAt' {env : Env} {r off : Nat} {x : BitVec 64}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 off) 8 x.toNat) : env.load r off 8 = x := by
  rw [load_wordAt h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [Kraken.Labels] in
/-- A region's base. -/
theorem base_of {env : Env} {r : Nat} {b : BitVec 64} {n : Nat} (h : env.regions[r]? = some (b, n)) :
    env.base r = b := Env.base_eq h

end

section
variable [Host] {c : NC} {k : Nat} {cur : List Region} {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState}

theorem base_at {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more) (hb : BaseG c g) (k : Nat)
    (d : MachineData) {r : Nat} (hr : r < 7) {b : BitVec 64} {n : Nat} (h : (baseList c)[r]? = some (b, n)) :
    (B.envAt k g d).regions[r]? = some (b, n) := (regions_base hrs hb hr).trans h

/-- The first window's base. -/
theorem base7 {gh n : Nat} {tl : List (Nat × Nat)} (hrs : B.rs = baseRs ++ (gh, n) :: tl) (g : Nat → BitVec 64) (k : Nat)
    (d : MachineData) : (B.envAt k g d).base 7 = g gh :=
  Env.base_eq (show (B.envAt k g d).regions[7]? = some (g gh, n) from regions_tail hrs g (Nat.le_refl 7))

/-- **The captures' aliases.** -/
theorem cap_alias {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more) (hb : BaseG c g) (k : Nat)
    (d : MachineData) : ∀ q ∈ capAliases, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [capAliases, List.mem_cons, List.not_mem_nil, or_false] at hq
  have z : ∀ x : BitVec 64, x + BitVec.ofInt 64 (0 : Int) = x := fun x ↦ BitVec.add_zero x
  rcases hq with rfl | rfl | rfl
  · show g 22 = _ + _
    rw [z, Env.base_eq (base_at hrs hb k d (r := 4) (by decide) rfl), hb.g22]
  · show g 23 = _ + _
    rw [z, Env.base_eq (base_at hrs hb k d (r := 5) (by decide) rfl), hb.g23]
  · show g 24 = _ + _
    rw [z, Env.base_eq (base_at hrs hb k d (r := 6) (by decide) rfl), hb.g24]

/-- **A known word of a cut** at its state. -/
theorem word_of (hA : c.x.At k cur A P g st) {w : Write} (hw : w ∈ A.words) (h8 : w.n = 8) :
    WordAt st.data.dmem ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) 8 (w.v.eval (A.envAt k g st.data)).toNat :=
  wordAt_of_bytes fun i hi ↦ by
    rw [addr_add]
    exact hA.at2.m.known w hw i (by rw [h8]; exact hi)

/-! ## The edge rule -/

/-- **A leaf at a cut past the entry.** -/
theorem stepN (he : c.Entry) {mB : List (Nat × Nat)} (hrs : B.rs = baseRs ++ mB) (hro : ∀ r < 7, r ∈ B.ro ↔ r ∈ baseRo)
    {ext : List (Sym × Nat)} (hbd : B.bounds = baseBounds ++ ext) {al : List (Sym × Nat × Int)} (hal : B.aliases = capAliases ++ al)
    (hA : c.x.At k cur A P g st) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B 7 S lim = true)
    (hb : BaseG c (gOf σ (A.envAt k g st.data))) (hcur : c.x.Cur cur st'.data.dmem)
    (hW : ∀ j gh n, mB[j]? = some (gh, n) → c.x.Win cur B (7 + j) (gOf σ (A.envAt k g st.data) gh) n ∧
      Mapped st'.data.dmem (gOf σ (A.envAt k g st.data) gh) n ∧ NoWrap (gOf σ (A.envAt k g st.data) gh) n ∧ 0 < n)
    (hpair : ∀ j j2 : Nat, j ≠ j2 → ∀ (gh n gh2 n2 : Nat), mB[j]? = some (gh, n) → mB[j2]? = some (gh2, n2) →
      Apart (gOf σ (A.envAt k g st.data) gh) n (gOf σ (A.envAt k g st.data) gh2) n2)
    (hal' : ∀ q ∈ al, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hext : ∀ q ∈ ext, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) : c.x.At k cur B P' (gOf σ (A.envAt k g st.data)) st' := by
  have win : ∀ {r b n}, 7 ≤ r → (B.regions (gOf σ (A.envAt k g st.data)))[r]? = some (b, n) →
      ∃ gh, mB[r - 7]? = some (gh, n) ∧ b = gOf σ (A.envAt k g st.data) gh := fun hr h ↦ by
    rw [regions_tail hrs _ hr] at h
    obtain ⟨⟨gh, n'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
    cases h2
    exact ⟨gh, h1, rfl⟩
  refine Fun.At.next (NC.ok he) hA hm hpc hok hrs hro hb.base hcur (fun r hr b n h ↦ ?_) (fun r r2 hr hr2 hne b n b2 n2 h h2 _ ↦ ?_)
    (fun q hq ↦ ?_) (fun q hq ↦ ?_) hP
  · obtain ⟨gh, h1, rfl⟩ := win hr h
    have := hW _ gh n h1
    have hr' : 7 ≤ r := hr
    rwa [show 7 + (r - 7) = r by omega] at this
  · obtain ⟨gh, h1, rfl⟩ := win hr h
    obtain ⟨gh2, h3, rfl⟩ := win hr2 h2
    have hr' : 7 ≤ r := hr
    have hr2' : 7 ≤ r2 := hr2
    exact hpair (r - 7) (r2 - 7) (by omega) gh n gh2 n2 h1 h3
  · rw [hal] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact cap_alias hrs hb k _ q hq
    · exact hal' q hq
  · rw [hbd] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact align_ok he (base_at hrs hb k _ (r := 0) (by decide) rfl) (base_at hrs hb k _ (r := 2) (by decide) rfl) q hq
    · exact hext q hq

/-- **A leaf at a cut with no window.** -/
theorem step0 (he : c.Entry) (hrs : B.rs = baseRs ++ []) (hro : ∀ r < 7, r ∈ B.ro ↔ r ∈ baseRo) (hbd : B.bounds = baseBounds ++ [])
    (hal : B.aliases = capAliases ++ []) (hA : c.x.At k cur A P g st) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B 7 S lim = true)
    (hb : BaseG c (gOf σ (A.envAt k g st.data))) (hcur : c.x.Cur cur st'.data.dmem)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) : c.x.At k cur B P' (gOf σ (A.envAt k g st.data)) st' :=
  stepN he hrs hro hbd hal hA hm hpc hok hb hcur (fun j gh n h ↦ by simp at h) (fun j j2 _ gh n gh2 n2 h ↦ by simp at h)
    (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) hP

/-- **A leaf at a cut with one window**, `n` bytes at the ghost `gh`. -/
theorem step1 (he : c.Entry) {gh n : Nat} (hrs : B.rs = baseRs ++ [(gh, n)]) (hro : ∀ r < 7, r ∈ B.ro ↔ r ∈ baseRo)
    (hbd : B.bounds = baseBounds ++ []) {al : List (Sym × Nat × Int)} (hal : B.aliases = capAliases ++ al) (hA : c.x.At k cur A P g st)
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)}
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B 7 S lim = true) (hb : BaseG c (gOf σ (A.envAt k g st.data)))
    (hcur : c.x.Cur cur st'.data.dmem) (hn : 0 < n) (hW : c.x.Win cur B 7 (gOf σ (A.envAt k g st.data) gh) n)
    (hmap : Mapped st'.data.dmem (gOf σ (A.envAt k g st.data) gh) n) (hnw : NoWrap (gOf σ (A.envAt k g st.data) gh) n)
    (hal' : ∀ q ∈ al, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) : c.x.At k cur B P' (gOf σ (A.envAt k g st.data)) st' := by
  have one : ∀ {j gh' n'}, [(gh, n)][j]? = some (gh', n') → j = 0 ∧ gh' = gh ∧ n' = n := fun {j gh' n'} h ↦ by
    match j, h with
    | 0, h => cases h; exact ⟨rfl, rfl, rfl⟩
    | _ + 1, h => simp at h
  refine stepN he hrs hro hbd hal hA hm hpc hok hb hcur (fun j gh' n' h ↦ ?_) (fun j j2 hne gh' n' gh2 n2 h h2 ↦ ?_) hal'
    (fun q hq ↦ by cases hq) hP
  · obtain ⟨rfl, rfl, rfl⟩ := one h
    exact ⟨hW, hmap, hnw, hn⟩
  · exact absurd ((one h).1.trans (one h2).1.symm) hne

/-! ## Leaves -/

/-- **A leaf that writes only the frame and the iterator.** -/
theorem leaf0 (hA : c.x.At k cur A P g st) {mA : List (Nat × Nat)} (hrs : A.rs = baseRs ++ mA) (hb : BaseG c g) {S : SState}
    {d' : MachineData} (hm : Match (A.envAt k g st.data) S d') (hw : writesWithin S lim0 = true) :
    SameBut c cur st.data.dmem d'.dmem ∧ Kept st.data.dmem d'.dmem := by
  refine ⟨fun q _ h1 h2 _ ↦ hm.sameOutside_within hA.at2.wf hw q ?_, hm.kept_ro hA.at2.wf⟩
  rintro ⟨r, hr, b, sz, hb', h3, h4⟩
  simp only [lim0, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · rw [base_at hrs hb k st.data (r := 0) (by decide) rfl] at hb'
    cases hb'
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := c.base) (n := frameSize) (by simpa using h3) h4
    exact h1 (inRange_base_add (Nat.lt_of_lt_of_le hi (by decide)))
  · rw [base_at hrs hb k st.data (r := 1) (by decide) rfl] at hb'
    cases hb'
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := c.it) (n := 72) (by simpa using h3) h4
    exact h2 (inRange_base_add hi)

omit [Host] in
theorem edgeOk2_within {σ : List (Nat × Sym)} {p : Nat} {S : SState} {lim : List (Nat × Nat × Nat)}
    (h : edgeOk2 σ A B p S lim = true) : writesWithin S lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact h.1.1.2

omit [Host] in
theorem callOk2_within {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat} {S : SState}
    {lim clim cp : List (Nat × Nat × Nat)} (h : callOk2 σ res resM A B p S lim clim cp = true) : writesWithin S lim = true := by
  simp only [callOk2, Bool.and_eq_true] at h
  exact h.1.1.1.1.2

/-- **The facts before the insert after such a leaf.** -/
theorem PhA.leaf (h : PhA c cur g st.data) (hA : c.x.At k cur A P g st) {mA : List (Nat × Nat)} (hrs : A.rs = baseRs ++ mA)
    {S : SState} {d' : MachineData} (hm : Match (A.envAt k g st.data) S d') (hw : writesWithin S lim0 = true) {g' : Nat → BitVec 64}
    (hb : BaseG c g') : PhA c cur g' d' := by
  obtain ⟨h1, h2⟩ := leaf0 hA hrs h.base.bg hm hw
  exact ⟨⟨hm.df.trans h.base.df, hb⟩, h.eq, h.same.trans h1, h.held.kept h2⟩

omit [Host] in
/-- A hint's facts under ghosts that agree. -/
theorem HintP.keep {i j : Nat} {x : ProverAsm.Model.Execute.RHint} (h : HintP c g i j x) {g' : Nat → BitVec 64}
    (hg : ∀ j, 25 ≤ j → j < 31 → g' j = g j) : HintP c g' i j x :=
  ⟨h.i1, h.ihi, h.hi, h.jlt, h.hx, by rw [hg _ (by decide) (by decide)]; exact h.g26, by rw [hg _ (by decide) (by decide)]; exact h.g27,
    by rw [hg _ (by decide) (by decide)]; exact h.g28, by rw [hg _ (by decide) (by decide)]; exact h.g29,
    by rw [hg _ (by decide) (by decide)]; exact h.g30, h.rem⟩

omit [Host] in
theorem NameP.keep {x : ProverAsm.Model.Execute.RHint} {s : String} (h : NameP c g x s) {g' : Nat → BitVec 64}
    (h1 : g' 31 = g 31) (h2 : g' 32 = g 32) : NameP c g' x s :=
  ⟨h.hs, h.lt, h2.trans h.g32, h1 ▸ h.inR, h1 ▸ h.bytes, h1 ▸ h.noWrap⟩

/-- **The insert's facts after such a leaf**, for ghosts from 37 on. -/
theorem InsS.leaf (he : c.Entry) {s : String} {hn : VecHdr} {vn : List (String × Nat)} {ctrl : BitVec 64} {t : RawTable String Nat}
    (h : InsS c cur g st.data s hn vn ctrl t) (hA : c.x.At k cur A P g st) {mA : List (Nat × Nat)} (hrs : A.rs = baseRs ++ mA)
    {S : SState} {d' : MachineData} (hm : Match (A.envAt k g st.data) S d') (hw : writesWithin S lim0 = true) {g' : Nat → BitVec 64}
    (hg : ∀ j < 37, g' j = g j) : InsS c cur g' d' s hn vn ctrl t := by
  obtain ⟨h1, h2⟩ := leaf0 hA hrs h.base.bg hm hw
  obtain ⟨i, j, x, h3, h4⟩ := h.hint
  exact ⟨⟨hm.df.trans h.base.df, h.base.bg.keep fun j hj ↦ hg j (by omega)⟩,
    ⟨i, j, x, h3.keep fun j _ hj ↦ hg j (by omega), h4.keep (hg _ (by decide)) (hg _ (by decide))⟩,
    (hg _ (by decide)).trans h.g36, h.absent, h.st.agree he (h1.seen he h.st.held.own) (h.st.held.kept h2), h.room⟩

/-! ## Goals -/

variable {rt : Runtime} {j : Nat}

theorem Goal.to {j' : Nat} {g' : Nat → BitVec 64} (h : c.x.At k cur (node j') (fact c cur j') g' st') (hlt : μ j' g' st'.data < μ j g st.data) :
    Eventually (c.x.tr rt cur) (fun st' ↦ Ret c cur st' ∨ ∃ j' g', c.x.At k cur (node j') (fact c cur j') g' st' ∧
      μ j' g' st'.data < μ j g st.data) st' :=
  .done _ (.inr ⟨j', g', h, hlt⟩)

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next
