module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure.Contract
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure.Walks
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Calls
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.Ends

/-!
# `Plan::new::{closure#0}` (x86-64): the call, its base regions, the edge rule

- `CC`: a call. `baseList`: the regions that every cut has. `CC.ok`: the call as a function of the kit.
- `stepN`: a leaf at a cut, its windows given by `Fun.Win`; `step0`: at a cut with none. `win_ro`: a word that the closure reads.
- `frame_obj`, `frame_same`: the bytes that a leaf leaves.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint numberStep numberTask noMark listsPerTask)
open ProverAsm.Model.End (StrRefAt ReadsIn)
open ProverX64V3Clmul.Shim (emptyTableLabel emptyGroupLabel)
open ProverX64V3Clmul.Execute.ExecutePlanClosure0 (code jumpTargets)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next (gOf_lt inRange_sub word_agree nameIn_agree load_word load_wordAt' toNat_of_ofNat
  wordAt_of_bytes bytes_of_wordAt iterAt_agree word_write eval_not eval_cmpEq eval_isZero edgeOk2_within callOk2_within)

@[expose] public section

/-- A call of the closure: `S` bytes of stack for its callees, its bytes `R` and `W`, the entry's state. -/
structure CC extends ClosArgs where
  S : Nat
  R : BitVec 64 → Prop
  W : BitVec 64 → Prop
  m0 : MachineData

/-- The frame's base. -/
abbrev CC.base (c : CC) : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 frameSize

/-- The hints' names' bytes. -/
abbrev CC.N (c : CC) : BitVec 64 → Prop := HintNames c.m0.dmem c.ls c.hp

section
variable [Kraken.Labels]

/-- The empty table's address. -/
abbrev tblAddr : BitVec 64 := (Kraken.label! emptyTableLabel).toBitVec

/-- The empty group's address. -/
abbrev grpAddr : BitVec 64 := (Kraken.label! emptyGroupLabel).toBitVec

/-- The base regions. -/
def baseList (c : CC) : List Region :=
  [(c.base, frameSize + 8), (c.e.env, 8), (tblAddr, 32), (gotAddr "malloc", 8), (gotAddr "realloc", 8), (gotAddr "free", 8)]

/-- **The call as a function of the kit.** -/
abbrev CC.x (c : CC) : Fun := ⟨c.S, frameSize, c.R, c.W, c.m0, baseRs, baseRo, baseList c⟩

/-- The entry's facts. -/
abbrev CC.Entry (c : CC) : Prop := ClosPre (c.S + frameSize) c.toClosArgs c.R c.W [] c.m0

/-- The base regions' ghosts. -/
structure BaseG (c : CC) (g : Nat → BitVec 64) : Prop where
  g17 : g 17 = c.base
  rdi : g Reg64.rdi.idx = c.e.env
  g18 : g 18 = tblAddr
  g19 : g 19 = gotAddr "malloc"
  g20 : g 20 = gotAddr "realloc"
  g21 : g 21 = gotAddr "free"

end

end

public section

section
variable [Kraken.Labels] {c : CC} {g g' : Nat → BitVec 64} {B : Cut2}

theorem BaseG.base (h : BaseG c g) : c.x.Base g := by
  show baseRs.map (fun p ↦ (g p.1, p.2)) = baseList c
  simp only [baseRs, List.map_cons, List.map_nil, baseList, h.g17, h.rdi, h.g18, h.g19, h.g20, h.g21]

/-- An edge keeps the base ghosts. -/
theorem BaseG.keep (h : BaseG c g) (hk : ∀ j < 22, g' j = g j) : BaseG c g' :=
  ⟨by rw [hk 17 (by decide)]; exact h.g17, by rw [hk _ (by decide)]; exact h.rdi, by rw [hk 18 (by decide)]; exact h.g18,
    by rw [hk 19 (by decide)]; exact h.g19, by rw [hk 20 (by decide)]; exact h.g20, by rw [hk 21 (by decide)]; exact h.g21⟩

/-- A range that the closure reads is clean. -/
theorem clean_rd (he : c.Entry) {b : BitVec 64} {n : Nat} (hnw : NoWrap b n) (hr : ReadsIn c.R b n) : c.x.Clean b n :=
  clean_own (x := c.x) he.fn hnw fun q hq ↦ .inl (by obtain ⟨i, hi, rfl⟩ := at_off hq; exact hr i hi)

/-- The constants. -/
theorem const_rd (he : c.Entry) {b : Region} (hb : b ∈ planConstRegions) : NoWrap b.1 b.2 ∧ ReadsIn c.R b.1 b.2 :=
  ⟨(he.constsR b hb).1, fun _ hi ↦ (he.constsR b hb).2 _ (inRange_base_add hi)⟩

/-- **The base regions are clean**, none empty. -/
theorem base_clean (he : c.Entry) : ∀ (j : Nat) (b : BitVec 64) (n : Nat), (baseList c)[j]? = some (b, n) → c.x.Clean b n ∧ 0 < n := by
  intro j b n hb
  match j, hb with
  | 0, hb => cases hb; exact ⟨clean_frame (x := c.x) he.fn, by decide⟩
  | 1, hb =>
    cases hb
    obtain ⟨-, h2, h3⟩ := he.words (c.e.env, c.e.cap.toNat) (by simp [PlanEnv.words])
    exact ⟨clean_rd he h2 h3, by decide⟩
  | 2, hb =>
    cases hb
    obtain ⟨h1, h2⟩ := const_rd he (b := (tblAddr, 32)) (by simp [planConstRegions])
    exact ⟨clean_rd he h1 h2, by decide⟩
  | 3, hb => cases hb; exact ⟨clean_got (x := c.x) he.fn (by simp [runtimeSyms]) (by decide), by decide⟩
  | 4, hb => cases hb; exact ⟨clean_got (x := c.x) he.fn (by simp [runtimeSyms]) (by decide), by decide⟩
  | 5, hb => cases hb; exact ⟨clean_got (x := c.x) he.fn (by simp [runtimeSyms]) (by decide), by decide⟩
  | _ + 6, hb => simp [baseList] at hb

/-- **The entry's facts as the kit's.** -/
theorem CC.ok (he : c.Entry) : c.x.Ok [] where
  fn := he.fn
  len := rfl
  size := base_clean he
  wr j b n hb hro i hi := by
    match j, hb with
    | 0, hb => cases hb; exact .inr (frame_scr (x := c.x) he.fn hi)
    | 1, _ => exact absurd (by simp [baseRo]) hro
    | 2, _ => exact absurd (by simp [baseRo]) hro
    | 3, _ => exact absurd (by simp [baseRo]) hro
    | 4, _ => exact absurd (by simp [baseRo]) hro
    | 5, _ => exact absurd (by simp [baseRo]) hro
    | _ + 6, hb => simp [baseList] at hb
  first := ⟨_, rfl⟩

omit [Kraken.Labels] in
/-- A cut's windows: its regions from 6 on. -/
theorem regions_tail {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more) (g : Nat → BitVec 64) {r : Nat} (hr : 6 ≤ r) :
    (B.regions g)[r]? = more[r - 6]?.map fun p ↦ (g p.1, p.2) := by
  rw [Cut.regions_get, hrs, List.getElem?_append_right (show baseRs.length ≤ r from hr)]
  rfl

/-- Its base regions. -/
theorem regions_base {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more) (hb : BaseG c g) {r : Nat} (hr : r < 6) :
    (B.regions g)[r]? = (baseList c)[r]? := by
  rw [Fun.Base.regions hb.base hrs, List.getElem?_append_left (show r < (baseList c).length from hr)]

/-- **The numbers of the frame.** -/
theorem frame_num (he : c.Entry) : c.S + 320 ≤ (rspOf c.m0).toNat ∧ (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 ∧
    c.base.toNat = (rspOf c.m0).toNat - 320 ∧ (rspOf c.m0).toNat % 16 = 8 := by
  obtain ⟨h1, h2, -, h4⟩ := (CC.ok he).rsp
  exact ⟨h1, h2, h4, he.fn.align⟩

/-- An address in the frame. -/
theorem frame_toNat (he : c.Entry) {o : Nat} (ho : o < 328) : (c.base + BitVec.ofNat 64 o).toNat = c.base.toNat + o := by
  obtain ⟨h1, h2, h3, -⟩ := frame_num he
  exact toNat_add_ofNat _ _ (by omega)

/-- **The cuts' alignment fact**: the second iterator's first 16 bytes aligned. -/
theorem align_ok (he : c.Entry) {env : Env} {n : Nat} (h0 : env.regions[0]? = some (c.base, n)) :
    ∀ q ∈ baseBounds, (q.1.eval env).toNat < q.2 := by
  obtain ⟨h1, h2, h3, h4⟩ := frame_num he
  intro q hq
  simp only [baseBounds, List.mem_cons, List.not_mem_nil, or_false] at hq
  subst hq
  simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
  rw [Env.base_eq h0, BitVec.ofInt_natCast, toNat_add_ofNat c.base _ (by omega), h3,
    show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [Nat.reducePow]; omega

end

section
variable [Host] {c : CC} {k : Nat} {cur : List Region} {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState}

theorem base_at {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more) (hb : BaseG c g) (k : Nat) (d : MachineData) {r : Nat} (hr : r < 6)
    {b : BitVec 64} {n : Nat} (h : (baseList c)[r]? = some (b, n)) : (B.envAt k g d).regions[r]? = some (b, n) :=
  (regions_base hrs hb hr).trans h

/-- The frame's base. -/
theorem base0 {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more) (hb : BaseG c g) (k : Nat) (d : MachineData) :
    (B.envAt k g d).base 0 = c.base := Env.base_eq (base_at hrs hb k d (r := 0) (by decide) rfl)

/-- A window. -/
theorem win_at {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more) (g : Nat → BitVec 64) (k : Nat) (d : MachineData) (j : Nat) {gh n : Nat}
    (h : more[j]? = some (gh, n)) : (B.envAt k g d).regions[6 + j]? = some (g gh, n) := by
  have := regions_tail hrs g (r := 6 + j) (by omega)
  rw [Nat.add_sub_cancel_left, h] at this
  exact this

/-- **A word that the closure reads, as a window.** -/
theorem win_ro (he : c.Entry) {b : BitVec 64} {n r : Nat} (hnw : NoWrap b n) (h0 : 0 < n) (hr : ReadsIn c.R b n) (hro : r ∈ B.ro)
    (hbo : r ∉ B.born) : c.x.Win cur B r b n := by
  refine .inl ⟨clean_rd he hnw hr, hbo, fun h ↦ absurd hro h, fun j b' n' hb hj ↦ ?_⟩
  have hj : j ∉ c.x.ro := hj.resolve_left fun h ↦ h hro
  match j, hb with
  | 0, hb =>
    cases hb
    refine Classical.byContradiction fun hap ↦ ?_
    obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart h0 (show 0 < frameSize + 8 by decide) hap
    obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
    obtain ⟨j, hj', e⟩ := addr_of_range h3 h4
    exact (he.fn.own _ (.inl (hr i hi))).2 (e ▸ frame_scr (x := c.x) he.fn hj')
  | 1, _ => exact absurd (by simp [baseRo]) hj
  | 2, _ => exact absurd (by simp [baseRo]) hj
  | 3, _ => exact absurd (by simp [baseRo]) hj
  | 4, _ => exact absurd (by simp [baseRo]) hj
  | 5, _ => exact absurd (by simp [baseRo]) hj
  | _ + 6, hb => simp [baseList] at hb

/-- **A known word of a cut** at its state. -/
theorem word_of (hA : c.x.At k cur A P g st) {w : Write} (hw : w ∈ A.words) (h8 : w.n = 8) :
    WordAt st.data.dmem ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) 8 (w.v.eval (A.envAt k g st.data)).toNat :=
  wordAt_of_bytes fun i hi ↦ by
    rw [addr_add]
    exact hA.at2.m.known w hw i (by rw [h8]; exact hi)

/-- **A leaf at a cut.** -/
theorem stepN (he : c.Entry) {mB : List (Nat × Nat)} (hrs : B.rs = baseRs ++ mB) (hro : ∀ r < 6, r ∈ B.ro ↔ r ∈ baseRo)
    (hbd : B.bounds = baseBounds) (hA : c.x.At k cur A P g st) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B 6 S lim = true)
    (hb : BaseG c (gOf σ (A.envAt k g st.data))) (hcur : c.x.Cur cur st'.data.dmem)
    (hW : ∀ j gh n, mB[j]? = some (gh, n) → c.x.Win cur B (6 + j) (gOf σ (A.envAt k g st.data) gh) n ∧
      Mapped st'.data.dmem (gOf σ (A.envAt k g st.data) gh) n ∧ NoWrap (gOf σ (A.envAt k g st.data) gh) n ∧ 0 < n)
    (hpair : ∀ j j2 : Nat, j ≠ j2 → ∀ (gh n gh2 n2 : Nat), mB[j]? = some (gh, n) → mB[j2]? = some (gh2, n2) → (6 + j ∉ B.ro ∨ 6 + j2 ∉ B.ro) →
      Apart (gOf σ (A.envAt k g st.data) gh) n (gOf σ (A.envAt k g st.data) gh2) n2)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) : c.x.At k cur B P' (gOf σ (A.envAt k g st.data)) st' := by
  have win : ∀ {r b n}, 6 ≤ r → (B.regions (gOf σ (A.envAt k g st.data)))[r]? = some (b, n) →
      ∃ gh, mB[r - 6]? = some (gh, n) ∧ b = gOf σ (A.envAt k g st.data) gh := fun hr h ↦ by
    rw [regions_tail hrs _ hr] at h
    obtain ⟨⟨gh, n'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
    cases h2
    exact ⟨gh, h1, rfl⟩
  refine Fun.At.next (CC.ok he) hA hm hpc hok hrs hro hb.base hcur (fun r hr b n h ↦ ?_) (fun r r2 hr hr2 hne b n b2 n2 h h2 hr' ↦ ?_)
    hal (fun q hq ↦ ?_) hP
  · obtain ⟨gh, h1, rfl⟩ := win hr h
    have := hW _ gh n h1
    have hr' : 6 ≤ r := hr
    rwa [show 6 + (r - 6) = r by omega] at this
  · obtain ⟨gh, h1, rfl⟩ := win hr h
    obtain ⟨gh2, h3, rfl⟩ := win hr2 h2
    have h6 : 6 ≤ r := hr
    have h6' : 6 ≤ r2 := hr2
    exact hpair (r - 6) (r2 - 6) (by omega) gh n gh2 n2 h1 h3
      (by rwa [show 6 + (r - 6) = r by omega, show 6 + (r2 - 6) = r2 by omega])
  · rw [hbd] at hq
    exact align_ok he (base_at hrs hb k _ (r := 0) (by decide) rfl) q hq

/-- **A leaf at a cut with no window.** -/
theorem step0 (he : c.Entry) (hrs : B.rs = baseRs ++ []) (hro : ∀ r < 6, r ∈ B.ro ↔ r ∈ baseRo) (hbd : B.bounds = baseBounds)
    (hal : B.aliases = []) (hA : c.x.At k cur A P g st) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B 6 S lim = true)
    (hb : BaseG c (gOf σ (A.envAt k g st.data))) (hcur : c.x.Cur cur st'.data.dmem) (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    c.x.At k cur B P' (gOf σ (A.envAt k g st.data)) st' :=
  stepN he hrs hro hbd hA hm hpc hok hb hcur (fun j gh n h ↦ by simp at h) (fun j j2 _ gh n gh2 n2 h ↦ by simp at h)
    (fun q hq ↦ by rw [hal] at hq; cases hq) hP

/-- **A leaf at a cut with one window**, `n` bytes at the ghost `gh`. -/
theorem step1 (he : c.Entry) {gh n : Nat} (hrs : B.rs = baseRs ++ [(gh, n)]) (hro : ∀ r < 6, r ∈ B.ro ↔ r ∈ baseRo)
    (hbd : B.bounds = baseBounds) (hA : c.x.At k cur A P g st) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B 6 S lim = true)
    (hb : BaseG c (gOf σ (A.envAt k g st.data))) (hcur : c.x.Cur cur st'.data.dmem) (hn : 0 < n)
    (hW : c.x.Win cur B 6 (gOf σ (A.envAt k g st.data) gh) n) (hmap : Mapped st'.data.dmem (gOf σ (A.envAt k g st.data) gh) n)
    (hnw : NoWrap (gOf σ (A.envAt k g st.data) gh) n)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) : c.x.At k cur B P' (gOf σ (A.envAt k g st.data)) st' := by
  have one : ∀ {j gh' n'}, [(gh, n)][j]? = some (gh', n') → j = 0 ∧ gh' = gh ∧ n' = n := fun {j gh' n'} h ↦ by
    match j, h with
    | 0, h => cases h; exact ⟨rfl, rfl, rfl⟩
    | _ + 1, h => simp at h
  refine stepN he hrs hro hbd hA hm hpc hok hb hcur (fun j gh' n' h ↦ ?_) (fun j j2 hne gh' n' gh2 n2 h h2 _ ↦ ?_) hal hP
  · obtain ⟨rfl, rfl, rfl⟩ := one h
    exact ⟨hW, hmap, hnw, hn⟩
  · exact absurd ((one h).1.trans (one h2).1.symm) hne

/-! ## What a leaf leaves -/

/-- **The bytes off a leaf's ranges**, all in the frame. -/
theorem frame_same (hA : c.x.At k cur A P g st) {mA : List (Nat × Nat)} (hrs : A.rs = baseRs ++ mA) (hb : BaseG c g) {S : SState}
    {d' : MachineData} (hm : Match (A.envAt k g st.data) S d') {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hl : ∀ l ∈ lim, l.1 = 0 ∧ l.2.2 ≤ 328) {q : BitVec 64} (hq : ¬ InRange c.base (frameSize + 8) q) :
    d'.dmem.get? q = st.data.dmem.get? q := by
  refine hm.sameOutside_within hA.at2.wf hw q ?_
  rintro ⟨l, h, b, sz, hb', h1, h2⟩
  obtain ⟨e, h3⟩ := hl l h
  rw [e, base_at hrs hb k st.data (r := 0) (by decide) rfl] at hb'
  cases hb'
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := c.base) (n := frameSize + 8) (Nat.le_trans (Nat.le_add_right _ _) h1)
    (Nat.lt_of_lt_of_le h2 (Nat.add_le_add_left h3 _))
  exact hq (inRange_base_add hi)

/-- **A range of the frame off a leaf's ranges**; the leaf's other ranges are in a window off the frame. -/
theorem frame_obj (he : c.Entry) (hA : c.x.At k cur A P g st) {mA : List (Nat × Nat)} (hrs : A.rs = baseRs ++ mA) (hb : BaseG c g) {S : SState}
    {d' : MachineData} (hm : Match (A.envAt k g st.data) S d') {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) {a n : Nat}
    (han : a + n ≤ 328) (hl : ∀ l ∈ lim, l.1 = 0 ∧ (l.2.2 ≤ a ∨ a + n ≤ l.2.1) ∨
      ∃ b sz, (A.envAt k g st.data).regions[l.1]? = some (b, sz) ∧ l.2.2 ≤ sz ∧ ∀ i < sz, ¬ InRange c.base (frameSize + 8) (b + BitVec.ofNat 64 i))
    {q : BitVec 64} (hq : InRange (c.base + BitVec.ofNat 64 a) n q) : d'.dmem.get? q = st.data.dmem.get? q := by
  obtain ⟨n1, n2, n3, -⟩ := frame_num he
  have h320 : frameSize = 320 := rfl
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h ↦ by subst h; exact absurd hq (Nat.not_lt_zero _)
  have e := frame_toNat he (o := a) (by omega)
  rw [inRange_iff (by omega), e] at hq
  refine hm.sameOutside_within hA.at2.wf hw q ?_
  rintro ⟨l, h, b, sz, hb', h1, h2⟩
  rcases hl l h with ⟨e, h3⟩ | ⟨b2, sz2, hb2, h3, h4⟩
  · rw [e, base_at hrs hb k st.data (r := 0) (by decide) rfl] at hb'
    cases hb'
    omega
  · cases hb'.symm.trans hb2
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (n := sz) (Nat.le_trans (Nat.le_add_right _ _) h1)
      (Nat.lt_of_lt_of_le h2 (Nat.add_le_add_left h3 _))
    refine h4 i hi ((inRange_iff (show c.base.toNat + (frameSize + 8) ≤ 2 ^ 64 by omega)).mpr ?_)
    omega

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure
