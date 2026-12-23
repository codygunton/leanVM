module

public import ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm.Kit

/-!
# `leaf::add_term`: the entry and the three search loops

`entry_step`: an empty `Vec` to `push`, else the loop of the term's source's kind at its first element.
`li_step`, `lp_step`, `lc_step`: element `j` of the source sought (`found`), else the next element, or
`push` past the last. `loop_at` builds a loop's cut from a leaf, its facts given.
-/

namespace ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Finish ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves (Term Source addTerm swapRemove)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverAsm.Bus.X64.Coarsen (eq64 add64 and64 shl4 load_usize df_leaf)
open ProverX64V3Clmul.Bus.LeafAddTerm

set_option Elab.async false

@[expose] public section

/-! ## Arithmetic -/

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem eq64_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  rw [eq64]
  rcases Decidable.em (a = b) with h | h
  · subst h; simp
  · rw [decide_eq_false h]
    exact beq_eq_false_iff_ne.mpr fun e => h (ofNat_inj ha hb e)

/-- A tag's 32-bit comparison. -/
theorem tag32 (s : Source) {n : Nat} (hn : n < 3) :
    CmpOp.apply .eq .W32 (BitVec.ofNat 64 (tagOf s)) (BitVec.ofNat 64 n) = decide (tagOf s = n) := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> cases s <;> simp only [tagOf] <;> rfl

theorem tagOf_lt (s : Source) : tagOf s < 3 := by cases s <;> simp [tagOf]

/-- `48 j` and the next element's offset. -/
theorem off48 (j : Nat) :
    BitVec.ofNat 64 48 + BitVec.ofNat 64 (48 * j) = BitVec.ofNat 64 (48 * (j + 1)) := by
  rw [← BitVec.ofNat_add]; congr 1; omega

/-! ## Conditions -/

theorem cmp_eval [Kraken.Labels] {env : Env} {w : Width} {x y : Sym} {b : Bool}
    (h : (SBool.cmp .eq w x y).eval env = b) : CmpOp.apply .eq w (x.eval env) (y.eval env) = b := h

theorem ncmp_eval [Kraken.Labels] {env : Env} {w : Width} {x y : Sym} {b : Bool}
    (h : (SBool.cmp .eq w x y).not.eval env = b) : CmpOp.apply .eq w (x.eval env) (y.eval env) = !b := by
  rw [← h]; simp [SBool.eval]

/-- A source of tag `0`, `1`, `2`. -/
theorem src_of_tag (s : Source) :
    (tagOf s = 0 → ∃ i, s = .col i) ∧ (tagOf s = 1 → ∃ i j, s = .prod i j) ∧ (tagOf s = 2 → s = .index) := by
  cases s <;> simp [tagOf]

/-- The fields of a term. -/
theorem TermAt.col {d : DataMem} {a : BitVec 64} {u : Term} (h : TermAt d a u) {i : Nat} (hu : u.1 = .col i) :
    UsizeAt d (off a 8) i := by
  rcases u with ⟨s, c⟩
  simp only at hu
  subst hu
  exact h.1.2

theorem TermAt.prod {d : DataMem} {a : BitVec 64} {u : Term} (h : TermAt d a u) {i j : Nat}
    (hu : u.1 = .prod i j) : UsizeAt d (off a 8) i ∧ UsizeAt d (off a 16) j := by
  rcases u with ⟨s, c⟩
  simp only at hu
  subst hu
  exact h.1.2

/-- `48 x` as `times48` forms it. -/
theorem times48_eval [Kraken.Labels] {env : Env} {x : Sym} {j : Nat} (h : x.eval env = BitVec.ofNat 64 j)
    (hj : 48 * j < 2 ^ 64) : (times48 x).eval env = BitVec.ofNat 64 (48 * j) := by
  show BinOp.apply .shl .W64 (BinOp.apply .add .W64 (x.eval env) (BinOp.apply .mul .W64 (x.eval env)
    (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4) = _
  rw [h, mul64, add64, shl4, t48_val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- A 64-bit equality the walk tested, of two values. -/
theorem cmpv [Kraken.Labels] {env : Env} {x y : Sym} {c : Bool} (h : (SBool.cmp .eq .W64 x y).eval env = c)
    {a b : Nat} (hx : x.eval env = BitVec.ofNat 64 a) (hy : y.eval env = BitVec.ofNat 64 b) (ha : a < 2 ^ 64)
    (hb : b < 2 ^ 64) : decide (a = b) = c := by
  have h' : CmpOp.apply .eq .W64 (x.eval env) (y.eval env) = c := h
  rwa [hx, hy, eq64_ofNat ha hb] at h'

theorem ncmpv [Kraken.Labels] {env : Env} {x y : Sym} {c : Bool} (h : (SBool.cmp .eq .W64 x y).not.eval env = c)
    {a b : Nat} (hx : x.eval env = BitVec.ofNat 64 a) (hy : y.eval env = BitVec.ofNat 64 b) (ha : a < 2 ^ 64)
    (hb : b < 2 ^ 64) : decide (a = b) = !c := by
  have h' : (!CmpOp.apply .eq .W64 (x.eval env) (y.eval env)) = c := h
  rw [hx, hy, eq64_ofNat ha hb] at h'
  rw [← h', Bool.not_not]

/-- A tag the walk tested in 32 bits. -/
theorem cmpt [Kraken.Labels] {env : Env} {x : Sym} {n : Nat} {c : Bool}
    (h : (SBool.cmp .eq .W32 x (.lit n)).eval env = c) {s : Source} (hx : x.eval env = BitVec.ofNat 64 (tagOf s))
    (hn : n < 3) : decide (tagOf s = n) = c := by
  have h' : CmpOp.apply .eq .W32 (x.eval env) (BitVec.ofNat 64 n) = c := h
  rwa [hx, tag32 s hn] at h'

theorem ncmpt [Kraken.Labels] {env : Env} {x : Sym} {n : Nat} {c : Bool}
    (h : (SBool.cmp .eq .W32 x (.lit n)).not.eval env = c) {s : Source}
    (hx : x.eval env = BitVec.ofNat 64 (tagOf s)) (hn : n < 3) : decide (tagOf s = n) = !c := by
  have h' : (!CmpOp.apply .eq .W32 (x.eval env) (BitVec.ofNat 64 n)) = c := h
  rw [hx, tag32 s hn] at h'
  rw [← h', Bool.not_not]

/-- `x & x = 0`, as `testq` sets ZF. -/
theorem testv [Kraken.Labels] {env : Env} {x : Sym} {c : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval env = c) {a : Nat}
    (hx : x.eval env = BitVec.ofNat 64 a) (ha : a < 2 ^ 64) :
    decide (a = 0) = c := by
  have h' : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (x.eval env) (x.eval env)) (BitVec.ofNat 64 0) = c := h
  rwa [and64, hx, eq64_ofNat ha (by decide)] at h'

theorem ne_of_tag {u v : Source} (h : tagOf u ≠ tagOf v) : u ≠ v := fun e => h (e ▸ rfl)

theorem prod_ne {i i' a b : Nat} (h : i ≠ a ∨ i' ≠ b) : Source.prod i i' ≠ .prod a b := fun e => by
  cases e; exact h.elim (· rfl) (· rfl)

theorem col_ne {i a : Nat} (h : i ≠ a) : Source.col i ≠ .col a := fun e => by cases e; exact h rfl

theorem SrcG.of_eq {t : Term} {g g' : Nat → BitVec 64} (h24 : g' 24 = g 24) (h25 : g' 25 = g 25)
    (h : SrcG t g) : SrcG t g' := by
  unfold SrcG at h ⊢
  rcases t with ⟨s, c⟩
  cases s with
  | col i => simpa [h24] using h
  | prod i j => simpa [h24, h25] using h
  | index => trivial

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {ts : Array Term} {t : Term}
  {tp : BitVec 64} {cap : Nat} {m0 : MachineData}

/-- The length's and the capacity's bounds: `48 cap < 2^63`. -/
theorem len_bound (hpre : AddTermPre rt S σ0 ts t tp cap m0) : ts.size ≤ cap ∧ 48 * cap < 2 ^ 63 := by
  obtain ⟨-, -, -, hle, hc63, -⟩ := pre_vec hpre
  rcases Nat.eq_zero_or_pos cap with h0 | hpos
  · exact ⟨hle, by omega⟩
  · exact ⟨hle, (pre_buf hpre hpos).2.2.2.1⟩

/-! ## A loop's cut -/

/-- **At a loop's cut**, from a leaf of a cut `A` with the frame at region 0, through an edge with
region 3 new. -/
theorem loop_at (hS : 32 ≤ S) (hpre : AddTermPre rt S σ0 ts t tp cap m0) {A B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : AtA k m0 σ0 S tp cap A P g st) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B 3 Sy lim = true) (hcv : (A.dirty ++ lim).all (covered σ [] A B) = true)
    (hrs : B.rs = baseRs ++ [(28, 48)]) (hborn : 3 ∈ B.born) (hal : B.aliases = [(eltA, 3, 0)])
    (hbd : B.bounds = []) {tag : Nat}
    (hP : PLoop rt σ0 m0 ts t tp cap tag (gOf σ (A.envAt k g st.data)) st'.data) :
    AtA k m0 σ0 S tp cap B (PLoop rt σ0 m0 ts t tp cap tag) (gOf σ (A.envAt k g st.data)) st' := by
  have hfx : σ.all (fun q => decide (18 ≤ q.1)) = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok; exact hok.1.1.1.1.1.1.1.1
  have hlow : ∀ j < 18, gOf σ (A.envAt k g st.data) j = g j := fun j hj => by
    simp only [gOf, fixed_sv hfx hj]; rfl
  obtain ⟨⟨-, -, -, ⟨e18, -, -⟩, -⟩, -, -, j, hj, -, e27, e28, -, -⟩ := id hP
  have hle := (len_bound hpre).1
  refine hA.next hm hpc hok ?_ ?_ (by rw [hbd]; intro q hq; cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcv h)) .inr) hP
  · refine elt_fresh hS hpre hrs hborn ?_ ?_ ?_ (j := j) (by omega) e28 (hA.kept.trans (hm.kept_ro hA.wf))
    · rw [hlow 17 (by decide)]; exact base17 hA
    · rw [hlow 5 (by decide)]; exact hA.fixed.regs .rdi
    · rw [hlow 4 (by decide)]; exact hA.fixed.regs .rsi
  · rw [hal]
    intro q hq
    rw [List.mem_singleton] at hq
    subst hq
    rw [Env.base_eq (b := gOf σ (A.envAt k g st.data) 28) (n := 48)
      (by rw [regs4 hrs]; rfl)]
    show BinOp.apply .add .W64 (gOf σ (A.envAt k g st.data) 18) (gOf σ (A.envAt k g st.data) 27) = _
    rw [add64, e18, e27, e28, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-! ## The entry -/

/-- The entry's environment. -/
abbrev E0 (k : Nat) (m0 : MachineData) : Env := entry.envAt k (g0 m0) m0

theorem e0_regions : (E0 k m0).regions = [(rspOf m0 - BitVec.ofNat 64 32, 40), (reg m0 .rdi, 24), (reg m0 .rsi, 48)] :=
  entry_regions

/-- The words the entry reads: the `Vec`'s and the term's. -/
theorem entry_loads (hpre : AddTermPre rt S σ0 ts t tp cap m0) :
    (E0 k m0).load 1 0 8 = BitVec.ofNat 64 cap ∧ (E0 k m0).load 1 8 8 = tp ∧
      (E0 k m0).load 1 16 8 = BitVec.ofNat 64 ts.size ∧ (E0 k m0).load 2 0 8 = BitVec.ofNat 64 (tagOf t.1) ∧
      (∀ l < 3, (E0 k m0).load 2 (24 + 8 * l) 8 = limbW t.2 l) := by
  have hb1 : (E0 k m0).regions[1]? = some (reg m0 .rdi, 24) := by rw [e0_regions]; rfl
  have hb2 : (E0 k m0).regions[2]? = some (reg m0 .rsi, 48) := by rw [e0_regions]; rfl
  obtain ⟨h0, h8, h16, -⟩ := pre_vec hpre
  have ht : TermAt m0.dmem (reg m0 .rsi) t := hpre.2.2.2.2.2.1
  have z : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a => by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine ⟨load_usize hb1 (by rw [z]; exact h0), ?_, load_usize hb1 h16, load_usize hb2 (by rw [z]; exact TermAt.tag ht),
    fun l hl => ?_⟩
  · rw [load_usize hb1 h8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [load_usize hb2 (TermAt.limb ht hl), BitVec.ofNat_toNat, BitVec.setWidth_eq]


/-- A loop's leaf, the facts kept: `Before` across a leaf that writes nothing. -/
theorem before_leaf (hS : 32 ≤ S) (hpre : AddTermPre rt S σ0 ts t tp cap m0) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : AtA k m0 σ0 S tp cap A P g st) (hrs : A.rs[0]? = some (17, 40))
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy [] = true)
    (h : Before rt σ0 m0 ts t tp cap g st.data) (hv : ∀ j, 18 ≤ j → j < 26 → g' j = g j) :
    Before rt σ0 m0 ts t tp cap g' st'.data := by
  obtain ⟨hdf, hσ, h0, ⟨e18, e19, e20⟩, ⟨e21, e22, e23⟩⟩ := h
  refine ⟨(df_leaf hm).trans hdf, rtIn_frame hS hpre hA hrs hm (lim := []) hw rfl hσ,
    same0_leaf hS hpre hA hrs hm (lim := []) hw rfl h0, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    rw [hv _ (by decide) (by decide)] <;> assumption

omit [Host] in
theorem ww_of_edge {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {Sy : SState} {lim : List (Nat × Nat × Nat)}
    (h : edgeOk2 σ A B p Sy lim = true) : writesWithin Sy lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h; exact h.1.1.2

/-- The loop's element `j`: its words as the loop reads them. -/
theorem loop_loads (hS : 32 ≤ S) (hpre : AddTermPre rt S σ0 ts t tp cap m0) {A : Cut2} {tag : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k m0 σ0 S tp cap A (PLoop rt σ0 m0 ts t tp cap tag) g st) (hrs : A.rs = baseRs ++ [(28, 48)])
    {j : Nat} (hj : j < ts.size) (h28 : g 28 = tp + BitVec.ofNat 64 (48 * j)) :
    TermAt (A.envAt k g st.data).mem0 (off ((A.envAt k g st.data).base 3) 0) ts[j] ∧
      (A.envAt k g st.data).load 3 0 4 = BitVec.ofNat 64 (tagOf ts[j].1) ∧
      (A.envAt k g st.data).load 3 0 8 = BitVec.ofNat 64 (tagOf ts[j].1) ∧
      (∀ {i}, ts[j].1 = .col i → (A.envAt k g st.data).load 3 8 8 = BitVec.ofNat 64 i) ∧
      (∀ {i i'}, ts[j].1 = .prod i i' → (A.envAt k g st.data).load 3 8 8 = BitVec.ofNat 64 i ∧
        (A.envAt k g st.data).load 3 16 8 = BitVec.ofNat 64 i') := by
  have hb3 : (A.envAt k g st.data).regions[3]? = some (g 28, 48) := by rw [regs4 hrs]; rfl
  have hbase : (A.envAt k g st.data).base 3 = off tp (48 * j) := by rw [Env.base_eq hb3, h28]
  have he := elt_at hS hpre hA.p.1.2.2.1 hj
  have he' : TermAt (A.envAt k g st.data).mem0 (off ((A.envAt k g st.data).base 3) 0) ts[j] := by
    rw [hbase, off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact he
  have htag := TermAt.tag he
  have z : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a => by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine ⟨he', load4_usize (by rw [hbase]; exact htag) (by have := tagOf_lt ts[j].1; omega),
    load_usize hb3 (by rw [z, h28]; exact htag), fun hc => ?_, fun hc => ?_⟩
  · exact load_usize hb3 (by rw [h28]; exact TermAt.col he hc)
  · exact ⟨load_usize hb3 (by rw [h28]; exact (TermAt.prod he hc).1),
      load_usize hb3 (by rw [h28]; exact (TermAt.prod he hc).2)⟩

/-- **From a loop to `found`**: element `j` is of `t`'s source. -/
theorem to_found (hS : 32 ≤ S) (hpre : AddTermPre rt S σ0 ts t tp cap m0) {A : Cut2} {tag : Nat}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
    (hA : AtA k m0 σ0 S tp cap A (PLoop rt σ0 m0 ts t tp cap tag) g st) (hrs : A.rs = baseRs ++ [(28, 48)])
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + found.i))
    (hok : edgeOk2 [] A found 4 Sy [] = true) (hcv : (A.dirty ++ []).all (covered [] [] A found) = true)
    (heq : ∀ j (hj : j < ts.size), g 26 = BitVec.ofNat 64 j → ts[j].1 = t.1) :
    AtA k m0 σ0 S tp cap found (PFound rt σ0 m0 ts t tp cap) (gOf [] (A.envAt k g st.data)) st' := by
  obtain ⟨hB, -, -, j, hj, e26, -, e28, -, hn⟩ := hA.p
  have hg : gOf [] (A.envAt k g st.data) = g := rfl
  have hle := (len_bound hpre).2
  have hL := (len_bound hpre).1
  have hrs0 : A.rs[0]? = some (17, 40) := by rw [hrs]; rfl
  rw [hg]
  refine hA.next hm hpc hok (fresh2_none (by decide)) ?_ (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcv h)) .inr)
    ⟨before_leaf hS hpre hA hrs0 hm (ww_of_edge hok) hB fun _ _ _ => rfl, j, hj, e26, e28,
      heq j hj e26, hn⟩
  intro q hq
  simp only [found, List.mem_singleton] at hq
  subst hq
  rw [Env.base_eq (b := g 28) (n := 48) (by show (found.regions g)[3]? = _; rfl)]
  show BinOp.apply .add .W64 (g 18) ((times48 (.var 26)).eval (found.envAt k g st'.data)) =
    g 28 + BitVec.ofInt 64 0
  rw [times48_eval (x := .var 26) (env := found.envAt k g st'.data) (j := j) e26 (by omega), add64,
    hB.2.2.2.1.1, e28,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- **The next element**: element `j` is not of `t`'s source, and `j + 1` is an element. -/
theorem to_back (hS : 32 ≤ S) (hpre : AddTermPre rt S σ0 ts t tp cap m0) {A : Cut2} {tag : Nat}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
    (hA : AtA k m0 σ0 S tp cap A (PLoop rt σ0 m0 ts t tp cap tag) g st) (hrs : A.rs = baseRs ++ [(28, 48)])
    (hborn : 3 ∈ A.born) (hal : A.aliases = [(eltA, 3, 0)]) (hbd : A.bounds = [])
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + A.i))
    (hok : edgeOk2 σNext A A 3 Sy [] = true) (hcv : (A.dirty ++ []).all (covered σNext [] A A) = true)
    (hne : ∀ j (hj : j < ts.size), g 26 = BitVec.ofNat 64 j → ts[j].1 ≠ t.1)
    (hlast : (g 26).toNat + 1 ≠ ts.size) :
    AtA k m0 σ0 S tp cap A (PLoop rt σ0 m0 ts t tp cap tag) (gOf σNext (A.envAt k g st.data)) st' ∧
      (gOf σNext (A.envAt k g st.data) 26).toNat = (g 26).toNat + 1 ∧ (g 26).toNat < ts.size := by
  obtain ⟨hB, htag, hsrc, j, hj, e26, e27, e28, e29, hn⟩ := hA.p
  have hle := (len_bound hpre).2
  have hL := (len_bound hpre).1
  have hrs0 : A.rs[0]? = some (17, 40) := by rw [hrs]; rfl
  have hj26 : (g 26).toNat = j := by rw [e26, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hj1 : j + 1 < ts.size := by omega
  have g26 : gOf σNext (A.envAt k g st.data) 26 = BitVec.ofNat 64 (j + 1) := by
    show BinOp.apply .add .W64 (g 26) (BitVec.ofNat 64 1) = _
    rw [add64, e26, ← BitVec.ofNat_add]
  have g27 : gOf σNext (A.envAt k g st.data) 27 = BitVec.ofNat 64 (48 * (j + 1)) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 48) (g 27) = _
    rw [add64, e27, off48]
  have g28 : gOf σNext (A.envAt k g st.data) 28 = tp + BitVec.ofNat 64 (48 * (j + 1)) := by
    show BinOp.apply .add .W64 (g 18) (BinOp.apply .add .W64 (BitVec.ofNat 64 48) (g 27)) = _
    rw [add64, add64, e27, off48, hB.2.2.2.1.1]
  refine ⟨loop_at hS hpre hA hm hpc hok hcv hrs hborn hal hbd
    ⟨before_leaf hS hpre hA hrs0 hm (ww_of_edge hok) hB fun i h1 h2 => ?_, htag, ?_, j + 1, hj1, g26, g27, g28,
      e29, fun i hi hij => ?_⟩, ?_, by rw [e26, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hj⟩
  · show (sv σNext i).eval _ = g i
    simp only [sv, σNext, List.lookup]
    rcases (by omega : i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · exact SrcG.of_eq rfl rfl hsrc
  · rcases Nat.lt_or_ge i j with h | h
    · exact hn i hi h
    · obtain rfl : i = j := by omega
      exact hne i hi e26
  · rw [g26, e26, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- **Past the last element**: no term of `t`'s source, at `push`. -/
theorem to_push (hS : 32 ≤ S) (hpre : AddTermPre rt S σ0 ts t tp cap m0) {A : Cut2} {tag : Nat}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
    (hA : AtA k m0 σ0 S tp cap A (PLoop rt σ0 m0 ts t tp cap tag) g st) (hrs : A.rs = baseRs ++ [(28, 48)])
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + push.i))
    (hok : edgeOk2 [] A push 3 Sy [] = true) (hcv : (A.dirty ++ []).all (covered [] [] A push) = true)
    (hne : ∀ j (hj : j < ts.size), g 26 = BitVec.ofNat 64 j → ts[j].1 ≠ t.1)
    (hlast : (g 26).toNat + 1 = ts.size) :
    AtA k m0 σ0 S tp cap push (PPush rt σ0 m0 ts t tp cap) (gOf [] (A.envAt k g st.data)) st' := by
  obtain ⟨hB, -, -, j, hj, e26, -, -, -, hn⟩ := hA.p
  have hg : gOf [] (A.envAt k g st.data) = g := rfl
  have hle := (len_bound hpre).2
  have hL := (len_bound hpre).1
  have hrs0 : A.rs[0]? = some (17, 40) := by rw [hrs]; rfl
  have hjl : j + 1 = ts.size := by
    rw [e26, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hlast; exact hlast
  rw [hg]
  refine hA.next hm hpc hok (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcv h)) .inr)
    ⟨before_leaf hS hpre hA hrs0 hm (ww_of_edge hok) hB fun _ _ _ => rfl, fun i hi hij => ?_⟩
  rcases Nat.lt_or_ge i j with h | h
  · exact hn i hi h
  · obtain rfl : i = j := by omega
    exact hne i hi e26

end

end

end ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm
