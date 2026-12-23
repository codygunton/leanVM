module

public import ProverAsm.Bus.X64.Balance.Steps.DeltaSteps

/-!
# `prove_balance`'s groups: the delta's search for term `t`'s source

The search runs over the delta's entries by term `t`'s source's kind: a column (2102, the next entry from 2097), a
product (2118, from 2113), the index (2057). Each entry `e` (region 7) is the term's source (to 2128) or not (the next
entry, or the push at 2064 past the last).

- `e_next`: entry `e` not the source (2102 to 2097, 2118 to 2113).
- `e_end`: past the last entry (2097, 2113 to 2064).
- `e_step`: the entry after (2097 to 2102, 2113 to 2118).
- `e_found`: entry `e` the source (2102, 2118, 2057 to 2128).
- `e2057_2057`, `e2057_2064`: the index's search's next entry and its end.
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Contract.Bus.Callees (TermAt TermsAt LeafBlockAt)
open ProverAsm.Model.Bus.Leaves (LeafBlock Term Source addTerm swapRemove)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq)

@[expose] public section

/-! ## Words -/

/-- `48 + 48 e`. -/
theorem add48 (e : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 48) (BitVec.ofNat 64 (48 * e)) = BitVec.ofNat 64 (48 * (e + 1)) := by
  rw [add_eq, ← BitVec.ofNat_add]
  congr 1
  omega

/-- `e + 1`. -/
theorem add1 (e : Nat) : BinOp.apply .add .W64 (BitVec.ofNat 64 e) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (e + 1) := by
  rw [add_eq, ← BitVec.ofNat_add]

/-- **Two sources' words equal** where the sources are: the tags, the field at `8` unless the index, at `16` for a
product. -/
theorem srcW_eq {s : Source} {t a b t' a' b' : BitVec 64} (h : SrcW t a b s) (h' : SrcW t' a' b' s) :
    t = t' ∧ (tagOf s ≠ 2 → a = a') ∧ (tagOf s = 1 → b = b') := by
  rcases s with _ | _ | _ <;> dsimp only [SrcW, tagOf] at h h' ⊢
  · exact ⟨h.1.trans h'.1.symm, fun _ => h.2.1.trans h'.2.1.symm, fun h1 => absurd h1 (by decide)⟩
  · exact ⟨h.1.trans h'.1.symm, fun _ => h.2.1.trans h'.2.1.symm, fun _ => h.2.2.1.trans h'.2.2.1.symm⟩
  · exact ⟨h.trans h'.symm, fun h2 => absurd rfl h2, fun h1 => absurd h1 (by decide)⟩

section
variable [Kraken.Labels] {env : Env}

/-- A 4-byte tag compared: `m = n`. -/
theorem c32 {v : Sym} {m n : Nat} (hv : v.eval env = BitVec.ofNat 64 m) (hm : m < 3) (hn : n < 3) :
    SBool.eval env (.cmp .eq .W32 v (.lit n)) = decide (m = n) := by
  show CmpOp.apply .eq .W32 (v.eval env) (BitVec.ofNat 64 n) = _
  rw [hv]
  interval_cases m <;> interval_cases n <;> decide

end

/-! ## Entry `e` -/

/-- **Entry `e`'s words** through region 7: its source's, its tag's low 4 bytes. -/
def EntryW [Kraken.Labels] (env : Env) (s : Source) : Prop :=
  SrcW (env.load 7 0 8) (env.load 7 8 8) (env.load 7 16 8) s ∧ env.load 7 0 4 = BitVec.ofNat 64 (tagOf s)

/-- Past the last entry: `48 n = 48 + 48 e`. -/
theorem end_eq {n e : Nat} (hn : 48 * n < 2 ^ 64) (he : e < n)
    (h : BitVec.ofNat 64 (48 * n) = BinOp.apply .add .W64 (BitVec.ofNat 64 48) (BitVec.ofNat 64 (48 * e))) :
    n = e + 1 := by
  rw [add48 _] at h
  have := ofNat_inj hn (by omega) h
  omega

/-- The ghosts of the context and the `Vec` among those `keepS` gives. -/
theorem mem_keepS {q : Nat} (hq : q ∈ deltaCG ++ [1034, 1035, 1036]) :
    q ∈ deltaCG ++ [1034, 1035, 1036, 1002, 1004, 1008] := by
  rcases List.mem_append.mp hq with h | h
  · exact List.mem_append_left _ h
  · apply List.mem_append_right
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    omega

/-- The coefficient's ghosts among those `keepS` gives. -/
theorem mem_keepS' {q : Nat} (hq : q ∈ [1002, 1004, 1008]) : q ∈ deltaCG ++ [1034, 1035, 1036, 1002, 1004, 1008] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> simp

/-- **Entry `e` read** through region 7 at it: its source's words, its tag's low 4 bytes. -/
theorem entry_loads [Kraken.Labels] {env : Env} {Ld : List (BitVec 64 × Nat)} {tp : BitVec 64} {tc : Nat}
    {ts : Array Term} (hD : DeltaT Ld env.mem0 tp tc ts) {e : Nat} (he : e < ts.size)
    (hb : env.base 7 = off tp (48 * e)) :
    EntryW env ts[e].1 := by
  have hT := hD.2.2.2 e he
  rw [← hb] at hT
  obtain ⟨hs, ht, -⟩ := term_loads hT
  exact ⟨hs, ht⟩

/-- None of the entries to `e` of term `u`'s source. -/
theorem none_le {ts : Array Term} {u : Term} {e : Nat} (h : ∀ k (hk : k < ts.size), k < e → ts[k].1 ≠ u.1)
    (he : e < ts.size) (hne : ts[e].1 ≠ u.1) : ∀ k (hk : k < ts.size), k ≤ e → ts[k].1 ≠ u.1 := fun k hk hle => by
  rcases Nat.lt_or_ge k e with hlt | hge
  · exact h k hk hlt
  · obtain rfl : k = e := by omega
    exact hne

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

omit [Host] in
/-- The ghosts `nextσ`, `endσ`, `stepσ`, `foundσ` keep: the loop's context, the delta's `Vec`, the coefficient. -/
theorem keepS : ∀ σl ∈ [nextσ, endσ, stepσ, foundσ],
    ((deltaCG ++ [1034, 1035, 1036, 1002, 1004, 1008]).all fun q => !(σl.map Prod.fst).contains q) = true := by
  decide

omit [Host] in
/-- `CoefG` across ghosts that keep slots `16`, `32`, `64`. -/
theorem CoefG.keep {g g' : Nat → BitVec 64} {c : LeanVM.Parameters.E} (h : CoefG g c)
    (hg : ∀ q ∈ [1002, 1004, 1008], g' q = g q) : CoefG g' c := by
  obtain ⟨h4, h8, h2⟩ := h
  exact ⟨(hg 1004 (by simp)).trans h4, (hg 1008 (by simp)).trans h8, (hg 1002 (by simp)).trans h2⟩

/-- **Entry `e` not term `t`'s source** (`A` 2102 or 2118, `B` 2097 or 2113): the registers moved on by one. -/
theorem e_next (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {A B : Cut2} {τ : Nat}
    {QA QB : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop}
    (hQA : ∀ σ L g d, QA σ L g d → SrchQ τ L g d) (hQB : ∀ σ L g d, NextQ τ L g d → QB σ L g d)
    (hrsA : A.rs = rsF ++ [(118, 48)]) (hlabA : A.labels = labsF) (hrs : B.rs = rsF ++ [])
    (hpos : B.rs.all (0 < ·.2) = true) (hborn : (List.range' 7 (B.rs.length - 7)).all B.born.contains = true)
    (hbd : B.bounds = alignF ++ []) (hal : B.aliases = []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A (BaseB rt S σ0 m0 a A QA) g st)
    {lf : Leaf} (hok : leafOk A (.edge B 7 (some nextσ) (some [])) lf = true) {st' : MachineState}
    (hl : lf.Holds (A.envAt k g st.data) k st')
    (hne : ∀ s, tagOf s = τ → EntryW (A.envAt k g st.data) s → SrcW (g 34) (g 37) (g 33) s → False) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) B (BaseB rt S σ0 m0 a B QB)
      (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  refine edge_step h hS hA hrsA hlabA hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, i, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, j, t, e, hL, hC, hV, hτ, hcf, hsw, h36, h40, h35, h31,
    he, h32, h41, h118, hbef⟩ := hQA σ L g st.data hq
  subst hL
  have hnw : ∀ x ∈ Ld ++ Lf ++ L1, NoWrap x.1 x.2 := fun x hx => (hs'.2.2.1.2 x hx).2.1.2.1
  set g' := gOf (sigmaOf A B lf.S) (A.envAt k g st.data) with hg'
  have gv : ∀ q, g' q = (sv nextσ q).eval (A.envAt k g st.data) := fun q => by rw [hg', gOf_sv hσ]
  have hkp : ∀ q ∈ deltaCG ++ [1034, 1035, 1036, 1002, 1004, 1008], g' q = g q :=
    keepG hσ _ (keepS nextσ (by simp))
  obtain ⟨hC', hV'⟩ := hC.keepV hV (fun q hq => hkp q (mem_keepS hq)) hnw hk
  have hb7 : (A.envAt k g st.data).base 7 = off (g 1035) (48 * e) := by rw [Env.base_eq (region7 hrsA g), h118]
  have hse := entry_loads (env := A.envAt k g st.data) hV.1 he hb7
  have hdiff : (dts bs j t)[e].1 ≠ (uT bs j t).1 := fun heq => hne _ hτ (heq ▸ hse) hsw
  exact ⟨(reg0 (L := Ld ++ Lf ++ L1) hrs).1, (reg0 (L := Ld ++ Lf ++ L1) hrs).2,
    (fun _ hq => by rw [hal] at hq; cases hq), (fun _ hq => by cases hq),
    hQB _ _ _ _ ⟨w, i, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, j, t, e, rfl, hC', hV', hτ,
      hcf.keep fun q hq => hkp q (mem_keepS' hq), by rw [gv 36, gv 39, gv 35]; exact hsw,
      by rw [gv 38]; exact h36, by rw [gv 32, hkp 1035 (by simp)]; exact h40, by rw [gv 37]; exact h35,
      by rw [gv 31]; exact h31, he, by rw [gv 33]; exact h32, by rw [gv 34]; exact h41,
      none_le hbef he hdiff⟩⟩

/-- **Past the last entry** (`A` 2097 or 2113 to 2064): term `t` new. -/
theorem e_end (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {A : Cut2} {τ : Nat}
    {QA : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop}
    (hQA : ∀ σ L g d, QA σ L g d → NextQ τ L g d) (hrsA : A.rs = rsF ++ []) (hlabA : A.labels = labsF)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A (BaseB rt S σ0 m0 a A QA) g st)
    {lf : Leaf} (hok : leafOk A (.edge c2064 7 (some endσ) (some [])) lf = true) {st' : MachineState}
    (hl : lf.Holds (A.envAt k g st.data) k st') (hc : g 31 = BinOp.apply .add .W64 (BitVec.ofNat 64 48) (g 34)) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2064 (BaseB rt S σ0 m0 a c2064 Q2064)
      (gOf (sigmaOf A c2064 lf.S) (A.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrs : c2064.rs = rsF ++ [] := (List.append_nil _).symm
  have hpos : c2064.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c2064.rs.length - 7)).all c2064.born.contains = true := by decide
  have hbd : c2064.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA hlabA hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, i, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, j, t, e, hL, hC, hV, -, hcf, hsw, h38, h32, h37, h31,
    he, -, h34, hle⟩ := hQA σ L g st.data hq
  subst hL
  have hnw : ∀ x ∈ Ld ++ Lf ++ L1, NoWrap x.1 x.2 := fun x hx => (hs'.2.2.1.2 x hx).2.1.2.1
  set g' := gOf (sigmaOf A c2064 lf.S) (A.envAt k g st.data) with hg'
  have gv : ∀ q, g' q = (sv endσ q).eval (A.envAt k g st.data) := fun q => by rw [hg', gOf_sv hσ]
  have hkp : ∀ q ∈ deltaCG ++ [1034, 1035, 1036, 1002, 1004, 1008], g' q = g q :=
    keepG hσ _ (keepS endσ (by simp))
  obtain ⟨hC', hV'⟩ := hC.keepV hV (fun q hq => hkp q (mem_keepS hq)) hnw hk
  have hn : (dts bs j t).size = e + 1 := by
    obtain ⟨⟨hDs, hD48, -, -⟩, -⟩ := hV
    exact end_eq (by omega) he (by rw [← h31, ← h34]; exact hc)
  exact ⟨(reg0 (L := Ld ++ Lf ++ L1) hrs).1, (reg0 (L := Ld ++ Lf ++ L1) hrs).2, (fun _ hq => by cases hq),
    (fun _ hq => by cases hq), ⟨w, i, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, j, t, rfl, hC', hV',
      hcf.keep fun q hq => hkp q (mem_keepS' hq), by rw [gv 33, gv 36, gv 32]; exact hsw,
      by rw [gv 35]; exact h38, by rw [gv 34]; exact h37, fun q hq => hle q hq (by omega)⟩,
    by rw [gv 31, hkp 1035 (by simp)]; exact h32⟩

/-- **The entry after** (`A` 2097 or 2113 to `B` 2102 or 2118): entry `e + 1`. -/
theorem e_step (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {A B : Cut2} {τ : Nat}
    {QA QB : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop}
    (hQA : ∀ σ L g d, QA σ L g d → NextQ τ L g d) (hQB : ∀ σ L g d, SrchQ τ L g d → QB σ L g d)
    (hrsA : A.rs = rsF ++ []) (hlabA : A.labels = labsF) (hrs : B.rs = rsF ++ [(118, 48)])
    (hpos : B.rs.all (0 < ·.2) = true) (hborn : (List.range' 7 (B.rs.length - 7)).all B.born.contains = true)
    (hbd : B.bounds = alignF ++ []) (hal : B.aliases = [(Sym.bin .add .W64 (.var 40) (.var 41), 7, 0)])
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A (BaseB rt S σ0 m0 a A QA) g st)
    {lf : Leaf} (hok : leafOk A (.edge B 7 (some stepσ) (some [])) lf = true) {st' : MachineState}
    (hl : lf.Holds (A.envAt k g st.data) k st') (hc : g 31 ≠ BinOp.apply .add .W64 (BitVec.ofNat 64 48) (g 34)) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) B (BaseB rt S σ0 m0 a B QB)
      (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  refine edge_step h hS hA hrsA hlabA hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, i, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, j, t, e, hL, hC, hV, hτ, hcf, hsw, h38, h32, h37, h31,
    he, h33, h34, hle⟩ := hQA σ L g st.data hq
  subst hL
  have hnw : ∀ x ∈ Ld ++ Lf ++ L1, NoWrap x.1 x.2 := fun x hx => (hs'.2.2.1.2 x hx).2.1.2.1
  set g' := gOf (sigmaOf A B lf.S) (A.envAt k g st.data) with hg'
  have gv : ∀ q, g' q = (sv stepσ q).eval (A.envAt k g st.data) := fun q => by rw [hg', gOf_sv hσ]
  have hkp : ∀ q ∈ deltaCG ++ [1034, 1035, 1036, 1002, 1004, 1008], g' q = g q :=
    keepG hσ _ (keepS stepσ (by simp))
  obtain ⟨hC', hV'⟩ := hC.keepV hV (fun q hq => hkp q (mem_keepS hq)) hnw hk
  obtain ⟨⟨hDs, hD48, -, -⟩, -⟩ := hV
  have he1 : e + 1 < (dts bs j t).size := by
    refine lt_of_le_of_ne he fun hn => hc ?_
    rw [h31, h34, add48 _, hn]
  have g41 : g' 41 = BitVec.ofNat 64 (48 * (e + 1)) := by
    rw [gv 41]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 48) (g 34) = _
    rw [h34, add48 _]
  have g40 : g' 40 = g 1035 := (gv 40).trans h32
  have g118 : g' 118 = g' 40 + g' 41 := by
    rw [gv 118, gv 40, gv 41]
    exact add_eq _ _
  have g118' : g' 118 = off (g' 1035) (48 * (e + 1)) := by rw [g118, g40, g41, hkp 1035 (by simp)]
  have hent := hV'.1.entry (fun x hx => hnw x (by simp [hx])) (e := e + 1) (by rw [hkp 1034 (by simp)]; omega)
  rw [← g118'] at hent
  have hin : InL (Ld ++ Lf ++ L1) (g' 118) 48 := by
    obtain ⟨x, hx, h1, h2⟩ := hent
    exact ⟨x, by simp [hx], h1, h2⟩
  exact ⟨(reg1 hrs hin).1, (reg1 hrs hin).2, alias_add hrs hal g118, (fun _ hq => by cases hq),
    hQB _ _ _ _ ⟨w, i, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, j, t, e + 1, rfl, hC', hV', hτ,
      hcf.keep fun q hq => hkp q (mem_keepS' hq), by rw [gv 34, gv 37, gv 33]; exact hsw,
      by rw [gv 36]; exact h38, by rw [g40, hkp 1035 (by simp)], by rw [gv 35]; exact h37,
      by rw [gv 31]; exact h31, he1,
      by rw [gv 32]; show BinOp.apply .add .W64 (g 33) (BitVec.ofNat 64 1) = _; rw [h33, add1], g41, g118',
      fun q hq hlt => hle q hq (by omega)⟩⟩

/-- **Entry `e` term `t`'s source** (`A` 2102, 2118 or 2057 to 2128). -/
theorem e_found (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {A : Cut2} {τ : Nat}
    {QA : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop}
    (hQA : ∀ σ L g d, QA σ L g d → SrchQ τ L g d) (hrsA : A.rs = rsF ++ [(118, 48)]) (hlabA : A.labels = labsF)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A (BaseB rt S σ0 m0 a A QA) g st)
    {lf : Leaf} (hok : leafOk A (.edge c2128 7 (some foundσ) (some [])) lf = true) {st' : MachineState}
    (hl : lf.Holds (A.envAt k g st.data) k st')
    (hfound : ∀ s s', tagOf s' = τ → EntryW (A.envAt k g st.data) s → SrcW (g 34) (g 37) (g 33) s' → s = s') :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2128 (BaseB rt S σ0 m0 a c2128 Q2128)
      (gOf (sigmaOf A c2128 lf.S) (A.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrs : c2128.rs = rsF ++ [(119, 48)] := rfl
  have hpos : c2128.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c2128.rs.length - 7)).all c2128.born.contains = true := by decide
  have hbd : c2128.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA hlabA hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, i, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, j, t, e, hL, hC, hV, hτ, hcf, hsw, h36, h40, h35, h31,
    he, h32, -, h118, hbef⟩ := hQA σ L g st.data hq
  subst hL
  have hnw : ∀ x ∈ Ld ++ Lf ++ L1, NoWrap x.1 x.2 := fun x hx => (hs'.2.2.1.2 x hx).2.1.2.1
  set g' := gOf (sigmaOf A c2128 lf.S) (A.envAt k g st.data) with hg'
  have gv : ∀ q, g' q = (sv foundσ q).eval (A.envAt k g st.data) := fun q => by rw [hg', gOf_sv hσ]
  have hkp : ∀ q ∈ deltaCG ++ [1034, 1035, 1036, 1002, 1004, 1008], g' q = g q :=
    keepG hσ _ (keepS foundσ (by simp))
  obtain ⟨hC', hV'⟩ := hC.keepV hV (fun q hq => hkp q (mem_keepS hq)) hnw hk
  have hb7 : (A.envAt k g st.data).base 7 = off (g 1035) (48 * e) := by rw [Env.base_eq (region7 hrsA g), h118]
  have hse := entry_loads (env := A.envAt k g st.data) hV.1 he hb7
  obtain ⟨⟨hDs, hD48, -, -⟩, -⟩ := hV
  have g41 : g' 41 = BitVec.ofNat 64 (48 * e) := by
    rw [gv 41]
    exact nbytes3_eval (x := .var 32) (env := A.envAt k g st.data) h32 (by omega)
  have g40 : g' 40 = g 1035 := (gv 40).trans h40
  have g119 : g' 119 = g' 40 + g' 41 := by
    rw [gv 119, gv 40, gv 41]
    exact add_eq _ _
  have g119' : g' 119 = off (g' 1035) (48 * e) := by rw [g119, g40, g41, hkp 1035 (by simp)]
  have hent := hV'.1.entry (fun x hx => hnw x (by simp [hx])) (e := e) (by rw [hkp 1034 (by simp)]; omega)
  rw [← g119'] at hent
  have hin : InL (Ld ++ Lf ++ L1) (g' 119) 48 := by
    obtain ⟨x, hx, h1, h2⟩ := hent
    exact ⟨x, by simp [hx], h1, h2⟩
  exact ⟨(reg1 hrs hin).1, (reg1 hrs hin).2, alias_add hrs rfl g119, (fun _ hq => by cases hq),
    ⟨w, i, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, j, t, e, rfl, hC', hV',
      hcf.keep fun q hq => hkp q (mem_keepS' hq), by rw [gv 32]; exact h36, by rw [g40, hkp 1035 (by simp)],
      by rw [gv 31]; exact h35, he, g41, g119', hfound _ _ hτ hse hsw, hbef⟩⟩

end

end

end ProverAsm.Bus.X64.Balance.Steps
