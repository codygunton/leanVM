module

public import ProverAsm.Bus.X64.Balance.Steps.DeltaSum

/-!
# `prove_balance`'s groups: the delta's loop, its steps

The index's search (2057: its next entry and its end), then each cut of the delta's loop as a step (`step_c2023` to
`step_c2153`): its walk, each leaf the edge its conditions select, or the call (`step_c2069`). A term's source's tag
not 0, 1 or 2 at 2034 is no term's (`no2034`).
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Contract.Bus.Callees (TermAt TermsAt LeafBlockAt)
open ProverAsm.Model.Bus.Leaves (LeafBlock Term Source addTerm swapRemove)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq cmp_eq)
open ProverAsm.Contract.Bus.BalanceCallees (TermGrowOneSpec)

@[expose] public section

variable {bks : List LeafBlock} {i j t e n : Nat}

/-! ## Conditions -/

section
variable [Kraken.Labels] {env : Env}

/-- A 4-byte tag `m` that is `n`. -/
theorem c32_t {m n : Nat} (hv : env.load 7 0 4 = BitVec.ofNat 64 m) (hm : m < 3) (hn : n < 3)
    (h : SBool.eval env (.cmp .eq .W32 (.load 7 0 4) (.lit n)) = true) : m = n := by
  rw [c32 (v := .load 7 0 4) hv hm hn] at h
  exact of_decide_eq_true h

/-- A 4-byte tag `m` not `n`. -/
theorem c32_f {m n : Nat} (hv : env.load 7 0 4 = BitVec.ofNat 64 m) (hm : m < 3) (hn : n < 3)
    (h : SBool.eval env (.cmp .eq .W32 (.load 7 0 4) (.lit n)) = false) : m ≠ n := by
  rw [c32 (v := .load 7 0 4) hv hm hn] at h
  exact of_decide_eq_false h

/-- A 4-byte tag `m` not `n`, by the negated test. -/
theorem c32_ne {m n : Nat} (hv : env.load 7 0 4 = BitVec.ofNat 64 m) (hm : m < 3) (hn : n < 3)
    (h : SBool.eval env (.not (.cmp .eq .W32 (.load 7 0 4) (.lit n))) = true) : m ≠ n :=
  c32_f hv hm hn ((Bool.not_eq_true' _).mp h)

/-- A 4-byte tag `m` that is `n`, by the negated test. -/
theorem c32_eq {m n : Nat} (hv : env.load 7 0 4 = BitVec.ofNat 64 m) (hm : m < 3) (hn : n < 3)
    (h : SBool.eval env (.not (.cmp .eq .W32 (.load 7 0 4) (.lit n))) = false) : m = n :=
  c32_t hv hm hn ((Bool.not_eq_false' _).mp h)

/-- A word XORed with its equal. -/
theorem xz {x y : Sym} (h : y.eval env = x.eval env) :
    (Sym.bin .xor .W64 x y).eval env = (Sym.lit 0).eval env := by
  show BinOp.apply .xor .W64 (x.eval env) (y.eval env) = BitVec.ofNat 64 0
  rw [xor_eq, h, BitVec.xor_self]

/-- Two words whose XOR is zero are equal. -/
theorem xz_inv {x y : Sym} (h : (Sym.bin .xor .W64 x y).eval env = (Sym.lit 0).eval env) :
    x.eval env = y.eval env := by
  have : BinOp.apply .xor .W64 (x.eval env) (y.eval env) = 0#64 := h
  rw [xor_eq] at this
  exact BitVec.xor_eq_zero_iff.mp this

end

/-- The index's tag. -/
theorem tag2 {s : Source} (h : tagOf s = 2) : s = .index := by
  rcases s with _ | _ | _ <;> simp_all [tagOf]

/-- A source's tag is 0, 1 or 2. -/
theorem tagOf_lt (s : Source) : tagOf s < 3 := by
  rcases s with _ | _ | _ <;> simp [tagOf]

/-- A source's words' tag is its tag's. -/
theorem srcW_tag_eq {t a b : BitVec 64} {s : Source} (h : SrcW t a b s) : t = BitVec.ofNat 64 (tagOf s) := by
  rcases s with _ | _ | _ <;> dsimp only [SrcW, tagOf] at h ⊢
  · exact h.1
  · exact h.1
  · exact h

/-- **Two sources equal** whose words are: the tags, the field at `8` unless the index, at `16` for a product. -/
theorem src_eq {s s' : Source} {t a b t' a' b' : BitVec 64} (h : SrcW t a b s) (h' : SrcW t' a' b' s')
    (ht : t = t') (ha : tagOf s ≠ 2 → a = a') (hb : tagOf s = 1 → b = b') : s = s' := by
  rcases s with c | ⟨x, y⟩ | _ <;> rcases s' with c' | ⟨x', y'⟩ | _ <;> dsimp only [SrcW, tagOf] at h h' ha hb <;>
    first
    | (exfalso; have := h.1.symm.trans (ht.trans h'.1); exact absurd (ofNat_inj (by decide) (by decide) this)
        (by decide))
    | (exfalso; have := h.symm.trans (ht.trans h'.1); exact absurd (ofNat_inj (by decide) (by decide) this)
        (by decide))
    | (exfalso; have := h.1.symm.trans (ht.trans h'); exact absurd (ofNat_inj (by decide) (by decide) this)
        (by decide))
    | rw [ofNat_inj h.2.2 h'.2.2 (h.2.1.symm.trans ((ha (by decide)).trans h'.2.1))]
    | rw [ofNat_inj h.2.2.2.1 h'.2.2.2.1 (h.2.1.symm.trans ((ha (by decide)).trans h'.2.1)),
        ofNat_inj h.2.2.2.2 h'.2.2.2.2 (h.2.2.1.symm.trans ((hb rfl).trans h'.2.2.1))]
    | rfl

section
variable [Kraken.Labels] {env : Env}

/-- Entry `e` of source `s` and term `t`'s words of `s`: their words agree. -/
theorem entry_agree {s : Source} (hE : EntryW env s) {t a b : BitVec 64} (hs : SrcW t a b s) :
    env.load 7 0 8 = t ∧ (tagOf s ≠ 2 → env.load 7 8 8 = a) ∧ (tagOf s = 1 → env.load 7 16 8 = b) :=
  srcW_eq hE.1 hs

/-- **The entry the search finds**, by its words: the tag, the field at `8` unless the index, at `16` for a
product, those of term `t`'s source. -/
theorem found_of {τ : Nat} {t a b : BitVec 64} (htg : ∀ s, EntryW env s → tagOf s = τ)
    (ha : τ ≠ 2 → env.load 7 8 8 = a) (hb : τ = 1 → env.load 7 16 8 = b) :
    ∀ s s', tagOf s' = τ → EntryW env s → SrcW t a b s' → s = s' := fun s s' hτ hE hs' => by
  have hτs : tagOf s = τ := htg s hE
  refine src_eq hE.1 hs' ((srcW_tag_eq hE.1).trans ((congrArg _ (hτs.trans hτ.symm)).trans (srcW_tag_eq hs').symm))
    (fun h2 => ha (hτs ▸ h2)) fun h1 => hb (hτs ▸ h1)

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

omit [Host] in
/-- The ghosts `l2057_2057` and `l2057_2064` keep. -/
theorem keep2057 : ∀ σl ∈ ([[(32, .bin .add .W64 (.var 32) (.lit 1)), (41, .bin .add .W64 (.lit 48) (.var 41)),
    (118, .bin .add .W64 (.var 40) (.bin .add .W64 (.lit 48) (.var 41)))],
    [(31, .var 40), (32, .var 33), (33, .var 34), (34, .var 35), (35, .var 36), (36, .var 37)]] :
      List (List (Nat × Sym))),
    ((deltaCG ++ [1034, 1035, 1036, 1002, 1004, 1008]).all fun q => !(σl.map Prod.fst).contains q) = true := by
  decide

/-- **The index's search, entry `e` not the index** (2057 to 2057): entry `e + 1`. -/
theorem e2057_2057 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2057
      (BaseB rt S σ0 m0 a c2057 (Q2057 bks i j t e)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c2057 l2057_2057 lf = true) {st' : MachineState}
    (hl : lf.Holds (c2057.envAt k g st.data) k st')
    (hne : ∀ s, EntryW (c2057.envAt k g st.data) s → tagOf s ≠ 2)
    (hc : g 31 ≠ BinOp.apply .add .W64 (BitVec.ofNat 64 48) (g 41)) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2057 (BaseB rt S σ0 m0 a c2057 (Q2057 bks i j t (e + 1)))
      (gOf (sigmaOf c2057 c2057 lf.S) (c2057.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrs : c2057.rs = rsF ++ [(118, 48)] := rfl
  refine edge_step h hS hA hrs rfl hrs (by decide) (by decide) (List.append_nil _).symm hok hl
    fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, hL, hC, hV, hτ, hcf, hsw, h36, h40, h35, h31,
    he, h32, h41, h118, hbef⟩ := hq
  subst hL
  have hnw : ∀ x ∈ Ld ++ Lf ++ L1, NoWrap x.1 x.2 := fun x hx => (hs'.2.2.1.2 x hx).2.1.2.1
  set g' := gOf (sigmaOf c2057 c2057 lf.S) (c2057.envAt k g st.data) with hg'
  have gv : ∀ q, g' q = (sv [(32, .bin .add .W64 (.var 32) (.lit 1)), (41, .bin .add .W64 (.lit 48) (.var 41)),
      (118, .bin .add .W64 (.var 40) (.bin .add .W64 (.lit 48) (.var 41)))] q).eval (c2057.envAt k g st.data) :=
    fun q => by rw [hg', gOf_sv hσ]
  have hkp : ∀ q ∈ deltaCG ++ [1034, 1035, 1036, 1002, 1004, 1008], g' q = g q := keepG hσ _ (keep2057 _ (by simp))
  have hkq : ∀ q ∈ [31, 33, 34, 35, 36, 37, 40], g' q = g q := keepG hσ _ (by decide)
  obtain ⟨hC', hV'⟩ := hC.keepV hV (fun q hq => hkp q (mem_keepS hq)) hnw hk
  have hb7 : (c2057.envAt k g st.data).base 7 = off (g 1035) (48 * e) := by rw [Env.base_eq (region7 hrs g), h118]
  have hse := entry_loads (env := c2057.envAt k g st.data) hV.1 he hb7
  have hdiff : (dts bs j t)[e].1 ≠ (uT bs j t).1 := fun heq => hne _ hse (by rw [heq]; exact hτ)
  obtain ⟨⟨hDs, hD48, -, -⟩, -⟩ := hV
  have he1 : e + 1 < (dts bs j t).size := by
    refine lt_of_le_of_ne he fun hn => hc ?_
    rw [h31, h41, add48, hn]
  have g41 : g' 41 = BitVec.ofNat 64 (48 * (e + 1)) := by
    rw [gv 41]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 48) (g 41) = _
    rw [h41, add48]
  have g118 : g' 118 = g' 40 + g' 41 := by
    rw [gv 118, gv 41, hkq 40 (by simp)]
    exact add_eq _ _
  have g118' : g' 118 = off (g' 1035) (48 * (e + 1)) := by
    rw [g118, hkq 40 (by simp), h40, g41, hkp 1035 (by simp)]
  have hent := hV'.1.entry (fun x hx => hnw x (by simp [hx])) (e := e + 1) (by rw [hkp 1034 (by simp)]; omega)
  rw [← g118'] at hent
  have hin : InL (Ld ++ Lf ++ L1) (g' 118) 48 := by
    obtain ⟨x, hx, h1, h2⟩ := hent
    exact ⟨x, by simp [hx], h1, h2⟩
  exact ⟨(reg1 hrs hin).1, (reg1 hrs hin).2, alias_add hrs rfl g118, (fun _ hq => by cases hq),
    w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, rfl, hC', hV', hτ,
    hcf.keep fun q hq => hkp q (mem_keepS' hq),
    by rw [hkq 34 (by simp), hkq 37 (by simp), hkq 33 (by simp)]; exact hsw, by rw [hkq 36 (by simp)]; exact h36,
    by rw [hkq 40 (by simp), hkp 1035 (by simp)]; exact h40, by rw [hkq 35 (by simp)]; exact h35,
    by rw [hkq 31 (by simp)]; exact h31, he1,
    by rw [gv 32]; show BinOp.apply .add .W64 (g 32) (BitVec.ofNat 64 1) = _; rw [h32, add1], g41, g118',
    fun q hq hlt => none_le hbef he hdiff q hq (by omega)⟩

/-- **The index's search past the last entry** (2057 to 2064): term `t` new. -/
theorem e2057_2064 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2057
      (BaseB rt S σ0 m0 a c2057 (Q2057 bks i j t e)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c2057 l2057_2064 lf = true) {st' : MachineState}
    (hl : lf.Holds (c2057.envAt k g st.data) k st')
    (hne : ∀ s, EntryW (c2057.envAt k g st.data) s → tagOf s ≠ 2)
    (hc : g 31 = BinOp.apply .add .W64 (BitVec.ofNat 64 48) (g 41)) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2064 (BaseB rt S σ0 m0 a c2064 (Q2064 bks i j t))
      (gOf (sigmaOf c2057 c2064 lf.S) (c2057.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrsA : c2057.rs = rsF ++ [(118, 48)] := rfl
  have hrs : c2064.rs = rsF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA rfl hrs (by decide) (by decide) (List.append_nil _).symm hok hl
    fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, hL, hC, hV, hτ, hcf, hsw, h36, h40, h35, h31,
    he, -, h41, h118, hbef⟩ := hq
  subst hL
  have hnw : ∀ x ∈ Ld ++ Lf ++ L1, NoWrap x.1 x.2 := fun x hx => (hs'.2.2.1.2 x hx).2.1.2.1
  set g' := gOf (sigmaOf c2057 c2064 lf.S) (c2057.envAt k g st.data) with hg'
  have gv : ∀ q, g' q = (sv [(31, .var 40), (32, .var 33), (33, .var 34), (34, .var 35), (35, .var 36),
      (36, .var 37)] q).eval (c2057.envAt k g st.data) := fun q => by rw [hg', gOf_sv hσ]
  have hkp : ∀ q ∈ deltaCG ++ [1034, 1035, 1036, 1002, 1004, 1008], g' q = g q := keepG hσ _ (keep2057 _ (by simp))
  obtain ⟨hC', hV'⟩ := hC.keepV hV (fun q hq => hkp q (mem_keepS hq)) hnw hk
  have hb7 : (c2057.envAt k g st.data).base 7 = off (g 1035) (48 * e) := by rw [Env.base_eq (region7 hrsA g), h118]
  have hse := entry_loads (env := c2057.envAt k g st.data) hV.1 he hb7
  have hdiff : (dts bs j t)[e].1 ≠ (uT bs j t).1 := fun heq => hne _ hse (by rw [heq]; exact hτ)
  obtain ⟨⟨hDs, hD48, -, -⟩, -⟩ := hV
  have hn : (dts bs j t).size = e + 1 := end_eq (by omega) he (by rw [← h31, ← h41]; exact hc)
  exact ⟨(reg0 (L := Ld ++ Lf ++ L1) hrs).1, (reg0 (L := Ld ++ Lf ++ L1) hrs).2, (fun _ hq => by cases hq),
    (fun _ hq => by cases hq), ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, rfl, hC', hV',
      hcf.keep fun q hq => hkp q (mem_keepS' hq), by rw [gv 33, gv 36, gv 32]; exact hsw,
      by rw [gv 35]; exact h36, by rw [gv 34]; exact h35, fun q hq => none_le hbef he hdiff q hq (by omega)⟩,
    by rw [gv 31, hkp 1035 (by simp)]; exact h40⟩

/-! ## The steps -/

/-- **Window `j`'s delta started** (`c2023`): `group[j + 1]` without terms the delta done, else its first term. -/
theorem step_c2023 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2023
      (BaseB rt S σ0 m0 a c2023 (Q2023 bks i j)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2168 (BaseB rt S σ0 m0 a c2168 (Q2168 bks i j)) g st (rtRel σ0.own) ∨
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2034
        (BaseB rt S σ0 m0 a c2034 (Q2034 bks i j 0)) g st (rtRel σ0.own)) st := by
  have hw := w2023_ok
  rw [w2023] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w2023 ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, .inl (e2023_2168 h hS hA h1 hl (c_and_eq (c_eq_t hl.2.1.1)))⟩,
     fun st' hl => .done _ ⟨_, .inr (e2023_2034 h hS hA h2 hl (c_and_ne (c_eq_f hl.2.1.1)))⟩, trivial⟩

/-- **Term `t`** (`c2034`): the delta's terms empty its push, else the search by its source's kind. -/
theorem step_c2034 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2034
      (BaseB rt S σ0 m0 a c2034 (Q2034 bks i j t)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2064 (BaseB rt S σ0 m0 a c2064 (Q2064 bks i j t)) g st (rtRel σ0.own) ∨
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2102
        (BaseB rt S σ0 m0 a c2102 (Q2102 bks i j t 0)) g st (rtRel σ0.own) ∨
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2118
        (BaseB rt S σ0 m0 a c2118 (Q2118 bks i j t 0)) g st (rtRel σ0.own) ∨
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2057
        (BaseB rt S σ0 m0 a c2057 (Q2057 bks i j t 0)) g st (rtRel σ0.own)) st := by
  have hw := w2034_ok
  rw [w2034] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w2034 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, .inl (e2034_2064 h hS hA h1 hl (c_and_eq (c_eq_t hl.2.1.1)))⟩,
     fun st' hl => .done _ ⟨_, .inr
         (.inl (e2034_srch (B := c2102) (τ := 0) h hS hA (by decide) (fun _ _ _ _ h => h) rfl (by decide) (by decide)
         (List.append_nil _).symm rfl h2 hl (c_and_ne (c_eq_f hl.2.1.2.1)) (c_and_eq (c_eq_t hl.2.1.1))))⟩,
     fun st' hl => .done _ ⟨_, .inr
         (.inr (.inl
         (e2034_srch (B := c2118) (τ := 1) h hS hA (by decide) (fun _ _ _ _ h => h) rfl (by decide) (by decide)
         (List.append_nil _).symm rfl h3 hl (c_and_ne (c_eq_f hl.2.1.2.2.1)) (c_eq_t hl.2.1.1))))⟩,
     fun st' hl => (no2034 hA (c_and_ne (c_eq_f hl.2.1.2.2.1)) (c_eq_f hl.2.1.2.1) (c_ne_t hl.2.1.1)).elim,
     fun st' hl => .done _ ⟨_, .inr
         (.inr (.inr
         (e2034_srch (B := c2057) (τ := 2) h hS hA (by decide) (fun _ _ _ _ h => h) rfl (by decide) (by decide)
         (List.append_nil _).symm rfl h5 hl (c_and_ne (c_eq_f hl.2.1.2.2.2.1)) (c_ne_f hl.2.1.1))))⟩, trivial⟩

/-- **The index's search** (`c2057`): entry `e` the index, the next entry, or past the last. -/
theorem step_c2057 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2057
      (BaseB rt S σ0 m0 a c2057 (Q2057 bks i j t e)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2128
        (BaseB rt S σ0 m0 a c2128 (Q2128 bks i j t e)) g st (rtRel σ0.own) ∨
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2057
        (BaseB rt S σ0 m0 a c2057 (Q2057 bks i j t (e + 1))) g st (rtRel σ0.own) ∨
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2064
        (BaseB rt S σ0 m0 a c2064 (Q2064 bks i j t)) g st (rtRel σ0.own)) st := by
  have hw := w2057_ok
  rw [w2057] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2, h3⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w2057 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, .inl
        (e_found (A := c2057) (τ := 2) h hS (fun _ _ _ _ h => h) rfl rfl hA h1 hl
        (found_of (fun s hE => c32_t hE.2 (tagOf_lt _) (by decide) hl.2.1.1) (fun h2 => absurd rfl h2)
        (fun h1 => absurd h1 (by decide))))⟩,
     fun st' hl => .done _ ⟨_, .inr
         (.inl (e2057_2057 h hS hA h2 hl (fun s hE => c32_f hE.2 (tagOf_lt _) (by decide) hl.2.1.2.1)
         (c_ne_t hl.2.1.1)))⟩,
     fun st' hl => .done _ ⟨_, .inr
         (.inr (e2057_2064 h hS hA h3 hl (fun s hE => c32_f hE.2 (tagOf_lt _) (by decide) hl.2.1.2.1)
         (c_ne_f hl.2.1.1)))⟩, trivial⟩

/-- **The push of term `t`** (`c2064`): with room its slot, else `grow_one`. -/
theorem step_c2064 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2064
      (BaseB rt S σ0 m0 a c2064 (Q2064 bks i j t)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2075 (BaseB rt S σ0 m0 a c2075 (Q2075 bks i j t)) g st (rtRel σ0.own) ∨
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2069
        (BaseB rt S σ0 m0 a c2069 (Q2069 bks i j t)) g st (rtRel σ0.own)) st := by
  have hw := w2064_ok
  rw [w2064] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w2064 ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, .inl (e2064_2075 h hS hA h1 hl (c_ne_t hl.2.1.1))⟩,
     fun st' hl => .done _ ⟨_, .inr (e2064_2069 h hS hA h2 hl (c_ne_f hl.2.1.1))⟩, trivial⟩

/-- **`grow_one` on the delta's full `Vec`** (`c2069`): after it, room for term `t`, or a stop. -/
theorem step_c2069 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hgrow : TermGrowOneSpec rt Sr)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2069
      (BaseB rt S σ0 m0 a c2069 (Q2069 bks i j t)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => (∃ g, At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2070
      (BaseB rt S σ0 m0 a c2070 (Q2070 bks i j t)) g st (rtRel σ0.own)) ∨ AtStop st) st := by
  have hw := w2069_ok
  rw [w2069] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w2069 ⟨rfl, trivial⟩
    ⟨fun st' hl => e2069_2070 h hSr hgrow hA h1 hl rfl, trivial⟩

/-- **After `grow_one`** (`c2070`). -/
theorem step_c2070 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2070
      (BaseB rt S σ0 m0 a c2070 (Q2070 bks i j t)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2075
        (BaseB rt S σ0 m0 a c2075 (Q2075 bks i j t)) g st (rtRel σ0.own)) st := by
  have hw := w2070_ok
  rw [w2070] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w2070 ⟨trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, e2070_2075 h hS hA h1 hl⟩, trivial⟩

/-- **Term `t`'s slot** (`c2075`). -/
theorem step_c2075 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2075
      (BaseB rt S σ0 m0 a c2075 (Q2075 bks i j t)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2085
        (BaseB rt S σ0 m0 a c2085 (Q2085 bks i j t)) g st (rtRel σ0.own)) st := by
  have hw := w2075_ok
  rw [w2075] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w2075 ⟨trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, e2075_2085 h hS hA h1 hl⟩, trivial⟩

/-- **Term `t` added** (`c2085`). -/
theorem step_c2085 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2085
      (BaseB rt S σ0 m0 a c2085 (Q2085 bks i j t)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2087
        (BaseB rt S σ0 m0 a c2087 (Q2087 bks i j t)) g st (rtRel σ0.own)) st := by
  have hw := w2085_ok
  rw [w2085] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w2085 ⟨trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, e2085_2087 h hS hA h1 hl⟩, trivial⟩

/-- **The count stored** (`c2087`): the next term, or past the last the delta done. -/
theorem step_c2087 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2087
      (BaseB rt S σ0 m0 a c2087 (Q2087 bks i j t)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2034
        (BaseB rt S σ0 m0 a c2034 (Q2034 bks i j (t + 1))) g st (rtRel σ0.own) ∨
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2168
        (BaseB rt S σ0 m0 a c2168 (Q2168 bks i j)) g st (rtRel σ0.own)) st := by
  have hw := w2087_ok
  rw [w2087] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w2087 ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, .inl (e2087_2034 h hS hA h1 hl (c_ne_t hl.2.1.1))⟩,
     fun st' hl => .done _ ⟨_, .inr (e2087_2168 h hS hA h2 hl (c_ne_f hl.2.1.1))⟩, trivial⟩

/-- **Entry `e` not the source** (`c2097`): past the last the push, else the entry after. -/
theorem step_c2097 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2097
      (BaseB rt S σ0 m0 a c2097 (Q2097 bks i j t e)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2064 (BaseB rt S σ0 m0 a c2064 (Q2064 bks i j t)) g st (rtRel σ0.own) ∨
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2102
        (BaseB rt S σ0 m0 a c2102 (Q2102 bks i j t (e + 1))) g st (rtRel σ0.own)) st := by
  have hw := w2097_ok
  rw [w2097] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w2097 ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, .inl
        (e_end (A := c2097) h hS (fun _ _ _ _ h => h) (List.append_nil _).symm rfl hA h1 hl (c_eq_t hl.2.1.1))⟩,
     fun st' hl => .done _ ⟨_, .inr
         (e_step (A := c2097) (B := c2102) h hS (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (List.append_nil _).symm rfl
         rfl (by decide) (by decide) (List.append_nil _).symm rfl hA h2 hl (c_eq_f hl.2.1.1))⟩, trivial⟩

/-- **Entry `e` not the source** (`c2113`): past the last the push, else the entry after. -/
theorem step_c2113 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2113
      (BaseB rt S σ0 m0 a c2113 (Q2113 bks i j t e)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2064 (BaseB rt S σ0 m0 a c2064 (Q2064 bks i j t)) g st (rtRel σ0.own) ∨
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2118
        (BaseB rt S σ0 m0 a c2118 (Q2118 bks i j t (e + 1))) g st (rtRel σ0.own)) st := by
  have hw := w2113_ok
  rw [w2113] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w2113 ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, .inl
        (e_end (A := c2113) h hS (fun _ _ _ _ h => h) (List.append_nil _).symm rfl hA h1 hl (c_eq_t hl.2.1.1))⟩,
     fun st' hl => .done _ ⟨_, .inr
         (e_step (A := c2113) (B := c2118) h hS (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (List.append_nil _).symm rfl
         rfl (by decide) (by decide) (List.append_nil _).symm rfl hA h2 hl (c_eq_f hl.2.1.1))⟩, trivial⟩

/-- **A column's search, entry `e`** (`c2102`): not the source the next, else found. -/
theorem step_c2102 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2102
      (BaseB rt S σ0 m0 a c2102 (Q2102 bks i j t e)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2097
        (BaseB rt S σ0 m0 a c2097 (Q2097 bks i j t e)) g st (rtRel σ0.own) ∨
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2128
        (BaseB rt S σ0 m0 a c2128 (Q2128 bks i j t e)) g st (rtRel σ0.own)) st := by
  have hw := w2102_ok
  rw [w2102] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2, h3⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w2102 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, .inl
        (e_next (A := c2102) (B := c2097) h hS (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) rfl rfl
        (List.append_nil _).symm (by decide) (by decide) (List.append_nil _).symm rfl hA h1 hl
        (fun s hτ hE _ => c_ne_t hl.2.1.1 ((srcW_tag_eq hE.1).trans (by rw [hτ]; rfl))))⟩,
     fun st' hl => .done _ ⟨_, .inl
         (e_next (A := c2102) (B := c2097) h hS (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) rfl rfl
         (List.append_nil _).symm (by decide) (by decide) (List.append_nil _).symm rfl hA h2 hl
         (fun s hτ hE hs => c_ne_t hl.2.1.1 ((entry_agree hE hs).2.1 (by rw [hτ]; decide))))⟩,
     fun st' hl => .done _ ⟨_, .inr
         (e_found (A := c2102) (τ := 0) h hS (fun _ _ _ _ h => h) rfl rfl hA h3 hl
         (found_of (fun s hE => tag_of_srcW hE.1 (c_ne_f hl.2.1.2.1) (by decide)) (fun _ => c_ne_f hl.2.1.1)
         (fun h1 => absurd h1 (by decide))))⟩, trivial⟩

/-- **A product's search, entry `e`** (`c2118`): not the source the next, else found. -/
theorem step_c2118 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2118
      (BaseB rt S σ0 m0 a c2118 (Q2118 bks i j t e)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2113
        (BaseB rt S σ0 m0 a c2113 (Q2113 bks i j t e)) g st (rtRel σ0.own) ∨
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2128
        (BaseB rt S σ0 m0 a c2128 (Q2128 bks i j t e)) g st (rtRel σ0.own)) st := by
  have hw := w2118_ok
  rw [w2118] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2, h3, h4⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w2118 ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, .inl
        (e_next (A := c2118) (B := c2113) h hS (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) rfl rfl
        (List.append_nil _).symm (by decide) (by decide) (List.append_nil _).symm rfl hA h1 hl
        (fun s hτ hE _ => c32_ne hE.2 (tagOf_lt _) (by decide) hl.2.1.1 hτ))⟩,
     fun st' hl => .done _ ⟨_, .inl
         (e_next (A := c2118) (B := c2113) h hS (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) rfl rfl
         (List.append_nil _).symm (by decide) (by decide) (List.append_nil _).symm rfl hA h2 hl
         (fun s hτ hE hs => c_ne_t hl.2.1.1 ((entry_agree hE hs).2.1 (by rw [hτ]; decide))))⟩,
     fun st' hl => .done _ ⟨_, .inl
         (e_next (A := c2118) (B := c2113) h hS (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) rfl rfl
         (List.append_nil _).symm (by decide) (by decide) (List.append_nil _).symm rfl hA h3 hl
         (fun s hτ hE hs => c_ne_t hl.2.1.1 ((entry_agree hE hs).2.2 hτ)))⟩,
     fun st' hl => .done _ ⟨_, .inr
         (e_found (A := c2118) (τ := 1) h hS (fun _ _ _ _ h => h) rfl rfl hA h4 hl
         (found_of (fun s hE => c32_eq hE.2 (tagOf_lt _) (by decide) hl.2.1.2.2.1) (fun _ => c_ne_f hl.2.1.2.1)
         (fun _ => c_ne_f hl.2.1.1)))⟩, trivial⟩

/-- **Entry `e` found** (`c2128`): the sum not zero the count, else `swap_remove`. -/
theorem step_c2128 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2128
      (BaseB rt S σ0 m0 a c2128 (Q2128 bks i j t e)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2087 (BaseB rt S σ0 m0 a c2087 (Q2087 bks i j t)) g st (rtRel σ0.own) ∨
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2151
        (BaseB rt S σ0 m0 a c2151 (Q2151 bks i j t e)) g st (rtRel σ0.own)) st := by
  have hw := w2128_ok
  rw [w2128] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2, h3, h4⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w2128 ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, .inl
        (e2128_2087 h hS hA h1 hl ⟨0, by decide, fun he => c_ne_t hl.2.1.1
        (xz (x := .var 1004) (y := .load 7 24 8) he)⟩)⟩,
     fun st' hl => .done _ ⟨_, .inl (e2128_2087 h hS hA h2 hl ⟨1, by decide, c_ne_t hl.2.1.1⟩)⟩,
     fun st' hl => .done _ ⟨_, .inl (e2128_2087 h hS hA h3 hl ⟨2, by decide, c_ne_t hl.2.1.1⟩)⟩,
     fun st' hl => .done _ ⟨_, .inr
         (e2128_2151 h hS hA h4 hl fun q hq => by interval_cases q; exacts
         [(xz_inv (c_ne_f hl.2.1.2.2.1)).symm, c_ne_f hl.2.1.2.1, c_ne_f hl.2.1.1])⟩, trivial⟩

/-- **`swap_remove(e)`** (`c2151`). -/
theorem step_c2151 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2151
      (BaseB rt S σ0 m0 a c2151 (Q2151 bks i j t e)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2153
        (BaseB rt S σ0 m0 a c2153 (Q2153 bks i j t e)) g st (rtRel σ0.own)) st := by
  have hw := w2151_ok
  rw [w2151] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w2151 ⟨trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, e2151_2153 h hS hA h1 hl⟩, trivial⟩

/-- **The last entry read** (`c2153`). -/
theorem step_c2153 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2153
      (BaseB rt S σ0 m0 a c2153 (Q2153 bks i j t e)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2085
        (BaseB rt S σ0 m0 a c2085 (Q2085 bks i j t)) g st (rtRel σ0.own)) st := by
  have hw := w2153_ok
  rw [w2153] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w2153 ⟨trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, e2153_2085 h hS hA h1 hl⟩, trivial⟩

end

end

end ProverAsm.Bus.X64.Balance.Steps
