module

public import ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm.Loop

/-!
# `leaf::add_term`: the search for the term's source

`entry_step`: an empty `Vec` to `push`, else the loop of the term's source's kind (`Index` `li`, `Prod`
`lp`, `Col` `lc`) at element `0`. `li_step`, `lp_step`, `lc_step`: element `j` of the source, to
`found`; else the next element, or `push` past the last (`LoopOut`).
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

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {ts : Array Term} {t : Term}
  {tp : BitVec 64} {cap : Nat} {m0 : MachineData}

/-- Where a loop's step goes: `found`, `push`, or the loop's next element. -/
def LoopOut (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (ts : Array Term) (t : Term)
    (tp : BitVec 64) (cap : Nat) (A : Cut2) (tag : Nat) (g : Nat → BitVec 64) (st' : MachineState) : Prop :=
  (∃ g', AtA k m0 σ0 S tp cap found (PFound rt σ0 m0 ts t tp cap) g' st') ∨
    (∃ g', AtA k m0 σ0 S tp cap push (PPush rt σ0 m0 ts t tp cap) g' st') ∨
    ∃ g', AtA k m0 σ0 S tp cap A (PLoop rt σ0 m0 ts t tp cap tag) g' st' ∧
      (g' 26).toNat = (g 26).toNat + 1 ∧ (g 26).toNat < ts.size

/-! ## The entry -/

/-- The term's fields. -/
theorem t_fields (hpre : AddTermPre rt S σ0 ts t tp cap m0) :
    (∀ {i}, t.1 = .col i → (E0 k m0).load 2 8 8 = BitVec.ofNat 64 i ∧ i < 2 ^ 64) ∧
      ∀ {i i'}, t.1 = .prod i i' → (E0 k m0).load 2 8 8 = BitVec.ofNat 64 i ∧
        (E0 k m0).load 2 16 8 = BitVec.ofNat 64 i' ∧ i < 2 ^ 64 ∧ i' < 2 ^ 64 := by
  have hb2 : (E0 k m0).regions[2]? = some (reg m0 .rsi, 48) := by rw [e0_regions]; rfl
  have ht : TermAt m0.dmem (reg m0 .rsi) t := hpre.2.2.2.2.2.1
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · have := TermAt.col ht hc
    exact ⟨load_usize hb2 this, this.1⟩
  · have := TermAt.prod ht hc
    exact ⟨load_usize hb2 this.1, load_usize hb2 this.2, this.1.1, this.2.1⟩

/-- **`Before` at the entry's leaf**, its ghosts the `Vec`'s and the coefficient's. -/
theorem entry_before (hS : 32 ≤ S) (hpre : AddTermPre rt S σ0 ts t tp cap m0) {st' : MachineState}
    {Sy : SState} (hm : Match (E0 k m0) Sy st'.data) (hw : writesWithin Sy frameLim = true)
    {g' : Nat → BitVec 64} (hv : VecG ts tp cap g') (hc : CoefG t g') :
    Before rt σ0 m0 ts t tp cap g' st'.data := by
  have hA := entry_at (k := k) hpre hS
  refine ⟨hm.df.trans hpre.1, rtIn_frame hS hpre hA rfl hm hw (by decide) (rtIn0 hpre),
    same0_leaf hS hpre hA rfl hm hw (by decide) (SameOutside.refl _ _), hv, hc⟩

/-- The `Vec`'s and the coefficient's ghosts as the entry's edges give them. -/
theorem entry_vecG (hpre : AddTermPre rt S σ0 ts t tp cap m0) {σ : List (Nat × Sym)}
    (h18 : sv σ 18 = .load 1 8 8) (h19 : sv σ 19 = .load 1 16 8) (h20 : sv σ 20 = .load 1 0 8) :
    VecG ts tp cap (gOf σ (E0 k m0)) := by
  obtain ⟨l0, l8, l16, -, -⟩ := entry_loads (k := k) hpre
  refine ⟨?_, ?_, ?_⟩
  · show (sv σ 18).eval _ = _; rw [h18]; exact l8
  · show (sv σ 19).eval _ = _; rw [h19]; exact l16
  · show (sv σ 20).eval _ = _; rw [h20]; exact l0

theorem entry_coefG (hpre : AddTermPre rt S σ0 ts t tp cap m0) {σ : List (Nat × Sym)}
    (h21 : sv σ 21 = .load 2 24 8) (h22 : sv σ 22 = .load 2 32 8) (h23 : sv σ 23 = .load 2 40 8) :
    CoefG t (gOf σ (E0 k m0)) := by
  obtain ⟨-, -, -, -, ll⟩ := entry_loads (k := k) hpre
  refine ⟨?_, ?_, ?_⟩
  · show (sv σ 21).eval _ = _; rw [h21]; exact ll 0 (by decide)
  · show (sv σ 22).eval _ = _; rw [h22]; exact ll 1 (by decide)
  · show (sv σ 23).eval _ = _; rw [h23]; exact ll 2 (by decide)

/-- At a loop from the entry: element `0`, its address, `48 · len`. -/
theorem entry_loop (hpre : AddTermPre rt S σ0 ts t tp cap m0) (fs : List (Nat × Sym)) (hn : ts.size ≠ 0) :
    ∃ j < ts.size, gOf (σLoop fs) (E0 k m0) 26 = BitVec.ofNat 64 j ∧
      gOf (σLoop fs) (E0 k m0) 27 = BitVec.ofNat 64 (48 * j) ∧
      gOf (σLoop fs) (E0 k m0) 28 = tp + BitVec.ofNat 64 (48 * j) ∧
      gOf (σLoop fs) (E0 k m0) 29 = BitVec.ofNat 64 (48 * ts.size) ∧ NoneBefore ts t j := by
  obtain ⟨-, l8, l16, -, -⟩ := entry_loads (k := k) hpre
  have hL := len_bound hpre
  refine ⟨0, by omega, rfl, rfl, ?_, ?_, fun i _ h => absurd h (Nat.not_lt_zero _)⟩
  · show (E0 k m0).load 1 8 8 = _
    rw [l8, show 48 * 0 = 0 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  · show BinOp.apply .add .W64 (BinOp.apply .shl .W64 ((E0 k m0).load 1 16 8) (BitVec.ofNat 64 4))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 ((E0 k m0).load 1 16 8) (BitVec.ofNat 64 4))
        (BitVec.ofNat 64 2)) = _
    rw [add64, mul64, shl4, r9_val, l16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **From the entry**: an empty `Vec` to `push`, else the loop of the term's source's kind. -/
theorem entry_step (hp : Placed code k) (hS : 32 ≤ S) (hpre : AddTermPre rt S σ0 ts t tp cap m0) :
    Eventually (step1 Host.exe) (fun st' => ∃ j', j' < 4 ∧ ∃ g',
      AtA k m0 σ0 S tp cap (node j') (fact rt σ0 m0 ts t tp cap S j') g' st') ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) hpre hS
  obtain ⟨-, -, l16, l2, -⟩ := entry_loads (k := k) hpre
  have hL := len_bound hpre
  have htl := tagOf_lt t.1
  obtain ⟨tf1, tf2⟩ := t_fields (k := k) hpre
  have hl16 : (Sym.load 1 16 8).eval (E0 k m0) = BitVec.ofNat 64 ts.size := l16
  have hl2 : (Sym.load 2 0 8).eval (E0 k m0) = BitVec.ofNat 64 (tagOf t.1) := l2
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wEntry
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- an empty `Vec`: `push`
    have h0 := testv hc.1 hl16 (by omega)
    simp only [decide_eq_true_eq] at h0
    have hP : PPush rt σ0 m0 ts t tp cap (gOf σEP (E0 k m0)) st'.data :=
      ⟨entry_before hS hpre hm (ww_of_edge entry_push) (entry_vecG hpre rfl rfl rfl)
        (entry_coefG hpre rfl rfl rfl), fun i hi => absurd hi (by omega)⟩
    have h3 : AtA k m0 σ0 S tp cap push (PPush rt σ0 m0 ts t tp cap) (gOf σEP (E0 k m0)) st' :=
      hA.next (B := push) hm hpc entry_push (fresh2_none (by decide))
        (fun q hq => by cases hq) (fun q hq => by cases hq)
        (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) entry_cov_push h)) .inr) hP
    exact .done _ ⟨3, by decide, _, h3⟩
  · -- `Col`
    have h0 := testv hc.2.1 hl16 (by omega)
    have ht := testv hc.1 hl2 (by omega)
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h0 ht
    obtain ⟨i, hi⟩ := (src_of_tag t.1).1 ht
    obtain ⟨j, hj, e26, e27, e28, e29, hn⟩ := entry_loop (k := k) hpre [(24, .load 2 8 8)] h0
    have hP : PLoop rt σ0 m0 ts t tp cap 0 (gOf (σLoop [(24, .load 2 8 8)]) (E0 k m0)) st'.data :=
      ⟨entry_before hS hpre hm (ww_of_edge entry_lc) (entry_vecG hpre rfl rfl rfl)
        (entry_coefG hpre rfl rfl rfl), ht, by unfold SrcG; rw [hi]; exact (tf1 hi).1,
        j, hj, e26, e27, e28, e29, hn⟩
    have h' : AtA k m0 σ0 S tp cap lc (PLoop rt σ0 m0 ts t tp cap 0) (gOf (σLoop [(24, .load 2 8 8)]) (E0 k m0)) st' :=
      loop_at (B := lc) hS hpre hA hm hpc entry_lc entry_cov_lc rfl (by decide) rfl rfl hP
    exact .done _ ⟨2, by decide, _, h'⟩
  · -- `Prod`
    have h0 := testv hc.2.2.1 hl16 (by omega)
    have ht := cmpv hc.1 hl2 rfl (by omega) (by decide)
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h0 ht
    obtain ⟨i, i', hi⟩ := (src_of_tag t.1).2.1 ht
    obtain ⟨j, hj, e26, e27, e28, e29, hn⟩ :=
      entry_loop (k := k) hpre [(24, .load 2 8 8), (25, .load 2 16 8)] h0
    have hP : PLoop rt σ0 m0 ts t tp cap 1 (gOf (σLoop [(24, .load 2 8 8), (25, .load 2 16 8)]) (E0 k m0)) st'.data :=
      ⟨entry_before hS hpre hm (ww_of_edge entry_lp) (entry_vecG hpre rfl rfl rfl)
        (entry_coefG hpre rfl rfl rfl), ht, by unfold SrcG; rw [hi]; exact ⟨(tf2 hi).1, (tf2 hi).2.1⟩,
        j, hj, e26, e27, e28, e29, hn⟩
    have h' : AtA k m0 σ0 S tp cap lp (PLoop rt σ0 m0 ts t tp cap 1) (gOf (σLoop [(24, .load 2 8 8), (25, .load 2 16 8)]) (E0 k m0)) st' :=
      loop_at (B := lp) hS hpre hA hm hpc entry_lp entry_cov_lp rfl (by decide) rfl rfl hP
    exact .done _ ⟨1, by decide, _, h'⟩
  · -- no source of a fourth kind
    have t2 := ncmpv hc.1 hl2 rfl (by omega) (by decide)
    have t1 := cmpv hc.2.1 hl2 rfl (by omega) (by decide)
    have t0 := testv hc.2.2.1 hl2 (by omega)
    simp only [Bool.not_true, decide_eq_false_iff_not] at t2 t1 t0
    omega
  · -- `Index`
    have h0 := testv hc.2.2.2.1 hl16 (by omega)
    have ht := ncmpv hc.1 hl2 rfl (by omega) (by decide)
    simp only [Bool.not_false, decide_eq_true_eq, decide_eq_false_iff_not] at h0 ht
    obtain ⟨j, hj, e26, e27, e28, e29, hn⟩ := entry_loop (k := k) hpre [] h0
    have hP : PLoop rt σ0 m0 ts t tp cap 2 (gOf (σLoop []) (E0 k m0)) st'.data :=
      ⟨entry_before hS hpre hm (ww_of_edge entry_li) (entry_vecG hpre rfl rfl rfl)
        (entry_coefG hpre rfl rfl rfl), ht, by unfold SrcG; rw [(src_of_tag _).2.2 ht]; trivial,
        j, hj, e26, e27, e28, e29, hn⟩
    have h' : AtA k m0 σ0 S tp cap li (PLoop rt σ0 m0 ts t tp cap 2) (gOf (σLoop []) (E0 k m0)) st' :=
      loop_at (B := li) hS hpre hA hm hpc entry_li entry_cov_li rfl (by decide) rfl rfl hP
    exact .done _ ⟨0, by decide, _, h'⟩

/-! ## The loops -/

/-- A loop's element `j` and the comparison of its successor with the length. -/
theorem loop_facts (hpre : AddTermPre rt S σ0 ts t tp cap m0) {A : Cut2} {tag : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k m0 σ0 S tp cap A (PLoop rt σ0 m0 ts t tp cap tag) g st) :
    ∃ j, j < ts.size ∧ (g 26).toNat = j ∧
      (∀ j', j' < ts.size → g 26 = BitVec.ofNat 64 j' → j' = j) ∧
      (Sym.var 29).eval (A.envAt k g st.data) = BitVec.ofNat 64 (48 * ts.size) ∧
      (Sym.bin .add .W64 (.lit 48) (.var 27)).eval (A.envAt k g st.data) = BitVec.ofNat 64 (48 * (j + 1)) ∧
      g 28 = tp + BitVec.ofNat 64 (48 * j) := by
  obtain ⟨-, -, -, j, hj, e26, e27, e28, e29, -⟩ := hA.p
  have hL := len_bound hpre
  refine ⟨j, hj, by rw [e26, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
    fun j' hj' e => ofNat_inj (by omega) (by omega) (e.symm.trans e26), e29, ?_, e28⟩
  show BinOp.apply .add .W64 (BitVec.ofNat 64 48) (g 27) = _
  rw [add64, e27, off48]

/-- **`Index`'s loop**. -/
theorem li_step (hp : Placed code k) (hS : 32 ≤ S) (hpre : AddTermPre rt S σ0 ts t tp cap m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k m0 σ0 S tp cap li (PLoop rt σ0 m0 ts t tp cap 2) g st) :
    Eventually (step1 Host.exe) (LoopOut k rt S σ0 m0 ts t tp cap li 2 g) st := by
  have htag := hA.p.2.1
  have hL := len_bound hpre
  obtain ⟨j, hj, h26, hJ, hv29, hv27, e28⟩ := loop_facts hpre hA
  obtain ⟨-, hL4, -, -, -⟩ := loop_loads hS hpre hA rfl hj e28
  have miss : ts[j].1 ≠ t.1 → ∀ j' (hj' : j' < ts.size), g 26 = BitVec.ofNat 64 j' → ts[j'].1 ≠ t.1 :=
    fun h j' hj' e => by obtain rfl := hJ j' hj' e; exact h
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wI ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have ht := cmpt hc.1 hL4 (by decide)
    simp only [decide_eq_true_eq] at ht
    exact .done _ (.inl ⟨_, to_found hS hpre hA rfl hm hpc li_found li_cov_found fun j' hj' e => by
      obtain rfl := hJ j' hj' e
      rw [(src_of_tag _).2.2 ht, (src_of_tag _).2.2 htag]⟩)
  · have ht := cmpt hc.2.1 hL4 (by decide)
    have hl := ncmpv hc.1 hv29 hv27 (by omega) (by omega)
    simp only [decide_eq_false_iff_not, Bool.not_true] at ht hl
    obtain ⟨hA', h1, h2⟩ := to_back hS hpre hA rfl (by decide) rfl rfl hm hpc li_back li_cov_back
      (miss (ne_of_tag (by rw [htag]; exact ht))) (by omega)
    exact .done _ (.inr (.inr ⟨_, hA', h1, h2⟩))
  · have ht := cmpt hc.2.1 hL4 (by decide)
    have hl := ncmpv hc.1 hv29 hv27 (by omega) (by omega)
    simp only [decide_eq_false_iff_not, Bool.not_false, decide_eq_true_eq] at ht hl
    exact .done _ (.inr (.inl ⟨_, to_push hS hpre hA rfl hm hpc li_push li_cov_push
      (miss (ne_of_tag (by rw [htag]; exact ht))) (by omega)⟩))

/-- **`Prod`'s loop**. -/
theorem lp_step (hp : Placed code k) (hS : 32 ≤ S) (hpre : AddTermPre rt S σ0 ts t tp cap m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k m0 σ0 S tp cap lp (PLoop rt σ0 m0 ts t tp cap 1) g st) :
    Eventually (step1 Host.exe) (LoopOut k rt S σ0 m0 ts t tp cap lp 1 g) st := by
  obtain ⟨-, htag, hsrc, -⟩ := hA.p
  have hL := len_bound hpre
  obtain ⟨j, hj, h26, hJ, hv29, hv27, e28⟩ := loop_facts hpre hA
  obtain ⟨hT, hL4, -, -, hLp⟩ := loop_loads hS hpre hA rfl hj e28
  obtain ⟨a, b, hab⟩ := (src_of_tag t.1).2.1 htag
  obtain ⟨-, -, ha, hb⟩ := (t_fields (k := k) hpre).2 hab
  have hsrc' : g 24 = BitVec.ofNat 64 a ∧ g 25 = BitVec.ofNat 64 b := by
    unfold SrcG at hsrc; rw [hab] at hsrc; exact hsrc
  have miss : ts[j].1 ≠ t.1 → ∀ j' (hj' : j' < ts.size), g 26 = BitVec.ofNat 64 j' → ts[j'].1 ≠ t.1 :=
    fun h j' hj' e => by obtain rfl := hJ j' hj' e; exact h
  -- an element of kind `Prod`, its fields against the term's
  have fields : tagOf ts[j].1 = 1 → ∃ i i', ts[j].1 = .prod i i' ∧
      (Sym.load 3 8 8).eval (lp.envAt k g st.data) = BitVec.ofNat 64 i ∧
      (Sym.load 3 16 8).eval (lp.envAt k g st.data) = BitVec.ofNat 64 i' ∧ i < 2 ^ 64 ∧ i' < 2 ^ 64 :=
    fun h1 => by
      obtain ⟨i, i', hii⟩ := (src_of_tag _).2.1 h1
      have hf := TermAt.prod hT hii
      exact ⟨i, i', hii, (hLp hii).1, (hLp hii).2, hf.1.1, hf.2.1⟩
  have hv24 : (Sym.var 24).eval (lp.envAt k g st.data) = BitVec.ofNat 64 a := hsrc'.1
  have hv25 : (Sym.var 25).eval (lp.envAt k g st.data) = BitVec.ofNat 64 b := hsrc'.2
  have toPush : ∀ {st' : MachineState}, Match (lp.envAt k g st.data) wP.S0 st'.data →
      st'.pc = Host.addrOf (k + 32) → ts[j].1 ≠ t.1 → ts.size = j + 1 →
      Eventually (step1 Host.exe) (LoopOut k rt S σ0 m0 ts t tp cap lp 1 g) st' := fun hm hpc hne hl =>
    .done _ (.inr (.inl ⟨_, to_push hS hpre hA rfl hm hpc lp_push lp_cov_push (miss hne) (by omega)⟩))
  have toBack : ∀ {st' : MachineState}, Match (lp.envAt k g st.data) wP.S0 st'.data →
      st'.pc = Host.addrOf (k + 62) → ts[j].1 ≠ t.1 → ts.size ≠ j + 1 →
      Eventually (step1 Host.exe) (LoopOut k rt S σ0 m0 ts t tp cap lp 1 g) st' := fun hm hpc hne hl => by
    obtain ⟨hA', h1, h2⟩ := to_back hS hpre hA rfl (by decide) rfl rfl hm hpc lp_back lp_cov_back (miss hne)
      (by omega)
    exact .done _ (.inr (.inr ⟨_, hA', h1, h2⟩))
  have last : ∀ {c : Bool}, (SBool.cmp .eq .W64 (.var 29) (.bin .add .W64 (.lit 48) (.var 27))).eval
      (lp.envAt k g st.data) = c → (ts.size = j + 1 ↔ c = true) := fun h => by
    have := cmpv h hv29 hv27 (by omega) (by omega)
    rw [← this, decide_eq_true_iff]; omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wP
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- another kind, the last
    have ht := ncmpt hc.2.1 hL4 (by decide)
    simp only [Bool.not_true, decide_eq_false_iff_not] at ht
    exact toPush hm hpc (ne_of_tag (by rw [htag]; exact ht)) ((last hc.1).mpr rfl)
  · have ht := ncmpt hc.2.1 hL4 (by decide)
    simp only [Bool.not_true, decide_eq_false_iff_not] at ht
    exact toBack hm hpc (ne_of_tag (by rw [htag]; exact ht)) fun h => by cases (last hc.1).mp h
  · -- its first field differs, the last
    have ht := ncmpt hc.2.2.1 hL4 (by decide)
    simp only [Bool.not_false, decide_eq_true_eq] at ht
    obtain ⟨i, i', hii, l8, -, hi, -⟩ := fields ht
    have hf := ncmpv hc.2.1 l8 hv24 hi ha
    simp only [Bool.not_true, decide_eq_false_iff_not] at hf
    exact toPush hm hpc (by rw [hii, hab]; exact prod_ne (.inl hf)) ((last hc.1).mpr rfl)
  · have ht := ncmpt hc.2.2.1 hL4 (by decide)
    simp only [Bool.not_false, decide_eq_true_eq] at ht
    obtain ⟨i, i', hii, l8, -, hi, -⟩ := fields ht
    have hf := ncmpv hc.2.1 l8 hv24 hi ha
    simp only [Bool.not_true, decide_eq_false_iff_not] at hf
    exact toBack hm hpc (by rw [hii, hab]; exact prod_ne (.inl hf)) fun h => by cases (last hc.1).mp h
  · -- its second field differs, the last
    have ht := ncmpt hc.2.2.2.1 hL4 (by decide)
    simp only [Bool.not_false, decide_eq_true_eq] at ht
    obtain ⟨i, i', hii, -, l16, -, hi'⟩ := fields ht
    have hf := ncmpv hc.2.1 l16 hv25 hi' hb
    simp only [Bool.not_true, decide_eq_false_iff_not] at hf
    exact toPush hm hpc (by rw [hii, hab]; exact prod_ne (.inr hf)) ((last hc.1).mpr rfl)
  · have ht := ncmpt hc.2.2.2.1 hL4 (by decide)
    simp only [Bool.not_false, decide_eq_true_eq] at ht
    obtain ⟨i, i', hii, -, l16, -, hi'⟩ := fields ht
    have hf := ncmpv hc.2.1 l16 hv25 hi' hb
    simp only [Bool.not_true, decide_eq_false_iff_not] at hf
    exact toBack hm hpc (by rw [hii, hab]; exact prod_ne (.inr hf)) fun h => by cases (last hc.1).mp h
  · -- the term's source: found
    have ht := ncmpt hc.2.2.1 hL4 (by decide)
    simp only [Bool.not_false, decide_eq_true_eq] at ht
    obtain ⟨i, i', hii, l8, l16, hi, hi'⟩ := fields ht
    have h1 := ncmpv hc.2.1 l8 hv24 hi ha
    have h2 := ncmpv hc.1 l16 hv25 hi' hb
    simp only [Bool.not_false, decide_eq_true_eq] at h1 h2
    exact .done _ (.inl ⟨_, to_found hS hpre hA rfl hm hpc lp_found lp_cov_found fun j' hj' e => by
      obtain rfl := hJ j' hj' e
      rw [hii, hab, h1, h2]⟩)

/-- **`Col`'s loop**. -/
theorem lc_step (hp : Placed code k) (hS : 32 ≤ S) (hpre : AddTermPre rt S σ0 ts t tp cap m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k m0 σ0 S tp cap lc (PLoop rt σ0 m0 ts t tp cap 0) g st) :
    Eventually (step1 Host.exe) (LoopOut k rt S σ0 m0 ts t tp cap lc 0 g) st := by
  obtain ⟨-, htag, hsrc, -⟩ := hA.p
  have hL := len_bound hpre
  obtain ⟨j, hj, h26, hJ, hv29, hv27, e28⟩ := loop_facts hpre hA
  obtain ⟨hT, -, hL8, hLc, -⟩ := loop_loads hS hpre hA rfl hj e28
  obtain ⟨a, ha'⟩ := (src_of_tag t.1).1 htag
  have ha := ((t_fields (k := k) hpre).1 ha').2
  have hv24 : (Sym.var 24).eval (lc.envAt k g st.data) = BitVec.ofNat 64 a := by
    unfold SrcG at hsrc; rw [ha'] at hsrc; exact hsrc
  have htl := tagOf_lt ts[j].1
  have miss : ts[j].1 ≠ t.1 → ∀ j' (hj' : j' < ts.size), g 26 = BitVec.ofNat 64 j' → ts[j'].1 ≠ t.1 :=
    fun h j' hj' e => by obtain rfl := hJ j' hj' e; exact h
  have field : tagOf ts[j].1 = 0 → ∃ i, ts[j].1 = .col i ∧
      (Sym.load 3 8 8).eval (lc.envAt k g st.data) = BitVec.ofNat 64 i ∧ i < 2 ^ 64 := fun h0 => by
    obtain ⟨i, hi⟩ := (src_of_tag _).1 h0
    exact ⟨i, hi, hLc hi, (TermAt.col hT hi).1⟩
  have toPush : ∀ {st' : MachineState}, Match (lc.envAt k g st.data) wC.S0 st'.data →
      st'.pc = Host.addrOf (k + 32) → ts[j].1 ≠ t.1 → ts.size = j + 1 →
      Eventually (step1 Host.exe) (LoopOut k rt S σ0 m0 ts t tp cap lc 0 g) st' := fun hm hpc hne hl =>
    .done _ (.inr (.inl ⟨_, to_push hS hpre hA rfl hm hpc lc_push lc_cov_push (miss hne) (by omega)⟩))
  have toBack : ∀ {st' : MachineState}, Match (lc.envAt k g st.data) wC.S0 st'.data →
      st'.pc = Host.addrOf (k + 80) → ts[j].1 ≠ t.1 → ts.size ≠ j + 1 →
      Eventually (step1 Host.exe) (LoopOut k rt S σ0 m0 ts t tp cap lc 0 g) st' := fun hm hpc hne hl => by
    obtain ⟨hA', h1, h2⟩ := to_back hS hpre hA rfl (by decide) rfl rfl hm hpc lc_back lc_cov_back (miss hne)
      (by omega)
    exact .done _ (.inr (.inr ⟨_, hA', h1, h2⟩))
  have last : ∀ {c : Bool}, (SBool.cmp .eq .W64 (.var 29) (.bin .add .W64 (.lit 48) (.var 27))).eval
      (lc.envAt k g st.data) = c → (ts.size = j + 1 ↔ c = true) := fun h => by
    have := cmpv h hv29 hv27 (by omega) (by omega)
    rw [← this, decide_eq_true_iff]; omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wC
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have ht := ncmpv hc.2.1 hL8 rfl (by omega) (by decide)
    simp only [Bool.not_true, decide_eq_false_iff_not] at ht
    exact toPush hm hpc (ne_of_tag (by rw [htag]; exact ht)) ((last hc.1).mpr rfl)
  · have ht := ncmpv hc.2.1 hL8 rfl (by omega) (by decide)
    simp only [Bool.not_true, decide_eq_false_iff_not] at ht
    exact toBack hm hpc (ne_of_tag (by rw [htag]; exact ht)) fun h => by cases (last hc.1).mp h
  · have ht := ncmpv hc.2.2.1 hL8 rfl (by omega) (by decide)
    simp only [Bool.not_false, decide_eq_true_eq] at ht
    obtain ⟨i, hi, l8, hib⟩ := field ht
    have hf := ncmpv hc.2.1 l8 hv24 hib ha
    simp only [Bool.not_true, decide_eq_false_iff_not] at hf
    exact toPush hm hpc (by rw [hi, ha']; exact col_ne hf) ((last hc.1).mpr rfl)
  · have ht := ncmpv hc.2.2.1 hL8 rfl (by omega) (by decide)
    simp only [Bool.not_false, decide_eq_true_eq] at ht
    obtain ⟨i, hi, l8, hib⟩ := field ht
    have hf := ncmpv hc.2.1 l8 hv24 hib ha
    simp only [Bool.not_true, decide_eq_false_iff_not] at hf
    exact toBack hm hpc (by rw [hi, ha']; exact col_ne hf) fun h => by cases (last hc.1).mp h
  · have ht := ncmpv hc.2.1 hL8 rfl (by omega) (by decide)
    simp only [Bool.not_false, decide_eq_true_eq] at ht
    obtain ⟨i, hi, l8, hib⟩ := field ht
    have hf := ncmpv hc.1 l8 hv24 hib ha
    simp only [Bool.not_false, decide_eq_true_eq] at hf
    exact .done _ (.inl ⟨_, to_found hS hpre hA rfl hm hpc lc_found lc_cov_found fun j' hj' e => by
      obtain rfl := hJ j' hj' e
      rw [hi, ha', hf]⟩)

end

end

end ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm
