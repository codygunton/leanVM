module

public import ProverAsm.Bus.X64.Balance.Steps.DeltaPush

/-!
# `prove_balance`'s groups: the delta's loop, its push and its next term

- `e2064_2075`, `e2070_2075`: term `t`'s slot, the `Vec` with room (after `grow_one` at 2070).
- `e2064_2069`: the `Vec` full, `grow_one` next; `e2069_2070`: `grow_one` (`grown_stepB`).
- `e2085_2087`: the count stored.
- `e2087_2034`: the next term; `e2087_2168`: past the last, the delta done.
- `e2057_2057`, `e2057_2064`: the index's search's next entry and its end.
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Contract.Bus.Callees (TermAt TermsAt LeafBlockAt)
open ProverAsm.Model.Bus.Leaves (LeafBlock Term Source addTerm swapRemove)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq)
open ProverAsm.Contract.Bus.BalanceCallees (TermGrowOneSpec termGrowOneLabel)
open ProverAsm.Statement.RawVec (GrowOnePreFor GrowOnePostFor)
open ProverAsm.Statement.TranscriptTier (VecHdr)

@[expose] public section

variable {bks : List LeafBlock} {i j t e n : Nat}

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

omit [Host] in
/-- The ghosts the push's edges keep. -/
theorem keepP : ∀ σl ∈ [[(41, nbytes3 (.var 34)), (40, .var 31), (31, .var 32), (32, .var 33), (33, .var 34),
    (34, .var 35), (35, .var 36), (119, .bin .add .W64 (.var 31) (nbytes3 (.var 34)))],
    [(41, nbytes3 (.var 33)), (40, .var 1035), (119, .bin .add .W64 (.var 1035) (nbytes3 (.var 33)))],
    [(31, .ptr 0 280)], [(117, .bin .add .W64 (.lit 48) (.var 33))]],
    ((deltaCG ++ [1034, 1035, 1036, 1002, 1004, 1008]).all fun q => !(σl.map Prod.fst).contains q) = true := by
  decide

/-- **Term `t`'s slot** (`NewQ 34 32 35 31 33` with room, to 2075): region 7 the slot past the entries. -/
theorem to2075 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {A : Cut2}
    {QA : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A (BaseB rt S σ0 m0 a A QA) g st (rtRel σ0.own))
    (hrsA : A.rs = rsF ++ []) (hlabA : A.labels = labsF) {σl : List (Nat × Sym)}
    (hkσ : ((deltaCG ++ [1034, 1035, 1036, 1002, 1004, 1008]).all fun q => !(σl.map Prod.fst).contains q) = true)
    {lf : Leaf} (hok : leafOk A (.edge c2075 7 (some σl) (some [])) lf = true) {st' : MachineState}
    (hl : lf.Holds (A.envAt k g st.data) k st')
    (hq : ∀ σ L, QA σ L g st.data → ∃ pa pt p8 p16 pn, NewQ bks i j t pa pt p8 p16 pn L g st.data ∧
      (g pn).toNat < (g 1034).toNat ∧
      (∀ q ∈ [(34, pa), (32, pt), (35, p8), (31, p16), (33, pn)],
        gOf (sigmaOf A c2075 lf.S) (A.envAt k g st.data) q.1 = g q.2) ∧
      gOf (sigmaOf A c2075 lf.S) (A.envAt k g st.data) 40 = g 1035 ∧
      gOf (sigmaOf A c2075 lf.S) (A.envAt k g st.data) 41 = BitVec.ofNat 64 (48 * (g pn).toNat) ∧
      gOf (sigmaOf A c2075 lf.S) (A.envAt k g st.data) 119 =
        gOf (sigmaOf A c2075 lf.S) (A.envAt k g st.data) 40 + gOf (sigmaOf A c2075 lf.S) (A.envAt k g st.data) 41) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2075 (BaseB rt S σ0 m0 a c2075 (Q2075 bks i j t))
      (gOf (sigmaOf A c2075 lf.S) (A.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrs : c2075.rs = rsF ++ [(119, 48)] := rfl
  refine edge_step h hS hA hrsA hlabA hrs (by decide) (by decide) (List.append_nil _).symm hok hl
    fun σ L hs' hreg hQ => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨pa, pt, p8, p16, pn, ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, hL, hC, hV, hcf, hsw, hpa,
    hpn, hnew⟩, hlt, hgs, g40, g41, g119⟩ := hq σ L hQ
  subst hL
  have hnw : ∀ x ∈ Ld ++ Lf ++ L1, NoWrap x.1 x.2 := fun x hx => (hs'.2.2.1.2 x hx).2.1.2.1
  set g' := gOf (sigmaOf A c2075 lf.S) (A.envAt k g st.data) with hg'
  have hkp : ∀ q ∈ deltaCG ++ [1034, 1035, 1036, 1002, 1004, 1008], g' q = g q := keepG hσ _ hkσ
  obtain ⟨hC', hV'⟩ := hC.keepV hV (fun q hq => hkp q (mem_keepS hq)) hnw hk
  have e : ∀ x y, (x, y) ∈ [(34, pa), (32, pt), (35, p8), (31, p16), (33, pn)] → g' x = g y := fun x y hxy =>
    hgs (x, y) hxy
  have h33 : g' 33 = BitVec.ofNat 64 (dts bs j t).size := (e 33 pn (by simp)).trans hpn
  have hn64 : (dts bs j t).size < 2 ^ 64 := by have := hV.1.2.1; have := hV.1.1; omega
  have hn : (g' 33).toNat = (dts bs j t).size := by rw [h33, toNat_ofNat_lt hn64]
  have hlt' : (dts bs j t).size < (g 1034).toNat := by rw [← hn, e 33 pn (by simp)]; exact hlt
  have g119' : g' 119 = off (g' 1035) (48 * (g' 33).toNat) := by
    rw [g119, g40, g41, hkp 1035 (by simp), e 33 pn (by simp)]
  have hent := hV'.1.entry (fun x hx => hnw x (by simp [hx])) (e := (dts bs j t).size)
    (by rw [hkp 1034 (by simp)]; exact hlt')
  rw [← hn, ← g119'] at hent
  have hin : InL (Ld ++ Lf ++ L1) (g' 119) 48 := by
    obtain ⟨x, hx, h1, h2⟩ := hent
    exact ⟨x, by simp [hx], h1, h2⟩
  refine ⟨(reg1 hrs hin).1, (reg1 hrs hin).2, alias_add hrs rfl g119, (fun _ hq => by cases hq),
    ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, rfl, hC', hV',
      hcf.keep fun q hq => hkp q (mem_keepS' hq), ?_, (e 34 pa (by simp)).trans hpa, h33, hnew⟩,
    by rw [hn, hkp 1034 (by simp)]; exact hlt', g40.trans (hkp 1035 (by simp)).symm,
    by rw [g41, e 33 pn (by simp)], g119'⟩
  rw [e 32 pt (by simp), e 35 p8 (by simp), e 31 p16 (by simp)]
  exact hsw

/-- **The `Vec` with room** (2064 to 2075): term `t`'s slot. -/
theorem e2064_2075 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2064
      (BaseB rt S σ0 m0 a c2064 (Q2064 bks i j t)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c2064 l2064_2075 lf = true) {st' : MachineState}
    (hl : lf.Holds (c2064.envAt k g st.data) k st') (hne : g 34 ≠ g 1034) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2075 (BaseB rt S σ0 m0 a c2075 (Q2075 bks i j t))
      (gOf (sigmaOf c2064 c2075 lf.S) (c2064.envAt k g st.data)) st' (rtRel σ0.own) := by
  have hσ := leafOk_edge_sigma hok
  have gv : ∀ q, gOf (sigmaOf c2064 c2075 lf.S) (c2064.envAt k g st.data) q = (sv [(41, nbytes3 (.var 34)),
      (40, .var 31), (31, .var 32), (32, .var 33), (33, .var 34), (34, .var 35), (35, .var 36),
      (119, .bin .add .W64 (.var 31) (nbytes3 (.var 34)))] q).eval (c2064.envAt k g st.data) := fun q => by
    rw [gOf_sv hσ]
  refine to2075 h hS hA (List.append_nil _).symm rfl (keepP _ (by simp)) hok hl fun σ L hq => ?_
  obtain ⟨hN, h31⟩ := hq
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, hL, hC, hV, hcf, hsw, h35, h34, hnew⟩ := hN
  have hle := hV.1.1
  have hn64 : (dts bs j t).size < 2 ^ 64 := by have := hV.1.2.1; omega
  have hn : (g 34).toNat = (dts bs j t).size := by rw [h34, toNat_ofNat_lt hn64]
  refine ⟨35, 33, 36, 32, 34, ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, hL, hC, hV, hcf, hsw, h35,
    h34, hnew⟩, ?_, ?_, by rw [gv 40]; exact h31, ?_, by rw [gv 119, gv 40, gv 41]; exact add_eq _ _⟩
  · rw [hn]
    refine lt_of_le_of_ne hle fun he => hne ?_
    rw [h34, he, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> exact gv _
  · rw [gv 41, hn]
    exact nbytes3_eval (x := .var 34) (env := c2064.envAt k g st.data) h34 (by have := hV.1.2.1; omega)

/-- **After `grow_one`** (2070 to 2075): term `t`'s slot. -/
theorem e2070_2075 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2070
      (BaseB rt S σ0 m0 a c2070 (Q2070 bks i j t)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c2070 l2070_2075 lf = true) {st' : MachineState}
    (hl : lf.Holds (c2070.envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2075 (BaseB rt S σ0 m0 a c2075 (Q2075 bks i j t))
      (gOf (sigmaOf c2070 c2075 lf.S) (c2070.envAt k g st.data)) st' (rtRel σ0.own) := by
  have hσ := leafOk_edge_sigma hok
  have gv : ∀ q, gOf (sigmaOf c2070 c2075 lf.S) (c2070.envAt k g st.data) q = (sv [(41, nbytes3 (.var 33)),
      (40, .var 1035), (119, .bin .add .W64 (.var 1035) (nbytes3 (.var 33)))] q).eval (c2070.envAt k g st.data) :=
    fun q => by rw [gOf_sv hσ]
  refine to2075 h hS hA (List.append_nil _).symm rfl (keepP _ (by simp)) hok hl fun σ L hq => ?_
  obtain ⟨hN, hlt⟩ := hq
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, hL, hC, hV, hcf, hsw, h34, h33, hnew⟩ := hN
  have hn64 : (dts bs j t).size < 2 ^ 64 := by have := hV.1.2.1; have := hV.1.1; omega
  have hn : (g 33).toNat = (dts bs j t).size := by rw [h33, toNat_ofNat_lt hn64]
  refine ⟨34, 32, 35, 31, 33, ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, hL, hC, hV, hcf, hsw, h34,
    h33, hnew⟩, hlt, ?_, gv 40, ?_, by rw [gv 119, gv 40, gv 41]; exact add_eq _ _⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> exact gv _
  · rw [gv 41, hn]
    exact nbytes3_eval (x := .var 33) (env := c2070.envAt k g st.data) h33 (by have := hV.1.2.1; omega)

omit [Host] in
/-- `NewQ` where the ghosts it reads and the blocks' bytes are kept. -/
theorem NewQ.keep {pa pt p8 p16 pn : Nat} {L : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64}
    {d d' : MachineData} (hN : NewQ bks i j t pa pt p8 p16 pn L g d)
    (hg : ∀ q ∈ deltaCG ++ [1034, 1035, 1036, 1002, 1004, 1008, pa, pt, p8, p16, pn], g' q = g q)
    (hnw : ∀ x ∈ L, NoWrap x.1 x.2) (hk : ∀ q, InBlk L q → d'.dmem.get? q = d.dmem.get? q) :
    NewQ bks i j t pa pt p8 p16 pn L g' d' := by
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, rfl, hC, hV, hcf, hsw, hpa, hpn, hnew⟩ := hN
  have hg' : ∀ q ∈ deltaCG ++ [1034, 1035, 1036], g' q = g q := fun q hq => hg q (by
    rcases List.mem_append.mp hq with h | h
    · exact List.mem_append_left _ h
    · apply List.mem_append_right
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      omega)
  obtain ⟨hC', hV'⟩ := hC.keepV hV hg' hnw hk
  have e : ∀ q ∈ [pa, pt, p8, p16, pn], g' q = g q := fun q hq => hg q (List.mem_append_right _ (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
    omega))
  refine ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, rfl, hC', hV',
    hcf.keep fun q hq => hg q (by simp at hq ⊢; omega), ?_, (e pa (by simp)).trans hpa, (e pn (by simp)).trans hpn,
    hnew⟩
  rw [e pt (by simp), e p8 (by simp), e p16 (by simp)]
  exact hsw

/-- **The `Vec` full** (2064 to 2069): `grow_one(&vec.buf)` next. -/
theorem e2064_2069 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2064
      (BaseB rt S σ0 m0 a c2064 (Q2064 bks i j t)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c2064 l2064_2069 lf = true) {st' : MachineState}
    (hl : lf.Holds (c2064.envAt k g st.data) k st') (heq : g 34 = g 1034) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2069 (BaseB rt S σ0 m0 a c2069 (Q2069 bks i j t))
      (gOf (sigmaOf c2064 c2069 lf.S) (c2064.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrs : c2069.rs = rsF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA (List.append_nil _).symm rfl hrs (by decide) (by decide) (List.append_nil _).symm hok hl
    fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨hN, -⟩ := hq
  set g' := gOf (sigmaOf c2064 c2069 lf.S) (c2064.envAt k g st.data) with hg'
  have hkp : ∀ q, q ≠ 31 → g' q = g q := fun q hq => by
    rw [hg', gOf_sv hσ]
    exact sv_eval_of (fun x hx he => by simp at hx; rw [hx] at he; exact hq he.symm) _
  have hb0 : (c2064.envAt k g st.data).regions[0]? = some (g 17, fsz + 72) := rfl
  have g31 : g' 31 = g 17 + BitVec.ofNat 64 280 := by
    rw [hg', hσ]
    show (c2064.envAt k g st.data).base 0 + BitVec.ofInt 64 280 = _
    rw [Env.base_eq hb0]
    rfl
  exact ⟨(reg0 (L := L) hrs).1, (reg0 (L := L) hrs).2, (fun _ hq => by cases hq), (fun _ hq => by cases hq),
    hN.keep (fun q hq => hkp q (by simp [deltaCG, winCG, gsG', gctxG] at hq ⊢; omega))
      (fun x hx => (hs'.2.2.1.2 x hx).2.1.2.1) hk,
    by rw [g31, hkp 17 (by decide)],
    by rw [hkp 1034 (by decide), hkp 34 (by decide)]; exact heq.symm⟩

omit [Host] in
/-- **The delta's block** of capacity `c` and buffer `tp`: the `Vec`'s, none for capacity 0. -/
theorem deltaT_block {Ld : List (BitVec 64 × Nat)} {d : DataMem} {tp c : BitVec 64} {ts : Array Term}
    (h : DeltaT Ld d tp c.toNat ts) : Ld = VecHdr.block ⟨c, tp⟩ 48 := by
  obtain ⟨-, -, ⟨h0, rfl, -⟩ | ⟨hpos, rfl, -⟩, -⟩ := h
  · have hc : c = 0 := BitVec.eq_of_toNat_eq h0
    subst hc
    simp [VecHdr.block]
  · rw [block_pos fun hc => by subst hc; exact Nat.lt_irrefl 0 hpos]

/-- **`grow_one(&vec.buf)`** (2069 to 2070), the delta's `Vec` full, of capacity 0 (the buffer dangling) or a block:
after it, room for term `t` (`grown_stepB`), or a stop. -/
theorem e2069_2070 (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S)
    (hgrow : TermGrowOneSpec rt Sr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2069
      (BaseB rt S σ0 m0 a c2069 (Q2069 bks i j t)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c2069 l2069_2070 lf = true) {st1 : MachineState}
    (hl : lf.Holds (c2069.envAt k g st.data) k st1) (hstop : lf.stop = .call termGrowOneLabel 2070) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2070
      (BaseB rt S σ0 m0 a c2070 (Q2070 bks i j t)) g' st2 (rtRel σ0.own)) ∨ AtStop st2) st1 := by
  have hσ := leafOk_call_sigma rfl hok
  obtain ⟨-, -, -, -, -, -, -, h31, -⟩ := hA.p
  have hrdi : reg st1.data .rdi = g 17 + BitVec.ofNat 64 280 :=
    (hl.1.regs .rdi _ (leafOk_call_arg hok List.mem_cons_self)).trans h31
  -- no `CapacityOverflow`: the delta holds at most the two blocks' terms, `2 ^ 40` each
  have hfits : GrowOneFitsB 48 8 ⟨g 1034, g 1035⟩ := by
    obtain ⟨-, -, -, L, -, -, ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, -, hC, -, -, -, -, hpn, -⟩, -,
      h34⟩ := hA.p
    have hT := hC.1.1.terms_le
    have hj1 := hC.1.2.2.2.2.1
    have ht := hC.2.2.2.1
    have hd := dts_size_le bs j t
    have h0 := hT j (by omega)
    have h1 := hT (j + 1) hj1
    exact growOneFitsB_of (by show (g 1034).toNat = (dts bs j t).size; rw [h34, hpn, toNat_ofNat_lt (by omega)])
      (by omega)
  refine grown_stepB (sz := 48) (align := 8) (o := 280) (gc := 1034) (gp := 1035)
    (Pre := fun σ hd => GrowOnePreFor 48 rt Sr σ hd) (Post := fun σ hd => GrowOnePostFor 48 8 rt Sr σ hd)
    (Fits := fun hd _ => GrowOneFitsB 48 8 hd) h hSr (fun σ hd => SpecOrStop.inB (hgrow σ hd) _)
    hA (List.append_nil _).symm rfl (by decide) (by decide) (by decide) (by decide) (by decide) hok hl hstop rfl rfl
    rfl rfl rfl rfl (List.append_nil _).symm (List.append_nil _).symm rfl
    (fun σ L hq => ?_) hrdi hfits
    (fun σ hdf hrt hraw h63 hbl hdis hno hgot => ⟨hdf, hrt, hraw, h63, hbl, hdis, hno, hgot⟩)
    (fun σ d2 hq => GrownPost.mono (fun c (hc : c = max (2 * (g 1034).toNat) 4) => by
      rw [hc]
      rcases Nat.lt_or_ge (g 1034).toNat 4 with h4 | h4
      · exact Nat.lt_of_lt_of_le h4 (Nat.le_max_right _ _)
      · exact Nat.lt_of_lt_of_le (by omega) (Nat.le_max_left _ _)) hq) ?_
  · obtain ⟨⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, hL, -, hV, -⟩, -⟩ := hq
    intro x hx
    rw [hL, ← deltaT_block hV.1] at *
    exact List.mem_append_left _ (List.mem_append_left _ hx)
  intro st2 σ σ' L h' hq hs2 hkeep hkB hroom hcap' hby hmap hnwL hnwN hal g1034 g1035
  obtain ⟨⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, hL, hC, hV, hcf, hsw, hpa, hpn, hnew⟩, -, h34⟩ := hq
  have hrest : (VecHdr.block ⟨g 1034, g 1035⟩ 48).foldl List.erase L = Lf ++ L1 := by
    rw [hL, deltaT_block hV.1, List.append_assoc, VecHdr.block_foldl_erase]
  rw [hrest] at hs2 hkeep ⊢
  simp only [CallB.ghosts] at g1034 g1035 ⊢
  rw [hσ] at g1034 g1035 ⊢
  set g' := gC [(31, .var 32), (32, .var 33), (33, .var 34), (34, .var 35), (35, .var 36)] []
    [(0, 280, 1034), (0, 288, 1035)] (c2069.envAt k g st.data) st2.data with hg'
  -- the ghosts: `σ` moves 32 to 36 down by one, the call sets 1034 and 1035, the others kept
  have gs : g' 31 = g 32 ∧ g' 32 = g 33 ∧ g' 33 = g 34 ∧ g' 34 = g 35 ∧ g' 35 = g 36 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hkp : ∀ q ∈ deltaCG ++ [1036, 1002, 1004, 1008], g' q = g q := fun q hq => by
    have hne : 35 < q ∧ q ≠ 1034 ∧ q ≠ 1035 := by
      simp only [deltaCG, winCG, gsG', gctxG, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      omega
    have hnone : ([(0, 280, 1034), (0, 288, 1035)] : List (Nat × Nat × Nat)).find? (fun x => x.2.2 == q) = none := by
      simp only [List.find?, beq_false_of_ne (Ne.symm hne.2.1), beq_false_of_ne (Ne.symm hne.2.2)]
    rw [hg']
    unfold gC
    rw [hnone]
    refine sv_eval_of (fun x hx => ?_) _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  -- the old terms moved to the new block
  have hsz : (g 1034).toNat = (dts bs j t).size := by
    have := hV.1.1
    have := (g 1034).isLt
    rw [h34, hpn, toNat_ofNat_lt (by omega)]
  have hD1 := hV.1.keep (fun x hx => hnwL x (by rw [hL]; simp [hx]))
    fun q hq => hkB q (by rw [hL]; exact InBlk.of_append_left (InBlk.of_append_left hq))
  have hmov : Moved st1.data.dmem (g 1035) st2.data.dmem h'.ptr (48 * (dts bs j t).size) := by
    rw [← hsz]
    exact moved_of_bytes hby hmap
  have hmem : (h'.ptr, 48 * h'.cap.toNat) ∈ σ'.live := (hs2.2.2.1.2 _ List.mem_cons_self).2.2
  have hptr0 : h'.ptr ≠ 0 := (hs2.1.2.1.1.2.2 _ hmem).2.2.1
  have hnwf : ∀ x ∈ Lf, NoWrap x.1 x.2 := fun x hx => (hs2.2.2.1.2 x (by simp [hx])).2.1.2.1
  have hcap64 := h'.cap.isLt
  refine ⟨⟨w, Ln, ns, p, ks, cap, xs, bs, tq, [(h'.ptr, 48 * h'.cap.toNat)], Lf, L1, rfl,
    hC.keep (fun q hq => hkp q (List.mem_append_left _ hq)) hnwf
      (fun q hq => hkeep q (InBlk.of_append_right hq)) (fun q hq => hkeep q (InBlk.of_append_left hq)),
    ⟨?_, (hkp 1036 (by simp)).trans hV.2⟩, hcf.keep fun q hq => hkp q (List.mem_append_right _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      omega)), by rw [gs.2.1, gs.2.2.2.2, gs.1]; exact hsw, gs.2.2.2.1.trans hpa, gs.2.2.1.trans hpn, hnew⟩, ?_⟩
  · rw [g1035, g1034, toNat_ofNat_lt hcap64]
    exact ⟨by omega, by omega, .inr ⟨by omega, rfl, hptr0, hal⟩, termbuf_move hD1.2.2.2 hmov⟩
  · rw [gs.2.2.1, g1034, hpn, toNat_ofNat_lt hcap64, toNat_ofNat_lt (by have := hV.1.1; omega)]
    omega

/-- **The count stored** (2085 to 2087). -/
theorem e2085_2087 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2085
      (BaseB rt S σ0 m0 a c2085 (Q2085 bks i j t)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c2085 l2085_2087 lf = true) {st' : MachineState}
    (hl : lf.Holds (c2085.envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2087 (BaseB rt S σ0 m0 a c2087 (Q2087 bks i j t))
      (gOf (sigmaOf c2085 c2087 lf.S) (c2085.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrs : c2087.rs = rsF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA (List.append_nil _).symm rfl hrs (by decide) (by decide) (List.append_nil _).symm hok hl
    fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, hL, hC, hD, h31, h32, h33⟩ := hq
  subst hL
  set g' := gOf (sigmaOf c2085 c2087 lf.S) (c2085.envAt k g st.data) with hg'
  have hkp : ∀ q, q ≠ 1036 → g' q = g q := fun q hq => by
    rw [hg', gOf_sv hσ]
    exact sv_eval_of (fun x hx he => by simp at hx; rw [hx] at he; exact hq he.symm) _
  have g36 : g' 1036 = g 32 := by rw [hg', hσ]; rfl
  have hnw : ∀ x ∈ Ld ++ Lf ++ L1, NoWrap x.1 x.2 := fun x hx => (hs'.2.2.1.2 x hx).2.1.2.1
  obtain ⟨hC', hD'⟩ := hC.keepT hD (fun q hq => hkp q (by simp [deltaCG, winCG, gsG', gctxG] at hq ⊢; omega)) hnw hk
  exact ⟨(reg0 (L := Ld ++ Lf ++ L1) hrs).1, (reg0 (L := Ld ++ Lf ++ L1) hrs).2, (fun _ hq => by cases hq),
      (fun _ hq => by cases hq),
    w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, rfl, hC', ⟨hD', g36.trans h32⟩,
    by rw [hkp 31 (by decide), hkp 1035 (by decide)]; exact h31, by rw [hkp 32 (by decide), g36],
    by rw [hkp 33 (by decide)]; exact h33⟩

/-- **The next term** (2087 to 2034): term `t + 1`. -/
theorem e2087_2034 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2087
      (BaseB rt S σ0 m0 a c2087 (Q2087 bks i j t)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c2087 l2087_2034 lf = true) {st' : MachineState}
    (hl : lf.Holds (c2087.envAt k g st.data) k st')
    (hne : BinOp.apply .add .W64 (BitVec.ofNat 64 48) (g 33) ≠ g 1001) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2034 (BaseB rt S σ0 m0 a c2034 (Q2034 bks i j (t + 1)))
      (gOf (sigmaOf c2087 c2034 lf.S) (c2087.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrs : c2034.rs = rsF ++ [(117, 48)] := rfl
  refine edge_step h hS hA (List.append_nil _).symm rfl hrs (by decide) (by decide) (List.append_nil _).symm hok hl
    fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, hL, hC, hV, h31, h32, h33⟩ := hq
  subst hL
  set g' := gOf (sigmaOf c2087 c2034 lf.S) (c2087.envAt k g st.data) with hg'
  have hkp : ∀ q, q ≠ 117 → g' q = g q := fun q hq => by
    rw [hg', gOf_sv hσ]
    exact sv_eval_of (fun x hx he => by simp at hx; rw [hx] at he; exact hq he.symm) _
  have hnw : ∀ x ∈ Ld ++ Lf ++ L1, NoWrap x.1 x.2 := fun x hx => (hs'.2.2.1.2 x hx).2.1.2.1
  obtain ⟨hC', hV'⟩ := hC.keepV hV (fun q hq => hkp q (by simp [deltaCG, winCG, gsG', gctxG] at hq ⊢; omega)) hnw hk
  obtain ⟨hnwt, htp⟩ := hC.nowrap
  have ht : t + 1 < (bs.getD (j + 1) default).terms.size := by
    refine lt_of_le_of_ne hC.2.2.2.1 fun he => hne ?_
    rw [h33, next_term, hC.2.2.2.2, he]
  have hC1 := hC'.next ht
  have g117 : g' 117 = off (tq (j + 1)) (48 * (t + 1)) := by
    rw [hg', hσ]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 48) (g 33) = _
    rw [h33, next_term]
  obtain ⟨-, hin⟩ := hC1.term
  rw [← g117] at hin
  have hin' : InL (Ld ++ Lf ++ L1) (g' 117) 48 := by
    obtain ⟨x, hx, h1, h2⟩ := hin
    exact ⟨x, by simp [hx], h1, h2⟩
  exact ⟨(reg1 hrs hin').1, (reg1 hrs hin').2, (fun _ hq => by cases hq), (fun _ hq => by cases hq),
    w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, rfl, hC1, hV',
    by rw [hkp 32 (by decide), hkp 1036 (by decide)]; exact h32,
    by rw [hkp 31 (by decide), hkp 1035 (by decide)]; exact h31, g117⟩

/-- **Past the last term** (2087 to 2168): the delta done. -/
theorem e2087_2168 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2087
      (BaseB rt S σ0 m0 a c2087 (Q2087 bks i j t)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c2087 l2087_2168 lf = true) {st' : MachineState}
    (hl : lf.Holds (c2087.envAt k g st.data) k st')
    (heq : BinOp.apply .add .W64 (BitVec.ofNat 64 48) (g 33) = g 1001) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2168 (BaseB rt S σ0 m0 a c2168 (Q2168 bks i j))
      (gOf (sigmaOf c2087 c2168 lf.S) (c2087.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrs : c2168.rs = rsF ++ [(120, 8)] := rfl
  refine edge_step h hS hA (List.append_nil _).symm rfl hrs (by decide) (by decide) (List.append_nil _).symm hok hl
    fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, hL, hC, hV, h31, h32, h33⟩ := hq
  subst hL
  set g' := gOf (sigmaOf c2087 c2168 lf.S) (c2087.envAt k g st.data) with hg'
  have gv : ∀ q, g' q = (sv [(120, .bin .add .W64 (.lit 8) (.var 1013)), (31, .var 1035), (32, .var 1024),
      (33, .var 1034), (34, .var 1036), (1013, .bin .add .W64 (.lit 8) (.var 1013))] q).eval
      (c2087.envAt k g st.data) := fun q => by rw [hg', gOf_sv hσ]
  have hkp : ∀ q ∈ winCG ++ [1020], g' q = g q := keepG hσ _ (by decide)
  have hnw : ∀ x ∈ Ld ++ Lf ++ L1, NoWrap x.1 x.2 := fun x hx => (hs'.2.2.1.2 x hx).2.1.2.1
  obtain ⟨hnwt, htp⟩ := hC.nowrap
  have ht : t + 1 = (bs.getD (j + 1) default).terms.size := by
    rw [h33, next_term, hC.2.2.2.2] at heq
    exact (next_end hnwt htp hC.2.2.2.1).mp heq
  have hall : dts bs j (t + 1) = ((bs.getD j default).delta (bs.getD (j + 1) default)).terms := by
    rw [ht, dts_all]
  obtain ⟨hW, h13, h24, -, -⟩ := hC
  have hW' := hW.keep (fun q hq => hkp q (List.mem_append_left _ hq)) (fun x hx => hnw x (by simp [hx]))
    (fun q hq => hk q (inBlk3 (.inr (.inr hq)))) (fun q hq => hk q (inBlk3 (.inr (.inl hq))))
  have g120 : g' 120 = off (g' 1020) (8 * (j + 1)) := by
    rw [gv 120, hkp 1020 (by simp)]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 1013) = _
    rw [h13, slot8]
  have hin := hW'.slot
  rw [← g120] at hin
  have hin' : InL (Ld ++ Lf ++ L1) (g' 120) 8 := by
    obtain ⟨x, hx, h1, h2⟩ := hin
    exact ⟨x, by simp [hx], h1, h2⟩
  obtain ⟨hD, h36⟩ := hV
  exact ⟨(reg1 hrs hin').1, (reg1 hrs hin').2, (fun _ hq => by cases hq), (fun _ hq => by cases hq),
    w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, rfl, hW',
    by rw [gv 31, gv 33, ← hall]; exact hD.keep (fun x hx => hnw x (by simp [hx])) fun q hq => hk q (inBlk3 (.inl hq)),
    by rw [gv 34, ← hall]; exact h36, by rw [gv 32]; exact h24, g120,
    (gv 1013).trans (gv 120).symm⟩

end

end

end ProverAsm.Bus.X64.Balance.Steps
