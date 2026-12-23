module

public import ProverAsm.Bus.X64.Sort.QsK.SsUU.Leaf

/-!
# `quicksort<(usize, usize)>`'s small sort: the left half's insertion

`la_step`, `lb_step`, `lz_step`, `lp_step`: from the head of step `i` (`la`), the inner loop (`lb`), the hole at `0`
(`lz`) and the insertion's start (`lp`). As `SmallP.Left`'s, over the key `keyUU`: `tmp = v[i]` stays when it is not
below the scratch's `[i - 1]`, else the hole moves left until the element before it is not above `tmp`, which then
fills it (`Model.Sort.holeAt`). After the half's last element, the right half's insertion (`rp`).
-/

namespace ProverAsm.Bus.X64.Sort.QsK.SsUU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs ProverAsm.Bus.X64.Sort.QsK.Ss
open ProverAsm.Bus.X64.Sort.SmallP (hl srcL srcR Ins cpB regions_of ins_step ins_done ins_get srcL_get
  holeAt_take_length holeAt_take_set holeAt_take_get)
open ProverX64V3Clmul.Std.UsizeUsizeLt6

set_option Elab.async false

@[expose] public section

/-! ## Runs of pairs -/

/-- A byte no range of `lim` covers. -/
theorem not_lim [Kraken.Labels] {E : Env} {lim : List (Nat × Nat × Nat)} {p : BitVec 64}
    (h : ∀ q ∈ lim, ∀ b n, E.regions[q.1]? = some (b, n) → p.toNat < b.toNat + q.2.1 ∨ b.toNat + q.2.2 ≤ p.toNat) :
    ¬InLim E lim p := fun ⟨q, hq, b, n, hb, h1, h2⟩ => by rcases h q hq b n hb with h | h <;> omega

/-- A run of pairs, one more at its end. -/
theorem run_snoc {d : DataMem} {a : BitVec 64} {M : List T} {x : T} (hv : ElemsAt PairAt 16 d a M)
    (hx : PairAt d (el a M.length) x) : ElemsAt PairAt 16 d a (M ++ [x]) :=
  ElemsAt.append.mpr ⟨hv, fun j hj => by
    obtain rfl : j = 0 := by simp at hj; omega
    simpa [off] using hx⟩

/-- A run's element `j` set. -/
theorem run_set {d d' : DataMem} {a : BitVec 64} {M : List T} {j : Nat} {x : T} (hv : ElemsAt PairAt 16 d a M)
    (hx : PairAt d' (el a j) x) (hnw : a.toNat + 16 * M.length < 2 ^ 64)
    (he : ∀ p : BitVec 64, a.toNat ≤ p.toNat → p.toNat < a.toNat + 16 * M.length →
      (p.toNat < a.toNat + 16 * j ∨ a.toNat + 16 * j + 16 ≤ p.toNat) → d'.get? p = d.get? p) :
    ElemsAt PairAt 16 d' a (M.set j x) :=
  ElemsAt.set pairAt_local hv hx fun t ht hout => he _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
    (by rw [toNat_add_ofNat _ _ (by omega)]; omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega)

/-- A run's element, by `getD`. -/
theorem run_get {d : DataMem} {a : BitVec 64} {M : List T} (hv : ElemsAt PairAt 16 d a M) {j : Nat}
    (hj : j < M.length) : PairAt d (el a j) (M.getD j default) := by
  rw [getD_eq hj]; exact hv j hj

/-! ## The cuts of the frame's top -/

section
variable [Host] {k : Nat} {rt : Runtime} {S L : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}

/-- `Parts` of a cut from its regions past the frame. -/
theorem parts_of {pre : List T} {c : Cut2} {g : Nat → BitVec 64} {rest : List (Nat × Nat)}
    (hrs : c.rs = fr48 :: rest)
    (h : ∀ q ∈ rest, 0 < q.2 ∧ (InCur xs m0 pre (g q.1) q.2 ∨ InScr 840 m0 (g q.1) q.2)) : Parts 840 xs m0 pre c g := by
  intro r hr b n hb
  obtain ⟨p, hp, rfl, rfl⟩ := regions_of hb
  rw [hrs] at hp
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [List.getElem?_cons_succ] at hp
  exact h p (List.mem_of_getElem? hp)

/-- `cur`'s element `i`, at `SsUU.vC`. -/
theorem elv_nat (hpre : Pre LexLe rt S L σ xs m0) {pre cur : List T} (hp : (pre ++ cur).Perm xs) {i : Nat}
    (hi : i ≤ cur.length) : (el (vC m0 pre) i).toNat = (reg m0 .rdi).toNat + 16 * (pre.length + i) :=
  el_v_nat hpre hp hi

/-- A part of `cur` and one of the scratch's area are apart. -/
theorem apart_cs (hpre : Pre LexLe rt S L σ xs m0) (hS : 848 ≤ S) {pre : List T} {b b2 : BitVec 64} {n n2 : Nat}
    (h1 : InCur xs m0 pre b n) (h2 : InScr 840 m0 b2 n2) : Apart b n b2 n2 ∧ Apart b2 n2 b n := by
  obtain ⟨hS0, hS1, hend, hsl⟩ := nums hpre
  unfold InCur at h1
  unfold InScr at h2
  unfold Apart
  omega

omit [Host] in
/-- The regions of a cut with one past the frame are apart. -/
theorem hap_one {c : Cut2} {q : Nat × Nat} (hrs : c.rs = [fr48, q]) (g : Nat → BitVec 64) :
    ∀ r r2 b n b2 n2, 1 ≤ r → 1 ≤ r2 → r ≠ r2 → (c.regions g)[r]? = some (b, n) →
      (c.regions g)[r2]? = some (b2, n2) → (r ∉ c.ro ∨ r2 ∉ c.ro) → Apart b n b2 n2 := by
  intro r r2 b n b2 n2 h1 h2 hne hb hb2 _
  have l1 := regions_lt (B := c.toCut) hb
  have l2 := regions_lt (B := c.toCut) hb2
  rw [show c.toCut.rs = c.rs from rfl, hrs] at l1 l2
  simp only [List.length_cons, List.length_nil] at l1 l2
  omega

/-- The regions of a cut with two past the frame, one in `cur` and one in the scratch's area, are apart. -/
theorem hap_two (hpre : Pre LexLe rt S L σ xs m0) (hS : 848 ≤ S) {pre : List T} {c : Cut2} {q1 q2 : Nat × Nat}
    (hrs : c.rs = [fr48, q1, q2]) {g : Nat → BitVec 64} (h1 : InCur xs m0 pre (g q1.1) q1.2)
    (h2 : InScr 840 m0 (g q2.1) q2.2) :
    ∀ r r2 b n b2 n2, 1 ≤ r → 1 ≤ r2 → r ≠ r2 → (c.regions g)[r]? = some (b, n) →
      (c.regions g)[r2]? = some (b2, n2) → (r ∉ c.ro ∨ r2 ∉ c.ro) → Apart b n b2 n2 := by
  intro r r2 b n b2 n2 hr1 hr2 hne hb hb2 _
  have ap := apart_cs hpre hS h1 h2
  have l1 := regions_lt (B := c.toCut) hb
  have l2 := regions_lt (B := c.toCut) hb2
  rw [show c.toCut.rs = c.rs from rfl, hrs] at l1 l2
  simp only [List.length_cons, List.length_nil] at l1 l2
  rw [Cut.regions_get, hrs] at hb hb2
  rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl <;> rcases (show r2 = 1 ∨ r2 = 2 by omega) with rfl | rfl
  · exact absurd rfl hne
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb hb2
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨rfl, rfl⟩ := hb2
    exact ap.1
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb hb2
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨rfl, rfl⟩ := hb2
    exact ap.2
  · exact absurd rfl hne

omit [Host] in
/-- The regions of a cut with none past the frame. -/
theorem hap_zero {c : Cut2} (hrs : c.rs = [fr48]) (g : Nat → BitVec 64) :
    ∀ r r2 b n b2 n2, 1 ≤ r → 1 ≤ r2 → r ≠ r2 → (c.regions g)[r]? = some (b, n) →
      (c.regions g)[r2]? = some (b2, n2) → (r ∉ c.ro ∨ r2 ∉ c.ro) → Apart b n b2 n2 := by
  intro r r2 b n b2 n2 h1 _ _ hb _ _
  have l1 := regions_lt (B := c.toCut) hb
  rw [show c.toCut.rs = c.rs from rfl, hrs] at l1
  simp only [List.length_cons, List.length_nil] at l1
  omega

/-- `Parts` of a cut with none past the frame. -/
theorem parts_zero {pre : List T} {c : Cut2} (hrs : c.rs = [fr48]) (g : Nat → BitVec 64) : Parts 840 xs m0 pre c g :=
  parts_of hrs (fun q hq => by cases hq)

/-- The ghosts an edge sets, from its check. -/
theorem gOf_of {σ' l : List (Nat × Sym)} (h : gsOk σ' l = true) {j : Nat} {x : Sym} (hj : (j, x) ∈ l) (E : Env) :
    gOf σ' E j = x.eval E := by
  unfold gOf; rw [sv_of_gsOk h hj]

omit [Host] in
/-- The right half presorted, its ghosts and its run kept. -/
theorem RPres.mv {cur : List T} {g g' : Nat → BitVec 64} {d d' : MachineData} {p0 : Nat} {R : List T}
    (h : RPres m0 cur g d p0 R) (e30 : g' 30 = g 30) (e31 : g' 31 = g 31) (e32 : g' 32 = g 32)
    (hR : EAt d' (el (sp m0) (hl cur)) (R.take p0)) : RPres m0 cur g' d' p0 R := by
  obtain ⟨a1, a2, a3, -, a5, a6, a7⟩ := h
  exact ⟨a1, a2, a3, hR, e30.trans a5, e31.trans a6, e32.trans a7⟩

end

/-- `16 + (x + (-16 + y)) = x + y`. -/
theorem add16m (x y : BitVec 64) :
    BitVec.ofNat 64 16 + (x + (BitVec.ofNat 64 m16 + y)) = x + y := by
  rw [← BitVec.add_assoc x, BitVec.add_comm x, BitVec.add_assoc (BitVec.ofNat 64 m16),
    ← BitVec.add_assoc (BitVec.ofNat 64 16), show BitVec.ofNat 64 16 + BitVec.ofNat 64 m16 = 0#64 by decide,
    BitVec.zero_add]

theorem ofInt16 : BitVec.ofInt 64 16 = BitVec.ofNat 64 16 := rfl
theorem ofInt0 (x : BitVec 64) : x + BitVec.ofInt 64 0 = x := BitVec.add_zero x

/-! ## Into the cuts of the left half -/

section
variable [Host] {k : Nat} {rt : Runtime} {S L : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
  {Sy : SState} {pre : List T}

/-- An edge's ghost `17`, the frame's base, kept. -/
theorem e17_of {B : Cut2} (hok : edgeOk2 (σOf B Sy) A B 1 Sy (limOf A) = true) :
    gOf (σOf B Sy) (A.envAt k g st.data) 17 = g 17 := by
  show (sv _ 17).eval _ = _; rw [sv_low2 hok (by decide)]; rfl

/-- **Into the right half's insertion.** -/
theorem into_rp (hpre : Pre LexLe rt S L σ xs m0) (hS : 848 ≤ S) (hA : AtQ 16 F' k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some fr48) (hAd : A.dirty = [(0, 0, F')]) (hAp : Parts 840 xs m0 pre A g)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + rp.i))
    (hok : edgeOk2 (σOf rp Sy) A rp 1 Sy (limOf A) = true) {σc : RtState} {cur : List T}
    (hP : PRp rt S σ xs m0 σc pre cur (gOf (σOf rp Sy) (A.envAt k g st.data)) st'.data) :
    AtQ 16 F' k S σ xs m0 (node 5) (fact rt S σ xs m0 5) (gOf (σOf rp Sy) (A.envAt k g st.data)) st' :=
  to_topc hpre hS hA hA0 hAd hAp hm hpc hok rfl rfl (fun r h1 h2 => by have : (node 5).rs.length = 1 := rfl; omega)
    rfl (parts_zero rfl _) (hap_zero rfl _) (fun q hq => by cases hq) ⟨σc, pre, cur, hP⟩

/-- **Into the left half's head.** -/
theorem into_la (hpre : Pre LexLe rt S L σ xs m0) (hS : 848 ≤ S) (hA : AtQ 16 F' k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some fr48) (hAd : A.dirty = [(0, 0, F')]) (hAp : Parts 840 xs m0 pre A g)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + la.i))
    (hok : edgeOk2 (σOf la Sy) A la 1 Sy (limOf A) = true) {σc : RtState} {cur : List T}
    (hP : PLa rt S σ xs m0 σc pre cur (gOf (σOf la Sy) (A.envAt k g st.data)) st'.data) :
    AtQ 16 F' k S σ xs m0 (node 2) (fact rt S σ xs m0 2) (gOf (σOf la Sy) (A.envAt k g st.data)) st' := by
  set g' := gOf (σOf la Sy) (A.envAt k g st.data) with hg'
  have e17 : g' 17 = rspOf m0 - BitVec.ofNat 64 48 := (e17_of hok).trans (base_fr hA)
  have hP' := hP
  obtain ⟨⟨hb, ⟨g20, -, h33⟩, -, -, -⟩, -, ⟨i, Lh, hi1, hil, -, -, g22, g29, g23, g24⟩, -⟩ := hP'
  obtain ⟨hS0, hS1, hend, hsl⟩ := nums hpre
  have hpl : pre.length + cur.length = xs.length := by simpa using hb.2.2.2.1.length_eq
  have hh : hl cur = cur.length / 2 := rfl
  replace hil : i < hl cur := by simp only [srcL, List.length_take] at hil; omega
  rw [Nat.zero_add] at g23 g24
  have hVi := elv_nat hpre hb.2.2.2.1 (i := i) (by omega)
  have hRi := el_sp_nat hpre hS (j := i - 1) (by omega)
  have p1 : InCur xs m0 pre (g' 23) 16 := by unfold InCur; rw [g23, hVi]; omega
  have p2 : InScr 840 m0 (g' 24) 32 := by unfold InScr; rw [g24, hRi]; omega
  set E' := (node 2).envAt k g' st'.data
  have r0 : E'.regions[0]? = some (g' 17, 56) := by rw [reg_at]; rfl
  have r1 : E'.regions[1]? = some (g' 23, 16) := by rw [reg_at]; rfl
  have r2 : E'.regions[2]? = some (g' 24, 32) := by rw [reg_at]; rfl
  have v22 : (Sym.var 22).eval E' = BitVec.ofNat 64 i := g22
  have s22 : (sh4 (.var 22)).eval E' = BitVec.ofNat 64 (16 * i) := by rw [sh4]; exact ev_shl4 v22 (by omega)
  have sp16 : g' 17 + BitVec.ofInt 64 (-792) + BitVec.ofNat 64 (16 * i) = g' 24 := by
    rw [e17, g24, show 16 * i = 16 * (i - 1 + 1) by omega]; exact rs_el m0 (i - 1)
  refine to_topc hpre hS hA hA0 hAd hAp hm hpc hok rfl rfl (fun r h1 h2 => by
      have : (node 2).rs.length = 3 := rfl
      rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl <;> simp [node, la]) rfl
    (parts_of rfl fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨by decide, .inl p1⟩
      · exact ⟨by decide, .inr p2⟩) (hap_two hpre hS (q1 := (23, 16)) (q2 := (24, 32)) rfl p1 p2) (fun q hq => ?_) ⟨σc, pre, cur, hP⟩
  simp only [node, la, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · show (Sym.bin .add .W64 (.var 20) (sh4 (.var 22))).eval E' = E'.base 1 + BitVec.ofInt 64 0
    rw [ofInt0, Env.base_eq r1, ev_add, s22, g23]
    exact congrArg (· + _) g20
  · show (spAdd (sh4 (.var 22))).eval E' = E'.base 2 + BitVec.ofInt 64 0
    rw [ofInt0, Env.base_eq r2, ev_spAdd r0, s22, sp16]
  · show (spAdd (.var 29)).eval E' = E'.base 2 + BitVec.ofInt 64 0
    rw [ofInt0, Env.base_eq r2, ev_spAdd r0, ev_var]
    exact (congrArg (_ + ·) g29).trans sp16

/-- **Into the left half's inner loop.** -/
theorem into_lb (hpre : Pre LexLe rt S L σ xs m0) (hS : 848 ≤ S) (hA : AtQ 16 F' k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some fr48) (hAd : A.dirty = [(0, 0, F')]) (hAp : Parts 840 xs m0 pre A g)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + lb.i))
    (hok : edgeOk2 (σOf lb Sy) A lb 1 Sy (limOf A) = true) {σc : RtState} {cur : List T}
    (hP : PLb rt S σ xs m0 σc pre cur (gOf (σOf lb Sy) (A.envAt k g st.data)) st'.data) :
    AtQ 16 F' k S σ xs m0 (node 3) (fact rt S σ xs m0 3) (gOf (σOf lb Sy) (A.envAt k g st.data)) st' := by
  set g' := gOf (σOf lb Sy) (A.envAt k g st.data) with hg'
  have e17 : g' 17 = rspOf m0 - BitVec.ofNat 64 48 := (e17_of hok).trans (base_fr hA)
  have hP' := hP
  obtain ⟨⟨hb, ⟨-, -, h33⟩, -, -, -⟩, -, ⟨p, hp1, ⟨i, Lh, hi1, hil, -, hpi, -⟩, g25, g24⟩, -⟩ := hP'
  obtain ⟨hS0, hS1, hend, hsl⟩ := nums hpre
  have hpl : pre.length + cur.length = xs.length := by simpa using hb.2.2.2.1.length_eq
  have hh : hl cur = cur.length / 2 := rfl
  replace hil : i < hl cur := by simp only [srcL, List.length_take] at hil; omega
  have hRp := el_sp_nat hpre hS (j := p - 1) (by omega)
  have t24 := pred16_nat g24 (by omega)
  have p1 : InScr 840 m0 (g' 24) 48 := by unfold InScr; rw [t24, hRp]; omega
  set E' := (node 3).envAt k g' st'.data
  have r0 : E'.regions[0]? = some (g' 17, 56) := by rw [reg_at]; rfl
  have r1 : E'.regions[1]? = some (g' 24, 48) := by rw [reg_at]; rfl
  have sp16 : g' 17 + BitVec.ofInt 64 (-792) + BitVec.ofNat 64 (16 * p) = g' 24 + BitVec.ofInt 64 16 := by
    rw [e17, ofInt16, g24, show 16 * p = 16 * (p - 1 + 1) by omega]; exact rs_el m0 (p - 1)
  refine to_topc hpre hS hA hA0 hAd hAp hm hpc hok rfl rfl (fun r h1 h2 => by
      have : (node 3).rs.length = 2 := rfl
      rcases (show r = 1 by omega) with rfl; simp [node, lb]) rfl
    (parts_of rfl fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      exact ⟨by decide, .inr p1⟩) (hap_one rfl _) (fun q hq => ?_) ⟨σc, pre, cur, hP⟩
  simp only [node, lb, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show (spAdd (.var 25)).eval E' = E'.base 1 + BitVec.ofInt 64 16
    rw [Env.base_eq r1, ev_spAdd r0, ev_var]
    exact (congrArg (_ + ·) g25).trans sp16
  · show (lbW).eval E' = E'.base 1 + BitVec.ofInt 64 16
    rw [Env.base_eq r1, lbW, ev_add, ev_lit, ev_spAdd r0, ev_add, ev_lit, ev_var, add16m]
    exact (congrArg (_ + ·) g25).trans sp16

/-- **Into the left half's hole at `0`.** -/
theorem into_lz (hpre : Pre LexLe rt S L σ xs m0) (hS : 848 ≤ S) (hA : AtQ 16 F' k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some fr48) (hAd : A.dirty = [(0, 0, F')]) (hAp : Parts 840 xs m0 pre A g)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + lz.i))
    (hok : edgeOk2 (σOf lz Sy) A lz 1 Sy (limOf A) = true) {σc : RtState} {cur : List T}
    (hP : PLz rt S σ xs m0 σc pre cur (gOf (σOf lz Sy) (A.envAt k g st.data)) st'.data) :
    AtQ 16 F' k S σ xs m0 (node 4) (fact rt S σ xs m0 4) (gOf (σOf lz Sy) (A.envAt k g st.data)) st' := by
  set g' := gOf (σOf lz Sy) (A.envAt k g st.data) with hg'
  have e17 : g' 17 = rspOf m0 - BitVec.ofNat 64 48 := (e17_of hok).trans (base_fr hA)
  have g24 : g' 24 = sp m0 := hP.2.2.2.1
  obtain ⟨hS0, hS1, hend, hsl⟩ := nums hpre
  have hR0 := el_sp_nat hpre hS (j := 0) (by omega)
  rw [el_zero] at hR0
  have p1 : InScr 840 m0 (g' 24) 16 := by unfold InScr; rw [g24, hR0]; omega
  set E' := (node 4).envAt k g' st'.data
  have r0 : E'.regions[0]? = some (g' 17, 56) := by rw [reg_at]; rfl
  have r1 : E'.regions[1]? = some (g' 24, 16) := by rw [reg_at]; rfl
  refine to_topc hpre hS hA hA0 hAd hAp hm hpc hok rfl rfl (fun r h1 h2 => by
      have : (node 4).rs.length = 2 := rfl
      rcases (show r = 1 by omega) with rfl; simp [node, lz]) rfl
    (parts_of rfl fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      exact ⟨by decide, .inr p1⟩) (hap_one rfl _) (fun q hq => ?_) ⟨σc, pre, cur, hP⟩
  simp only [node, lz, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show (Sym.ptr 0 (-776)).eval E' = E'.base 1 + BitVec.ofInt 64 0
    rw [ofInt0, Env.base_eq r1, ev_ptr r0, e17, g24, sp_eq]
  · show (Sym.ptr 0 (-768)).eval E' = E'.base 1 + BitVec.ofInt 64 8
    rw [Env.base_eq r1, ev_ptr r0, e17, g24, sp_w8]

end

/-! ## The left half's head -/

section
variable [Host] {k : Nat} {rt : Runtime} {S L : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}

/-- **From the left half's head of step `i`**: `tmp = v[i]` to the scratch's `[i]`; not below `[i - 1]`, the next
element or the right half's insertion; else the inner loop, the hole at `i`. -/
theorem la_step (hp : Placed code k) (hpre : Pre LexLe rt S L σ xs m0) (hS : 848 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtQ 16 F' k S σ xs m0 la (fact rt S σ xs m0 2) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 2 g st.data) st := by
  obtain ⟨σc, pre, cur, ⟨hb, ⟨g20, g21, h33⟩, h2, g31, g32⟩, hv, ⟨i, Lh, hi1, hil, hI, hsc, g22, g29, g23, g24⟩,
    ⟨p0, R, hR⟩⟩ := hA.p
  obtain ⟨hS0, hS1, hend, hsl⟩ := nums hpre
  have hpl : pre.length + cur.length = xs.length := by simpa using hb.2.2.2.1.length_eq
  have hh : hl cur = cur.length / 2 := rfl
  have hsrc : (srcL cur).length = hl cur := by simp only [srcL, List.length_take]; omega
  rw [hsrc] at hil
  have hLl : Lh.length = hl cur := hI.1.trans hsrc
  set E := la.envAt k g st.data with hE
  have h17 := base48 hpre hS hA
  have r0 : E.regions[0]? = some (g 17, 56) := by rw [reg_at]; rfl
  have r1 : E.regions[1]? = some (g 23, 16) := by rw [reg_at]; rfl
  have r2 : E.regions[2]? = some (g 24, 32) := by rw [reg_at]; rfl
  -- the elements: `tmp = v[i]`, the scratch's `[i - 1]`
  have htmp : Lh.getD i default = cur.getD i default := by
    rw [ins_get hI (by rw [hsrc]; omega), srcL_get (by rw [hsrc]; omega), Nat.zero_add]
  have hx : PairAt st.data.dmem (el (vC m0 pre) i) (Lh.getD i default) := by
    rw [htmp]; exact run_get hv (by omega)
  have hy : PairAt st.data.dmem (el (sp m0) (i - 1)) (Lh.getD (i - 1) default) := by
    have := run_get hsc (j := i - 1) (by simp only [List.length_take]; omega)
    rwa [el_el, Nat.zero_add, SmallP.getD_take (by omega)] at this
  obtain ⟨l10, l18⟩ := pair_load r1 (o := 0) (by rw [g23, Nat.zero_add, BitVec.add_zero]; exact hx)
  obtain ⟨l20, l28⟩ := pair_load r2 (o := 0) (by rw [g24, Nat.zero_add, BitVec.add_zero]; exact hy)
  have hxw := pair_lt hx
  have hyw := pair_lt hy
  set tmp := Lh.getD i default with htmpd
  set Ly := Lh.getD (i - 1) default with hLyd
  have e1 : (SBool.cmp .eq .W64 (addL (.var 22) 1) (.var 31)).eval E = decide (i + 1 = hl cur) :=
    ev_eqN (ev_add1 (show E.vars 22 = _ from g22)) (show E.vars 31 = _ from g31) (by omega) (by omega)
  have eC := cmpH (E := E) (a0 := .load 1 0 8) (a1 := .load 1 8 8) (b0 := .load 2 0 8) (b1 := .load 2 8 8)
    hxw hyw l10 l18 l20 l28
  -- numbers
  have hR0 := el_sp_nat hpre hS (j := 0) (by omega)
  have hRi := el_sp_nat hpre hS (j := i) (by omega)
  have hRi1 := el_sp_nat hpre hS (j := i - 1) (by omega)
  have hRh := el_sp_nat hpre hS (j := hl cur) (by omega)
  have hV0 := elv_nat hpre hb.2.2.2.1 (i := 0) (by omega)
  have hVi := elv_nat hpre hb.2.2.2.1 (i := i) (by omega)
  have hVi1 := elv_nat hpre hb.2.2.2.1 (i := i + 1) (by omega)
  have hRpl := (R.length_take_le' p0)
  have hRl : R.length = cur.length - hl cur := hR.2.2.1.1.trans (by simp only [srcR, List.length_drop])
  have hR0' := hR0
  rw [el_zero] at hR0'
  have hV0' := hV0
  rw [el_zero] at hV0'
  have hpA : Parts 840 xs m0 pre la g := parts_of rfl fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · refine ⟨by decide, .inl ?_⟩
      show InCur xs m0 pre (g 23) 16
      unfold InCur; rw [g23, Nat.zero_add, hVi]; omega
    · refine ⟨by decide, .inr ?_⟩
      show InScr 840 m0 (g 24) 32
      unfold InScr; rw [g24, Nat.zero_add, hRi1]; omega
  -- the leaf's store: `tmp` to the scratch's `[i]`
  have store : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data → writesWithin Sy (limOf la) = true →
      writesWithin Sy [frW, (2, 16, 32)] = true → cpB Sy 2 16 16 (ldw 1 0) = true →
      Base rt S σ xs m0 σc pre cur st'.data ∧ EAt st'.data (vC m0 pre) cur ∧
        EAt st'.data (el (sp m0) 0) (Lh.take (i + 1)) ∧ EAt st'.data (el (sp m0) (hl cur)) (R.take p0) := by
    intro Sy st' hm hw hw' hcp
    obtain ⟨hb', -⟩ := base_leaf hpre hS hA rfl rfl hpA hm hw hb
    have hso := hm.sameOutside_within hA.wf hw'
    have hd : ∀ (a : BitVec 64) (M : List T), (a.toNat + 16 * M.length ≤ (rspOf m0).toNat - 824 + 16 * i ∨
        (rspOf m0).toNat - 824 + 16 * i + 16 ≤ a.toNat) → (a.toNat + 16 * M.length ≤ (rspOf m0).toNat - 48 ∨
        (rspOf m0).toNat + 8 ≤ a.toNat) →
        ∀ q ∈ [frW, (2, 16, 32)], ∀ b n, E.regions[q.1]? = some (b, n) →
          b.toNat + q.2.2 ≤ a.toNat ∨ a.toNat + 16 * M.length ≤ b.toNat + q.2.1 := by
      intro a M ha1 ha2 q hq b n hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [r0, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        dsimp only; omega
      · rw [r2, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        rw [g24, Nat.zero_add, hRi1]
        dsimp only; omega
    have hpt := put_pair hm r2 hcp (by decide) r1 (o' := 0) (by rw [g23, Nat.zero_add, BitVec.add_zero]; exact hx)
    rw [g24, Nat.zero_add, el_succ, Nat.sub_add_cancel hi1] at hpt
    have hsc' := keep_run hso hsc (by simp only [List.length_take]; omega)
      (hd _ _ (.inl (by simp only [List.length_take]; omega)) (.inl (by simp only [List.length_take]; omega)))
    have hsc2 := run_snoc hsc' (x := tmp) (by
      rw [el_el, Nat.zero_add, List.length_take, Nat.min_eq_left (by omega)]; exact hpt)
    rw [htmpd, getD_eq (by omega), ← List.take_succ_eq_append_getElem (by omega)] at hsc2
    refine ⟨hb', keep_run hso hv (by omega) (hd _ _ (by omega) (by omega)), hsc2,
      keep_run hso hR.2.2.2.1 (by omega) (hd _ _ (.inr (by omega)) (.inl (by omega)))⟩
  have hIn : keyUU Ly ≤ keyUU tmp → Ins keyUU (srcL cur) Lh (i + 1) := fun hle => by
    have := ins_step (key := keyUU) (h := i) (by rw [hsrc]; omega) hI le_rfl (fun _ => hle) (fun r h1 h2 => by omega)
    rwa [holeAt_self (by omega)] at this
  refine At2.walk hp hA (cuts := cutsS) (jt := uuJt) wLa ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the last element, not below: the right half's insertion
    have v1 : decide (i + 1 = hl cur) = true := e1.symm.trans hc.1
    have v2 : decide (keyUU Ly ≤ keyUU tmp) = true := eC.symm.trans hc.2.1
    simp only [decide_eq_true_eq] at v1 v2
    obtain ⟨hb', hv', hsc', hR'⟩ := store hm (ww_of_edgeOk2 okLaRp) wHead.1 cHead.1
    have hI' := hIn v2
    rw [v1, ← hsrc] at hI'
    obtain ⟨hperm, hsort⟩ := ins_done hI'
    rw [el_zero, List.take_of_length_le (by omega)] at hsc'
    have gk := fun j (hj : (j, Sym.var j) ∈ idG [20, 21, 30, 31, 32]) => gOf_of gLa.1 hj E
    refine .done _ (Next.to 5 (to_topc hpre hS hA rfl rfl hpA hm hpc okLaRp rfl rfl (fun r h1 h2 => by
        have : (node 5).rs.length = 1 := rfl; omega) rfl (parts_zero rfl _) (hap_zero rfl _)
        (fun q hq => by cases hq) ⟨σc, pre, cur, hb', ⟨(gk 20 (by decide)).trans g20, (gk 21 (by decide)).trans g21,
          h33⟩, h2, hv', p0, R, Lh, hR.mv (gk 30 (by decide)) (gk 31 (by decide)) (gk 32 (by decide)) hR', hperm,
          hsort, hsc'⟩) (μ_rank (by decide) _ _ _ _))
  · -- not below: the next element
    have v1 : decide (i + 1 = hl cur) = false := e1.symm.trans hc.1
    have v2 : decide (keyUU Ly ≤ keyUU tmp) = true := eC.symm.trans hc.2.1
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at v1 v2
    obtain ⟨hb', hv', hsc', hR'⟩ := store hm (ww_of_edgeOk2 okLaLa) wHead.1 cHead.1
    have gk := fun j (hj : (j, Sym.var j) ∈ gLaN) => gOf_of gLa.2.1 hj E
    have f22 : gOf (σOf la wLa.S0) E 22 = BitVec.ofNat 64 (i + 1) :=
      (gOf_of gLa.2.1 (j := 22) (x := addL (.var 22) 1) (by decide) E).trans (ev_add1 (a := .var 22) g22)
    have f29 : gOf (σOf la wLa.S0) E 29 = BitVec.ofNat 64 (16 * (i + 1)) := by
      rw [show 16 * (i + 1) = 16 * i + 16 by omega, gOf_of gLa.2.1 (j := 29) (x := addC 16 (.var 29)) (by decide) E]
      exact ev_add16 (a := .var 29) g29
    have s22 : (sh4 (addL (.var 22) 1)).eval E = BitVec.ofNat 64 (16 * (i + 1)) := by
      rw [sh4]; exact ev_shl4 (ev_add1 (a := .var 22) g22) (by omega)
    have f23 : gOf (σOf la wLa.S0) E 23 = el (vC m0 pre) (0 + (i + 1)) := by
      rw [gOf_of gLa.2.1 (j := 23) (x := .bin .add .W64 (.var 20) (sh4 (addL (.var 22) 1))) (by decide) E, ev_add,
        s22, Nat.zero_add, ev_var]
      show g 20 + _ = _
      rw [g20]
    have f24 : gOf (σOf la wLa.S0) E 24 = el (sp m0) (0 + (i + 1) - 1) := by
      rw [gOf_of gLa.2.1 (j := 24) (x := spAdd (sh4 (addL (.var 22) 1))) (by decide) E, ev_spAdd r0, s22, base_fr hA, Nat.zero_add, Nat.add_sub_cancel]
      exact rs_el m0 i
    have hA' := into_la hpre hS hA rfl rfl hpA hm hpc okLaLa (σc := σc) (cur := cur)
      ⟨⟨hb', ⟨(gk 20 (by decide)).trans g20, (gk 21 (by decide)).trans g21, h33⟩, h2,
        (gk 31 (by decide)).trans g31, (gk 32 (by decide)).trans g32⟩, hv',
        ⟨i + 1, Lh, by omega, by rw [hsrc]; omega, hIn v2, hsc', f22, f29, f23, f24⟩,
        ⟨p0, R, hR.mv (gk 30 (by decide)) (gk 31 (by decide)) (gk 32 (by decide)) hR'⟩⟩
    have h22' : (gOf (σOf la wLa.S0) E 22).toNat = i + 1 := by
      rw [f22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hg22 : (g 22).toNat = i := by rw [g22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact .done _ (Next.to 2 hA' (μ_inner (n := 2) (n' := 2) rfl (by
      show (64 - min 64 (gOf (σOf la wLa.S0) E 22).toNat) * 2048 + 1000 < (64 - min 64 (g 22).toNat) * 2048 + 1000
      rw [h22', hg22]; omega) _ _))
  · -- below: the inner loop, the hole at `i`
    have v2 : decide (keyUU Ly ≤ keyUU tmp) = false := eC.symm.trans hc.1
    simp only [decide_eq_false_iff_not, Nat.not_le] at v2
    obtain ⟨hb', hv', hsc', hR'⟩ := store hm (ww_of_edgeOk2 okLaLb) wHead.2.1 cHead.2.1
    have hl3 := gLa.2.2
    have gk := fun j (hj : (j, Sym.var j) ∈ idG [20, 21, 22, 29, 30, 31, 32]) => gOf_of hl3 (List.mem_append_left _ hj) E
    have f25 : gOf (σOf lb wLa.S1) E 25 = BitVec.ofNat 64 (16 * i) :=
      (gOf_of hl3 (j := 25) (x := .var 29) (by decide) E).trans g29
    have f26 : gOf (σOf lb wLa.S1) E 26 = BitVec.ofNat 64 tmp.1 :=
      (gOf_of hl3 (j := 26) (x := .load 1 0 8) (by decide) E).trans l10
    have f27 : gOf (σOf lb wLa.S1) E 27 = BitVec.ofNat 64 tmp.2 :=
      (gOf_of hl3 (j := 27) (x := .load 1 8 8) (by decide) E).trans l18
    have f24 : gOf (σOf lb wLa.S1) E 24 + BitVec.ofNat 64 16 = el (sp m0) (i - 1) := by
      rw [gOf_of hl3 (j := 24) (x := addL (spAdd (.var 29)) m16) (by decide) E, ev_add, ev_lit, m16_add, ev_spAdd r0,
        ev_var, base_fr hA]
      show _ + _ + g 29 = _
      rw [g29, show 16 * i = 16 * (i - 1 + 1) by omega]
      exact rs_el m0 (i - 1)
    have hA' := into_lb hpre hS hA rfl rfl hpA hm hpc okLaLb (σc := σc) (cur := cur)
      ⟨⟨hb', ⟨(gk 20 (by decide)).trans g20, (gk 21 (by decide)).trans g21, h33⟩, h2,
        (gk 31 (by decide)).trans g31, (gk 32 (by decide)).trans g32⟩, hv',
        ⟨i, hi1, ⟨i, Lh, hi1, by rw [hsrc]; omega, hI, le_rfl, by rw [holeAt_self (by omega)]; exact hsc',
          (gk 22 (by decide)).trans g22, (gk 29 (by decide)).trans g29, f26, f27, fun r h1 h2 => by
            obtain rfl : r = i - 1 := by omega
            exact v2⟩, f25, f24⟩,
        ⟨p0, R, hR.mv (gk 30 (by decide)) (gk 31 (by decide)) (gk 32 (by decide)) hR'⟩⟩
    have h22' : (gOf (σOf lb wLa.S1) E 22).toNat = i := by
      rw [gk 22 (by decide), ev_var, show E.vars 22 = g 22 from rfl, g22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h25' : (gOf (σOf lb wLa.S1) E 25).toNat = 16 * i := by
      rw [f25, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hg22 : (g 22).toNat = i := by rw [g22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact .done _ (Next.to 3 hA' (μ_inner (n := 2) (n' := 3) rfl (by
      show (64 - min 64 (gOf (σOf lb wLa.S1) E 22).toNat) * 2048 + min 999 (gOf (σOf lb wLa.S1) E 25).toNat <
        (64 - min 64 (g 22).toNat) * 2048 + 1000
      rw [h22', h25', hg22]; omega) _ _))
/-! ## The left half's step done -/

omit [Host] in
/-- A run of pairs, two elements set. -/
theorem run_set2 {d d' : DataMem} {a : BitVec 64} {M : List T} {j : Nat} {x y : T} (hv : ElemsAt PairAt 16 d a M)
    (hx : PairAt d' (el a j) x) (hy : PairAt d' (el a (j + 1)) y) (hnw : a.toNat + 16 * M.length < 2 ^ 64)
    (he : ∀ p : BitVec 64, a.toNat ≤ p.toNat → p.toNat < a.toNat + 16 * M.length →
      (p.toNat < a.toNat + 16 * j ∨ a.toNat + 16 * j + 32 ≤ p.toNat) → d'.get? p = d.get? p) :
    ElemsAt PairAt 16 d' a ((M.set (j + 1) y).set j x) := by
  intro t ht
  simp only [List.length_set] at ht
  by_cases h1 : t = j
  · subst h1; rw [List.getElem_set_self]; exact hx
  rw [List.getElem_set_ne (Ne.symm h1)]
  by_cases h2 : t = j + 1
  · subst h2; rw [List.getElem_set_self]; exact hy
  rw [List.getElem_set_ne (Ne.symm h2)]
  have hjl : 16 * t + 16 ≤ 16 * M.length := by omega
  refine pairAt_local _ _ _ _ (hv t ht) fun u hu => ?_
  rw [off, addr_add]
  apply he <;> rw [toNat_add_ofNat _ _ (by omega)] <;> omega

variable {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
  {Sy : SState} {pre : List T}

/-- **The left half's step `i` done**, its first `i + 1` sorted in the scratch: the next element or, after the
half's last, the right half's insertion. -/
theorem left_next (hpre : Pre LexLe rt S L σ xs m0) (hS : 848 ≤ S) (hA : AtQ 16 F' k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some fr48) (hAd : A.dirty = [(0, 0, F')]) (hAp : Parts 840 xs m0 pre A g)
    {n : Nat} (hn : rank n = 5) (hm : Match (A.envAt k g st.data) Sy st'.data) {σc : RtState} {cur : List T}
    {i : Nat} {L' : List T} {p0 : Nat} {R : List T}
    (hin : (64 - i) * 2048 ≤ inner n g) (h33 : cur.length < 33) (h2 : 2 ≤ cur.length) (hil : i < hl cur)
    (g20 : g 20 = vC m0 pre) (g21 : g 21 = BitVec.ofNat 64 cur.length) (g22 : g 22 = BitVec.ofNat 64 i)
    (g29 : g 29 = BitVec.ofNat 64 (16 * i)) (g31 : g 31 = BitVec.ofNat 64 (hl cur))
    (g32 : g 32 = BitVec.ofNat 64 (cur.length - hl cur)) (hR : RPres m0 cur g st.data p0 R)
    (hb' : Base rt S σ xs m0 σc pre cur st'.data) (hv' : EAt st'.data (vC m0 pre) cur)
    (hR' : EAt st'.data (el (sp m0) (hl cur)) (R.take p0)) (hI' : Ins keyUU (srcL cur) L' (i + 1))
    (hsc' : EAt st'.data (el (sp m0) 0) (L'.take (i + 1)))
    (hx : (st'.pc = Host.addrOf (k + rp.i) ∧ i + 1 = hl cur ∧ edgeOk2 (σOf rp Sy) A rp 1 Sy (limOf A) = true ∧
      gsOk (σOf rp Sy) (idG [20, 21, 30, 31, 32]) = true) ∨
      (st'.pc = Host.addrOf (k + la.i) ∧ i + 1 < hl cur ∧ edgeOk2 (σOf la Sy) A la 1 Sy (limOf A) = true ∧
        gsOk (σOf la Sy) gLaN = true)) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 n g st.data) st' := by
  set E := A.envAt k g st.data
  have hh : hl cur = cur.length / 2 := rfl
  have hi16 : i < 16 := by omega
  have hsrc : (srcL cur).length = hl cur := by simp only [srcL, List.length_take]; omega
  have r0 : E.regions[0]? = some (g 17, 56) := by rw [reg_at, hA0]; rfl
  rcases hx with ⟨hpc, v1, hok, hg⟩ | ⟨hpc, v1, hok, hg⟩
  · rw [v1, ← hsrc] at hI'
    obtain ⟨hperm, hsort⟩ := ins_done hI'
    rw [el_zero, List.take_of_length_le (by rw [hI'.1]; omega)] at hsc'
    have gk := fun j (hj : (j, Sym.var j) ∈ idG [20, 21, 30, 31, 32]) => gOf_of hg hj E
    exact .done _ (Next.to 5 (into_rp hpre hS hA hA0 hAd hAp hm hpc hok ⟨hb', ⟨(gk 20 (by decide)).trans g20,
      (gk 21 (by decide)).trans g21, h33⟩, h2, hv', p0, R, L', hR.mv (gk 30 (by decide)) (gk 31 (by decide))
      (gk 32 (by decide)) hR', hperm, hsort, hsc'⟩) (μ_rank (by rw [hn]; decide) _ _ _ _))
  · have gk := fun j (hj : (j, Sym.var j) ∈ gLaN) => gOf_of hg hj E
    have f22 : gOf (σOf la Sy) E 22 = BitVec.ofNat 64 (i + 1) :=
      (gOf_of hg (j := 22) (x := addL (.var 22) 1) (by decide) E).trans (ev_add1 (a := .var 22) g22)
    have f29 : gOf (σOf la Sy) E 29 = BitVec.ofNat 64 (16 * (i + 1)) := by
      rw [show 16 * (i + 1) = 16 * i + 16 by omega, gOf_of hg (j := 29) (x := addC 16 (.var 29)) (by decide) E]
      exact ev_add16 (a := .var 29) g29
    have s22 : (sh4 (addL (.var 22) 1)).eval E = BitVec.ofNat 64 (16 * (i + 1)) := by
      rw [sh4]; exact ev_shl4 (ev_add1 (a := .var 22) g22) (by omega)
    have f23 : gOf (σOf la Sy) E 23 = el (vC m0 pre) (0 + (i + 1)) := by
      rw [gOf_of hg (j := 23) (x := .bin .add .W64 (.var 20) (sh4 (addL (.var 22) 1))) (by decide) E, ev_add,
        s22, Nat.zero_add, ev_var]
      show g 20 + _ = _
      rw [g20]
    have f24 : gOf (σOf la Sy) E 24 = el (sp m0) (0 + (i + 1) - 1) := by
      rw [gOf_of hg (j := 24) (x := spAdd (sh4 (addL (.var 22) 1))) (by decide) E, ev_spAdd r0, s22, base_fr hA,
        Nat.zero_add, Nat.add_sub_cancel]
      exact rs_el m0 i
    have hA' := into_la hpre hS hA hA0 hAd hAp hm hpc hok (σc := σc) (cur := cur)
      ⟨⟨hb', ⟨(gk 20 (by decide)).trans g20, (gk 21 (by decide)).trans g21, h33⟩, h2,
        (gk 31 (by decide)).trans g31, (gk 32 (by decide)).trans g32⟩, hv',
        ⟨i + 1, L', by omega, by rw [hsrc]; omega, hI', hsc', f22, f29, f23, f24⟩,
        ⟨p0, R, hR.mv (gk 30 (by decide)) (gk 31 (by decide)) (gk 32 (by decide)) hR'⟩⟩
    have h22' : (gOf (σOf la Sy) E 22).toNat = i + 1 := by
      rw [f22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact .done _ (Next.to 2 hA' (μ_inner (n := n) (n' := 2) (by rw [hn]; rfl) (by
      show (64 - min 64 (gOf (σOf la Sy) E 22).toNat) * 2048 + 1000 < inner n g
      rw [h22']; omega) _ _))

/-! ## The hole at `0`, the inner loop -/

/-- **From the left half's hole at `0`**: `tmp` into it, then the next element or the right half's insertion. -/
theorem lz_step (hp : Placed code k) (hpre : Pre LexLe rt S L σ xs m0) (hS : 848 ≤ S)
    (hA : AtQ 16 F' k S σ xs m0 lz (fact rt S σ xs m0 4) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 4 g st.data) st := by
  obtain ⟨σc, pre, cur, ⟨hb, ⟨g20, g21, h33⟩, h2, g31, g32⟩, hv,
    ⟨i, Lh, hi1, hil, hI, -, hsc, g22, g29, g26, g27, hlt⟩, g24, ⟨p0, R, hR⟩⟩ := hA.p
  obtain ⟨hS0, hS1, hend, hsl⟩ := nums hpre
  have hpl : pre.length + cur.length = xs.length := by simpa using hb.2.2.2.1.length_eq
  have hh : hl cur = cur.length / 2 := rfl
  have hsrc : (srcL cur).length = hl cur := by simp only [srcL, List.length_take]; omega
  rw [hsrc] at hil
  have hLl : Lh.length = hl cur := hI.1.trans hsrc
  set E := lz.envAt k g st.data with hE
  have r0 : E.regions[0]? = some (g 17, 56) := by rw [reg_at]; rfl
  have r1 : E.regions[1]? = some (g 24, 16) := by rw [reg_at]; rfl
  have h17 := base48 hpre hS hA
  set tmp := Lh.getD i default with htmpd
  have hxw : tmp.1 < 2 ^ 64 ∧ tmp.2 < 2 ^ 64 := by
    have := pair_lt (run_get hv (j := i) (by omega))
    rwa [← Nat.zero_add i, ← srcL_get (by rw [hsrc]; omega), ← ins_get hI (by rw [hsrc]; omega)] at this
  have hR0 := el_sp_nat hpre hS (j := 0) (by omega)
  have hR0' := hR0
  rw [el_zero] at hR0'
  have hRh := el_sp_nat hpre hS (j := hl cur) (by omega)
  have hV0 := elv_nat hpre hb.2.2.2.1 (i := 0) (by omega)
  rw [el_zero] at hV0
  have hRpl := R.length_take_le' p0
  have hRl : R.length = cur.length - hl cur := hR.2.2.1.1.trans (by simp only [srcR, List.length_drop])
  have hpA : Parts 840 xs m0 pre lz g := parts_of rfl fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    refine ⟨by decide, .inr ?_⟩
    show InScr 840 m0 (g 24) 16
    unfold InScr; rw [g24, hR0']; omega
  have hSC : ((holeAt Lh 0 i (Lh.getD 0 default)).take (i + 1)).length = i + 1 := holeAt_take_length (by omega) (by omega)
  have store : ∀ {st' : MachineState}, Match E wLz.S0 st'.data →
      Base rt S σ xs m0 σc pre cur st'.data ∧ EAt st'.data (vC m0 pre) cur ∧
        EAt st'.data (el (sp m0) 0) ((holeAt Lh 0 i tmp).take (i + 1)) ∧
        EAt st'.data (el (sp m0) (hl cur)) (R.take p0) := by
    intro st' hm
    obtain ⟨hb', -⟩ := base_leaf hpre hS hA rfl rfl hpA hm (ww_of_edgeOk2 okLzRp) hb
    have hso := hm.sameOutside_within hA.wf wZero.1
    have hd : ∀ (a : BitVec 64) (M : List T), (a.toNat + 16 * M.length ≤ (rspOf m0).toNat - 824 ∨
        (rspOf m0).toNat - 824 + 16 ≤ a.toNat) → (a.toNat + 16 * M.length ≤ (rspOf m0).toNat - 48 ∨
        (rspOf m0).toNat + 8 ≤ a.toNat) →
        ∀ q ∈ [frW, (1, 0, 16)], ∀ b n, E.regions[q.1]? = some (b, n) →
          b.toNat + q.2.2 ≤ a.toNat ∨ a.toNat + 16 * M.length ≤ b.toNat + q.2.1 := by
      intro a M ha1 ha2 q hq b n hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [r0, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        dsimp only; omega
      · rw [r1, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        rw [g24, hR0']
        dsimp only; omega
    have hpt := put_tmp hm r1 cZero.1 (by decide) hxw g26 g27
    rw [g24, BitVec.add_zero] at hpt
    have hsc' := run_set (j := 0) hsc (by rw [el_zero, el_zero]; exact hpt) (by rw [hSC]; omega)
      fun p h1 h2 h3 => hso p (not_lim fun q hq b n hb => by
        rw [hSC] at h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · rw [r0, Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          dsimp only; omega
        · rw [r1, Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          rw [g24, hR0']
          dsimp only; omega)
    rw [holeAt_take_set (by omega) (by omega)] at hsc'
    exact ⟨hb', keep_run hso hv (by omega) (hd _ _ (by omega) (by omega)), hsc',
      keep_run hso hR.2.2.2.1 (by omega) (hd _ _ (.inr (by omega)) (.inl (by omega)))⟩
  have hI' : Ins keyUU (srcL cur) (holeAt Lh 0 i tmp) (i + 1) :=
    ins_step (h := 0) (by rw [hsrc]; omega) hI (by omega) (fun h => absurd h (by omega))
      (fun r _ h2 => hlt r (by omega) h2)
  have e1 : (SBool.cmp .eq .W64 (addL (.var 22) 1) (.var 31)).eval E = decide (i + 1 = hl cur) :=
    ev_eqN (ev_add1 (show E.vars 22 = _ from g22)) (show E.vars 31 = _ from g31) (by omega) (by omega)
  have hg22 : (g 22).toNat = i := by rw [g22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hin : (64 - i) * 2048 ≤ inner 4 g := by simp only [inner, hg22]; omega
  refine At2.walk hp hA (cuts := cutsS) (jt := uuJt) wLz ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have v1 : decide (i + 1 = hl cur) = true := e1.symm.trans hc.1
    simp only [decide_eq_true_eq] at v1
    obtain ⟨hb', hv', hsc', hR'⟩ := store hm
    exact left_next hpre hS hA rfl rfl hpA rfl hm hin h33 h2 hil g20 g21 g22 g29 g31 g32 hR hb' hv' hR' hI' hsc'
      (.inl ⟨hpc, v1, okLzRp, gLz.1⟩)
  · have v1 : decide (i + 1 = hl cur) = false := e1.symm.trans hc.1
    simp only [decide_eq_false_iff_not] at v1
    obtain ⟨hb', hv', hsc', hR'⟩ := store hm
    exact left_next hpre hS hA rfl rfl hpA rfl hm hin h33 h2 hil g20 g21 g22 g29 g31 g32 hR hb' hv' hR' hI' hsc'
      (.inr ⟨hpc, by omega, okLzLa, gLz.2⟩)

omit [Host] in
/-- `16 p - 16`. -/
theorem m16_sh {p : Nat} (hp : 1 ≤ p) : BitVec.ofNat 64 m16 + BitVec.ofNat 64 (16 * p) = BitVec.ofNat 64 (16 * (p - 1)) := by
  rw [show 16 * p = 16 * (p - 1) + 16 by omega, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 (16 * (p - 1))),
    ← BitVec.add_assoc, show BitVec.ofNat 64 m16 + BitVec.ofNat 64 16 = 0#64 by decide, BitVec.zero_add]

/-- **From the left half's inner loop**, the hole at `p`: `[p - 1]` to `[p]`; at `p = 1` the hole at `0`; while `tmp`
is below `[p - 2]` the hole at `p - 1`; else `tmp` into it, then the next element or the right half's insertion. -/
theorem lb_step (hp : Placed code k) (hpre : Pre LexLe rt S L σ xs m0) (hS : 848 ≤ S)
    (hA : AtQ 16 F' k S σ xs m0 lb (fact rt S σ xs m0 3) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 3 g st.data) st := by
  obtain ⟨σc, pre, cur, ⟨hb, ⟨g20, g21, h33⟩, h2, g31, g32⟩, hv,
    ⟨p, hp1, ⟨i, Lh, hi1, hil, hI, hpi, hsc, g22, g29, g26, g27, hlt⟩, g25, g24⟩, ⟨p0, R, hR⟩⟩ := hA.p
  obtain ⟨hS0, hS1, hend, hsl⟩ := nums hpre
  have hpl : pre.length + cur.length = xs.length := by simpa using hb.2.2.2.1.length_eq
  have hh : hl cur = cur.length / 2 := rfl
  have hsrc : (srcL cur).length = hl cur := by simp only [srcL, List.length_take]; omega
  rw [hsrc] at hil
  have hLl : Lh.length = hl cur := hI.1.trans hsrc
  set E := lb.envAt k g st.data with hE
  have r0 : E.regions[0]? = some (g 17, 56) := by rw [reg_at]; rfl
  have r1 : E.regions[1]? = some (g 24, 48) := by rw [reg_at]; rfl
  have h17 := base48 hpre hS hA
  set tmp := Lh.getD i default with htmpd
  set Lp1 := Lh.getD (p - 1) default with hLp1
  set SC := (holeAt Lh p i (Lh.getD p default)).take (i + 1) with hSCd
  have hSC : SC.length = i + 1 := holeAt_take_length hpi (by omega)
  have hxw : tmp.1 < 2 ^ 64 ∧ tmp.2 < 2 ^ 64 := by
    have := pair_lt (run_get hv (j := i) (by omega))
    rwa [← Nat.zero_add i, ← srcL_get (by rw [hsrc]; omega), ← ins_get hI (by rw [hsrc]; omega)] at this
  have hRp := el_sp_nat hpre hS (j := p - 1) (by omega)
  have hRp' := el_sp_nat hpre hS (j := p) (by omega)
  have hR0 := el_sp_nat hpre hS (j := 0) (by omega)
  have hRh := el_sp_nat hpre hS (j := hl cur) (by omega)
  have hV0 := elv_nat hpre hb.2.2.2.1 (i := 0) (by omega)
  rw [el_zero] at hV0
  have hRpl := R.length_take_le' p0
  have hRl : R.length = cur.length - hl cur := hR.2.2.1.1.trans (by simp only [srcR, List.length_drop])
  have t24 := pred16_nat g24 (by omega)
  have hpA : Parts 840 xs m0 pre lb g := parts_of rfl fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    refine ⟨by decide, .inr ?_⟩
    show InScr 840 m0 (g 24) 48
    unfold InScr; rw [t24, hRp]; omega
  -- `[p - 1]`, read at `16` of region 1
  have hy1 : PairAt st.data.dmem (el (sp m0) (p - 1)) Lp1 := by
    have := run_get hsc (j := p - 1) (by omega)
    rwa [el_el, Nat.zero_add, holeAt_take_get (by omega) hpi (by omega)] at this
  obtain ⟨l116, l124⟩ := pair_load r1 (o := 16) (by rw [g24]; exact hy1)
  have e25 : (SBool.cmp .eq .W64 (.var 25) (.lit 16)).eval E = decide (p = 1) := by
    rw [ev_eqN (E := E) (a := .var 25) (b := .lit 16) (x := 16 * p) (y := 16) g25 rfl (by omega) (by decide)]
    exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
  have hd : ∀ (a : BitVec 64) (M : List T) (lo : Nat), (a.toNat + 16 * M.length ≤
      (rspOf m0).toNat - 840 + 16 * (p - 1) + lo ∨ (rspOf m0).toNat - 840 + 16 * (p - 1) + 48 ≤ a.toNat) → (a.toNat + 16 * M.length ≤ (rspOf m0).toNat - 48 ∨
      (rspOf m0).toNat + 8 ≤ a.toNat) →
      ∀ q ∈ [frW, (1, lo, 48)], ∀ b n, E.regions[q.1]? = some (b, n) →
        b.toNat + q.2.2 ≤ a.toNat ∨ a.toNat + 16 * M.length ≤ b.toNat + q.2.1 := by
    intro a M lo ha1 ha2 q hq b n hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [r0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only; omega
    · rw [r1, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [t24, hRp]
      dsimp only; omega
  -- the move: `[p - 1]` to `[p]`
  have move : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data → writesWithin Sy (limOf lb) = true →
      cpB Sy 1 32 16 (ldw 1 16) = true → PairAt st'.data.dmem (el (sp m0) p) Lp1 ∧
        Base rt S σ xs m0 σc pre cur st'.data := by
    intro Sy st' hm hw hcp
    obtain ⟨hb', -⟩ := base_leaf hpre hS hA rfl rfl hpA hm hw hb
    have hpt := put_pair hm r1 hcp (by decide) r1 (o' := 16) (by rw [g24]; exact hy1)
    rw [show (32 : Nat) = 16 + 16 from rfl, ← addr_add, g24, el_succ, Nat.sub_add_cancel hp1] at hpt
    exact ⟨hpt, hb'⟩
  have keeps : ∀ {Sy : SState} {st' : MachineState} {lo : Nat}, Match E Sy st'.data →
      writesWithin Sy [frW, (1, lo, 48)] = true → 16 ≤ lo →
      EAt st'.data (vC m0 pre) cur ∧ EAt st'.data (el (sp m0) (hl cur)) (R.take p0) := by
    intro Sy st' lo hm hw hlo
    have hso := hm.sameOutside_within hA.wf hw
    exact ⟨keep_run hso hv (by omega) (hd _ _ lo (by omega) (by omega)),
      keep_run hso hR.2.2.2.1 (by omega) (hd _ _ lo (.inr (by omega)) (.inl (by omega)))⟩
  -- after the move, the scratch's first `i + 1`: the hole at `p - 1`
  have moved : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data →
      writesWithin Sy [frW, (1, 32, 48)] = true → PairAt st'.data.dmem (el (sp m0) p) Lp1 →
      EAt st'.data (el (sp m0) 0) ((holeAt Lh (p - 1) i Lp1).take (i + 1)) := by
    intro Sy st' hm hw hpt
    have hso := hm.sameOutside_within hA.wf hw
    have hsc' := run_set (j := p) hsc (by rw [el_el, Nat.zero_add]; exact hpt) (by rw [hSC]; omega)
      fun a h1 h2 h3 => hso a (not_lim fun q hq b n hb => by
        rw [hSC] at h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · rw [r0, Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          dsimp only; omega
        · rw [r1, Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          rw [t24, hRp]
          dsimp only; omega)
    rwa [hSCd, holeAt_take_set hpi (by omega), hLp1, holeAt_shift (by omega) hpi (by omega)] at hsc'
  have hg22 : (g 22).toNat = i := by rw [g22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hg25 : (g 25).toNat = 16 * p := by rw [g25, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  set Lp2 := Lh.getD (p - 2) default with hLp2
  -- `[p - 2]`, read at `0` of region 1
  have lp2 : 2 ≤ p → (SBool.not (.cmp .eq .W8 (.bin .and .W8 (InsUU.lessF (.var 26) (.var 27) (.load 1 0 8)
      (.load 1 8 8)) (InsUU.lessF (.var 26) (.var 27) (.load 1 0 8) (.load 1 8 8))) (.lit 0))).eval E =
      decide (keyUU tmp < keyUU Lp2) := fun hp2 => by
    have hy2 : PairAt st.data.dmem (el (sp m0) (p - 2)) Lp2 := by
      have := run_get hsc (j := p - 2) (by omega)
      rwa [el_el, Nat.zero_add, holeAt_take_get (by omega) hpi (by omega)] at this
    have e24 : g 24 = el (sp m0) (p - 2) := by
      have := el_succ (sp m0) (p - 2)
      rw [show p - 2 + 1 = p - 1 by omega, ← g24] at this
      have h' := congrArg (· - BitVec.ofNat 64 16) this
      simpa using h'.symm
    obtain ⟨l100, l108⟩ := pair_load r1 (o := 0) (by rw [e24, BitVec.add_zero]; exact hy2)
    exact cmpK (E := E) (a0 := .var 26) (a1 := .var 27) (b0 := .load 1 0 8) (b1 := .load 1 8 8) hxw (pair_lt hy2)
      g26 g27 l100 l108
  -- `tmp` into the hole at `p - 1`: the step done
  have fin : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data → writesWithin Sy (limOf lb) = true →
      writesWithin Sy [frW, (1, 16, 48)] = true → cpB Sy 1 32 16 (ldw 1 16) = true → cpB Sy 1 16 16 tmpS = true →
      2 ≤ p → ¬keyUU tmp < keyUU Lp2 →
      Base rt S σ xs m0 σc pre cur st'.data ∧ EAt st'.data (vC m0 pre) cur ∧
        EAt st'.data (el (sp m0) (hl cur)) (R.take p0) ∧ Ins keyUU (srcL cur) (holeAt Lh (p - 1) i tmp) (i + 1) ∧
        EAt st'.data (el (sp m0) 0) ((holeAt Lh (p - 1) i tmp).take (i + 1)) := by
    intro Sy st' hm hw hw' hc1 hc2 hp2 hge
    obtain ⟨hy, hb'⟩ := move hm hw hc1
    obtain ⟨hv', hR'⟩ := keeps hm hw' (by decide)
    have hso := hm.sameOutside_within hA.wf hw'
    have hx := put_tmp hm r1 hc2 (by decide) hxw g26 g27
    rw [g24] at hx
    have hsc' := run_set2 (j := p - 1) hsc (by rw [el_el, Nat.zero_add]; exact hx)
      (by rw [el_el, Nat.zero_add, Nat.sub_add_cancel hp1]; exact hy) (by rw [hSC]; omega)
      fun a h1 h2 h3 => hso a (not_lim fun q hq b n hb => by
        rw [hSC] at h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · rw [r0, Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          dsimp only; omega
        · rw [r1, Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          rw [t24, hRp]
          dsimp only; omega)
    rw [Nat.sub_add_cancel hp1, hSCd, holeAt_take_set hpi (by omega), hLp1, holeAt_shift (by omega) hpi (by omega),
      holeAt_take_set (by omega) (by omega)] at hsc'
    refine ⟨hb', hv', hR', ins_step (h := p - 1) (by rw [hsrc]; omega) hI (by omega) (fun _ => ?_)
      (fun r h1 h2 => hlt r h1 h2), hsc'⟩
    rw [show p - 1 - 1 = p - 2 by omega, ← hLp2, ← htmpd]
    omega
  refine At2.walk hp hA (cuts := cutsS) (jt := uuJt) wLb ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `p = 1`: the hole at `0`
    have v1 : decide (p = 1) = true := e25.symm.trans hc.1
    simp only [decide_eq_true_eq] at v1
    subst v1
    obtain ⟨hpt, hb'⟩ := move hm (ww_of_edgeOk2 okLbLz) cHole.1
    have hsc' := moved hm wHole.1 hpt
    obtain ⟨hv', hR'⟩ := keeps hm wHole.1 (by decide)
    have hl3 := gLb.1
    have gk := fun j (hj : (j, Sym.var j) ∈ idG [20, 21, 22, 26, 27, 29, 30, 31, 32]) =>
      gOf_of hl3 (List.mem_append_left _ hj) E
    have f24 : gOf (σOf lz wLb.S0) E 24 = sp m0 := by
      rw [gOf_of hl3 (j := 24) (x := .ptr 0 (-776)) (by decide) E, ev_ptr r0, base_fr hA]
      exact sp_eq m0
    have hA' := into_lz hpre hS hA rfl rfl hpA hm hpc okLbLz (σc := σc) (cur := cur)
      ⟨⟨hb', ⟨(gk 20 (by decide)).trans g20, (gk 21 (by decide)).trans g21, h33⟩, h2,
        (gk 31 (by decide)).trans g31, (gk 32 (by decide)).trans g32⟩, hv',
        ⟨i, Lh, hi1, by rw [hsrc]; omega, hI, Nat.zero_le _, hsc', (gk 22 (by decide)).trans g22,
          (gk 29 (by decide)).trans g29, (gk 26 (by decide)).trans g26, (gk 27 (by decide)).trans g27, hlt⟩, f24,
        ⟨p0, R, hR.mv (gk 30 (by decide)) (gk 31 (by decide)) (gk 32 (by decide)) hR'⟩⟩
    have h22' : (gOf (σOf lz wLb.S0) E 22).toNat = i := by rw [gk 22 (by decide), ev_var]; exact hg22
    exact .done _ (Next.to 4 hA' (μ_inner (n := 3) (n' := 4) rfl (by
      show (64 - min 64 (gOf (σOf lz wLb.S0) E 22).toNat) * 2048 <
        (64 - min 64 (g 22).toNat) * 2048 + min 999 (g 25).toNat
      rw [h22', hg22, hg25]; omega) _ _))
  · -- `tmp` below `[p - 2]`: the hole at `p - 1`
    have v1 : decide (p = 1) = false := e25.symm.trans hc.2.1
    simp only [decide_eq_false_iff_not] at v1
    have v2 : decide (keyUU tmp < keyUU Lp2) = true := (lp2 (by omega)).symm.trans hc.1
    simp only [decide_eq_true_eq] at v2
    obtain ⟨hpt, hb'⟩ := move hm (ww_of_edgeOk2 okLbLb) cHole.2.1
    have hsc' := moved hm wHole.2.1 hpt
    obtain ⟨hv', hR'⟩ := keeps hm wHole.2.1 (by decide)
    have hl3 := gLb.2.1
    have gk := fun j (hj : (j, Sym.var j) ∈ idG [20, 21, 22, 26, 27, 29, 30, 31, 32]) =>
      gOf_of hl3 (List.mem_append_left _ hj) E
    have s25 : (addC m16 (.var 25)).eval E = BitVec.ofNat 64 (16 * (p - 1)) := by
      rw [ev_add, ev_lit, ev_var]; show _ + g 25 = _; rw [g25]; exact m16_sh hp1
    have f25 : gOf (σOf lb wLb.S1) E 25 = BitVec.ofNat 64 (16 * (p - 1)) :=
      (gOf_of hl3 (j := 25) (x := addC m16 (.var 25)) (by decide) E).trans s25
    have f24 : gOf (σOf lb wLb.S1) E 24 + BitVec.ofNat 64 16 = el (sp m0) (p - 1 - 1) := by
      rw [gOf_of hl3 (j := 24) (x := addL (spAdd (addC m16 (.var 25))) m16) (by decide) E, ev_add, ev_lit, m16_add,
        ev_spAdd r0, s25, base_fr hA, show 16 * (p - 1) = 16 * (p - 1 - 1 + 1) by omega]
      exact rs_el m0 (p - 1 - 1)
    have hA' := into_lb hpre hS hA rfl rfl hpA hm hpc okLbLb (σc := σc) (cur := cur)
      ⟨⟨hb', ⟨(gk 20 (by decide)).trans g20, (gk 21 (by decide)).trans g21, h33⟩, h2,
        (gk 31 (by decide)).trans g31, (gk 32 (by decide)).trans g32⟩, hv',
        ⟨p - 1, by omega, ⟨i, Lh, hi1, by rw [hsrc]; omega, hI, by omega, hsc', (gk 22 (by decide)).trans g22,
          (gk 29 (by decide)).trans g29, (gk 26 (by decide)).trans g26, (gk 27 (by decide)).trans g27,
          fun r h1 h2 => by
            by_cases hr : r = p - 2
            · subst hr; exact v2
            · exact hlt r (by omega) h2⟩, f25, f24⟩,
        ⟨p0, R, hR.mv (gk 30 (by decide)) (gk 31 (by decide)) (gk 32 (by decide)) hR'⟩⟩
    have h22' : (gOf (σOf lb wLb.S1) E 22).toNat = i := by rw [gk 22 (by decide), ev_var]; exact hg22
    have h25' : (gOf (σOf lb wLb.S1) E 25).toNat = 16 * (p - 1) := by
      rw [f25, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact .done _ (Next.to 3 hA' (μ_inner (n := 3) (n' := 3) rfl (by
      show (64 - min 64 (gOf (σOf lb wLb.S1) E 22).toNat) * 2048 + min 999 (gOf (σOf lb wLb.S1) E 25).toNat <
        (64 - min 64 (g 22).toNat) * 2048 + min 999 (g 25).toNat
      rw [h22', h25', hg22, hg25]; omega) _ _))
  · -- not below, the half's last: the right half's insertion
    have v1 : decide (p = 1) = false := e25.symm.trans hc.2.2.1
    simp only [decide_eq_false_iff_not] at v1
    have v2 : decide (keyUU tmp < keyUU Lp2) = false := (lp2 (by omega)).symm.trans hc.2.1
    simp only [decide_eq_false_iff_not] at v2
    have e1 : (SBool.cmp .eq .W64 (addL (.var 22) 1) (.var 31)).eval E = decide (i + 1 = hl cur) :=
      ev_eqN (ev_add1 (show E.vars 22 = _ from g22)) (show E.vars 31 = _ from g31) (by omega) (by omega)
    have v3 : decide (i + 1 = hl cur) = true := e1.symm.trans hc.1
    simp only [decide_eq_true_eq] at v3
    obtain ⟨hb', hv', hR', hI', hsc'⟩ := fin hm (ww_of_edgeOk2 okLbRp) wHole.2.2.1 cHole.2.2.1 cHole.2.2.2.1
      (by omega) v2
    exact left_next hpre hS hA rfl rfl hpA rfl hm (by simp only [inner, hg22]; omega) h33 h2 hil g20 g21 g22 g29
      g31 g32 hR hb' hv' hR' hI' hsc' (.inl ⟨hpc, v3, okLbRp, gLb.2.2.1⟩)
  · -- not below: the next element
    have v1 : decide (p = 1) = false := e25.symm.trans hc.2.2.1
    simp only [decide_eq_false_iff_not] at v1
    have v2 : decide (keyUU tmp < keyUU Lp2) = false := (lp2 (by omega)).symm.trans hc.2.1
    simp only [decide_eq_false_iff_not] at v2
    have e1 : (SBool.cmp .eq .W64 (addL (.var 22) 1) (.var 31)).eval E = decide (i + 1 = hl cur) :=
      ev_eqN (ev_add1 (show E.vars 22 = _ from g22)) (show E.vars 31 = _ from g31) (by omega) (by omega)
    have v3 : decide (i + 1 = hl cur) = false := e1.symm.trans hc.1
    simp only [decide_eq_false_iff_not] at v3
    obtain ⟨hb', hv', hR', hI', hsc'⟩ := fin hm (ww_of_edgeOk2 okLbLa) wHole.2.2.1 cHole.2.2.1 cHole.2.2.2.1
      (by omega) v2
    exact left_next hpre hS hA rfl rfl hpA rfl hm (by simp only [inner, hg22]; omega) h33 h2 hil g20 g21 g22 g29
      g31 g32 hR hb' hv' hR' hI' hsc' (.inr ⟨hpc, by omega, okLbLa, gLb.2.2.2⟩)

omit [Host] in
/-- `16 x` of `x`'s low `32` bits. -/
theorem ev_sh4w [Kraken.Labels] {E : Env} {x : Sym} {v : Nat} (hx : x.eval E = BitVec.ofNat 64 v) (hv : v < 2 ^ 28) :
    (sh4w x).eval E = BitVec.ofNat 64 (16 * v) := by
  show BinOp.apply .shl .W32 (UnOp.apply .trunc .W32 (x.eval E)) (BitVec.ofNat 64 4) = _
  rw [hx]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, show shiftCount .W32 (BitVec.ofNat 64 4) = 4 from rfl]
  omega

/-- **From the left half's insertion's start**, the halves presorted to `p0 < h`: the head of step `p0`. -/
theorem lp_step (hp : Placed code k) (hpre : Pre LexLe rt S L σ xs m0) (hS : 848 ≤ S)
    (hA : AtQ 16 F' k S σ xs m0 lp (fact rt S σ xs m0 1) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 1 g st.data) st := by
  obtain ⟨σc, pre, cur, hb, ⟨g20, g21, h33⟩, h2, hv, p0, Lh, R, hP, hp0⟩ := hA.p
  have hR := hP.r
  obtain ⟨h1p, -, hI, -, hsL, -, g30, g31, g32⟩ := hP
  obtain ⟨hS0, hS1, hend, hsl⟩ := nums hpre
  have hpl : pre.length + cur.length = xs.length := by simpa using hb.2.2.2.1.length_eq
  have hh : hl cur = cur.length / 2 := rfl
  have hsrc : (srcL cur).length = hl cur := by simp only [srcL, List.length_take]; omega
  set E := lp.envAt k g st.data with hE
  have r0 : E.regions[0]? = some (g 17, 56) := by rw [reg_at]; rfl
  have h17 := base48 hpre hS hA
  have hRh := el_sp_nat hpre hS (j := hl cur) (by omega)
  have hR0 := el_sp_nat hpre hS (j := 0) (by omega)
  have hV0 := elv_nat hpre hb.2.2.2.1 (i := 0) (by omega)
  rw [el_zero] at hV0 hR0
  have hRpl := R.length_take_le' p0
  have hRl : R.length = cur.length - hl cur := hR.2.2.1.1.trans (by simp only [srcR, List.length_drop])
  have hLpl := Lh.length_take_le' p0
  have hLl : Lh.length = hl cur := hI.1.trans hsrc
  have hpA : Parts 840 xs m0 pre lp g := parts_zero rfl _
  refine At2.walk hp hA (cuts := cutsS) (jt := uuJt) wLp ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hb', hso⟩ := base_leaf hpre hS hA rfl rfl hpA hm (ww_of_edgeOk2 okLpLa) hb
  have hd : ∀ (a : BitVec 64) (M : List T), (a.toNat + 16 * M.length ≤ (rspOf m0).toNat - 48 ∨
      (rspOf m0).toNat + 8 ≤ a.toNat) → ∀ q ∈ limOf lp, ∀ b n, E.regions[q.1]? = some (b, n) →
        b.toNat + q.2.2 ≤ a.toNat ∨ a.toNat + 16 * M.length ≤ b.toNat + q.2.1 := by
    intro a M ha q hq b n hb
    rw [show limOf lp = [frW] from rfl, List.mem_singleton] at hq
    subst hq
    rw [r0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    dsimp only; omega
  have hv' := keep_run hso hv (by omega) (hd _ _ (by omega))
  have hsL' := keep_run hso hsL (by rw [sp_toNat (by omega)]; omega) (hd _ _ (.inl (by rw [sp_toNat (by omega)]; omega)))
  have hR' := keep_run hso hR.2.2.2.1 (by omega) (hd _ _ (.inl (by omega)))
  have hl3 := gLp
  have gk := fun j (hj : (j, Sym.var j) ∈ idG [20, 21, 30, 31, 32]) => gOf_of hl3 (List.mem_append_left _ hj) E
  have v30 : (Sym.var 30).eval E = BitVec.ofNat 64 p0 := g30
  have s30 : (sh4 (.var 30)).eval E = BitVec.ofNat 64 (16 * p0) := by rw [sh4]; exact ev_shl4 v30 (by omega)
  have f22 : gOf (σOf la wLp.S0) E 22 = BitVec.ofNat 64 p0 := (gOf_of hl3 (j := 22) (x := .var 30) (by decide) E).trans g30
  have f29 : gOf (σOf la wLp.S0) E 29 = BitVec.ofNat 64 (16 * p0) :=
    (gOf_of hl3 (j := 29) (x := sh4w (.var 30)) (by decide) E).trans (ev_sh4w v30 (by omega))
  have f23 : gOf (σOf la wLp.S0) E 23 = el (vC m0 pre) (0 + p0) := by
    rw [gOf_of hl3 (j := 23) (x := .bin .add .W64 (.var 20) (sh4 (.var 30))) (by decide) E, ev_add, s30, Nat.zero_add,
      ev_var]
    show g 20 + _ = _
    rw [g20]
  have f24 : gOf (σOf la wLp.S0) E 24 = el (sp m0) (0 + p0 - 1) := by
    rw [gOf_of hl3 (j := 24) (x := spAdd (sh4 (.var 30))) (by decide) E, ev_spAdd r0, s30, base_fr hA, Nat.zero_add,
      show 16 * p0 = 16 * (p0 - 1 + 1) by omega]
    exact rs_el m0 (p0 - 1)
  have hA' := into_la hpre hS hA rfl rfl hpA hm hpc okLpLa (σc := σc) (cur := cur)
    ⟨⟨hb', ⟨(gk 20 (by decide)).trans g20, (gk 21 (by decide)).trans g21, h33⟩, h2,
      (gk 31 (by decide)).trans g31, (gk 32 (by decide)).trans g32⟩, hv',
      ⟨p0, Lh, h1p, by rw [hsrc]; omega, hI, by rw [el_zero]; exact hsL', f22, f29, f23, f24⟩,
      ⟨p0, R, hR.mv (gk 30 (by decide)) (gk 31 (by decide)) (gk 32 (by decide)) hR'⟩⟩
  exact .done _ (Next.to 2 hA' (μ_rank (by decide) _ _ _ _))

end

end

end ProverAsm.Bus.X64.Sort.QsK.SsUU
