module

public import ProverAsm.Bus.X64.Sort.QsK.SsUU.Table
public import ProverAsm.Bus.X64.Sort.QsK.SsUU.Walks
public import ProverAsm.Bus.X64.Sort.Qs.Tails
public import ProverAsm.Bus.X64.Sort.InsUU.Facts

/-!
# `quicksort<(usize, usize)>`'s small sort: a leaf in the frame's top

The addresses as numbers (`nums`): the entry's RSP `A0`, the slice at `R0` off the stack. Every region of a cut of the
frame's top past the frame is born (`Parts`): a part of `cur`, above `pre` (`InCur`), or of the scratch's area, the
`792` bytes below the frame's top (`InScr`). So a leaf from such a cut keeps the runtime now, the slice's `pre` and
every run of elements its writes miss (`keep_run`), and reaches a cut whose regions are such (`to_topc`).

Elements: a pair read through a region (`pair_load`), copied (`put_elem`), stored from `tmp`'s ghosts (`put_tmp`);
the code's compare of two pairs (`InsUU.condH`, `InsUU.condK`) as the key order (`lexLe_key`).
-/

namespace ProverAsm.Bus.X64.Sort.QsK.SsUU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs ProverAsm.Bus.X64.Sort.QsK.Ss
open ProverAsm.Bus.X64.Sort.SmallP (hl srcL srcR Ins cpB put_elem regions_of)
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

/-! ## Addresses as numbers -/

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}

/-- **The numbers of the addresses**: the stack's, the slice's, the slice off the stack. -/
theorem nums (hpre : Pre LexLe rt S L σ xs m0) :
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 ∧ (reg m0 .rdi).toNat + 16 * xs.length < 2 ^ 64 ∧
      ((reg m0 .rdi).toNat + 16 * xs.length ≤ (rspOf m0).toNat - S ∨
        (rspOf m0).toNat + 8 ≤ (reg m0 .rdi).toNat) := by
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre.1.1
  have hend := slice_end hpre.1.1
  obtain ⟨-, hap⟩ := (slice_facts hpre.1.1).1
  unfold Apart at hap
  rw [rsp_sub hS0] at hap
  exact ⟨hS0, hS1, hend, by omega⟩

/-- The scratch's element `j`. -/
theorem el_sp_nat (hpre : Pre LexLe rt S L σ xs m0) (hS : 848 ≤ S) {j : Nat} (hj : 16 * j ≤ 824) :
    (el (sp m0) j).toNat = (rspOf m0).toNat - 824 + 16 * j := by
  obtain ⟨hS0, hS1, -⟩ := nums hpre
  rw [toNat_add_ofNat _ _ (by rw [sp_toNat (by omega)]; omega), sp_toNat (by omega)]

omit [Host] in
/-- An address `16` below another. -/
theorem pred16_nat {x y : BitVec 64} (h : x + BitVec.ofNat 64 16 = y) (hy : 16 ≤ y.toNat) :
    x.toNat = y.toNat - 16 := by
  have h' := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h'
  have := x.isLt
  omega

/-- `cur`'s element `i`. -/
theorem el_v_nat (hpre : Pre LexLe rt S L σ xs m0) {pre cur : List T} (hp : (pre ++ cur).Perm xs) {i : Nat}
    (hi : i ≤ cur.length) : (el (vC m0 pre) i).toNat = (reg m0 .rdi).toNat + 16 * (pre.length + i) := by
  have hl : pre.length + cur.length = xs.length := by simpa using hp.length_eq
  obtain ⟨-, -, hend, -⟩ := nums hpre
  show (reg m0 .rdi + BitVec.ofNat 64 (16 * pre.length) + BitVec.ofNat 64 (16 * i)).toNat = _
  rw [addr_add, toNat_add_ofNat _ _ (by omega), Nat.mul_add]

end

/-! ## Addresses as values -/

/-- An element of an element's run. -/
theorem el_el (b : BitVec 64) (o j : Nat) : el (el b o) j = el b (o + j) := by
  show b + BitVec.ofNat 64 (16 * o) + BitVec.ofNat 64 (16 * j) = _
  rw [addr_add, ← Nat.mul_add]

theorem el_zero (b : BitVec 64) : el b 0 = b := BitVec.add_zero b

theorem el_succ (b : BitVec 64) (j : Nat) : el b j + BitVec.ofNat 64 16 = el b (j + 1) := by
  show b + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 16 = b + BitVec.ofNat 64 (16 * (j + 1))
  rw [addr_add, Nat.mul_succ]

/-- The frame's top's RSP, `16` below the scratch: element `j` of the scratch is `16 (j + 1)` past it. -/
theorem rs_el (m0 : MachineData) (j : Nat) :
    rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofInt 64 (-792) + BitVec.ofNat 64 (16 * (j + 1)) = el (sp m0) j := by
  rw [show 16 * (j + 1) = 16 + 16 * j by omega, ← addr_add, BitVec.add_assoc (rspOf m0 - BitVec.ofNat 64 48),
    show BitVec.ofInt 64 (-792) + BitVec.ofNat 64 16 = BitVec.ofInt 64 (-776) by decide, sp_eq]

/-- `x - 16 + 16`. -/
theorem m16_add (x : BitVec 64) : x + BitVec.ofNat 64 m16 + BitVec.ofNat 64 16 = x := by
  rw [BitVec.add_assoc, show BitVec.ofNat 64 m16 + BitVec.ofNat 64 16 = 0#64 by decide, BitVec.add_zero]

section
variable [Kraken.Labels] {E : Env}

theorem ev_ptr {b : BitVec 64} {n : Nat} (h0 : E.regions[0]? = some (b, n)) (o : Int) :
    (Sym.ptr 0 o).eval E = b + BitVec.ofInt 64 o := by
  show E.base 0 + _ = _
  rw [Env.base_eq h0]

theorem ev_spAdd {b : BitVec 64} {n : Nat} (h0 : E.regions[0]? = some (b, n)) (x : Sym) :
    (spAdd x).eval E = b + BitVec.ofInt 64 (-792) + x.eval E := by
  rw [spAdd, ev_add, rspS, ev_ptr h0]

/-- `x = y`, of words. -/
theorem ev_eqN {a b : Sym} {x y : Nat} (ha : a.eval E = BitVec.ofNat 64 x) (hb : b.eval E = BitVec.ofNat 64 y)
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : (SBool.cmp .eq .W64 a b).eval E = decide (x = y) := by
  rw [ev_eq, ha, hb]
  exact decide_eq_decide.mpr ⟨fun h => by
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this, fun h => h ▸ rfl⟩

/-- `x < y`, of words. -/
theorem ev_ltN {a b : Sym} {x y : Nat} (ha : a.eval E = BitVec.ofNat 64 x) (hb : b.eval E = BitVec.ofNat 64 y)
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : (SBool.cmp .ult .W64 a b).eval E = decide (x < y) := by
  rw [ev_ult, ha, hb, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

theorem ev_add1 {a : Sym} {x : Nat} (ha : a.eval E = BitVec.ofNat 64 x) :
    (addL a 1).eval E = BitVec.ofNat 64 (x + 1) := by
  rw [ev_add, ha, ev_lit, ← BitVec.ofNat_add]

theorem ev_add16 {a : Sym} {x : Nat} (ha : a.eval E = BitVec.ofNat 64 x) :
    (addC 16 a).eval E = BitVec.ofNat 64 (x + 16) := by
  rw [ev_add, ha, ev_lit, ← BitVec.ofNat_add, Nat.add_comm]

end

/-! ## Regions -/

/-- `n` bytes at `b` in `cur`, above `pre`. -/
def InCur (xs : List T) (m0 : MachineData) (pre : List T) (b : BitVec 64) (n : Nat) : Prop :=
  (reg m0 .rdi).toNat + 16 * pre.length ≤ b.toNat ∧ b.toNat + n ≤ (reg m0 .rdi).toNat + 16 * xs.length

/-- `n` bytes at `b` in the scratch's area, the `792` bytes below the frame's top. -/
def InScr (m0 : MachineData) (b : BitVec 64) (n : Nat) : Prop :=
  (rspOf m0).toNat - 840 ≤ b.toNat ∧ b.toNat + n ≤ (rspOf m0).toNat - 48

/-- A cut's regions past the frame: in `cur` or in the scratch's area. -/
def Parts [Kraken.Labels] (xs : List T) (m0 : MachineData) (pre : List T) (c : Cut2) (g : Nat → BitVec 64) : Prop :=
  ∀ r, 1 ≤ r → ∀ b n, (c.regions g)[r]? = some (b, n) → 0 < n ∧ (InCur xs m0 pre b n ∨ InScr m0 b n)

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}

theorem InCur.sl (hpre : Pre LexLe rt S L σ xs m0) {pre : List T} {b : BitVec 64} {n : Nat}
    (h : InCur xs m0 pre b n) : InSl 16 xs m0 b n := by
  obtain ⟨-, -, hend, -⟩ := nums hpre
  refine ⟨b.toNat - (reg m0 .rdi).toNat, by unfold InCur at h; omega, BitVec.eq_of_toNat_eq ?_⟩
  unfold InCur at h
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

theorem InScr.stk (hpre : Pre LexLe rt S L σ xs m0) (hS : 848 ≤ S) {b : BitVec 64} {n : Nat}
    (h : InScr m0 b n) : InStk F' S m0 b n := by
  obtain ⟨hS0, hS1, -⟩ := nums hpre
  have hF : F' = 48 := rfl
  unfold InScr at h
  refine ⟨S - 840 + (b.toNat - ((rspOf m0).toNat - 840)), by omega, BitVec.eq_of_toNat_eq ?_⟩
  rw [toNat_add_ofNat _ _ (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- The bytes a leaf from a cut with `Parts` may write. -/
theorem limOk_of_parts {pre : List T} {c : Cut2} {g : Nat → BitVec 64} (hpre : Pre LexLe rt S L σ xs m0)
    (hS : 848 ≤ S) (h0 : c.rs[0]? = some fr48) (h : Parts xs m0 pre c g) :
    LimOkS 16 F' S xs m0 c g (limOf c) := by
  intro q hq
  simp only [limOf, List.mem_filterMap] at hq
  obtain ⟨⟨p, r⟩, hpr, hq⟩ := hq
  have hr : c.rs[r]? = some p := by
    have := List.mem_zipIdx_iff_getElem?.mp hpr
    simpa using this
  by_cases hr0 : r = 0
  · subst hr0
    rw [h0] at hr
    obtain rfl := (Option.some.inj hr).symm
    simp only [↓reduceIte, Option.some.injEq] at hq
    subst hq
    exact .inl ⟨rfl, by decide⟩
  · simp only [hr0, ↓reduceIte] at hq
    split at hq
    · cases hq
    · obtain rfl := (Option.some.inj hq).symm
      have hb : (c.regions g)[r]? = some (g p.1, p.2) := by rw [Cut.regions_get, hr]; rfl
      obtain ⟨-, h'⟩ := h r (by omega) _ _ hb
      exact .inr ⟨_, _, hb, le_rfl, h'.imp (InCur.sl hpre) (InScr.stk hpre hS)⟩

omit [Host] in
/-- A run of pairs at `a` a leaf keeps: its writes' ranges miss it. -/
theorem keep_run {E : Env} {lim : List (Nat × Nat × Nat)} {d d' : DataMem}
    (hso : SameOutside d d' (InLim E lim)) {a : BitVec 64} {M : List T} (hv : ElemsAt PairAt 16 d a M)
    (hnw : a.toNat + 16 * M.length < 2 ^ 64)
    (hd : ∀ q ∈ lim, ∀ b n, E.regions[q.1]? = some (b, n) →
      b.toNat + q.2.2 ≤ a.toNat ∨ a.toNat + 16 * M.length ≤ b.toNat + q.2.1) :
    ElemsAt PairAt 16 d' a M :=
  ElemsAt.of_eq pairAt_local hv fun i hi => hso _ fun ⟨q, hq, b, n, hb, h1, h2⟩ => by
    rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
    rcases hd q hq b n hb with h | h <;> omega

end

/-! ## A leaf to a cut -/

section
variable [Host] {k : Nat} {rt : Runtime} {S L : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}

/-- The frame's base, the frame's top: `48` below the entry's RSP. -/
theorem base48 {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hpre : Pre LexLe rt S L σ xs m0) (hS : 848 ≤ S) (hA : AtQ 16 F' k S σ xs m0 c P g st) :
    (g 17).toNat = (rspOf m0).toNat - 48 := by
  obtain ⟨hS0, -⟩ := stack_bounds hpre.1.1
  have hF : F' = 48 := rfl
  rw [base_fr hA, rsp_sub (by omega), hF]

/-- A cut's region in its environment. -/
theorem reg_at (c : Cut2) (g : Nat → BitVec 64) (d : MachineData) (r : Nat) :
    (c.envAt k g d).regions[r]? = (c.rs[r]?).map fun p => (g p.1, p.2) :=
  Cut.regions_get c.toCut g r

/-- **A leaf to a cut of the frame's top**: its regions past the frame in `cur` or the scratch's area, born. -/
theorem to_topc (hpre : Pre LexLe rt S L σ xs m0) (hS : 848 ≤ S) {pre : List T} {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
    (hA : AtQ 16 F' k S σ xs m0 A P g st) (hA0 : A.rs[0]? = some fr48) (hAd : A.dirty = [(0, 0, F')])
    (hAp : Parts xs m0 pre A g) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hok : edgeOk2 (σOf B Sy) A B 1 Sy (limOf A) = true)
    (hB0 : B.rs[0]? = some fr48) (hBd : B.dirty = [(0, 0, F')])
    (hborn : ∀ r, 1 ≤ r → r < B.rs.length → r ∈ B.born) (hbd : B.bounds = [])
    (hBp : Parts xs m0 pre B (gOf (σOf B Sy) (A.envAt k g st.data)))
    (hap : ∀ r r2 b n b2 n2, 1 ≤ r → 1 ≤ r2 → r ≠ r2 →
      (B.regions (gOf (σOf B Sy) (A.envAt k g st.data)))[r]? = some (b, n) →
      (B.regions (gOf (σOf B Sy) (A.envAt k g st.data)))[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) →
      Apart b n b2 n2)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf (σOf B Sy) (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf (σOf B Sy) (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP : P' (gOf (σOf B Sy) (A.envAt k g st.data)) st'.data) :
    AtQ 16 F' k S σ xs m0 B P' (gOf (σOf B Sy) (A.envAt k g st.data)) st' := by
  have h17 : gOf (σOf B Sy) (A.envAt k g st.data) 17 = g 17 := by
    show (sv _ 17).eval _ = _; rw [sv_low2 hok (by decide)]; rfl
  have hF : F' = 48 := rfl
  refine to_cutS hpre (by omega) hA hA0 (fun q hq => by rw [hAd] at hq; exact List.mem_singleton.mp hq) hm hpc hok
    (limOk_of_parts hpre hS hA0 hAp) hB0 hBd h17 (fun r hr b n hb => ?_) hap hal
    (fun q hq => by rw [hbd] at hq; cases hq) hP
  obtain ⟨hn, h⟩ := hBp r hr b n hb
  obtain ⟨p, hp, -, -⟩ := regions_of hb
  have hlt : r < B.rs.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hp
    cases hp
  rcases h with h | h
  · exact (regOk_of_sl hpre (h.sl hpre) hn (hborn r hr hlt)).s
  · exact regOk_of_stk hpre (h.stk hpre hS) hn (hborn r hr hlt)

/-- **A leaf keeps the base**: the direction flag, the runtime now, `pre`; memory outside its writes. -/
theorem base_leaf (hpre : Pre LexLe rt S L σ xs m0) (hS : 848 ≤ S) {σc : RtState} {pre cur : List T} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
    (hA : AtQ 16 F' k S σ xs m0 A P g st) (hA0 : A.rs[0]? = some fr48) (hAd : A.dirty = [(0, 0, F')])
    (hAp : Parts xs m0 pre A g) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hw : writesWithin Sy (limOf A) = true) (hb : Base rt S σ xs m0 σc pre cur st.data) :
    Base rt S σ xs m0 σc pre cur st'.data ∧
      SameOutside st.data.dmem st'.data.dmem (InLim (A.envAt k g st.data) (limOf A)) := by
  obtain ⟨hdf, hrt, hv, hp, hd⟩ := hb
  obtain ⟨hS0, hS1, hend, hap⟩ := nums hpre
  have hF : F' = 48 := rfl
  have hso : SameOutside st.data.dmem st'.data.dmem (InLim (A.envAt k g st.data) (limOf A)) :=
    hm.sameOutside_within hA.wf hw
  have hl : pre.length + cur.length = xs.length := by simpa using hp.length_eq
  have h17 := base48 hpre hS hA
  refine ⟨⟨hm.df.trans hdf, (leaf_soS hpre (by omega) hA hA0
    (fun q hq => by rw [hAd] at hq; exact List.mem_singleton.mp hq) hm hw (limOk_of_parts hpre hS hA0 hAp)).2.2 hrt,
    keep_run hso hv (by omega) fun q hq b n hb => ?_, hp, hd⟩, hso⟩
  simp only [limOf, List.mem_filterMap] at hq
  obtain ⟨⟨p, r⟩, hpr, hq⟩ := hq
  have hr : A.rs[r]? = some p := by
    have := List.mem_zipIdx_iff_getElem?.mp hpr
    simpa using this
  by_cases hr0 : r = 0
  · subst hr0
    rw [hA0] at hr
    obtain rfl := (Option.some.inj hr).symm
    simp only [↓reduceIte, Option.some.injEq] at hq
    subst hq
    rw [reg_at, hA0] at hb
    simp only [fr48, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hf : fr48.2 = 56 := rfl
    dsimp only
    omega
  · simp only [hr0, ↓reduceIte] at hq
    split at hq
    · cases hq
    · obtain rfl := (Option.some.inj hq).symm
      rw [reg_at, hr] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      obtain ⟨-, h'⟩ := hAp r (by omega) _ _ (by rw [Cut.regions_get, hr]; rfl)
      dsimp only
      unfold InCur InScr at h'
      omega

end

/-! ## Elements -/

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- A pair through a region at byte `o`: its words. -/
theorem pair_load {E : Env} {r o : Nat} {b : BitVec 64} {n : Nat} (hb : E.regions[r]? = some (b, n)) {x : T}
    (h : PairAt E.mem0 (b + BitVec.ofNat 64 o) x) :
    E.load r o 8 = BitVec.ofNat 64 x.1 ∧ E.load r (o + 8) 8 = BitVec.ofNat 64 x.2 := by
  refine ⟨Coarsen.load_usize hb h.1, Coarsen.load_usize hb ?_⟩
  have := h.2
  rwa [off, addr_add] at this

omit [Kraken.Labels] in
/-- A pair's words are words. -/
theorem pair_lt {d : DataMem} {a : BitVec 64} {x : T} (h : PairAt d a x) : x.1 < 2 ^ 64 ∧ x.2 < 2 ^ 64 :=
  ⟨h.1.1, h.2.1⟩

/-- **`tmp` stored**: the pair whose words are ghosts 26 and 27, at byte `o` of region `r`. -/
theorem put_tmp {E : Env} {Sy : SState} {d : MachineData} (hm : Match E Sy d) {r o n : Nat} {b : BitVec 64}
    (hr : E.regions[r]? = some (b, n)) (hc : cpB Sy r o 16 tmpS = true) (hon : o + 16 ≤ n) {x : T}
    (hx : x.1 < 2 ^ 64 ∧ x.2 < 2 ^ 64) (h26 : E.vars 26 = BitVec.ofNat 64 x.1)
    (h27 : E.vars 27 = BitVec.ofNat 64 x.2) : PairAt d.dmem (b + BitVec.ofNat 64 o) x := by
  have hw : ∀ i < 16, findWrite r (o + i) Sy.mem = some (tmpS (i / 8), i % 8) := fun i hi => by
    have := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
    simpa using this
  have h1 := Coarsen.usize_leaf hm hr (off := o) (v := .var 26) (by omega) fun t ht => by
    simpa [tmpS, Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht] using hw t (by omega)
  have h2 := Coarsen.usize_leaf hm hr (off := o + 8) (v := .var 27) (by omega) fun t ht => by
    have := hw (8 + t) (by omega)
    rwa [show (8 + t) / 8 = 1 by omega, show (8 + t) % 8 = t by omega, ← Nat.add_assoc] at this
  rw [ev_var, h26, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx.1] at h1
  rw [ev_var, h27, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx.2] at h2
  exact ⟨h1, by rw [off, addr_add]; exact h2⟩

/-- **A pair copied** from byte `o'` of region `r'` to byte `o` of region `r`. -/
theorem put_pair {E : Env} {Sy : SState} {d : MachineData} (hm : Match E Sy d) {r o n : Nat} {b : BitVec 64}
    (hr : E.regions[r]? = some (b, n)) {r' o' : Nat} (hc : cpB Sy r o 16 (ldw r' o') = true) (hon : o + 16 ≤ n)
    {b' : BitVec 64} {n' : Nat} (hr' : E.regions[r']? = some (b', n')) {x : T}
    (hx : PairAt E.mem0 (b' + BitVec.ofNat 64 o') x) : PairAt d.dmem (b + BitVec.ofNat 64 o) x :=
  put_elem pairAt_moves pairAt_mapped hm hr hc hon (fun _ _ => rfl) (by rw [Env.base_eq hr']; exact hx)

/-- **The code's compare**, `jne` on the byte against `1`: `y` at most `x` by the key. -/
theorem cmpH {E : Env} {a0 a1 b0 b1 : Sym} {x y : T} (hx : x.1 < 2 ^ 64 ∧ x.2 < 2 ^ 64)
    (hy : y.1 < 2 ^ 64 ∧ y.2 < 2 ^ 64) (ha0 : a0.eval E = BitVec.ofNat 64 x.1) (ha1 : a1.eval E = BitVec.ofNat 64 x.2)
    (hb0 : b0.eval E = BitVec.ofNat 64 y.1) (hb1 : b1.eval E = BitVec.ofNat 64 y.2) :
    (SBool.not (SBool.cmp .eq .W8 (InsUU.lessF a0 a1 b0 b1) (.lit 1))).eval E = decide (keyUU y ≤ keyUU x) := by
  rw [InsUU.condH hx hy ha0 ha1 hb0 hb1]
  exact decide_eq_decide.mpr (lexLe_key hy.2 hx.2)

/-- The code's compare, `jne` on the byte tested: `x` below `y` by the key. -/
theorem cmpK {E : Env} {a0 a1 b0 b1 : Sym} {x y : T} (hx : x.1 < 2 ^ 64 ∧ x.2 < 2 ^ 64)
    (hy : y.1 < 2 ^ 64 ∧ y.2 < 2 ^ 64) (ha0 : a0.eval E = BitVec.ofNat 64 x.1) (ha1 : a1.eval E = BitVec.ofNat 64 x.2)
    (hb0 : b0.eval E = BitVec.ofNat 64 y.1) (hb1 : b1.eval E = BitVec.ofNat 64 y.2) :
    (SBool.not (SBool.cmp .eq .W8 (.bin .and .W8 (InsUU.lessF a0 a1 b0 b1) (InsUU.lessF a0 a1 b0 b1)) (.lit 0))).eval E =
      decide (keyUU x < keyUU y) := by
  rw [InsUU.condK hx hy ha0 ha1 hb0 hb1]
  have := lexLe_key hy.2 hx.2
  by_cases h : LexLe y x
  · simp [h, Nat.not_lt.mpr (this.mp h)]
  · simp [h, Nat.lt_of_not_le (mt this.mpr h)]

end

end

end ProverAsm.Bus.X64.Sort.QsK.SsUU
