module

public import ProverAsm.Bus.X64.Products.Entry
public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Runtime.PoolCarry
public import ProverX64V3Clmul.Runtime.Join

/-!
# `gkr::prove_products_with`: from cut to cut

The cuts from `f` on, as `cut2` builds them (`Std`): the frame, the `Leaves`, the GOT slots, the
local area, its return slot and the constants first (regions 0 to 23, ghosts below 26 and 400 to
413), the return slot's alias and the local area's and the constants' alignment first, the frame
dirty. An edge that keeps those ghosts (`KeepsBase`) keeps those regions.

`pstep`: a leaf of a walk at the next cut, its writes in the frame, the local area, the return slot
or the heap part (`Hp`); `Base` carried, the next cut's own facts given.
-/

namespace ProverAsm.Bus.X64.Products

open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64

set_option Elab.async false

@[expose] public section

/-- A cut as `cut2` builds it. -/
structure Std (c : Cut2) : Prop where
  rs : ∃ t, c.rs = baseRs ++ constRs ++ t
  labels : c.labels = labs ++ constLabs 10
  aliases : ∃ t, c.aliases = (.ptr 8 (-8), 9, 0) :: t
  bounds : ∃ t, c.bounds = alignB ++ constAl 10 ++ t
  dirty : ∃ t, c.dirty = (0, 0, 48) :: t

theorem cut2_std {i : Nat} {regs : List (Reg64 × Sym)} {words : List Write} {rs : List (Nat × Nat)}
    {al : List (Sym × Nat × Int)} {ro born : List Nat} {ret : Nat} {dirty : List (Nat × Nat × Nat)} :
    Std (cut2 i regs words rs al ro born ret dirty) :=
  ⟨⟨_, rfl⟩, rfl, ⟨_, rfl⟩, ⟨[], (List.append_nil _).symm⟩, ⟨_, rfl⟩⟩

/-- A cut with more bounds and its vector registers set. -/
theorem Std.with {c : Cut2} (h : Std c) (vr : List (RegMm × List Sym)) (bd : List (Sym × Nat)) :
    Std { c with vregs := vr, bounds := c.bounds ++ bd } :=
  ⟨h.rs, h.labels, h.aliases, by obtain ⟨t, ht⟩ := h.bounds; exact ⟨t ++ bd, by simp [ht]⟩, h.dirty⟩

/-- A ghost an edge may set: not a base one (below 26) nor a constant's (400 to 413). -/
def keyOk (j : Nat) : Bool := decide (26 ≤ j) && (decide (j < 400) || decide (414 ≤ j))

/-- An edge's ghosts leave the base ones and the constants'. -/
def KeepsBase (σ : List (Nat × Sym)) : Bool := σ.all fun q => keyOk q.1

/-- A base ghost. -/
def BaseG (j : Nat) : Prop := j < 26 ∨ 400 ≤ j ∧ j < 414

theorem gOf_base [Kraken.Labels] {σ : List (Nat × Sym)} (h : KeepsBase σ = true) {env : Env} {j : Nat}
    (hj : BaseG j) : gOf σ env j = env.vars j := by
  have : σ.lookup j = none := by
    induction σ with
    | nil => rfl
    | cons q σ ih =>
      obtain ⟨a, s⟩ := q
      simp only [KeepsBase, keyOk, List.all_cons, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      have ha : (j == a) = false := by simp only [BaseG] at hj; simp only [beq_eq_false_iff_ne]; omega
      simp only [List.lookup, ha]
      exact ih h.2
  simp [gOf, sv, this, Sym.eval]

theorem keyOk_not {j : Nat} (h : keyOk j = true) (hj : BaseG j) : False := by
  simp only [keyOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  simp only [BaseG] at hj
  omega

/-- The base ghosts after a call: neither `σ`'s nor a result's. -/
theorem gC_base [Kraken.Labels] {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    (hk : KeepsBase σ = true) (hr : (exOf res resM).all keyOk = true) {env : Env} {d2 : MachineData}
    {j : Nat} (hj : BaseG j) : gC σ res resM env d2 j = env.vars j := by
  simp only [exOf, List.all_append, List.all_map, Bool.and_eq_true, List.all_eq_true, Function.comp] at hr
  have h1 : res.find? (fun q => q.2 == j) = none :=
    List.find?_eq_none.mpr fun q hq he => keyOk_not (hr.1 q hq) (by rw [beq_iff_eq.mp he]; exact hj)
  have h2 : resM.find? (fun q => q.2.2 == j) = none :=
    List.find?_eq_none.mpr fun q hq he => keyOk_not (hr.2 q hq) (by rw [beq_iff_eq.mp he]; exact hj)
  simp only [gC, h1, h2]
  exact gOf_base hk hj

theorem baseRs_constRs_length : (baseRs ++ constRs).length = 24 := by
  simp [baseRs, constRs, consts_length]

/-- The base regions' ghosts are base ghosts. -/
theorem baseRs_ghosts : ∀ p ∈ baseRs ++ constRs, BaseG p.1 := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · simp only [baseRs, List.mem_cons, List.not_mem_nil, or_false] at hp
    unfold BaseG
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp hp
    rw [consts_length] at hj
    exact .inr ⟨by simp, by simp; omega⟩

theorem Std.region {c : Cut2} (h : Std c) (g : Nat → BitVec 64) {r : Nat} (hr : r < 24) :
    (c.regions g)[r]? = ((baseRs ++ constRs)[r]?).map fun p => (g p.1, p.2) := by
  obtain ⟨t, ht⟩ := h.rs
  rw [Cut.regions_get, ht, List.getElem?_append_left (by rw [baseRs_constRs_length]; exact hr)]

/-- Two standard cuts' base regions, under ghosts that agree on the base ones. -/
theorem Std.region_eq {A B : Cut2} (hA : Std A) (hB : Std B) {g g' : Nat → BitVec 64}
    (hg : ∀ j, BaseG j → g' j = g j) {r : Nat} (hr : r < 24) :
    (B.regions g')[r]? = (A.regions g)[r]? := by
  rw [hA.region g hr, hB.region g' hr]
  cases hp : (baseRs ++ constRs)[r]? with
  | none => rfl
  | some p => simp [hg p.1 (baseRs_ghosts p (List.mem_of_getElem? hp))]

/-- The constants' label regions: the `j`th at region `10 + j`. -/
theorem constLabs_lookup : ∀ j (h : j < consts.length),
    (labs ++ constLabs 10).lookup consts[j].1 = some (10 + j) := by
  decide

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

theorem Std.base {c : Cut2} (h : Std c) {g : Nat → BitVec 64} {d : MachineData} {r : Nat}
    (hr : r < 24) : (c.envAt k g d).base r = (((baseRs ++ constRs)[r]?).map fun p => g p.1).getD 0 := by
  have e : (c.envAt k g d).regions[r]? = _ := h.region g hr
  unfold Env.base
  rw [e]
  cases (baseRs ++ constRs)[r]? <;> rfl

/-- A standard cut's constants' bases: their labels'. -/
theorem Std.const_base {c : Cut2} (h : Std c) {g : Nat → BitVec 64} {d : MachineData}
    {S : SState} (hS : S.labels = c.labels) (hm : Match (c.envAt k g d) S d) :
    ∀ j (hj : j < consts.length), (c.envAt k g d).base (10 + j) = addrOf consts[j].1 := by
  intro j hj
  exact hm.labels _ _ (by rw [hS, h.labels]; exact constLabs_lookup j hj)

/-- A write range of a leaf in the frame (its first 48 bytes), the local area or the return slot. -/
def StackLim (q : Nat × Nat × Nat) : Bool :=
  (q.1 == 0 && decide (q.2.2 ≤ 48)) || (q.1 == 8 && decide (q.2.2 ≤ 3072)) || (q.1 == 9 && decide (q.2.2 ≤ 8))

/-- A write range of `A`'s own dirty ranges or of `lim` (the stack, `B`'s dirty ranges or the heap
part): in `B`'s dirty ranges, the heap part or the outer memory, `B` standard over ghosts `g'` that keep
the base ones. -/
theorem std_cov (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S) {A B : Cut2}
    (hAs : Std A) (hBs : Std B) {g g' : Nat → BitVec 64} (hgg : ∀ j, BaseG j → g' j = g j)
    {d d' : MachineData} (hb : Base m0 g d) {lim : List (Nat × Nat × Nat)}
    (hlim : ∀ q ∈ A.dirty.tail ++ lim, StackLim q = true ∨ ∀ x, InLim (A.envAt k g d) [q] x →
      InLim (B.envAt k g' d') B.dirty x ∨ Hp S σ0 T pool wp sc a m0 g x) {x : BitVec 64}
    (h : InLim (A.envAt k g d) (A.dirty ++ lim) x ∨ Hp S σ0 T pool wp sc a m0 g x) :
    InLim (B.envAt k g' d') B.dirty x ∨ Hp S σ0 T pool wp sc a m0 g' x ∨ Out σ0 S m0 T sc a x := by
  have hs := pre_stack hpre
  have hS0 := hs.1
  have hS1 := hs.2.1
  obtain ⟨hl64, hl1, hl2⟩ := hb.loc
  have hl8 : (g 24 - BitVec.ofNat 64 8).toNat = (g 24).toNat - 8 := toNat_sub_ofNat (by omega)
  rcases h with h | h
  · obtain ⟨q, hq, b, sz, hrb, h1, h2⟩ := h
    obtain ⟨tA, htA⟩ := hAs.dirty
    obtain ⟨tB, htB⟩ := hBs.dirty
    have hq0 : q ∈ (0, 0, 48) :: (tA ++ lim) := by rw [htA] at hq; simpa using hq
    have hlim' : ∀ q ∈ tA ++ lim, _ := fun q hq => hlim q (by rw [htA]; exact hq)
    have hstack : StackLim q = true → InLim (B.envAt k g' d') B.dirty x ∨ Out σ0 S m0 T sc a x := by
      intro hq'
      obtain ⟨r, lo, hi⟩ := q
      simp only [StackLim, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq' hrb h1 h2
      rcases hq' with (⟨rfl, hn⟩ | ⟨rfl, hn⟩) | ⟨rfl, hn⟩
      · refine .inl ⟨(0, 0, 48), by rw [htB]; exact List.mem_cons_self .., b, sz, ?_, ?_, ?_⟩
        · have e : (B.regions g')[0]? = (A.regions g)[0]? := Std.region_eq hAs hBs hgg (by omega)
          exact e.trans hrb
        · show b.toNat + 0 ≤ x.toNat; omega
        · show x.toNat < b.toNat + 48; omega
      · have e : (A.regions g)[8]? = some (b, sz) := hrb
        rw [hAs.region g (by omega)] at e
        have e' : (g 24, 3072) = (b, sz) := Option.some.inj e
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
        exact .inr (.inr (.inl ((below_iff hs (by omega)).mpr ⟨by omega, by omega⟩)))
      · have e : (A.regions g)[9]? = some (b, sz) := hrb
        rw [hAs.region g (by omega)] at e
        have e' : (g 25, 8) = (b, sz) := Option.some.inj e
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
        rw [hb.ret, hl8] at h1 h2
        exact .inr (.inr (.inl ((below_iff hs (by omega)).mpr ⟨by omega, by omega⟩)))
    rcases List.mem_cons.mp hq0 with rfl | hq
    · exact (hstack rfl).imp_right .inr
    · rcases hlim' q hq with hq' | hH
      · exact (hstack hq').imp_right .inr
      · exact (hH x ⟨q, List.mem_singleton_self _, b, sz, hrb, h1, h2⟩).imp_right .inl
  · exact .inr (.inl h)

/-- A standard cut's aliases: the return slot's, then `B`'s own. -/
theorem std_aliases {B : Cut2} (hBs : Std B) {g g' : Nat → BitVec 64}
    (hgg : ∀ j, BaseG j → g' j = g j) {d d' : MachineData} (hb : Base m0 g d)
    (hal : ∀ q ∈ B.aliases.tail, q.1.eval (B.envAt k g' d') = (B.envAt k g' d').base q.2.1 + BitVec.ofInt 64 q.2.2) :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k g' d') = (B.envAt k g' d').base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  obtain ⟨t, ht⟩ := hBs.aliases
  intro q hq
  rw [ht] at hq hal
  rcases List.mem_cons.mp hq with rfl | hq
  · show (B.envAt k g' d').base 8 + BitVec.ofInt 64 (-8) = (B.envAt k g' d').base 9 + BitVec.ofInt 64 0
    rw [hBs.base (by omega), hBs.base (by omega)]
    show g' 24 + BitVec.ofInt 64 (-8) = g' 25 + BitVec.ofInt 64 0
    rw [hgg 24 (.inl (by omega)), hgg 25 (.inl (by omega)), hb.ret,
      show BitVec.ofInt 64 (-8) = -BitVec.ofNat 64 8 by decide,
      BitVec.sub_eq_add_neg, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · exact hal q hq

/-- A standard cut's bounds: the local area's alignment, the constants', then `B`'s own. -/
theorem std_bounds (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {A B : Cut2}
    (hAs : Std A) (hBs : Std B) {g g' : Nat → BitVec 64} (hgg : ∀ j, BaseG j → g' j = g j)
    {d d' : MachineData} (hb : Base m0 g d) (hm : Match (A.envAt k g d) A.S d)
    (hbd : ∀ q ∈ B.bounds.drop 17, (q.1.eval (B.envAt k g' d')).toNat < q.2) :
    ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g' d')).toNat < q.2 := by
  have hBb : ∀ r, r < 24 → (B.envAt k g' d').base r = (A.envAt k g d).base r := fun r hr => by
    unfold Env.base
    rw [show (B.envAt k g' d').regions[r]? = (A.envAt k g d).regions[r]? from Std.region_eq hAs hBs hgg hr]
  have hB8 : (B.envAt k g' d').base 8 = g 24 := by
    rw [hBs.base (by omega)]; exact hgg 24 (.inl (by omega))
  obtain ⟨hl64, -, -⟩ := hb.loc
  obtain ⟨t, ht⟩ := hBs.bounds
  intro q hq
  have hdrop : B.bounds.drop 17 = t := by
    rw [ht]; exact List.drop_left' (by simp [alignB, constAl, consts_length])
  rw [ht] at hq
  rcases List.mem_append.mp hq with hq | hq
  · rcases List.mem_append.mp hq with hq | hq
    · simp only [alignB, alignFact, List.mem_cons, List.not_mem_nil, or_false] at hq
      have hal : ∀ n, n ≤ 6 → (g 24).toNat % 2 ^ n = 0 →
          ((Sym.bin .and .W64 (.ptr 8 0) (.lit (2 ^ n - 1))).eval (B.envAt k g' d')).toNat < 1 :=
        fun n hn hbn => by
          show (BinOp.apply .and .W64 ((B.envAt k g' d').base 8 + BitVec.ofInt 64 0)
            (BitVec.ofNat 64 (2 ^ n - 1))).toNat < 1
          rw [hB8]
          exact and_mask_lt hn hbn
      rcases hq with rfl | rfl | rfl
      · exact hal 6 le_rfl hl64
      · exact hal 5 (by omega) (by omega)
      · exact hal 4 (by omega) (by omega)
    · refine constAl_ok (fun j hj => ?_) (fun c hc => (consts_ok hpre c hc).align) q hq
      rw [hBb _ (by rw [consts_length] at hj; omega)]
      exact hAs.const_base rfl hm j hj
  · exact hbd q (hdrop ▸ hq)

omit [Host] in
/-- `Base` at the next cut. -/
theorem Base.next {g g' : Nat → BitVec 64} (hgg : ∀ j, BaseG j → g' j = g j) {d d' : MachineData}
    (hb : Base m0 g d) (hdf : d'.df = false) : Base m0 g' d' :=
  ⟨hdf, by rw [hgg 24 (.inl (by omega))]; exact hb.loc,
    by rw [hgg 24 (.inl (by omega)), hgg 25 (.inl (by omega))]; exact hb.ret⟩

/-- **A leaf at the next cut**: `B` under `σ`, its writes and `A`'s own dirty ranges in the stack
(`StackLim`), `B`'s dirty ranges or the heap part; `Base` carried, `B`'s new regions, extra aliases and bounds and own facts given. -/
theorem pstep (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} (hAs : Std A) (hBs : Std B) {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A (fun g d => Base m0 g d ∧ Q g d) g st)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p Sy lim = true) (hkeys : KeepsBase σ = true)
    (hlim : ∀ q ∈ A.dirty.tail ++ lim, StackLim q = true ∨ ∀ x, InLim (A.envAt k g st.data) [q] x →
      InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) B.dirty x ∨ Hp S σ0 T pool wp sc a m0 g x)
    (hfr : Fresh2 m0 st'.data (Out σ0 S m0 T sc a) B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases.tail, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds.drop 17,
      (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hQ : Q' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B (fun g d => Base m0 g d ∧ Q' g d)
      (gOf σ (A.envAt k g st.data)) st' := by
  have hgg : ∀ j, BaseG j → gOf σ (A.envAt k g st.data) j = g j := fun j hj => gOf_base hkeys hj
  have hb := hA.p.1
  exact hA.next_out hm hpc hok hfr (std_aliases hBs hgg hb hal) (std_bounds hpre hAs hBs hgg hb hA.m hbd)
    (fun x h => std_cov hpre hS hAs hBs hgg hb hlim h) ⟨hb.next hgg (hm.df.trans hb.df), hQ⟩

/-- **A call leaf at the next cut**: the callee's contract (`hspec`), then `B` under `σ` and the
results `res` (registers) and `resM` (words); the leaf's and the callee's ranges in the stack or the heap part;
`Base` carried from the callee's direction flag; the callee's effect (`CallEff`), `B`'s new regions,
extra aliases and bounds and own facts given after the call. -/
theorem pcall (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} (hAs : Std A) (hBs : Std B) {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A (fun g d => Base m0 g d ∧ Q g d) g st)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    {l : Label} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    (hspec : Spec (Kraken.Labels.label! l) Pc Qc) (hPc : Pc st1.data)
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ res resM A B p Sy lim clim [] = true) (hkeys : KeepsBase σ = true)
    (hres : (exOf res resM).all keyOk = true)
    (hlim : ∀ q ∈ A.dirty.tail ++ (lim ++ clim), StackLim q = true ∨ ∀ x, InLim (A.envAt k g st.data) [q] x →
      ∀ st2 : MachineState, InLim (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) B.dirty x ∨
        Hp S σ0 T pool wp sc a m0 g x)
    {Rc : BitVec 64 → Prop}
    (hB : ∀ st2 : MachineState, Qc st1.data st2.data →
      CallEff (A.envAt k g st.data) (Out σ0 S m0 T sc a) m0 B (gC σ res resM (A.envAt k g st.data) st2.data) p clim
        Rc st1.data st2.data ∧
      Fresh2 m0 st2.data (Out σ0 S m0 T sc a) B (gC σ res resM (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases.tail,
        q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds.drop 17,
        (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2) ∧
      st2.data.df = false ∧ Q' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ Q' g d) (gC σ res resM (A.envAt k g st.data) st2.data) st2) st1 := by
  have hb := hA.p.1
  refine At2.call hA hm hpc hspec hPc rfl (cp := []) (Rc := Rc) hok fun st2 hq => ?_
  obtain ⟨he, hfr, hal, hbd, hdf, hQ⟩ := hB st2 hq
  have hgg : ∀ j, BaseG j → gC σ res resM (A.envAt k g st.data) st2.data j = g j :=
    fun j hj => gC_base hkeys hres hj
  refine ⟨he, fun _ hc => (List.not_mem_nil hc).elim, hfr, std_aliases hBs hgg hb hal,
    std_bounds hpre hAs hBs hgg hb hA.m hbd, fun x h => ?_, hb.next hgg hdf, hQ⟩
  have h' : InLim (A.envAt k g st.data) (A.dirty ++ (lim ++ clim)) x ∨ Hp S σ0 T pool wp sc a m0 g x := by
    rwa [← List.append_assoc]
  exact (std_cov hpre hS hAs hBs hgg hb (fun q hq => (hlim q hq).imp_right fun h x hx => h x hx st2) h').imp_right
    fun h => h.imp_right .inl

/-- **A call leaf whose callee may stop** (`pcall` for a `SpecOrStop` contract, through
`At2.callS`): at `B` after a return, or at the stop `Stp`. -/
theorem pcallS (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} (hAs : Std A) (hBs : Std B) {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A (fun g d => Base m0 g d ∧ Q g d) g st)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    {l : Label} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop} {Stp : MachineState → Prop}
    (hspec : ∀ m, Pc m → Eventually (step1 Host.exe) (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Qc m st.data) ∨ Stp st)
      ⟨m, Kraken.Labels.label! l⟩) (hPc : Pc st1.data)
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat} {lim clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ res resM A B p Sy lim clim [] = true) (hkeys : KeepsBase σ = true)
    (hres : (exOf res resM).all keyOk = true)
    (hlim : ∀ q ∈ A.dirty.tail ++ (lim ++ clim), StackLim q = true ∨ ∀ x, InLim (A.envAt k g st.data) [q] x →
      ∀ st2 : MachineState, InLim (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) B.dirty x ∨
        Hp S σ0 T pool wp sc a m0 g x)
    {Rc : BitVec 64 → Prop}
    (hB : ∀ st2 : MachineState, Qc st1.data st2.data →
      CallEff (A.envAt k g st.data) (Out σ0 S m0 T sc a) m0 B (gC σ res resM (A.envAt k g st.data) st2.data) p clim
        Rc st1.data st2.data ∧
      Fresh2 m0 st2.data (Out σ0 S m0 T sc a) B (gC σ res resM (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases.tail,
        q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds.drop 17,
        (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2) ∧
      st2.data.df = false ∧ Q' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ Q' g d) (gC σ res resM (A.envAt k g st.data) st2.data) st2 ∨ Stp st2) st1 := by
  have hb := hA.p.1
  refine At2.callS hA hm hpc hspec hPc rfl (cp := []) (Rc := Rc) hok fun st2 hq => ?_
  obtain ⟨he, hfr, hal, hbd, hdf, hQ⟩ := hB st2 hq
  have hgg : ∀ j, BaseG j → gC σ res resM (A.envAt k g st.data) st2.data j = g j :=
    fun j hj => gC_base hkeys hres hj
  refine ⟨he, fun _ hc => (List.not_mem_nil hc).elim, hfr, std_aliases hBs hgg hb hal,
    std_bounds hpre hAs hBs hgg hb hA.m hbd, fun x h => ?_, hb.next hgg hdf, hQ⟩
  have h' : InLim (A.envAt k g st.data) (A.dirty ++ (lim ++ clim)) x ∨ Hp S σ0 T pool wp sc a m0 g x := by
    rwa [← List.append_assoc]
  exact (std_cov hpre hS hAs hBs hgg hb (fun q hq => (hlim q hq).imp_right fun h x hx => h x hx st2) h').imp_right
    fun h => h.imp_right .inl

/-- A runtime call's footprint, entered at `d1` with `Sr` bytes of stack: the runtime's memory, the
callee's stack and what was not data memory. -/
abbrev RtFoot (σ : RtState) (Sr : Nat) (d1 : MachineData) (x : BitVec 64) : Prop :=
  σ.own x ∨ scratch d1 Sr x ∨ (d1.dmem.get? x).isNone

/-- **A runtime call's effect** (`RtPost`), entered from the local area's base with the runtime at
`σ`: `CallEff` with footprint `RtFoot`, the bytes it is given (`G`) in the leaf's call ranges `clim`;
the runtime at `σ'` after it, when what it may now own besides was the runtime's or not data memory
at the entry (`hG'`). The cut's regions apart from the footprint are the caller's (`hap`). -/
theorem rt_callEff (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) H A (fun g d => Base m0 g d ∧ Q g d) g st)
    {Sy : SState} {st1 st2 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hr : rspOf st1.data = g 24 - 8#64) {σ σ' : RtState} (hrt : RtAt rt σ0 m0 σ st1.data)
    {G : BitVec 64 → Prop} (hpost : RtPost rt Sr σ σ' G st1.data st2.data)
    {clim : List (Nat × Nat × Nat)} (hG : ∀ x, G x → InLim (A.envAt k g st.data) clim x)
    (hG' : ∀ x, G x → σ0.own x ∨ Unm m0 x)
    (hap : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ¬RtFoot σ Sr st1.data (b + BitVec.ofNat 64 i))
    {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (A.envAt k g st.data) (Out σ0 S m0 T sc a) m0 B g' p clim (RtFoot σ Sr st1.data) st1.data st2.data ∧
      RtAt rt σ0 m0 σ' st2.data := by
  have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have unm : ∀ x, (st1.data.dmem.get? x).isNone → Unm m0 x := fun x h => by
    unfold Unm
    cases h0 : m0.dmem.get? x
    · rfl
    · have := hk1 x (by rw [h0]; rfl)
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  obtain ⟨hsv, hinv, hla, hso, hown, hgot, hth⟩ := hpost
  refine ⟨⟨fun x hx => hso x fun h => hx ?_, fun x h => ?_, hap, hsv.2, hsv.1⟩,
    hinv, ⟨hla, hgot, hth.1.trans hrt.threads.1, hth.2.trans hrt.threads.2⟩, fun x h => ?_⟩
  · rcases h with h | h | h | h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr (.inl h)))
    · exact .inl (hG x h)
    · exact .inr (.inl (.inr (.inr h)))
  · rcases h with h | h | h
    · exact (hrt.2.2 x h).imp_left .inl
    · exact .inl (callee_out hpre hSr hA.p.1.loc hr h)
    · exact .inr (unm x h)
  · rcases hown x h with h | h | h
    · exact hrt.2.2 x h
    · exact .inr (unm x h)
    · exact hG' x h

/-- Memory a call may change at the entry (`RtMem`) or a block it may free (`taken`, of `freedB`) is
the outer memory's or was not data memory. -/
theorem rtMem_out {taken : List (BitVec 64 × Nat)} (htk : taken ⊆ freedB a) {x : BitVec 64}
    (h : RtMem σ0 T sc.lines m0.dmem x ∨ InRegions taken x) :
    Out σ0 S m0 T sc a x ∨ Unm m0 x := by
  rcases h with (h | h | h) | ⟨r, hr, h⟩
  · exact .inl (.inl h)
  · exact .inr h
  · exact .inl (Out.line (line_blocks h))
  · exact .inl (.inr (.inr (.inl ⟨r, htk hr, h⟩)))

/-- A runtime call's footprint (`RtFoot`) or memory a call may change along the dispatch (`RtMem`,
the blocks it may free): what a call that frees a block may change besides its ranges. -/
abbrev RtFootG (σ0 : RtState) (T : Nat) (sc : Scratches) (taken : List (BitVec 64 × Nat)) (m0 : MachineData)
    (σ : RtState) (Sr : Nat) (d1 : MachineData) (x : BitVec 64) : Prop :=
  RtFoot σ Sr d1 x ∨ RtMem σ0 T sc.lines m0.dmem x ∨ InRegions taken x

/-- **A runtime call's effect after a dispatch** (`rt_callEff` over `RtAtM`): the call's footprint
(`RtFoot`) or the extra bytes `E` it may change, the outer memory's or not data memory at the entry,
the runtime after it at `σ'`; `G` in the leaf's ranges `clim` or `E`, and what of it the runtime owns
after the call memory a call may change along the dispatch, as are the call's new live blocks
(`LiveStep`). -/
theorem rt_callEffO (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) H A (fun g d => Base m0 g d ∧ Q g d) g st)
    {Sy : SState} {st1 st2 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hr : rspOf st1.data = g 24 - 8#64) {taken : List (BitVec 64 × Nat)} (htk : taken ⊆ freedB a) {σ σ' : RtState}
    (hrt : RtAtM rt σ0 m0 T sc.lines taken σ st1.data)
    {G : BitVec 64 → Prop} (hpost : RtPost rt Sr σ σ' G st1.data st2.data)
    {E : BitVec 64 → Prop} (hE : ∀ x, E x → Out σ0 S m0 T sc a x ∨ Unm m0 x)
    {clim : List (Nat × Nat × Nat)} (hG : ∀ x, G x → InLim (A.envAt k g st.data) clim x ∨ E x)
    (hG' : ∀ x, G x → σ'.own x → RtMem σ0 T sc.lines m0.dmem x ∨ InRegions taken x)
    (hN : LiveStep σ0 m0 T sc.lines taken σ σ')
    (hap : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ¬(RtFoot σ Sr st1.data (b + BitVec.ofNat 64 i) ∨ E (b + BitVec.ofNat 64 i)))
    {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (A.envAt k g st.data) (Out σ0 S m0 T sc a) m0 B g' p clim (fun x => RtFoot σ Sr st1.data x ∨ E x)
      st1.data st2.data ∧
      RtAtM rt σ0 m0 T sc.lines taken σ' st2.data := by
  have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have unm : ∀ x, (st1.data.dmem.get? x).isNone → Unm m0 x := fun x h => by
    unfold Unm
    cases h0 : m0.dmem.get? x
    · rfl
    · have := hk1 x (by rw [h0]; rfl)
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  obtain ⟨hsv, hinv, hla, hso, hown, hgot, -⟩ := hpost
  refine ⟨⟨fun x hx => hso x fun h => hx ?_, fun x h => ?_, hap, hsv.2, hsv.1⟩,
    ⟨hinv, hrt.1.2.step hN⟩, ⟨hla, hgot⟩, fun x h => ?_⟩
  · rcases h with h | h | h | h
    · exact .inr (.inl (.inl (.inl h)))
    · exact .inr (.inl (.inl (.inr (.inl h))))
    · rcases hG x h with h' | h'
      · exact .inl h'
      · exact .inr (.inl (.inr h'))
    · exact .inr (.inl (.inl (.inr (.inr h))))
  · rcases h with (h | h | h) | h
    · exact rtMem_out htk (hrt.2.2 x h)
    · exact .inl (callee_out hpre hSr hA.p.1.loc hr h)
    · exact .inr (unm x h)
    · exact hE x h
  · rcases hown x h with h' | h' | h'
    · exact hrt.2.2 x h'
    · exact .inl (.inr (.inl (unm x h')))
    · exact hG' x h' h

/-- **A runtime call's effect after a dispatch** (`rt_callEffO`), the extra bytes `E` memory a call
may change along the dispatch (`rtMem_out`). -/
theorem rt_callEffE (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) H A (fun g d => Base m0 g d ∧ Q g d) g st)
    {Sy : SState} {st1 st2 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hr : rspOf st1.data = g 24 - 8#64) {taken : List (BitVec 64 × Nat)} (htk : taken ⊆ freedB a) {σ σ' : RtState}
    (hrt : RtAtM rt σ0 m0 T sc.lines taken σ st1.data)
    {G : BitVec 64 → Prop} (hpost : RtPost rt Sr σ σ' G st1.data st2.data)
    {E : BitVec 64 → Prop} (hE : ∀ x, E x → RtMem σ0 T sc.lines m0.dmem x ∨ InRegions taken x)
    {clim : List (Nat × Nat × Nat)} (hG : ∀ x, G x → InLim (A.envAt k g st.data) clim x ∨ E x)
    (hG' : ∀ x, G x → σ'.own x → RtMem σ0 T sc.lines m0.dmem x ∨ InRegions taken x)
    (hN : LiveStep σ0 m0 T sc.lines taken σ σ')
    (hap : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ¬(RtFoot σ Sr st1.data (b + BitVec.ofNat 64 i) ∨ E (b + BitVec.ofNat 64 i)))
    {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (A.envAt k g st.data) (Out σ0 S m0 T sc a) m0 B g' p clim (fun x => RtFoot σ Sr st1.data x ∨ E x)
      st1.data st2.data ∧
      RtAtM rt σ0 m0 T sc.lines taken σ' st2.data :=
  rt_callEffO hpre hSr hA hm hr htk hrt hpost (fun x h => rtMem_out htk (hE x h)) hG hG' hN hap

/-- **A runtime call's effect after a dispatch** (`rt_callEffE`), the extra bytes all memory a call
may change along the dispatch: the footprint `RtFootG`. -/
theorem rt_callEffM (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) H A (fun g d => Base m0 g d ∧ Q g d) g st)
    {Sy : SState} {st1 st2 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hr : rspOf st1.data = g 24 - 8#64) {taken : List (BitVec 64 × Nat)} (htk : taken ⊆ freedB a) {σ σ' : RtState}
    (hrt : RtAtM rt σ0 m0 T sc.lines taken σ st1.data)
    {G : BitVec 64 → Prop} (hpost : RtPost rt Sr σ σ' G st1.data st2.data)
    {clim : List (Nat × Nat × Nat)}
    (hG : ∀ x, G x → InLim (A.envAt k g st.data) clim x ∨ RtMem σ0 T sc.lines m0.dmem x ∨ InRegions taken x)
    (hG' : ∀ x, G x → σ'.own x → RtMem σ0 T sc.lines m0.dmem x ∨ InRegions taken x)
    (hN : LiveStep σ0 m0 T sc.lines taken σ σ')
    (hap : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ¬RtFootG σ0 T sc taken m0 σ Sr st1.data (b + BitVec.ofNat 64 i))
    {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (A.envAt k g st.data) (Out σ0 S m0 T sc a) m0 B g' p clim (RtFootG σ0 T sc taken m0 σ Sr st1.data)
      st1.data st2.data ∧
      RtAtM rt σ0 m0 T sc.lines taken σ' st2.data :=
  rt_callEffE hpre hSr hA hm hr htk hrt hpost (fun _ h => h) hG hG' hN hap

omit [Host] in
/-- The GOT slots' label regions: the `j`th at region `2 + j`. -/
theorem labs_lookup : ∀ j (h : j < gots.length), (labs ++ constLabs 10).lookup (gotLabel gots[j]) = some (2 + j) := by
  decide

/-- **A standard cut's base regions** (the frame, the `Leaves`, the GOT slots, the local area, the
return slot, the constants), none born but the local area and the return slot: their bytes were
data memory at the entry and none of the runtime's. -/
theorem Std.old (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} (hAs : Std A)
    (hborn : ∀ r ∈ A.born, r = 8 ∨ r = 9 ∨ 24 ≤ r) {Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) H A (fun g d => Base m0 g d ∧ Q g d) g st)
    {r : Nat} (hr : r < 24) {b : BitVec 64} {n : Nat}
    (hb : (A.envAt k g st.data).regions[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧ ¬σ0.own (b + BitVec.ofNat 64 i) := by
  have hs := pre_stack hpre
  have hS0 := hs.1
  have hS1 := hs.2.1
  obtain ⟨hl64, hl1, hl2⟩ := hA.p.1.loc
  have e := hAs.region g hr
  rw [show A.regions g = (A.envAt k g st.data).regions from rfl, hb] at e
  /- the local area and the return slot: the stack -/
  have stk : b.toNat + n ≤ (rspOf m0).toNat - 48 → (rspOf m0).toNat - S ≤ b.toNat → b.toNat + n ≤ 2 ^ 64 →
      (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧ ¬σ0.own (b + BitVec.ofNat 64 i) := fun h1 h2 h3 => by
    have hx : (b + BitVec.ofNat 64 i).toNat = b.toNat + i := toNat_add_ofNat _ _ (by omega)
    refine ⟨by simpa using stack_mapped hs (b := b + BitVec.ofNat 64 i) (n := 1) (by omega) (by omega) 0 (by omega),
      fun h => (pre_rt hpre).2.2.2.1 _ ((scratchRet_iff hs).mpr ⟨by omega, by omega⟩) h⟩
  have own : r ≠ 8 → r ≠ 9 → ¬σ0.own (b + BitVec.ofNat 64 i) := fun h8 h9 h =>
    hA.outer r b n hb (fun hr' => by rcases hborn r hr' with h' | h' | h' <;> omega) i hi (.inl h)
  have hfx := hA.fixed
  have hbase : (A.envAt k g st.data).base r = b := by unfold Env.base; rw [hb]; rfl
  rcases (show r = 0 ∨ r = 1 ∨ r = 8 ∨ r = 9 ∨ (2 ≤ r ∧ r < 8) ∨ 10 ≤ r by omega) with
    rfl | rfl | rfl | rfl | ⟨h2, h8⟩ | h10
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (e.trans (by rfl : _ = some (g 17, 56))))
    have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := by rw [← hfx.base]; exact (BitVec.add_sub_cancel _ _).symm
    have h48 := rsp_sub_toNat hs (n := 48) (by omega)
    have hx : (g 17 + BitVec.ofNat 64 i).toNat = (g 17).toNat + i := toNat_add_ofNat _ _ (by rw [h17, h48]; omega)
    exact ⟨(frame_ok hpre (by omega) (by rw [hx, h17, h48]; omega) (by rw [hx, h17, h48]; omega)).1,
      own (by omega) (by omega)⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (e.trans (by rfl : _ = some (g 4, 288))))
    exact ⟨by rw [show g 4 = reg m0 .rsi from hfx.regs .rsi]; exact leaves_mapped hpre i hi, own (by omega) (by omega)⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (e.trans (by rfl : _ = some (g 24, 3072))))
    exact stk (by omega) (by omega) (by omega)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (e.trans (by rfl : _ = some (g 25, 8))))
    have h8 : (g 25).toNat = (g 24).toNat - 8 := by rw [hA.p.1.ret, toNat_sub_ofNat (by omega)]
    exact stk (by omega) (by omega) (by omega)
  · refine ⟨?_, own (by omega) (by omega)⟩
    obtain ⟨j, rfl⟩ : ∃ j, r = 2 + j := ⟨r - 2, by omega⟩
    have hj6 : j < 6 := by omega
    have hj : j < gots.length := by simp [gots]; omega
    have hl := hA.m.labels (gotLabel gots[j]) (2 + j) (by
      rw [show A.S.labels = A.labels from rfl, hAs.labels, labs_lookup j hj])
    rw [hbase] at hl
    have hn : n = 8 := by
      have e' := e.trans (by rw [List.getElem?_append_left (by simp [baseRs]; omega)] :
        _ = ((baseRs[2 + j]?).map fun p => (g p.1, p.2)))
      interval_cases j <;> exact ((by simpa [baseRs] using e'.symm : _ = b ∧ 8 = n).2).symm
    subst hn
    rw [hl]
    exact (got_facts hpre).1.mapped (List.getElem_mem _) i hi
  · refine ⟨?_, own (by omega) (by omega)⟩
    have hj : r - 10 < consts.length := by rw [consts_length]; omega
    have hcb := hAs.const_base rfl hA.m (r - 10) hj
    rw [show 10 + (r - 10) = r by omega, hbase] at hcb
    have hn : n = consts[r - 10].2 := by
      rw [List.getElem?_append_right (by simp [baseRs]; omega)] at e
      simp only [baseRs, List.length_cons, List.length_nil, constRs, List.getElem?_mapIdx,
        List.getElem?_eq_getElem hj, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at e
      exact e.2
    subst hn
    rw [hcb]
    exact (consts_ok hpre _ (List.getElem_mem _)).mapped i hi


/-- **A standard cut's base region's byte**: the entry's stack (the frame, the local area, the return
slot), the `Leaves` (an argument's), a GOT slot's or a constant's. -/
theorem Std.byte (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} (hAs : Std A)
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) H A (fun g d => Base m0 g d ∧ Q g d) g st)
    {r : Nat} (hr : r < 24) {b : BitVec 64} {n : Nat}
    (hb : (A.envAt k g st.data).regions[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    scratchRet m0 S (b + BitVec.ofNat 64 i) ∨ InRegions (a.regions m0) (b + BitVec.ofNat 64 i) ∨
      (∃ l ∈ gots, InRange (gotAddr l) 8 (b + BitVec.ofNat 64 i)) ∨
      (∃ c ∈ consts, InRange (addrOf c.1) c.2 (b + BitVec.ofNat 64 i)) := by
  have hs := pre_stack hpre
  have hS0 := hs.1
  have hS1 := hs.2.1
  obtain ⟨hl64, hl1, hl2⟩ := hA.p.1.loc
  have e := hAs.region g hr
  rw [show A.regions g = (A.envAt k g st.data).regions from rfl, hb] at e
  have stk : (rspOf m0).toNat - S ≤ b.toNat → b.toNat + n ≤ (rspOf m0).toNat + 8 →
      scratchRet m0 S (b + BitVec.ofNat 64 i) := fun h1 h2 => by
    rw [scratchRet_iff hs, toNat_add_ofNat _ _ (by omega)]
    omega
  have hfx := hA.fixed
  have hbase : (A.envAt k g st.data).base r = b := by unfold Env.base; rw [hb]; rfl
  rcases (show r = 0 ∨ r = 1 ∨ r = 8 ∨ r = 9 ∨ (2 ≤ r ∧ r < 8) ∨ 10 ≤ r by omega) with
    rfl | rfl | rfl | rfl | ⟨h2, h8⟩ | h10
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (e.trans (by rfl : _ = some (g 17, 56))))
    have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := by rw [← hfx.base]; exact (BitVec.add_sub_cancel _ _).symm
    have h48 := rsp_sub_toNat hs (n := 48) (by omega)
    exact .inl (stk (by rw [h17, h48]; omega) (by rw [h17, h48]; omega))
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (e.trans (by rfl : _ = some (g 4, 288))))
    rw [show g 4 = reg m0 .rsi from hfx.regs .rsi]
    have hlr : (reg m0 .rsi, 3 * leavesBytes) ∈ a.regions m0 := by simp [ProductsArgs.regions]
    exact .inr (.inl ⟨_, hlr, inRange_add_self (show i < 3 * leavesBytes by unfold leavesBytes; omega)⟩)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (e.trans (by rfl : _ = some (g 24, 3072))))
    exact .inl (stk (by omega) (by omega))
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (e.trans (by rfl : _ = some (g 25, 8))))
    have h8 : (g 25).toNat = (g 24).toNat - 8 := by rw [hA.p.1.ret, toNat_sub_ofNat (by omega)]
    exact .inl (stk (by omega) (by omega))
  · obtain ⟨j, rfl⟩ : ∃ j, r = 2 + j := ⟨r - 2, by omega⟩
    have hj6 : j < 6 := by omega
    have hj : j < gots.length := by simp [gots]; omega
    have hl := hA.m.labels (gotLabel gots[j]) (2 + j) (by
      rw [show A.S.labels = A.labels from rfl, hAs.labels, labs_lookup j hj])
    rw [hbase] at hl
    have hn : n = 8 := by
      have e' := e.trans (by rw [List.getElem?_append_left (by simp [baseRs]; omega)] :
        _ = ((baseRs[2 + j]?).map fun p => (g p.1, p.2)))
      interval_cases j <;> exact ((by simpa [baseRs] using e'.symm : _ = b ∧ 8 = n).2).symm
    subst hn
    rw [hl]
    exact .inr (.inr (.inl ⟨_, List.getElem_mem _, inRange_add_self hi⟩))
  · have hj : r - 10 < consts.length := by rw [consts_length]; omega
    have hcb := hAs.const_base rfl hA.m (r - 10) hj
    rw [show 10 + (r - 10) = r by omega, hbase] at hcb
    have hn : n = consts[r - 10].2 := by
      rw [List.getElem?_append_right (by simp [baseRs]; omega)] at e
      simp only [baseRs, List.length_cons, List.length_nil, constRs, List.getElem?_mapIdx,
        List.getElem?_eq_getElem hj, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at e
      exact e.2
    subst hn
    rw [hcb]
    exact .inr (.inr (.inr ⟨_, List.getElem_mem _, inRange_add_self hi⟩))

/-! ## The pool across a leaf or a call -/

/-- A byte of worker `i`'s scratch cell, or of its thread-locals that a pool ready for a dispatch reads
(`TlsScratch`). -/
def TlsCell [Kraken.Labels] (sc : Scratches) (i : Nat) (q : BitVec 64) : Prop :=
  InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q ∨ ThreadWord sc.tbs i q

/-- The pool's bytes and the workers' array (with two threads), the statics a dispatch reads, the
dispatcher's `WORKER_ID` cell and the workers' scratch cells and thread-locals: what `PoolReady` reads. -/
def PoolFoot [Kraken.Labels] (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (q : BitVec 64) : Prop :=
  (2 ≤ T ∧ InRange pool poolBytes q) ∨ (2 ≤ T ∧ InRange wp (workerBytes * T) q) ∨
    ProverX64V3Clmul.Runtime.Statics q ∨ InRange cell 8 q ∨ ∃ i < T, TlsCell sc i q

omit [Host] in
/-- **The workers' array since the entry**, with two threads: only a worker that started meanwhile has changed its
entry,
and has its record as handle (`Woken`); the dispatcher's entry is the entry's. -/
def ArrKept (σ0 : RtState) (m0 : MachineData) (wp : BitVec 64) (T : Nat) (d : DataMem) : Prop :=
  2 ≤ T → Woken T wp σ0.thr m0.dmem d ∧ ∀ q, InRange wp workerBytes q → d.get? q = m0.dmem.get? q

omit [Host] in
/-- **The pool's memory at the entry, or the record of a worker that may start later**: what the pool's memory lies in
from the entry on (`ArrKept.poolMem`). -/
def PoolRec (σ0 : RtState) (m0 : MachineData) (pool wp : BitVec 64) (T : Nat) (q : BitVec 64) : Prop :=
  PoolMem pool wp T m0.dmem q ∨ 2 ≤ T ∧ ∃ i, 0 < i ∧ i < T ∧ InRange (σ0.thr i) threadBytes q

omit [Host] in
/-- The workers' array at the entry. -/
theorem ArrKept.start {σ0 : RtState} {m0 : MachineData} {wp : BitVec 64} {T : Nat} : ArrKept σ0 m0 wp T m0.dmem :=
  fun _ => ⟨fun _ _ _ => ⟨fun h => ⟨h, rfl⟩, fun h h' => absurd h' h⟩, fun _ _ => rfl⟩

omit [Host] in
/-- The workers' array across a step in which workers may start. -/
theorem ArrKept.next {σ0 σ : RtState} {m0 : MachineData} {wp : BitVec 64} {T : Nat} {d d' : DataMem}
    (h : ArrKept σ0 m0 wp T d) (hthr : SameThreads σ0 σ) (hwk : 2 ≤ T → Woken T wp σ.thr d d')
    (h0 : 2 ≤ T → ∀ q, InRange wp workerBytes q → d'.get? q = d.get? q) : ArrKept σ0 m0 wp T d' := fun h2 =>
  ⟨(h h2).1.trans (hthr.2 ▸ hwk h2), fun q hq => (h0 h2 q hq).trans ((h h2).2 q hq)⟩

omit [Host] in
/-- The dispatcher's entry lies in the workers' array. -/
theorem entry0_array {wp : BitVec 64} {T : Nat} (h2 : 2 ≤ T) {q : BitVec 64} (h : InRange wp workerBytes q) :
    InRange wp (workerBytes * T) q := by
  unfold InRange workerBytes at *
  omega

omit [Host] in
/-- **The pool's memory since the entry** is the entry's or a later worker's record. -/
theorem ArrKept.poolMem {σ0 : RtState} {m0 : MachineData} {pool wp : BitVec 64} {T : Nat} {d : DataMem}
    (h : ArrKept σ0 m0 wp T d) {q : BitVec 64} (hq : PoolMem pool wp T d q) : PoolRec σ0 m0 pool wp T q :=
  (PoolMem.back (fun h2 => (h h2).1) (fun h2 => (h h2).2) hq).imp_right fun h => ⟨hq.1, h⟩

omit [Host] in
/-- The threads across two steps. -/
theorem _root_.ProverAsm.Bus.X64.sameThreads_trans {σ σ' σ'' : RtState}
  (h : SameThreads σ σ') (h' : SameThreads σ' σ'') :
    SameThreads σ σ'' := ⟨h'.1.trans h.1, h'.2.trans h.2⟩

omit [Host] in
/-- A byte of the pool's memory is in one of the pool's live blocks (`PoolLive`): the `Pool`, the
workers' array, or a started worker's thread block (its parker word). -/
theorem PoolLive.holds [Kraken.Labels] {σ : RtState} {p wp : BitVec 64} {T : Nat} {d : DataMem}
    (h : PoolLive σ p wp T d) {q : BitVec 64} (hq : PoolMem p wp T d q) : ∃ b ∈ σ.live, InRange b.1 b.2 q := by
  rcases hq with ⟨-, hq | hq | ⟨i, hi, ho, hq⟩⟩
  · exact ⟨_, h.1, hq⟩
  · exact ⟨_, h.2.1, hq⟩
  · exact ⟨_, (h.2.2.1 i hi ho).1, ProverAsm.Runtime.inRange_parker hq⟩

omit [Host] in
/-- `PoolLive.holds` for a later worker's record too. -/
theorem PoolLive.holdsRec [Kraken.Labels] {σ0 : RtState} {m0 : MachineData} {p wp : BitVec 64} {T : Nat}
    (h : 2 ≤ T → PoolLive σ0 p wp T m0.dmem) {q : BitVec 64} (hq : PoolRec σ0 m0 p wp T q) :
    ∃ b ∈ σ0.live, InRange b.1 b.2 q :=
  hq.elim (fun hq => PoolLive.holds (h hq.1) hq) fun ⟨h2, i, h0, hi, hq⟩ => ⟨_, ((h h2).2.2.2 i h0 hi).1, hq⟩

omit [Host] in
/-- **No byte of the pool's memory is the runtime's at `σ'`**: the pool's blocks at `σ` stay live at
`σ'` (`hpl`), and the runtime owns no byte of a live block (`LiveApart`). -/
theorem PoolLive.notOwn [Kraken.Labels] {σ σ' : RtState} {p wp : BitVec 64} {T : Nat} {d : DataMem}
    (h : 2 ≤ T → PoolLive σ p wp T d)
    (hpl : ∀ b ∈ σ.live, (∃ q, InRange b.1 b.2 q ∧ PoolMem p wp T d q) → b ∈ σ'.live)
    (hla : ∀ b ∈ σ'.live, ∀ i < b.2, ¬σ'.own (b.1 + BitVec.ofNat 64 i)) {q : BitVec 64}
    (hq : PoolMem p wp T d q) : ¬σ'.own q := by
  obtain ⟨b, hb, hin⟩ := PoolLive.holds (h hq.1) hq
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
  exact hla b (hpl b hb ⟨_, hin, hq⟩) i hi

omit [Host] in
/-- The bytes that a ready pool fixes are among those it reads. -/
theorem PoolFoot.of_fixed [Kraken.Labels] {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {q : BitVec 64}
    (h : PoolFixed T wp cell q) : PoolFoot T pool wp cell sc q := by
  rcases h with (h | h | h) | h | ⟨h2, h⟩
  · exact .inr (.inr (.inl (.inl h)))
  · exact .inr (.inr (.inl (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inl (.inr (.inr h))))
  · exact .inr (.inl ⟨h2, entry0_array h2 h⟩)

omit [Host] in
/-- The scratches across a change of memory that misses their cells and the threads' words, to the runtime at `σ'`. -/
theorem TlsScratch.keepC [Kraken.Labels] {σ : RtState} {T : Nat} {sc : Scratches} {lines : Nat → BitVec 64 × Nat}
    {d d' : DataMem} (h : TlsScratch σ T sc.tbs sc.off lines d) (hk : Kept d d') {W : BitVec 64 → Prop}
    (hs : SameOutside d d' W)
    (hc : ∀ i < T, ∀ q, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q → ¬W q) :
    TlsScratch σ T sc.tbs sc.off lines d' := fun i hi =>
  ⟨(h i hi).1.of_sameOutside hk hs fun _ hj _ => hc i hi _ (inRange_add_self hj),
    (h i hi).2.1, (h i hi).2.2.1, (h i hi).2.2.2.1, (h i hi).2.2.2.2.1,
    fun p hp => ⟨hk p ((h i hi).2.2.2.2.2.1 p hp).1, ((h i hi).2.2.2.2.2.1 p hp).2⟩, (h i hi).2.2.2.2.2.2⟩

omit [Host] in
/-- **The pool ready across a change of memory** that keeps data memory and its bytes (`PoolFoot`), the runtime's state
now `σ'` with the same threads, and the scratches holding `lines'` (`hts`): the pool's blocks (`hpl`) and the workers'
records (`hrl`) are still live. -/
theorem PoolReady.keepL [Kraken.Labels] {σ σ' : RtState} {T : Nat} {pool wp cell : BitVec 64}
    {sc : Scratches} {lines' : Nat → BitVec 64 × Nat} {d d' : DataMem} (h : PoolReady σ T pool wp cell sc d)
    {R : BitVec 64 → Prop} (hs : SameOutside d d' R) (hR : ∀ q, R q → ¬PoolFoot T pool wp cell sc q)
    (hthr : SameThreads σ σ') (hrt : LiveApart σ' d' ∧ GotSlots σ' d')
    (hts : TlsScratch σ' T sc.tbs sc.off lines' d')
    (hpl : ∀ b ∈ σ.live, (∃ q, InRange b.1 b.2 q ∧ PoolMem pool wp T d q) → b ∈ σ'.live)
    (hrl : ∀ i, 0 < i → i < T → (σ.thr i, threadBytes) ∈ σ'.live) :
    PoolReady σ' T pool wp cell { sc with lines := lines' } d' := by
  have ag : ∀ q, PoolFoot T pool wp cell sc q → d'.get? q = d.get? q := fun q hq => hs q fun hr => hR q hr hq
  exact PoolReady.carry h hthr hrt.1 hrt.2 hts hpl hrl
    (fun h2 => (h.1.2.1 h2).words.keep fun q hq => ag q (.inl ⟨h2, hq⟩)) (fun q hq => ag q (.of_fixed hq))
    fun h2 => .of_kept fun q hq => ag q (.inr (.inl ⟨h2, hq⟩))

omit [Host] in
/-- **The pool ready across writes** (the runtime's state the same) that keep data memory and miss the bytes that a
ready
pool reads, the runtime in place after them (`hrt`). -/
theorem PoolReady.keep [Kraken.Labels] {σ : RtState} {T : Nat} {pool wp cell : BitVec 64}
    {sc : Scratches} {d d' : DataMem} (h : PoolReady σ T pool wp cell sc d) (hk : Kept d d')
    {R : BitVec 64 → Prop} (hs : SameOutside d d' R) (hR : ∀ q, R q → ¬PoolFoot T pool wp cell sc q)
    (hrt : LiveApart σ d' ∧ GotSlots σ d') : PoolReady σ T pool wp cell sc d' :=
  PoolReady.keepL h (lines' := sc.lines) hs hR ⟨rfl, rfl⟩ hrt
    (TlsScratch.keepC h.1.2.2.2.1 hk hs fun i hi q hq hr => hR q hr (.inr (.inr (.inr (.inr ⟨i, hi, .inl hq⟩)))))
    (fun _ hb _ => hb) fun i h0 hi => ((h.1.2.2.2.2.2.2.1 (by omega)).2.2.2 i h0 hi).1

/-- **A byte of the pool's memory or of a worker's record is none a call may change**: none of the runtime's,
data memory, in no entry line and in no block the call may free (`SharedApart`, `PoolPre`). -/
theorem poolMem_not_heap (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {q : BitVec 64}
    (hq : PoolRec σ0 m0 pool wp T q) :
    ¬σ0.own q ∧ ¬Unm m0 q ∧ ¬InRegions (sc.blocks T) q ∧ ¬InRegions (freedB a) q := by
  have hst : ∀ i, 0 < i → i < T → InRange (σ0.thr i) threadBytes q → StartMem σ0 T sc.tbs q :=
    fun i h0 hi h => .inl ⟨i, h0, hi, .inl h⟩
  obtain ⟨-, hno, -, hnr⟩ := pre_sharedW hpre q (hq.elim (fun hq => .inl (.inl hq)) fun ⟨h2, i, h0, hi, h⟩ =>
    .inr (.inr ⟨h2, .inl (hst i h0 hi h)⟩))
  have hm : (m0.dmem.get? q).isSome := hq.elim (fun hq => (pre_poolAt hpre hq.1).2.2.2.2.2.2.2.2.2.2.2.1 q hq)
    fun ⟨h2, i, h0, hi, h⟩ => (hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2 h2).1 q (.inl (hst i h0 hi h))
  refine ⟨hno, fun h => ?_, fun ⟨b, hb, h⟩ => ?_, fun ⟨b, hb, h⟩ => hnr ⟨b, List.mem_append_right _
    (List.mem_append_left _ (freed_mem hb)), h⟩⟩
  · unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at hm
    cases hm
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    exact hnr ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨i, hi, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩), h⟩

/-- **A byte of the pool's memory at the entry is no memory a call may change** (`RtMem`) and in no
block the call may free. -/
theorem poolMem_not_rtMem (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {q : BitVec 64}
    (hq : PoolRec σ0 m0 pool wp T q) : ¬(RtMem σ0 T sc.lines m0.dmem q ∨ InRegions (freedB a) q) := by
  obtain ⟨ho, hu, hl, hf⟩ := poolMem_not_heap hpre hq
  rintro ((h | h | ⟨i, hi, h⟩) | h)
  · exact ho h
  · exact hu h
  · exact hl ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, h⟩
  · exact hf h

/-- **A live block that holds a byte of the pool's memory at the entry is an entry block the call
keeps** (`PoolNow.rtCall`'s `hFp` from a call's `F` that holds for those, `hF0`): the entry's pool
block holding the byte (`PoolLive.holds`) is in no block the call may free and no scratch line
(`poolMem_not_rtMem`, `poolMem_not_heap`), so live at `σ` (`hlive`), and two live blocks that
share a byte are one (`LiveDisjoint`). -/
theorem poolBlk_of (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {σ : RtState} {d : MachineData}
    (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d)
    (hlive : ∀ b ∈ σ0.live, b ∉ freedB a → b ∉ sc.blocks T → b ∈ σ.live) {F : BitVec 64 × Nat → Prop}
    (hF0 : ∀ b ∈ σ0.live, b ∉ freedB a → b ∉ sc.blocks T → F b) :
    ∀ b ∈ σ.live, (∃ q, InRange b.1 b.2 q ∧ PoolRec σ0 m0 pool wp T q) → F b := by
  rintro b hb ⟨q, hqb, hq⟩
  obtain ⟨b0, hb0, hq0⟩ := PoolLive.holdsRec hpre.2.2.2.1.1.2.2.2.2.2.2.1 hq
  have hnf : b0 ∉ freedB a := fun h => poolMem_not_rtMem hpre hq (.inr ⟨b0, h, hq0⟩)
  have hns : b0 ∉ sc.blocks T := fun h => (poolMem_not_heap hpre hq).2.2.1 ⟨b0, h, hq0⟩
  have hb0' := hlive b0 hb0 hnf hns
  have hla := hrt.2.1.1
  by_cases e : b = b0
  · subst e; exact hF0 b hb0 hnf hns
  · have : Std.Symm fun b b' : BitVec 64 × Nat => Apart b.1 b.2 b'.1 b'.2 :=
      ⟨fun _ _ h => ProverAsm.Commit.X64.Apart.symm h⟩
    exact (not_both (hla.2.2 b hb).2.1 (hla.2.2 b0 hb0').2.1 (hla.2.1.forall hb hb0' e) hqb hq0).elim


/-- **A worker's thread-locals that a ready pool reads are apart from the call's memory** (`pre_sharedW`). -/
theorem threadWord_shared (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {i : Nat} (hi : i < T) {q : BitVec 64}
    (h : ThreadWord sc.tbs i q) : ¬scratchRet m0 S q ∧ ¬σ0.own q ∧ GotApart q 1 ∧
      ¬InRegions (sc.regions T ++ (a.regions m0 ++ [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)])) q :=
  pre_sharedW hpre q (.inr (h.elim (fun h => .inl ⟨i, hi, .inr h⟩) fun ⟨h0, h⟩ =>
    .inr ⟨by omega, .inl (.inl ⟨i, h0, hi, .inr h⟩)⟩))

/-- **A worker's scratch cell and thread-locals are in no argument and not `IN_TASK`'s byte.** -/
theorem TlsCell.not_regions (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {i : Nat} (hi : i < T) {q : BitVec 64}
    (h : TlsCell sc i q) : ¬InRegions (a.regions m0 ++ [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)]) q := by
  rintro ⟨r, hr, hx⟩
  rcases h with h | h
  · exact hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q
      ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self ..⟩, h⟩
      ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), hx⟩
  · exact (threadWord_shared hpre hi h).2.2.2 ⟨r, List.mem_append_right _ hr, hx⟩

/-- **A worker's scratch cell and thread-locals are no memory a call may change** (`RtMem`), in no block it may free. -/
theorem TlsCell.not_heap (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {i : Nat} (hi : i < T) {q : BitVec 64}
    (hc : TlsCell sc i q) : ¬(RtMem σ0 T sc.lines m0.dmem q ∨ InRegions (freedB a) q) := by
  rintro (h | ⟨r, hr, hx⟩)
  swap
  · exact hc.not_regions hpre hi ⟨r, List.mem_append_left _ (freed_mem hr), hx⟩
  have htls := hpre.2.2.2.1.1.2.2.2.1 i hi
  rcases hc with hc | hc
  · rcases h with h | h | ⟨j, hj, h⟩
    · exact (htls.2.2.2.1 q hc).1 h
    · have hm := htls.1.2.2.2.2.2.2.2.2.1 _ hc
      rw [ProverX64V3Clmul.Runtime.addr_of_sub', Option.isNone_iff_eq_none.mp h] at hm
      cases hm
    · by_cases hij : i = j
      · subst hij
        exact (htls.2.2.2.1 q hc).2 h
      · exact htls.2.2.1 j hj hij q (.inl hc) (.inr h)
  · rcases h with h | h | ⟨j, hj, h⟩
    · exact (threadWord_shared hpre hi hc).2.1 h
    · have hm := (htls.2.2.2.2.2.1 q hc).1
      rw [Option.isNone_iff_eq_none.mp h] at hm
      cases hm
    · exact (threadWord_shared hpre hi hc).2.2.2 ⟨lineBlock (sc.lines j), List.mem_append_left _
        (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩), h⟩

/-- **A live block holds no byte of a worker's scratch cell or thread-locals**: one live at the entry by the ready pool
(`TlsScratch`), one new since then by `TlsCell.not_heap` (`LiveNewM`). -/
theorem TlsCell.not_new (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {σ : RtState}
    (hl : LiveNewM σ0 m0 T sc.lines (freedB a) σ) {i : Nat} (hi : i < T) {q : BitVec 64} (hc : TlsCell sc i q)
    {b : BitVec 64 × Nat} (hb : b ∈ σ.live) : ¬InRange b.1 b.2 q := fun hx => by
  by_cases h0 : b ∈ σ0.live
  · exact (hpre.2.2.2.1.1.2.2.2.1 i hi).2.2.2.2.2.2 q hc b h0 hx
  · exact hc.not_heap hpre hi (hl b hb h0 q hx)

/-- No byte of the stack is one `PoolReady` reads. -/
theorem PoolFoot.not_stack (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0)
    {q : BitVec 64} (hsr : scratchRet m0 S q) (hf : PoolFoot T pool wp cell sc q) : False := by
  have hsa := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sh : DispatchReads pool wp T cell m0.dmem q → False := fun hd => (pre_shared hpre q hd).1 hsr
  rcases hf with ⟨h2, h⟩ | ⟨h2, h⟩ | (h | h | h) | h | ⟨i, hi, h⟩
  · exact sh (.inl ⟨h2, .inl h⟩)
  · exact sh (.inl ⟨h2, .inr (.inl h)⟩)
  · exact sh (.inr (.inl h))
  · exact sh (.inr (.inr (.inl h)))
  · exact sh (.inr (.inr (.inr (.inr h))))
  · exact sh (.inr (.inr (.inr (.inl h))))
  · rcases h with h | h
    · exact hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q
        ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self ..⟩, h⟩ hsr
    · exact (threadWord_shared hpre hi h).1 hsr

omit [Host] in
/-- A byte `PoolReady` reads (`PoolFoot`): one a dispatch reads, or a worker's scratch cell or thread-local. -/
theorem PoolFoot.reads [Kraken.Labels] {pool wp cell : BitVec 64} {d : DataMem} {q : BitVec 64}
    (h : PoolFoot T pool wp cell sc q) :
    DispatchReads pool wp T cell d q ∨ ∃ i < T, TlsCell sc i q := by
  rcases h with ⟨h2, h⟩ | ⟨h2, h⟩ | (h | h | h) | h | h
  · exact .inl (.inl ⟨h2, .inl h⟩)
  · exact .inl (.inl ⟨h2, .inr (.inl h)⟩)
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr (.inr h))))
  · exact .inl (.inr (.inr (.inr (.inl h))))
  · exact .inr h

omit [Host] in
/-- **`PoolReady`'s bytes are data memory.** -/
theorem poolFoot_mapped [Kraken.Labels] {σ : RtState} {pool wp cell : BitVec 64} {d : DataMem}
    (h : PoolReady σ T pool wp cell sc d) {q : BitVec 64} (hq : PoolFoot T pool wp cell sc q) :
    (d.get? q).isSome := by
  obtain ⟨⟨⟨_, _, ht0, ht8, ht16, -⟩, hpp, hw, htls, -, -, -, hpoolm, hnp⟩, -⟩ := h
  have of : ∀ {b : BitVec 64} {n : Nat}, Mapped d b n → InRange b n q → (d.get? q).isSome := fun hm hr => by
    have := hm _ hr
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  rcases hq with ⟨h2, hq⟩ | ⟨h2, hq⟩ | (hq | hq | hq) | hq | ⟨i, hi, hq⟩
  · exact of (ProverX64V3Clmul.Runtime.PoolAt.bytes (hpp h2).pool).1 hq
  · exact of (ProverX64V3Clmul.Runtime.PoolAt.array (hpp h2).pool).1 hq
  · exact of (Mapped.append (Mapped.append ht0.1 ht8.1) ht16.1 : Mapped d _ (8 + 8 + 4)) hq
  · exact of hpoolm hq
  · exact of hnp.1 hq
  · exact of hw.1 hq
  · exact hq.elim (of (htls i hi).1.2.2.2.2.2.2.2.2.1) fun hq => ((htls i hi).2.2.2.2.2.1 q hq).1

/-- **A runtime call's footprint misses `PoolReady`'s bytes**: the call entered at `d1` from the
local area's base (RSP `l - 8`, `Sr` bytes of stack), the runtime at `σ` (`RtAtM`) and the pool
ready there with the scratches holding any lines; the runtime's bytes, the callee's stack and
unmapped bytes (`RtFoot`). -/
theorem foot_not_pool (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) {d1 : MachineData} (hd : rspOf d1 = l - 8#64)
    {σ : RtState} (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d1) {lines : Nat → BitVec 64 × Nat}
    (hp : PoolReady σ T pool wp cell { sc with lines := lines } d1.dmem) {q : BitVec 64}
    (hq : PoolFoot T pool wp cell sc q) : ¬RtFoot σ Sr d1 q := by
  rintro (ho | hs | hn)
  · rcases PoolFoot.reads (d := m0.dmem) hq with hD | ⟨i, hi, hc⟩
    · obtain ⟨-, hno, -, hnr⟩ := pre_shared hpre q hD
      rcases hrt.2.2 q ho with (h | h | ⟨i, hi, h⟩) | ⟨b, hb, h⟩
      · exact hno h
      · have := poolFoot_mapped hpre.2.2.2.1 hq
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
      · exact hnr ⟨lineBlock (sc.lines i), List.mem_append_left _ (List.mem_flatMap.mpr
          ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩), h⟩
      · exact hnr ⟨b, List.mem_append_right _ (List.mem_append_left _ (freed_mem hb)), h⟩
    · exact hc.elim (fun hc => ((hp.1.2.2.2.1 i hi).2.2.2.1 q hc).1 ho)
        fun hc => ((hp.1.2.2.2.1 i hi).2.2.2.2.2.1 q hc).2.1 ho
  · exact PoolFoot.not_stack hpre (callee_stack hpre hSr hl hd
      (show scratchRet d1 Sr q from Nat.lt_of_lt_of_le hs (Nat.le_add_right _ _))).1 hq
  · have := poolFoot_mapped hp hq
    rw [Option.isNone_iff_eq_none.mp hn] at this
    cases this

/-- **The runtime across writes to the stack**, its memory what a call may change at the entry
(`RtAtM`): an entry line's byte is off the stack. -/
theorem rtAtM_stack (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {σ : RtState}
    {d d' : MachineData} (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem) (hR : ∀ x, R x → scratchRet m0 S x) :
    RtAtM rt σ0 m0 T sc.lines (freedB a) σ d' :=
  hrt.frame hs hk (fun x hx ho => rtMemT_not_stack hpre (hrt.2.2 x ho) (hR x hx))
    fun l hl i hi h => (pre_rt hpre).2.2.2.2.2 l hl i hi (hR _ h)

/-- **The pool ready across writes to the stack**, the scratches holding any lines (a dispatch
changes them), the runtime in place after them (`hrt`). -/
theorem PoolReady.stackL (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0)
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d d' : DataMem}
    (h : PoolReady σ T pool wp cell { sc with lines := lines } d) (hk : Kept d d') {R : BitVec 64 → Prop}
    (hs : SameOutside d d' R) (hR : ∀ x, R x → scratchRet m0 S x) (hrt : LiveApart σ d' ∧ GotSlots σ d') :
    PoolReady σ T pool wp cell { sc with lines := lines } d' :=
  PoolReady.keep h hk hs (fun q hr hf => PoolFoot.not_stack hpre (hR q hr) hf) hrt

/-- **The pool ready across writes to the stack.** -/
theorem PoolReady.stack (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0)
    {σ : RtState} {d d' : DataMem}
    (h : PoolReady σ T pool wp cell sc d) (hk : Kept d d') {R : BitVec 64 → Prop}
    (hs : SameOutside d d' R) (hR : ∀ x, R x → scratchRet m0 S x) (hrt : LiveApart σ d' ∧ GotSlots σ d') :
    PoolReady σ T pool wp cell sc d' :=
  PoolReady.stackL hpre (lines := sc.lines) h hk hs hR hrt

omit [Host] in
/-- Each of the scratches' `lines` is memory the call may change: the runtime's at the entry, not
data memory then, an entry line's or a byte of the blocks the call may free (`taken`). -/
def LinesIn (σ0 : RtState) (m0 : MachineData) (T : Nat) (sc : Scratches) (taken : List (BitVec 64 × Nat))
    (lines : Nat → BitVec 64 × Nat) : Prop :=
  ∀ i < T, ∀ p, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p →
    σ0.own p ∨ Unm m0 p ∨ InRegions (sc.blocks T) p ∨ InRegions taken p

omit [Host] in
/-- **The pool ready now**, the scratches holding some `lines` (a dispatch changes them, `RtStep`),
each line memory the call may change (`LinesIn`), the workers' array as at the entry but for the workers started since
(`ArrKept`), the threads the entry's. -/
def PoolNow [Kraken.Labels] (σ0 : RtState) (m0 : MachineData) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (taken : List (BitVec 64 × Nat)) (d : DataMem) : Prop :=
  ∃ lines : Nat → BitVec 64 × Nat, PoolReady σ T pool wp cell { sc with lines := lines } d ∧
    LinesIn σ0 m0 T sc taken lines ∧ ArrKept σ0 m0 wp T d ∧ SameThreads σ0 σ

omit [Host] in
/-- The pool ready with the entry's lines and threads. -/
theorem PoolNow.of_ready [Kraken.Labels] {σ0 : RtState} {m0 : MachineData} {σ : RtState} {T : Nat}
    {pool wp cell : BitVec 64} {sc : Scratches} {taken : List (BitVec 64 × Nat)} {d : DataMem}
    (h : PoolReady σ T pool wp cell sc d) (ha : ArrKept σ0 m0 wp T d) (ht : SameThreads σ0 σ) :
    PoolNow σ0 m0 σ T pool wp cell sc taken d :=
  ⟨sc.lines, h, fun i hi _ hp => .inr (.inr (.inl ⟨lineBlock (sc.lines i),
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, hp⟩)), ha, ht⟩

omit [Host] in
/-- `PoolNow` for more blocks taken. -/
theorem PoolNow.mono [Kraken.Labels] {σ0 : RtState} {m0 : MachineData} {σ : RtState} {T : Nat}
    {pool wp cell : BitVec 64} {sc : Scratches} {taken taken' : List (BitVec 64 × Nat)} {d : DataMem}
    (h : PoolNow σ0 m0 σ T pool wp cell sc taken d) (hsub : ∀ x, InRegions taken x → InRegions taken' x) :
    PoolNow σ0 m0 σ T pool wp cell sc taken' d :=
  let ⟨lines, hr, hl, ha⟩ := h
  ⟨lines, hr, fun i hi p hp => (hl i hi p hp).imp_right (Or.imp_right (Or.imp_right (hsub p))), ha⟩

omit [Host] in
/-- **The pool ready now across writes** that keep data memory and miss the bytes that a ready pool reads, the runtime
in
place after them (`hrt`). -/
theorem PoolNow.write [Kraken.Labels] {taken : List (BitVec 64 × Nat)} {σ : RtState} {d d' : DataMem}
    (h : PoolNow σ0 m0 σ T pool wp cell sc taken d) (hk : Kept d d') {R : BitVec 64 → Prop} (hs : SameOutside d d' R)
    (hR : ∀ q, R q → ¬PoolFoot T pool wp cell sc q) (hrt : LiveApart σ d' ∧ GotSlots σ d') :
    PoolNow σ0 m0 σ T pool wp cell sc taken d' :=
  let ⟨lines, hr, hl, ha, ht⟩ := h
  have ag : 2 ≤ T → ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q := fun h2 q hq =>
    hs q fun hx => hR q hx (.inr (.inl ⟨h2, hq⟩))
  ⟨lines, PoolReady.keep hr hk hs hR hrt, hl, ha.next ht (fun h2 =>
      .of_kept (ag h2))
    fun h2 q hq => ag h2 q (entry0_array h2 hq), ht⟩

/-- **The pool ready now across writes to the stack.** -/
theorem PoolNow.stack (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0)
    {taken : List (BitVec 64 × Nat)} {σ : RtState} {d d' : DataMem} (h : PoolNow σ0 m0 σ T pool wp cell sc taken d)
    (hk : Kept d d') {R : BitVec 64 → Prop} (hs : SameOutside d d' R) (hR : ∀ x, R x → scratchRet m0 S x)
    (hrt : LiveApart σ d' ∧ GotSlots σ d') : PoolNow σ0 m0 σ T pool wp cell sc taken d' :=
  h.write hk hs (fun q hx => PoolFoot.not_stack hpre (hR q hx)) hrt

/-- **The pool ready now across a runtime call** (`RtPost`, the runtime from `σ` to `σ'`, the caller
giving it `G`) entered at `d1` from the local area's base (RSP `l - 8`, `Sr` bytes of stack), the
runtime at `σ` (`RtAtM`): the call keeps the live blocks of `F` (`hkl`), the scratches' lines among
them (`hFl`); `G` misses `PoolReady`'s bytes (`hGp`); the call's other footprint misses them by
`foot_not_pool`, and a scratch cell's byte the runtime owns after it was its before. It keeps the
pool's blocks live (`hFp`: `F` holds for a live block that holds a byte of the pool's memory at the
entry, so no block the call may free, `poolMem_not_rtMem`), so the runtime owns no byte of them. -/
theorem PoolNow.rtCall (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) {d1 d2 : MachineData} (hd : rspOf d1 = l - 8#64)
    {σ σ' : RtState} (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d1)
    (h : PoolNow σ0 m0 σ T pool wp cell sc (freedB a) d1.dmem)
    {G : BitVec 64 → Prop} (hpost : RtPost rt Sr σ σ' G d1 d2) {F : BitVec 64 × Nat → Prop}
    (hkl : ∀ b ∈ σ.live, F b → b ∈ σ'.live)
    (hFl : ∀ lines, PoolReady σ T pool wp cell { sc with lines := lines } d1.dmem → ∀ i < T,
      0 < (lines i).2 → F (lineBlock (lines i)))
    (hGp : ∀ x, G x → ¬PoolFoot T pool wp cell sc x)
    (hFp : ∀ b ∈ σ.live, (∃ q, InRange b.1 b.2 q ∧ PoolRec σ0 m0 pool wp T q) → F b)
    (hrt' : RtAtM rt σ0 m0 T sc.lines (freedB a) σ' d2) :
    PoolNow σ0 m0 σ' T pool wp cell sc (freedB a) d2.dmem := by
  obtain ⟨hsv, -, -, hso, hown, -, hthr⟩ := hpost
  obtain ⟨lines, hpr, hli, ha, ht⟩ := h
  have hRf : ∀ q, (σ.own q ∨ scratch d1 Sr q ∨ G q ∨ (d1.dmem.get? q).isNone) →
      ¬PoolFoot T pool wp cell sc q := fun q hx hf => by
    rcases hx with hx | hx | hx | hx
    · exact foot_not_pool hpre hSr hl hd hrt hpr hf (.inl hx)
    · exact foot_not_pool hpre hSr hl hd hrt hpr hf (.inr (.inl hx))
    · exact hGp q hx hf
    · exact foot_not_pool hpre hSr hl hd hrt hpr hf (.inr (.inr hx))
  have hpl : ∀ b ∈ σ.live, (∃ q, InRange b.1 b.2 q ∧ PoolMem pool wp T d1.dmem q) → b ∈ σ'.live :=
    fun b hb ⟨q, hq, hm⟩ => hkl b hb (hFp b hb ⟨q, hq, ha.poolMem hm⟩)
  have hrl : ∀ i, 0 < i → i < T → (σ.thr i, threadBytes) ∈ σ'.live := fun i h0 hi => by
    have hb := ((hpr.1.2.2.2.2.2.2.1 (by omega)).2.2.2 i h0 hi).1
    refine hkl _ hb (hFp _ hb ⟨σ.thr i, by unfold InRange threadBytes; simp, .inr ⟨by omega, i, h0, hi, ?_⟩⟩)
    rw [ht.2]
    unfold InRange threadBytes
    simp
  have ag : 2 ≤ T → ∀ q, InRange wp (workerBytes * T) q → d2.dmem.get? q = d1.dmem.get? q := fun h2 q hq =>
    hso q fun hx => hRf q hx (.inr (.inl ⟨h2, hq⟩))
  -- What the runtime owns after the call is none of a worker's cells.
  have hno : ∀ i < T, ∀ p, TlsCell sc i p → ¬σ'.own p := fun i hi p hp ho => by
    have hf : PoolFoot T pool wp cell sc p := .inr (.inr (.inr (.inr ⟨i, hi, hp⟩)))
    rcases hown p ho with h | h | h
    · exact hRf p (.inl h) hf
    · exact hRf p (.inr (.inr (.inr h))) hf
    · exact hGp p h hf
  have hts : TlsScratch σ' T sc.tbs sc.off lines d2.dmem := fun i hi => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hpr.1.2.2.2.1 i hi
    refine ⟨h1.of_sameOutside hsv.2 hso fun j hj _ hr => hRf _ hr
        (.inr (.inr (.inr (.inr ⟨i, hi, .inl (ProverAsm.Commit.X64.inRange_add _ hj)⟩)))),
      fun h0 => hkl _ (h2 h0) (hFl lines hpr i hi h0), h3, fun p hp => ⟨hno i hi p (.inl hp), (h4 p hp).2⟩,
      (congrFun hthr.1 i).trans h5, fun p hp => ⟨hsv.2 p (h6 p hp).1, hno i hi p (.inr hp), (h6 p hp).2.2⟩,
      fun p hp b hb hin => ?_⟩
    exact TlsCell.not_new hpre hrt'.1.2 hi hp hb hin
  exact ⟨lines, PoolReady.keepL (sc := { sc with lines := lines }) hpr hso hRf hthr hrt'.2.1 hts hpl hrl, hli,
    ha.next ht (fun h2 => .of_kept (ag h2))
      fun h2 q hq => ag h2 q (entry0_array h2 hq), sameThreads_trans ht hthr⟩

/-! ## The pool between a publication and the join -/

omit [Host] in
/-- Two bytes of the `Pool` at the same address are at the same offset. -/
theorem pool_ofNat_inj {p : BitVec 64} {i j : Nat} (hi : i < poolBytes) (hj : j < poolBytes)
    (e : p + BitVec.ofNat 64 i = p + BitVec.ofNat 64 j) : i = j := by
  have e' : p + BitVec.ofNat 64 i - p = p + BitVec.ofNat 64 j - p := by rw [e]
  rw [BitVec.add_comm p, BitVec.add_sub_cancel, BitVec.add_comm p, BitVec.add_sub_cancel] at e'
  have h := congrArg BitVec.toNat e'
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hj (by decide))] at h

/-- **An address that is not one of the `Pool`'s at the offsets `X`.** -/
def OffX (X : Nat → Prop) (pool q : BitVec 64) : Prop :=
  ∀ i < poolBytes, X i → q ≠ pool + BitVec.ofNat 64 i

omit [Host] in
theorem OffX.of_not {X : Nat → Prop} {pool q : BitVec 64} (h : ¬InRange pool poolBytes q) : OffX X pool q :=
  fun _ hi _ e => h (e ▸ inRange_add_self hi)

omit [Host] in
/-- **Memory with the `Pool`'s bytes at `X` those of `d0`**, the others `d`'s. -/
theorem restoreX (X : Nat → Prop) {pool : BitVec 64} {d d0 : DataMem} (hm : Mapped d pool poolBytes)
    (hm0 : Mapped d0 pool poolBytes) : ∃ d' : DataMem, (∀ q, OffX X pool q → d'.get? q = d.get? q) ∧
      (∀ i < poolBytes, X i → d'.get? (pool + BitVec.ofNat 64 i) = d0.get? (pool + BitVec.ofNat 64 i)) ∧ Kept d d' := by
  classical
  let f : Nat → UInt8 := fun i => ((if X i then d0 else d).get? (pool + BitVec.ofNat 64 i)).getD 0
  have hin : ∀ i < poolBytes, (pool + BitVec.ofNat 64 i - pool).toNat = i := fun i hi => by
    unfold poolBytes at hi; bv_omega
  refine ⟨writeBytes d pool f poolBytes, fun q hq => ?_, fun i hi hx => ?_, kept_writeBytes _ _ _ _⟩
  · rw [get?_writeBytes _ _ _ _ _ (by decide)]
    split
    · rename_i h
      have hx : ¬X (q - pool).toNat := fun hx => hq _ h hx (ProverX64V3Clmul.Runtime.addr_of_sub' pool q).symm
      have hs := hm _ h
      show some (((if X _ then d0 else d).get? _).getD 0) = _
      rw [ite_eq_right hx]
      rw [ProverX64V3Clmul.Runtime.addr_of_sub'] at hs ⊢
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
      rw [hv]; rfl
    · rfl
  · rw [get?_writeBytes _ _ _ _ _ (by decide), hin i hi, ite_eq_left hi]
    have hs := hm0 i hi
    show some (((if X i then d0 else d).get? _).getD 0) = _
    rw [ite_eq_left hx]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
    rw [hv]; rfl

/-- **The pool between a dispatch's publication and its join** (from the publication to the join's
end), so with two threads: with the `Pool`'s bytes at the offsets `X` as in some `d0`, the pool is ready for a dispatch
(`PoolReady`), the scratches holding some `lines` (`LinesIn`); memory now differs from `d0` only at these offsets (the
publication's, `PubOff`, up to `drain`'s return; with the join's, `JoinOff`, after), the workers' array and the threads
as `PoolNow` states them.
Writes to the `Pool` at `X` (`PoolMid.write`) and `drain` (`PoolMid.dispatch`) keep it; at `drain`'s
return with `X` the publication's it gives `JoinAt` (`PoolMid.joinAt`); the join's release of the
locks makes it `PoolNow` (`PoolMid.join`, by `PoolAt.of_join`). -/
def PoolMid [Kraken.Labels] (X : Nat → Prop) (σ0 : RtState) (m0 : MachineData) (σ : RtState) (T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches) (taken : List (BitVec 64 × Nat)) (d : DataMem) : Prop :=
  2 ≤ T ∧ ∃ (d0 : DataMem) (lines : Nat → BitVec 64 × Nat), PoolReady σ T pool wp cell { sc with lines := lines } d0 ∧
    Kept d0 d ∧ (∀ q, OffX X pool q → d.get? q = d0.get? q) ∧ LinesIn σ0 m0 T sc taken lines ∧
    ArrKept σ0 m0 wp T d0 ∧ SameThreads σ0 σ

omit [Host] in
/-- The pool ready now is between a publication and the join. -/
theorem PoolMid.of_now [Kraken.Labels] {X : Nat → Prop} {σ0 : RtState} {m0 : MachineData} {σ : RtState} {T : Nat}
    {pool wp cell : BitVec 64} {sc : Scratches} {taken : List (BitVec 64 × Nat)}
    {d : DataMem} (h2 : 2 ≤ T) (h : PoolNow σ0 m0 σ T pool wp cell sc taken d) :
    PoolMid X σ0 m0 σ T pool wp cell sc taken d :=
  let ⟨lines, hr, hl, ha, ht⟩ := h
  ⟨h2, d, lines, hr, fun _ h => h, fun _ _ => rfl, hl, ha, ht⟩

omit [Host] in
/-- `PoolMid` for more offsets written. -/
theorem PoolMid.mono [Kraken.Labels] {X : Nat → Prop} {σ0 : RtState} {m0 : MachineData} {σ : RtState} {T : Nat}
    {pool wp cell : BitVec 64} {sc : Scratches} {taken : List (BitVec 64 × Nat)}
    {X' : Nat → Prop} {d : DataMem} (h : PoolMid X σ0 m0 σ T pool wp cell sc taken d) (hX : ∀ i, X i → X' i) :
    PoolMid X' σ0 m0 σ T pool wp cell sc taken d :=
  let ⟨h2, d0, lines, hr, hk, hag, hl⟩ := h
  ⟨h2, d0, lines, hr, hk, fun q hq => hag q fun i hi hx => hq i hi (hX i hx), hl⟩

omit [Host] in
/-- **What a ready pool reads outside the `Pool` is none of the `Pool`'s**: the bytes it fixes, the workers' array and
their cells and thread-locals. -/
theorem PoolReady.off [Kraken.Labels] {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {d : DataMem}
    (h : PoolReady σ T pool wp cell sc d) (h2 : 2 ≤ T) {q : BitVec 64}
    (hq : ProverX64V3Clmul.Runtime.Statics q ∨ PoolFixed T wp cell q ∨ InRange wp (workerBytes * T) q ∨
      ∃ i < T, TlsCell sc i q) : ¬InRange pool poolBytes q := fun hp => by
  have P := h.1.2.1 h2
  have hm : PoolMem pool wp T d q := ⟨h2, .inl hp⟩
  have harr : ¬InRange wp (workerBytes * T) q := not_both (ProverX64V3Clmul.Runtime.PoolAt.bytes P.pool).2
    (ProverX64V3Clmul.Runtime.PoolAt.array P.pool).2 P.workers hp
  rcases hq with (h' | h' | h') | (h' | h' | ⟨-, h'⟩) | h' | ⟨i, hi, h'⟩
  · exact (P.statics q hm).1 (.inl h')
  · exact (P.statics q hm).1 (.inr (.inl h'))
  · exact (P.statics q hm).2 h'
  · exact (P.statics q hm).1 h'
  · exact (P.statics q hm).2 h'
  · exact harr (entry0_array h2 h')
  · exact harr h'
  · exact (h.1.2.2.2.1 i hi).2.2.2.2.2.2 q h' _ (h.1.2.2.2.2.2.2.1 h2).1 hp

omit [Host] in
/-- **A pool ready for a dispatch before the publication**: memory `d0` with `TOPOLOGY` and the pool between two
dispatches, and what memory now keeps of it: the `Pool`'s bytes but at `X`, the workers' array, the statics and the
`WORKER_ID` cell. -/
theorem PoolMid.base [Kraken.Labels] {X : Nat → Prop} {σ0 : RtState} {m0 : MachineData} {σ : RtState} {T : Nat}
    {pool wp cell : BitVec 64} {sc : Scratches} {taken : List (BitVec 64 × Nat)}
    {d : DataMem} (h : PoolMid X σ0 m0 σ T pool wp cell sc taken d) : ∃ d0, TopologyAt T d0 ∧ PoolAt pool wp T d0 ∧
      (∀ i < poolBytes, ¬X i → d.get? (pool + BitVec.ofNat 64 i) = d0.get? (pool + BitVec.ofNat 64 i)) ∧
      ∀ q, InRange wp (workerBytes * T) q ∨ ProverX64V3Clmul.Runtime.Statics q ∨ InRange cell 8 q →
        d.get? q = d0.get? q := by
  obtain ⟨h2, d0, lines, hr, -, hag, -⟩ := h
  refine ⟨d0, hr.1.1, (hr.1.2.1 h2).pool, fun i hi hx => hag _ fun j hj hxj e => hx (pool_ofNat_inj hi hj e ▸ hxj),
    fun q hq => hag q (.of_not (PoolReady.off hr h2 ?_))⟩
  rcases hq with hq | hq | hq
  · exact .inr (.inr (.inl hq))
  · exact .inl hq
  · exact .inr (.inl (.inl (.inr (.inr hq))))

omit [Host] in
/-- The threads between a publication and the join are the entry's. -/
theorem PoolMid.threads [Kraken.Labels] {X : Nat → Prop} {σ0 : RtState} {m0 : MachineData} {σ : RtState} {T : Nat}
    {pool wp cell : BitVec 64} {sc : Scratches} {taken : List (BitVec 64 × Nat)}
    {d : DataMem} (h : PoolMid X σ0 m0 σ T pool wp cell sc taken d) : SameThreads σ0 σ :=
  let ⟨_, _, _, _, _, _, _, _, ht⟩ := h
  ht

omit [Host] in
/-- The workers' array between a publication and the join. -/
theorem PoolMid.arr [Kraken.Labels] {X : Nat → Prop} {σ0 : RtState} {m0 : MachineData} {σ : RtState} {T : Nat}
    {pool wp cell : BitVec 64} {sc : Scratches} {taken : List (BitVec 64 × Nat)}
    {d : DataMem} (h : PoolMid X σ0 m0 σ T pool wp cell sc taken d) : ArrKept σ0 m0 wp T d := by
  obtain ⟨h2, d0, lines, hr, -, hag, -, ha, ht⟩ := h
  have ag : ∀ q, InRange wp (workerBytes * T) q → d.get? q = d0.get? q := fun q hq =>
    hag q (.of_not (PoolReady.off hr h2 (.inr (.inr (.inl hq)))))
  exact ha.next ht (fun _ => .of_kept ag)
    fun _ q hq => ag q (entry0_array h2 hq)

omit [Host] in
/-- The scratches' lines now. -/
theorem PoolMid.lines [Kraken.Labels] {X : Nat → Prop} {σ0 : RtState} {m0 : MachineData} {σ : RtState} {T : Nat}
    {pool wp cell : BitVec 64} {sc : Scratches} {taken : List (BitVec 64 × Nat)}
    {d : DataMem} (h : PoolMid X σ0 m0 σ T pool wp cell sc taken d) :
    ∃ lines : Nat → BitVec 64 × Nat, TlsScratch σ T sc.tbs sc.off lines d ∧ LinesIn σ0 m0 T sc taken lines := by
  obtain ⟨h2, d0, lines, hr, hk, hag, hl, -⟩ := h
  exact ⟨lines, TlsScratch.keepC hr.1.2.2.2.1 hk (W := fun q => ¬OffX X pool q)
    (fun q hq => hag q (Classical.not_not.mp hq))
    fun i hi q hq hn => hn (.of_not (PoolReady.off hr h2 (.inr (.inr (.inr ⟨i, hi, .inl hq⟩))))), hl⟩

omit [Host] in
/-- **The `Pool` at `drain`'s return** (`JoinAt`, by `JoinAt.of_lock`): written only at the
publication's offsets since `d0`, `entry` and `exited` `0` and the dispatch lock taken. -/
theorem PoolMid.joinAt [Kraken.Labels] {X : Nat → Prop} {σ0 : RtState} {m0 : MachineData} {σ : RtState} {T : Nat}
    {pool wp cell : BitVec 64} {sc : Scratches} {taken : List (BitVec 64 × Nat)}
    {d : DataMem} (h : PoolMid X σ0 m0 σ T pool wp cell sc taken d)
    (hX : ∀ i, X i → ProverX64V3Clmul.Runtime.PubOff i)
    (hpnw : NoWrap (addrOf globalPanicCountLabel) 8)
    (he : WordAt d (pool + BitVec.ofNat 64 ProverAsm.Runtime.poolEntry) 8 0)
    (hx : WordAt d (pool + BitVec.ofNat 64 ProverAsm.Runtime.poolExited) 8 0)
    (hl : WordAt d (pool + BitVec.ofNat 64 poolDispatchLock) 4 1) : ProverX64V3Clmul.Runtime.JoinAt pool d :=
  let ⟨h2, _, _, hr, hk, hag, _⟩ := h
  ProverX64V3Clmul.Runtime.JoinAt.of_lock (hr.1.2.1 h2).pool hk
    (fun _ hi hp => hag _ fun _ hj hxj e => hp (pool_ofNat_inj hi hj e ▸ hX _ hxj))
    (fun _ hi => hag _ (.of_not (PoolReady.off hr h2 (.inl (.inr (.inr (inRange_add_self hi))))))) hpnw he hx hl

omit [Host] in
/-- **The join**: written only at the publication's and the join's offsets since `d0`, with both
locks' futex words and the panic payload back to `0` and the gate closed, the pool is ready now. -/
theorem PoolMid.join [Kraken.Labels] {X : Nat → Prop} {σ0 : RtState} {m0 : MachineData} {σ : RtState} {T : Nat}
    {pool wp cell : BitVec 64} {sc : Scratches} {taken : List (BitVec 64 × Nat)}
    {d : DataMem} (h : PoolMid X σ0 m0 σ T pool wp cell sc taken d)
    (hX : ∀ i, X i → ProverX64V3Clmul.Runtime.PubOff i ∨ ProverX64V3Clmul.Runtime.JoinOff i)
    (hl : WordAt d (pool + BitVec.ofNat 64 poolDispatchLock) 4 0)
    (hpl : WordAt d (pool + BitVec.ofNat 64 poolPanicLock) 4 0)
    (hpay : WordAt d (pool + BitVec.ofNat 64 poolPanicPayload) 8 0)
    (hcl : ∃ v, entryClosed ≤ v ∧ WordAt d (pool + BitVec.ofNat 64 ProverAsm.Runtime.poolEntry) 8 v)
    (hrt : LiveApart σ d ∧ GotSlots σ d) : PoolNow σ0 m0 σ T pool wp cell sc taken d := by
  obtain ⟨h2, d0, lines, hr, hk, hag, hli, ha, ht⟩ := h
  have hpp := hr.1.2.1 h2
  have harr : ∀ q, InRange wp (workerBytes * T) q → d.get? q = d0.get? q := fun q hq =>
    hag q (.of_not (PoolReady.off hr h2 (.inr (.inr (.inl hq)))))
  have P : PoolAt pool wp T d := ProverX64V3Clmul.Runtime.PoolAt.of_join hpp.pool hk
    (fun i hi h1 h2 => hag _ fun j hj hx e => (hX j hx).elim (fun h => h1 (pool_ofNat_inj hi hj e ▸ h))
      fun h => h2 (pool_ofNat_inj hi hj e ▸ h))
    harr (fun q hq => hag q (.of_not (PoolReady.off hr h2 (.inl hq)))) hl hpl hpay
  have hwk : 2 ≤ T → Woken T wp σ.thr d0 d := fun _ =>
    .of_kept harr
  exact ⟨lines, PoolReady.carry (sc := { sc with lines := lines }) hr ⟨rfl, rfl⟩ hrt.1 hrt.2
      (TlsScratch.keepC (sc := sc) hr.1.2.2.2.1 hk (W := fun q => ¬OffX X pool q)
        (fun q hq => hag q (Classical.not_not.mp hq))
        fun i hi q hq hn => hn (.of_not (PoolReady.off hr h2 (.inr (.inr (.inr ⟨i, hi, .inl hq⟩))))))
      (fun _ hb _ => hb) (fun i h0 hi => ((hr.1.2.2.2.2.2.2.1 h2).2.2.2 i h0 hi).1)
      (fun _ => ⟨P.2.2.2.2.1, P.2.2.2.2.2.1, P.2.2.2.2.2.2.1, P.2.2.2.2.2.2.2.1, P.2.2.2.2.2.2.2.2.1, hcl⟩)
      (fun q hq => hag q (.of_not (PoolReady.off hr h2 (.inr (.inl hq))))) hwk,
    hli, ha.next ht hwk fun _ q hq => harr q (entry0_array h2 hq), ht⟩

omit [Host] in
/-- **The pool between a publication and the join across a step** that keeps data memory, and keeps the bytes that a
ready
pool fixes but for the `Pool`'s at the offsets `X`, to the runtime at `σ'` with the scratches holding `lines'`; workers
may have started meanwhile (`Woken`). -/
theorem PoolMid.step [Kraken.Labels] {X : Nat → Prop} {σ0 : RtState} {m0 : MachineData} {σ : RtState} {T : Nat}
    {pool wp cell : BitVec 64} {sc : Scratches} {taken : List (BitVec 64 × Nat)}
    {σ' : RtState} {d d' : DataMem} (h : PoolMid X σ0 m0 σ T pool wp cell sc taken d) (hthr : SameThreads σ σ')
    (hrt : LiveApart σ' d' ∧ GotSlots σ' d')
    (hag : ∀ q, InRange pool poolBytes q ∨ PoolFixed T wp cell q → OffX X pool q → d'.get? q = d.get? q)
    {lines' : Nat → BitVec 64 × Nat} (hts : TlsScratch σ' T sc.tbs sc.off lines' d')
    (hli : LinesIn σ0 m0 T sc taken lines')
    (hpl : ∀ b ∈ σ.live, (∃ q, InRange b.1 b.2 q ∧ PoolMem pool wp T d q) → b ∈ σ'.live)
    (hrl : ∀ i, 0 < i → i < T → (σ.thr i, threadBytes) ∈ σ'.live) (hwk : Woken T wp σ.thr d d') :
    PoolMid X σ0 m0 σ' T pool wp cell sc taken d' := by
  obtain ⟨h2, d0, lines, hr, hk0, hag0, -, ha, ht⟩ := h
  have hpp := hr.1.2.1 h2
  have offA : ∀ q, InRange wp (workerBytes * T) q → OffX X pool q := fun q hq =>
    .of_not (PoolReady.off hr h2 (.inr (.inr (.inl hq))))
  have harr : ∀ q, InRange wp (workerBytes * T) q → d.get? q = d0.get? q := fun q hq => hag0 q (offA q hq)
  have hself : InRange pool poolBytes pool := by unfold InRange poolBytes; simp
  have Lp := hpl _ (hr.1.2.2.2.2.2.2.1 h2).1 ⟨pool, hself, h2, .inl hself⟩
  have hmp := (hrt.1.2.2 _ Lp).1
  obtain ⟨d1, ho, hx, hk1⟩ := restoreX X hmp (ProverX64V3Clmul.Runtime.PoolAt.bytes hpp.pool).1
  have hfix : ∀ q, InRange pool poolBytes q ∨ PoolFixed T wp cell q → d1.get? q = d0.get? q := fun q hq => by
    by_cases hq' : OffX X pool q
    · exact (ho q hq').trans ((hag q hq hq').trans (hag0 q hq'))
    · unfold OffX at hq'
      push Not at hq'
      obtain ⟨i, hi, hxi, rfl⟩ := hq'
      exact hx i hi hxi
  have hwk1 : Woken T wp σ.thr d0 d1 := ((Woken.of_kept harr).trans hwk).trans
    (.of_kept fun q hq => ho q (offA q hq))
  have hts1 : TlsScratch σ' T sc.tbs sc.off lines' d1 := TlsScratch.keepC hts hk1 (W := InRange pool poolBytes)
    (fun q hq => ho q (.of_not hq)) fun i hi q hq hp => (hts i hi).2.2.2.2.2.2 q (.inl hq) _ Lp hp
  have hr1 := PoolReady.carry hr hthr (LibcWitness.LiveApart.kept hrt.1 hk1)
    (LibcWitness.GotSlots.frame hrt.2 fun l hl i hi => ho _ (.of_not fun hp => hrt.2.2.1 _ Lp l hl i hi hp)) hts1
    (fun b hb ⟨q, hq, hm⟩ => hpl b hb ⟨q, hq, (ProverX64V3Clmul.Runtime.poolMem_congr harr q).mpr hm⟩) hrl
    (fun _ => hpp.words.keep fun q hq => hfix q (.inl hq)) (fun q hq => hfix q (.inr hq)) fun _ => hwk1
  refine ⟨h2, d1, lines', hr1, fun q hq => ?_, fun q hq => (ho q hq).symm, hli,
    ha.next ht (fun _ => hwk1) fun _ q hq => hfix q (.inr (.inr (.inr ⟨h2, hq⟩))), sameThreads_trans ht hthr⟩
  by_cases hp : InRange pool poolBytes q
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hp
    exact hmp i hi
  · rwa [← ho q (.of_not hp)]

/-- **A byte of the pool's memory in `PoolReady`'s bytes** (`PoolFoot`) is the `Pool`'s or the
workers' array's: the pool's memory is apart from the statics and the `WORKER_ID` cell (`SharedApart`), and lies in live
blocks, which hold no worker's cell or thread-local (`TlsScratch`). -/
theorem PoolFoot.of_poolMem (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {q : BitVec 64}
    (hm : PoolMem pool wp T m0.dmem q) (hf : PoolFoot T pool wp cell sc q) :
    InRange pool poolBytes q ∨ InRange wp (workerBytes * T) q := by
  have hsa := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rcases hf with ⟨-, h⟩ | ⟨-, h⟩ | (h | h | h) | h | ⟨i, hi, h⟩
  · exact .inl h
  · exact .inr h
  · exact (hsa.1 q hm (.inl h)).elim
  · exact (hsa.1 q hm (.inr (.inl h))).elim
  · exact (hsa.1 q hm (.inr (.inr (.inr h)))).elim
  · exact (hsa.1 q hm (.inr (.inr (.inl h)))).elim
  · obtain ⟨b, hb, hin⟩ := PoolLive.holds (hpre.2.2.2.1.1.2.2.2.2.2.2.1 hm.1) hm
    exact ((hpre.2.2.2.1.1.2.2.2.1 i hi).2.2.2.2.2.2 q h b hb hin).elim

omit [Host] in
/-- **A `Pool` byte is not the workers' array's** (the `Pool` apart from it, `hpw`). -/
theorem pool_not_array [Kraken.Labels] {d : DataMem} (hpa : PoolAt pool wp T d)
    (hpw : Apart pool poolBytes wp (workerBytes * T)) {q : BitVec 64} (hq : InRange pool poolBytes q) :
    ¬InRange wp (workerBytes * T) q :=
  not_both (ProverX64V3Clmul.Runtime.PoolAt.bytes hpa).2 (ProverX64V3Clmul.Runtime.PoolAt.array hpa).2 hpw hq

/-- **What a dispatch writes to wake its workers**: a parker word of a worker started at the entry, or of a later one,
which
lies in its record. -/
def RecW [Kraken.Labels] (σ0 : RtState) (T : Nat) (m0 : MachineData) (x : BitVec 64) : Prop :=
  ParkerW T m0.dmem x ∨ 2 ≤ T ∧ ∃ i, 0 < i ∧ i < T ∧ InRange (σ0.thr i) threadBytes x

omit [Host] in
/-- A woken worker's parker word is among what a dispatch writes besides its job's. -/
theorem RecW.wake [Kraken.Labels] {x : BitVec 64} (h : RecW σ0 T m0 x) : WakeW σ0 T sc m0 x :=
  h.imp_right fun ⟨h2, i, h0, hi, hx⟩ => ⟨h2, .inl (.inl (.inl ⟨i, h0, hi, .inl hx⟩))⟩

/-- **A woken worker's parker word is off the `Pool` and the workers' array, and nothing a ready pool reads**: a later
worker's record is a live block (`PoolLive`) and off what a dispatch reads (`LateOff`). -/
theorem RecW.not_foot (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {x : BitVec 64} (h : RecW σ0 T m0 x) :
    ¬InRange pool poolBytes x ∧ ¬InRange wp (workerBytes * T) x ∧ ¬PoolFoot T pool wp cell sc x := by
  have hr := hpre.2.2.2.1
  rcases h with ⟨h2, i, hi, hw, hx⟩ | ⟨h2, i, h0, hi, hx⟩
  · have hpa := pre_poolAt hpre h2
    have hm := ParkerW.poolMem (pre_poolAt hpre) ⟨h2, i, hi, hw, hx⟩
    rw [workersOf_eq hpa] at hw hx
    obtain ⟨j, hj, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hx
    obtain ⟨o1, o2⟩ := ((hr.1.2.1 h2).parker i hi hw).2 j hj
    exact ⟨o1, o2, fun hf => (PoolFoot.of_poolMem hpre hm hf).elim o1 o2⟩
  · obtain ⟨o1, o2, o3, o4⟩ := hr.2.2.1 h2 x (.inl (.inl ⟨i, h0, hi, .inl hx⟩))
    refine ⟨o1, o2, ?_⟩
    rintro (⟨-, h⟩ | ⟨-, h⟩ | (h | h | h) | h | ⟨j, hj, h⟩)
    · exact o1 h
    · exact o2 h
    · exact o3 (.inl h)
    · exact o3 (.inr (.inl h))
    · exact o4 h
    · exact o3 (.inr (.inr h))
    · exact (hr.1.2.2.2.1 j hj).2.2.2.2.2.2 x h _ ((hr.1.2.2.2.2.2.2.1 h2).2.2.2 i h0 hi).1 hx

/-- **The parker word of a worker that is started now** does not wrap around and is a woken worker's (`RecW`): the
worker had started at the entry, or its handle is its record (`Woken.started`). -/
theorem ArrKept.parker (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {d : DataMem}
    (h : ArrKept σ0 m0 wp T d) (h2 : 2 ≤ T) {i : Nat} (hi : i < T)
    (hw : WordAt d (ProverAsm.Runtime.onceAddr wp i) 4 0) :
    NoWrap (ProverAsm.Runtime.parkerOf d wp i) 4 ∧
      ∀ j < 4, RecW σ0 T m0 (ProverAsm.Runtime.parkerOf d wp i + BitVec.ofNat 64 j) := by
  have hr := hpre.2.2.2.1
  have e : ∀ d', ProverAsm.Runtime.parkerOf d' wp i = threadOf d' wp i + BitVec.ofNat 64 threadParker := fun _ => rfl
  rcases (h h2).1.started (h h2).2 hi hw with ⟨s1, s2⟩ | ⟨h0, s2⟩
  · have ep : ProverAsm.Runtime.parkerOf d wp i = ProverAsm.Runtime.parkerOf m0.dmem wp i := by rw [e, e, s2]
    rw [ep]
    refine ⟨((hr.1.2.1 h2).parker i hi s1).1, fun j hj => .inl ⟨h2, i, hi, ?_, ?_⟩⟩
    · rw [workersOf_eq (pre_poolAt hpre h2)]; exact s1
    · rw [workersOf_eq (pre_poolAt hpre h2)]; exact inRange_add_self hj
  · have hb := ((hr.1.2.2.2.2.2.2.1 h2).2.2.2 i h0 hi).1
    have hnw := ((pre_rt hpre).2.2.1.2.2 _ hb).2.1
    rw [e, s2]
    refine ⟨by unfold NoWrap threadParker threadBytes at *; bv_omega, fun j hj => .inr ⟨h2, i, h0, hi, ?_⟩⟩
    unfold InRange threadParker threadBytes
    bv_omega

omit [Host] in
/-- **Writes that touch `PoolReady`'s bytes only at the `Pool`'s offsets `X`** (a publication's,
`drain`'s counter, the join's words). -/
def PoolW [Kraken.Labels] (X : Nat → Prop) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (W : BitVec 64 → Prop) : Prop :=
  ∀ q, W q → PoolFoot T pool wp cell sc q → ∃ i < poolBytes, X i ∧ q = pool + BitVec.ofNat 64 i

/-- **What writes `PoolW` keep**: the `Pool`'s bytes but at `X`, the workers' array, the statics and
the `WORKER_ID` cell (`pool_not_array`, `PoolFoot.of_poolMem`); none is a worker's cell's or thread-local's. -/
theorem PoolW.agree (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (h2 : 2 ≤ T)
    (hpw : 2 ≤ T → Apart pool poolBytes wp (workerBytes * T)) {X : Nat → Prop} {W : BitVec 64 → Prop}
    (hW : PoolW X T pool wp cell sc W) {d d' : DataMem} (hs : SameOutside d d' W) :
    (∀ i < poolBytes, ¬X i → d'.get? (pool + BitVec.ofNat 64 i) = d.get? (pool + BitVec.ofNat 64 i)) ∧
    (∀ q, InRange wp (workerBytes * T) q ∨ ProverX64V3Clmul.Runtime.Statics q ∨ InRange cell 8 q →
      d'.get? q = d.get? q) ∧
    ∀ i < T, ∀ q, TlsCell sc i q → ¬W q := by
  /- a written byte of `PoolReady`'s is the `Pool`'s, so neither the array's nor another's -/
  have hin : ∀ q, W q → PoolFoot T pool wp cell sc q → ¬InRange pool poolBytes q ∨
      InRange wp (workerBytes * T) q → False := fun q hw hf hn => by
    obtain ⟨i, hi, -, rfl⟩ := hW q hw hf
    exact hn.elim (· (inRange_add_self hi)) (pool_not_array (pre_poolAt hpre h2) (hpw h2) (inRange_add_self hi))
  have hpm : ∀ q, ProverX64V3Clmul.Runtime.Statics q ∨ InRange cell 8 q ∨
      (∃ i < T, TlsCell sc i q) → W q → False := fun q hq hw => by
    have hf : PoolFoot T pool wp cell sc q := .inr (.inr hq)
    obtain ⟨i, hi, -, rfl⟩ := hW q hw hf
    rcases PoolFoot.of_poolMem hpre ⟨h2, .inl (inRange_add_self hi)⟩ hf with _ | h
    · have hsa := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hm : PoolMem pool wp T m0.dmem (pool + BitVec.ofNat 64 i) :=
        ⟨h2, .inl (inRange_add_self hi)⟩
      rcases hq with (h | h | h) | h | ⟨j, hj, h⟩
      · exact hsa.1 _ hm (.inl h)
      · exact hsa.1 _ hm (.inr (.inl h))
      · exact hsa.1 _ hm (.inr (.inr (.inr h)))
      · exact hsa.1 _ hm (.inr (.inr (.inl h)))
      · exact (hpre.2.2.2.1.1.2.2.2.1 j hj).2.2.2.2.2.2 _ h _ (hpre.2.2.2.1.1.2.2.2.2.2.2.1 h2).1
          (inRange_add_self hi)
    · exact hin _ hw hf (.inr h)
  refine ⟨fun i hi hx => hs _ fun hw => ?_, fun q hq => hs q fun hw => ?_, fun i hi q hq hw =>
    hpm q (.inr (.inr ⟨i, hi, hq⟩)) hw⟩
  · obtain ⟨j, hj, hxj, e⟩ := hW _ hw (.inl ⟨h2, inRange_add_self hi⟩)
    exact hx (pool_ofNat_inj hi hj e ▸ hxj)
  · rcases hq with h | h
    · exact hin q hw (.inr (.inl ⟨h2, h⟩)) (.inr h)
    · exact hpm q (h.imp_right .inl) hw

/-- **The pool between a publication and the join across writes** that touch `PoolReady`'s bytes
only at the `Pool`'s offsets `X` (`PoolW`): the publication (from `PoolNow` by `PoolMid.of_now`),
the stack, `IN_TASK`, the wake loop's parker words, the join's words; the runtime in place after them (`hrt`). -/
theorem PoolMid.write (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0)
    (hpw : 2 ≤ T → Apart pool poolBytes wp (workerBytes * T)) {X : Nat → Prop} {taken : List (BitVec 64 × Nat)}
    {σ : RtState} {d d' : DataMem} (h : PoolMid X σ0 m0 σ T pool wp cell sc taken d) (hk : Kept d d')
    {W : BitVec 64 → Prop} (hs : SameOutside d d' W) (hW : PoolW X T pool wp cell sc W)
    (hrt : LiveApart σ d' ∧ GotSlots σ d') : PoolMid X σ0 m0 σ T pool wp cell sc taken d' := by
  have h2 := h.1
  obtain ⟨-, hst, hc⟩ := PoolW.agree hpre h2 hpw hW hs
  obtain ⟨lines, hts, hli⟩ := h.lines
  have hr := h.2.choose_spec.choose_spec.1
  refine h.step ⟨rfl, rfl⟩ hrt (fun q hq ho => hs q fun hw => ?_)
    (TlsScratch.keepC hts hk hs fun i hi q hq => hc i hi q (.inl hq)) hli (fun _ hb _ => hb)
    (fun i h0 hi => ((hr.1.2.2.2.2.2.2.1 h2).2.2.2 i h0 hi).1)
    (.of_kept fun q hq => hst q (.inl hq))
  obtain ⟨i, hi, hx, e⟩ := hW q hw (hq.elim (fun h => .inl ⟨h2, h⟩) .of_fixed)
  exact ho i hi hx e

/-- **The pool between a publication and the join across writes to the stack.** -/
theorem PoolMid.stack (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {X : Nat → Prop}
    {taken : List (BitVec 64 × Nat)} {σ : RtState} {d d' : DataMem} (h : PoolMid X σ0 m0 σ T pool wp cell sc taken d)
    (hk : Kept d d') {R : BitVec 64 → Prop} (hs : SameOutside d d' R) (hR : ∀ x, R x → scratchRet m0 S x)
    (hrt : LiveApart σ d' ∧ GotSlots σ d') : PoolMid X σ0 m0 σ T pool wp cell sc taken d' :=
  h.write hpre (fun h2 => (hpre.2.2.2.1.1.2.1 h2).workers) hk hs
    (fun q hw hf => (PoolFoot.not_stack hpre (hR q hw) hf).elim) hrt

/-! ## The runtime across a dispatch -/

omit [Host] in
/-- The runtime's state for a callee that may call the runtime or dispatch (`next_site`,
`next_inline`). -/
theorem RtAtM.rtAt [Kraken.Labels] {σ0 σ : RtState} {m0 d : MachineData} {T : Nat}
    {lines : Nat → BitVec 64 × Nat} {taken : List (BitVec 64 × Nat)} (h : RtAtM rt σ0 m0 T lines taken σ d) :
    ProverAsm.Runtime.RtAt rt σ d.dmem :=
  ⟨h.1.1, h.2.1⟩

omit [Host] in
/-- **Memory a call may change now is memory it could change at the entry** or a byte of the
blocks the call may free (`taken`): the runtime now at `σ` (`RtAtM`), the scratches now holding
`lines` (`LinesIn`), memory since kept mapped. -/
theorem RtMem.entry [Kraken.Labels] {taken : List (BitVec 64 × Nat)} {σ : RtState}
    {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : RtAtM rt σ0 m0 T sc.lines taken σ d) (hli : LinesIn σ0 m0 T sc taken lines) (hk : Kept m0.dmem d.dmem)
    {p : BitVec 64} (h : RtMem σ T lines d.dmem p) : RtMem σ0 T sc.lines m0.dmem p ∨ InRegions taken p := by
  rcases h with h | h | ⟨i, hi, h⟩
  · exact hrt.2.2 p h
  · refine .inl (.inr (.inl ?_))
    cases h0 : m0.dmem.get? p
    · rfl
    · have := hk p (by rw [h0]; rfl)
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  · rcases hli i hi p h with h | h | ⟨r, hr, h⟩ | h
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
      exact .inl (.inr (.inr ⟨j, List.mem_range.mp hj, h⟩))
    · exact .inr h

omit [Host] in
/-- **The live blocks across a dispatch** (`RtStep`): a new one lies in memory a call may change along
the dispatch (`RtMem.entry`). -/
theorem RtStep.liveStep [Kraken.Labels] {taken : List (BitVec 64 × Nat)} {σ σ' : RtState}
    {lines lines' : Nat → BitVec 64 × Nat}
    {d d' : MachineData} (hrt : RtAtM rt σ0 m0 T sc.lines taken σ d) (hli : LinesIn σ0 m0 T sc taken lines)
    (hk : Kept m0.dmem d.dmem) (hs : RtStep rt T sc.tbs sc.off σ lines σ' lines' d d') :
    LiveStep σ0 m0 T sc.lines taken σ σ' := fun b hb => by
  by_cases h : b ∈ σ.live
  · exact .inl h
  · exact .inr fun x hx => RtMem.entry hrt hli hk (hs.2.2.2.2.2.1 b hb h x hx)

omit [Host] in
/-- **The runtime after a dispatch** (`RtStep`) from the runtime at `σ` (`RtAtM`), the scratches
holding `lines` (`LinesIn`) and memory kept mapped since the entry: the runtime at `σ'` as `RtAtM`,
the scratches holding `lines'` (`TlsScratch`, `LinesIn`). -/
theorem RtStep.entry [Kraken.Labels] {taken : List (BitVec 64 × Nat)} {σ σ' : RtState}
    {lines lines' : Nat → BitVec 64 × Nat}
    {d d' : MachineData} (hrt : RtAtM rt σ0 m0 T sc.lines taken σ d) (hli : LinesIn σ0 m0 T sc taken lines)
    (hk : Kept m0.dmem d.dmem) (hs : RtStep rt T sc.tbs sc.off σ lines σ' lines' d d') :
    RtAtM rt σ0 m0 T sc.lines taken σ' d' ∧ TlsScratch σ' T sc.tbs sc.off lines' d'.dmem ∧
      LinesIn σ0 m0 T sc taken lines' :=
  ⟨⟨⟨hs.1.1, hrt.1.2.step (RtStep.liveStep hrt hli hk hs)⟩, hs.1.2,
      fun p hp => RtMem.entry hrt hli hk (hs.2.2.2.2.1 p hp)⟩, hs.2.1,
    fun i hi p hp => (RtMem.entry hrt hli hk (hs.2.2.1 i hi p hp)).elim
      (fun h => h.imp_right (Or.imp_right fun ⟨j, hj, h⟩ =>
        .inl ⟨_, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, h⟩))
      fun h => .inr (.inr (.inr h))⟩

omit [Host] in
/-- **A dispatch as a runtime call** (`RtPost`): the runtime from `σ` to `σ'` with the workers'
scratches from `lines` to `lines'` (`RtStep`), the callee-saved registers kept, memory changed only
on the stack of `Sr` bytes, in memory the runtime may change (`RtMem`) and in `W`. The bytes it gives
the runtime are the scratches' old lines and `W`. -/
theorem RtStep.rtPost [Kraken.Labels] {rt : Runtime} {T : Nat} {tbs : Nat → BitVec 64} {off Sr : Nat}
    {σ σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {m m' : MachineData}
    (hs : RtStep rt T tbs off σ lines σ' lines' m m') (hsv : Saved m m') {W : BitVec 64 → Prop}
    (hso : SameOutside m.dmem m'.dmem (fun p => scratch m Sr p ∨ RtMem σ T lines m.dmem p ∨ W p)) :
    RtPost rt Sr σ σ' (fun p => (∃ i < T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p) ∨ W p)
      m m' :=
  ⟨hsv, hs.1.1, hs.1.2.1, fun p hp => hso p fun h => hp (by
      rcases h with h | (h | h | h) | h
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr (.inr h))
      · exact .inr (.inr (.inl (.inl h)))
      · exact .inr (.inr (.inl (.inr h)))),
    fun p hp => (hs.2.2.2.2.1 p hp).imp_right (Or.imp_right .inl), hs.1.2.2, hs.2.2.2.2.2.2⟩

/-- **A dispatch keeps the pool's blocks live** (`RtStep` from the lines `L` to `L'`): a block that
holds a byte of the pool's memory holds one at the entry or one of a later worker's record (`ArrKept.poolMem`), so
it is none of the lines `L` (`LinesIn`, `poolMem_not_heap`). -/
theorem dispatch_keeps (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {σ σ' : RtState}
    {d1 d2 : MachineData} {L L' : Nat → BitVec 64 × Nat} (hLi : LinesIn σ0 m0 T sc (freedB a) L)
    (ha : ArrKept σ0 m0 wp T d1.dmem) (hstep : RtStep rt T sc.tbs sc.off σ L σ' L' d1 d2) :
    ∀ b ∈ σ.live, (∃ q, InRange b.1 b.2 q ∧ PoolMem pool wp T d1.dmem q) → b ∈ σ'.live :=
  fun b hb ⟨q, hq, hm⟩ => hstep.2.2.2.1 b hb fun i hi e => by
    subst e
    obtain ⟨ho, hu, hbl, hf⟩ := poolMem_not_heap hpre (ha.poolMem hm)
    rcases hLi i hi q hq with h | h | h | h
    · exact ho h
    · exact hu h
    · exact hbl h
    · exact hf h

omit [Host] in
/-- **A dispatch keeps the workers' records live**: a record is no line (`threadBlock_ne_line`). -/
theorem dispatch_recs [Kraken.Labels] {σ σ' : RtState} {d1 d2 : MachineData} {L L' : Nat → BitVec 64 × Nat}
    (hl : ∀ i, 0 < i → i < T → (σ.thr i, threadBytes) ∈ σ.live) (hstep : RtStep rt T sc.tbs sc.off σ L σ' L' d1 d2) :
    ∀ i, 0 < i → i < T → (σ.thr i, threadBytes) ∈ σ'.live := fun i h0 hi =>
  hstep.2.2.2.1 _ (hl i h0 hi) fun _ _ => ProverAsm.Runtime.threadBlock_ne_line _ _

omit [Host] in
/-- **What a late worker writes is nothing that a ready pool fixes**: neither the `Pool`'s bytes nor its fixed ones; the
array's entries it writes are not the dispatcher's. -/
theorem PoolReady.late_off [Kraken.Labels] {σ : RtState} {d : DataMem} (h : PoolReady σ T pool wp cell sc d)
    (h2 : 2 ≤ T) {q : BitVec 64} (hl : LateFree σ wp T sc.tbs q) :
    ¬(InRange pool poolBytes q ∨ PoolFixed T wp cell q) := by
  have P := h.1.2.1 h2
  have hnw := (ProverX64V3Clmul.Runtime.PoolAt.array P.pool).2
  rcases hl with hl | ⟨i, h0, hi, hl⟩
  · obtain ⟨o1, o2, o3, o4⟩ := h.2.2.1 h2 q hl
    rintro (h' | h' | h' | ⟨-, h'⟩)
    · exact o1 h'
    · exact o3 h'
    · exact o4 h'
    · exact o2 (entry0_array h2 h')
  · have hin := entry_array hi hl
    have hm : PoolMem pool wp T d q := ⟨h2, .inr (.inl hin)⟩
    rintro (h' | h' | h' | ⟨-, h'⟩)
    · exact PoolReady.off h h2 (.inr (.inr (.inl hin))) h'
    · exact (P.statics q hm).1 h'
    · exact (P.statics q hm).2 h'
    · have hle : workerBytes * (i + 1) ≤ workerBytes * T := Nat.mul_le_mul_left _ hi
      unfold NoWrap at hnw
      unfold workerBytes at *
      have e : (wp + BitVec.ofNat 64 (24 * i)).toNat = wp.toNat + 24 * i := toNat_add_ofNat _ _ (by omega)
      rw [inRange_iff (by rw [e]; omega), e] at hl
      rw [inRange_iff (by omega)] at h'
      omega

omit [Host] in
/-- **What a dispatch on the pool writes**: `W`, and with two threads what a late worker writes. -/
def LateW [Kraken.Labels] (σ : RtState) (T : Nat) (wp : BitVec 64) (sc : Scratches) (W : BitVec 64 → Prop)
    (q : BitVec 64) : Prop :=
  W q ∨ 2 ≤ T ∧ LateFree σ wp T sc.tbs q

/-- What a late worker writes is, at the entry, what a dispatch writes besides its job's. -/
theorem late_wake (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {σ : RtState} (ht : SameThreads σ0 σ)
    {x : BitVec 64} (h : 2 ≤ T ∧ LateFree σ wp T sc.tbs x) : WakeW σ0 T sc m0 x := by
  refine .inr ⟨h.1, ?_⟩
  rw [workersOf_eq (pre_poolAt hpre h.1)]
  exact (ProverAsm.Runtime.lateFree_congr ht).mp h.2

/-- **The pool ready now across a dispatch** (`RtStep` from the lines `L` to `L'`): the pool, the
statics and `WORKER_ID` kept across writes that miss a ready pool's bytes but for those of a late worker (`LateW`,
`Woken`), the scratches holding `L'` (`RtStep.entry`). -/
theorem PoolNow.dispatchL (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {σ σ' : RtState}
    {d1 d2 : MachineData} (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d1) (hk0 : Kept m0.dmem d1.dmem)
    {L L' : Nat → BitVec 64 × Nat} (hpr : PoolReady σ T pool wp cell { sc with lines := L } d1.dmem)
    (hLi : LinesIn σ0 m0 T sc (freedB a) L) (ha : ArrKept σ0 m0 wp T d1.dmem) (ht : SameThreads σ0 σ)
    {W : BitVec 64 → Prop} (hs : SameOutside d1.dmem d2.dmem (LateW σ T wp sc W))
    (hW : ∀ q, W q → ¬PoolFoot T pool wp cell sc q) (hwk : 2 ≤ T → Woken T wp σ.thr d1.dmem d2.dmem)
    (hstep : RtStep rt T sc.tbs sc.off σ L σ' L' d1 d2) :
    PoolNow σ0 m0 σ' T pool wp cell sc (freedB a) d2.dmem := by
  obtain ⟨-, hts, hli⟩ := RtStep.entry hrt hLi hk0 hstep
  have hthr : SameThreads σ σ' := hstep.2.2.2.2.2.2
  have hfix : ∀ q, 2 ≤ T ∧ InRange pool poolBytes q ∨ PoolFixed T wp cell q → d2.dmem.get? q = d1.dmem.get? q :=
    fun q hq => hs q fun hx => hx.elim (fun hx => hW q hx (hq.elim .inl .of_fixed)) fun hx =>
      PoolReady.late_off (sc := { sc with lines := L }) hpr hx.1 hx.2 (hq.imp_left And.right)
  exact ⟨L', PoolReady.carry (sc := { sc with lines := L }) hpr hthr hstep.1.2.1 hstep.1.2.2 hts
      (dispatch_keeps hpre hLi ha hstep)
      (dispatch_recs (fun i h0 hi => ((hpr.1.2.2.2.2.2.2.1 (by omega)).2.2.2 i h0 hi).1) hstep)
      (fun h2 => (hpr.1.2.1 h2).words.keep fun q hq => hfix q (.inl ⟨h2, hq⟩)) (fun q hq => hfix q (.inr hq)) hwk,
    hli, ha.next ht hwk fun h2 q hq => hfix q (.inr (.inr (.inr ⟨h2, hq⟩))), sameThreads_trans ht hthr⟩

/-- **The pool ready now across a dispatch run in place**, which starts no worker: `PoolNow.dispatchL` with the workers'
array kept. -/
theorem PoolNow.dispatch (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {σ σ' : RtState}
    {d1 d2 : MachineData} (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d1) (hk0 : Kept m0.dmem d1.dmem)
    {L L' : Nat → BitVec 64 × Nat} (hpr : PoolReady σ T pool wp cell { sc with lines := L } d1.dmem)
    (hLi : LinesIn σ0 m0 T sc (freedB a) L) (ha : ArrKept σ0 m0 wp T d1.dmem) (ht : SameThreads σ0 σ)
    {W : BitVec 64 → Prop}
    (hs : SameOutside d1.dmem d2.dmem W) (hW : ∀ q, W q → ¬PoolFoot T pool wp cell sc q)
    (hstep : RtStep rt T sc.tbs sc.off σ L σ' L' d1 d2) :
    PoolNow σ0 m0 σ' T pool wp cell sc (freedB a) d2.dmem :=
  PoolNow.dispatchL hpre hrt hk0 hpr hLi ha ht (hs.mono fun _ => .inl) hW (fun h2 =>
    .of_kept fun q hq =>
      hs q fun hx => hW q hx (.inr (.inl ⟨h2, hq⟩))) hstep

/-- **The pool between a publication and the join across `drain`** (`RtStep` from the lines `L` the
scratches hold, `LinesIn`, to `L'`), memory changed only in `W`, which touches `PoolReady`'s bytes
only at the `Pool`'s offsets `X` (`PoolW`: `drain`'s counter), and where a late worker writes (`LateW`, `Woken`): the
scratches holding `L'` by `RtStep.entry`. -/
theorem PoolMid.dispatch (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {X : Nat → Prop} {σ σ' : RtState}
    {d1 d2 : MachineData} (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d1) (hk0 : Kept m0.dmem d1.dmem)
    (h : PoolMid X σ0 m0 σ T pool wp cell sc (freedB a) d1.dmem) {L L' : Nat → BitVec 64 × Nat}
    (hLi : LinesIn σ0 m0 T sc (freedB a) L) {W : BitVec 64 → Prop}
    (hs : SameOutside d1.dmem d2.dmem (LateW σ T wp sc W)) (hW : PoolW X T pool wp cell sc W)
    (hwk : Woken T wp σ.thr d1.dmem d2.dmem) (hstep : RtStep rt T sc.tbs sc.off σ L σ' L' d1 d2) :
    PoolMid X σ0 m0 σ' T pool wp cell sc (freedB a) d2.dmem := by
  obtain ⟨-, hts, hli⟩ := RtStep.entry hrt hLi hk0 hstep
  have h2 := h.1
  have hr := h.2.choose_spec.choose_spec.1
  refine h.step hstep.2.2.2.2.2.2 hstep.1.2 (fun q hq ho => hs q ?_) hts hli (dispatch_keeps hpre hLi h.arr hstep)
    (dispatch_recs (fun i h0 hi => ((hr.1.2.2.2.2.2.2.1 h2).2.2.2 i h0 hi).1) hstep) hwk
  rintro (hx | hx)
  · obtain ⟨i, hi, hxi, e⟩ := hW q hx (hq.elim (fun h => .inl ⟨h2, h⟩) .of_fixed)
    exact ho i hi hxi e
  · exact PoolReady.late_off hr h2 hx.2 hq

omit [Host] in
/-- The workers' array in the pool ready now. -/
theorem PoolNow.arr [Kraken.Labels] {σ : RtState} {taken : List (BitVec 64 × Nat)} {d : DataMem}
    (h : PoolNow σ0 m0 σ T pool wp cell sc taken d) : ArrKept σ0 m0 wp T d :=
  let ⟨_, _, _, ha, _⟩ := h
  ha

omit [Host] in
/-- The pool between two dispatches in the pool ready now, with two threads: the dispatch lock free
(`PoolAt.lock`), so its `lock_contended` path is not taken. -/
theorem PoolNow.poolAt [Kraken.Labels] {σ : RtState} {taken : List (BitVec 64 × Nat)} {d : DataMem}
    (h : PoolNow σ0 m0 σ T pool wp cell sc taken d) (h2 : 2 ≤ T) : PoolAt pool wp T d :=
  let ⟨_, hr, _⟩ := h
  (hr.1.2.1 h2).pool

end

end

end ProverAsm.Bus.X64.Products
