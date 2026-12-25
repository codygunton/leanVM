module

public import ProverAsm.Bus.X64.Balance.Shape
public import ProverAsm.Bus.X64.Balance.SamplesRun
public import ProverAsm.Bus.X64.Balance.Steps.Base
public import ProverAsm.Bus.X64.LeafLayout.Copy

/-!
# `leaf::prove_balance`: what `check_bus_shape`'s steps share

Every cut of `check_bus_shape` (84 to 431) carries `PSh E`: the three layouts (`PLy … 3`), the layouts' shapes the
code asserts at 84 to 88 (`ShapeQ`), and its own facts `E` on its ghosts from 78 on. No walk of `check_bus_shape`
writes memory, so the layouts' facts cross each edge (`PLy.same`), and `shape_edge` takes an edge leaf that `edgeSh`
checks to its cut, given the new regions (`Fresh2`), the aliases, the bounds and `E`.

The new regions are read-only ranges a cut reads (`SafeR`, `fresh_safe`): the constants `.LCPI332_0` and `.LCPI332_1`
(`table_safe`) and the windows of a side's blocks (`win_safe`), whose bytes are inputs (`side_inputs`).
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64
open ProverAsm.Statement.Bus (balanceRodata)
open ProverAsm.Statement (tableRegions)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverAsm.Bus.X64.Balance.Steps (leafOk_edge_within)

@[expose] public section

/-- The layouts' shapes `check_bus_shape` asserts: the pull layout's `μ` the push layout's (ghosts 49, 45), the count
layout's at most it (53). -/
def ShapeQ (g : Nat → BitVec 64) : Prop := g 49 = g 45 ∧ (g 53).toNat ≤ (g 45).toNat

theorem ShapeQ.congr {g g' : Nat → BitVec 64} (he : ∀ i < 78, g' i = g i) (h : ShapeQ g) : ShapeQ g' := by
  unfold ShapeQ
  rw [he 49 (by omega), he 45 (by omega), he 53 (by omega)]
  exact h

/-- **A cut of `check_bus_shape`**: the three layouts, their shapes, the cut's facts `E`. -/
def PSh [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs) (n : Nat)
    (E : (Nat → BitVec 64) → Prop) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PLy rt σ0 m0 a n 3 g d ∧ ShapeQ g ∧ E g

section
variable [Kraken.Labels] {rt : Runtime} {σ0 : RtState} {m0 : MachineData} {a : BalanceArgs} {n l : Nat}

/-- `PLy` reads only the data memory and the direction flag. -/
theorem PLy.same {g : Nat → BitVec 64} {d d' : MachineData} (h : PLy rt σ0 m0 a n l g d) (hm : d'.dmem = d.dmem)
    (hdf : d'.df = d.df) : PLy rt σ0 m0 a n l g d' := by
  obtain ⟨r, z, s, df, m⟩ := d
  obtain ⟨r', z', s', df', m'⟩ := d'
  simp only at hm hdf
  subst hm hdf
  exact h

theorem PLy.congr {g g' : Nat → BitVec 64} {d : MachineData} (hl : l ≤ 3) (he : ∀ i < 78, g' i = g i)
    (h : PLy rt σ0 m0 a n l g d) : PLy rt σ0 m0 a n l g' d :=
  ⟨h.choose, h.choose_spec.1.congr hl he, h.choose_spec.2⟩

end

/-! ## No writes -/

/-- A leaf that writes nothing keeps the data memory. -/
theorem dmem_same [Kraken.Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d) (hwf : env.WFRo)
    (hw : writesWithin S [] = true) : d.dmem = env.mem0 :=
  Std.ExtHashMap.ext_getElem? fun p => by
    rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    exact (hm.sameOutside_within hwf hw) p fun ⟨_, hq, _⟩ => by cases hq

/-- `σ` keeps the ghosts below 78. -/
theorem gOf_78 [Kraken.Labels] {σ : List (Nat × Sym)} (h : keeps78 σ = true) (env : Env) {j : Nat} (hj : j < 78) :
    gOf σ env j = env.vars j := by
  have hj' := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  simp only [beq_iff_eq] at hj'
  show (sv σ j).eval env = _
  rw [hj']
  rfl

/-- A ghost an edge leaf gives. -/
theorem edgeSh_g [Kraken.Labels] {A B : Cut2} {p : Nat} {gs : List (Nat × Sym)} {os : List Nat} {lf : Leaf}
    (hok : edgeSh A B p gs os lf = true) {j : Nat} {v : Sym} (hq : (j, v) ∈ gs) (env : Env) :
    gOf (sigmaOf A B lf.S) env j = v.eval env := by
  unfold edgeSh at hok
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hok
  show (sv _ j).eval env = _
  rw [hok.1.1.1.2 _ hq]

/-! ## The edges -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {n : Nat}

/-- **An edge of `check_bus_shape`**: a leaf that `edgeSh A B p gs os` checks, from `A` with `PSh EA`, is at `B` with
`PSh EB`, given `B`'s new regions, its aliases, its bounds and `EB`. -/
theorem shape_edge {A B : Cut2} {EA EB : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A (PSh rt σ0 m0 a n EA) g st) {lf : Leaf} {p : Nat}
    {gs : List (Nat × Sym)} {os : List Nat} (hok : edgeSh A B p gs os lf = true) (hl : lf.Holds (A.envAt k g st.data) k st')
    (hfr : Fresh2 m0 st'.data (Out σ0 S pool wp T sc a m0) B (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hE : EB (gOf (sigmaOf A B lf.S) (A.envAt k g st.data))) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) B (PSh rt σ0 m0 a n EB)
      (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st' := by
  have hok' := hok
  unfold edgeSh at hok'
  simp only [Bool.and_eq_true] at hok'
  obtain ⟨⟨⟨⟨⟨hlf, h78⟩, -⟩, -⟩, -⟩, -⟩ := hok'
  have hw := leafOk_edge_within hlf
  rw [limOf, leafOk_edge_ws hlf, List.map_nil] at hw
  have hmem := dmem_same hl.1 hA.wf hw
  have he : ∀ j < 78, gOf (sigmaOf A B lf.S) (A.envAt k g st.data) j = g j := fun j hj => gOf_78 h78 _ hj
  obtain ⟨hP, hQ, -⟩ := hA.p
  exact Balance.At2.edgeStep hA hlf hl hfr hal hbd (fun _ h => .inl (h.elim id .inr))
    ⟨(hP.same hmem hl.1.df).congr (le_refl _) he, hQ.congr he, hE⟩

end

/-! ## The new regions -/

/-- **A range a cut may place as a new read-only region**: data memory, not wrapping, apart from the frame and the
result, none of its bytes outer memory. -/
def SafeR [Kraken.Labels] (m0 d : MachineData) (Out : BitVec 64 → Prop) (b : BitVec 64) (n : Nat) : Prop :=
  Mapped d.dmem b n ∧ NoWrap b n ∧ Apart b n (rspOf m0 - BitVec.ofNat 64 fsz) (fsz + 72) ∧
    Apart b n (reg m0 .rdi) 120 ∧ ∀ i < n, ¬Out (b + BitVec.ofNat 64 i)

/-- **A cut's new regions from `p` on**, read-only ranges `SafeR`, the cut's only other regions that are not
read-only the frame and the result. -/
theorem fresh_safe [Kraken.Labels] {m0 d : MachineData} {Out : BitVec 64 → Prop} {B : Cut2} {g' : Nat → BitVec 64}
    {p : Nat} (h0 : (B.regions g')[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72))
    (h1 : (B.regions g')[1]? = some (reg m0 .rdi, 120))
    (hro : ∀ r < B.rs.length, p ≤ r → r ∈ B.ro) (hold : ∀ r < B.rs.length, r ∉ B.ro → r = 0 ∨ r = 1)
    (hborn : B.born = []) (hs : ∀ r, p ≤ r → ∀ b n, (B.regions g')[r]? = some (b, n) → SafeR m0 d Out b n) :
    Fresh2 m0 d Out B g' p := by
  intro r hr b n hb
  obtain ⟨hm, hnw, hf, hres, hout⟩ := hs r hr b n hb
  refine ⟨hm, hnw, fun r2 b2 n2 hne hb2 hro2 => ?_, fun _ => hout, fun hb' => by rw [hborn] at hb'; cases hb'⟩
  have hr2 : r2 ∉ B.ro := hro2.resolve_left fun h => h (hro r (regions_lt hb) hr)
  rcases hold r2 (regions_lt hb2) hr2 with rfl | rfl
  · rw [h0, Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    exact hf
  · rw [h1, Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    exact hres

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- Ranges apart from the stack below the entry's RSP and its return address, and from the stack arguments, are
apart from the frame. -/
theorem frame_apart (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {b : BitVec 64} {n : Nat}
    (hn : 0 < n) (hst : Apart b n (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) (harg : Apart b n (off (rspOf m0) 8) 64) :
    Apart b n (rspOf m0 - BitVec.ofNat 64 fsz) (fsz + 72) := by
  obtain ⟨hS0, h72⟩ := stack_facts h
  have hfz : fsz = 2464 := rfl
  unfold Apart at hst harg ⊢
  rw [toNat_sub_ofNat hS0] at hst
  rw [toNat_add_ofNat _ _ (by omega)] at harg
  rw [toNat_sub_ofNat (by omega)]
  omega

/-- **A table of `balanceRodata`** is a range a cut may place as a new region. -/
theorem table_safe (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {d : MachineData}
    (hk : Kept m0.dmem d.dmem) {t : Label × List UInt8} (ht : t ∈ balanceRodata) (hpos : 0 < t.2.length) :
    SafeR m0 d (Out σ0 S pool wp T sc a m0) (Kraken.Labels.label! t.1).toBitVec t.2.length := by
  have hy := table_mem ht
  have hyL : ((Kraken.Labels.label! t.1).toBitVec, t.2.length) ∈
      preRs m0 a ++ balanceBlocks m0 a ++ tableRegions balanceRodata := List.mem_append_right _ hy
  obtain ⟨hoff, -, -⟩ := (pre_regs h).entry _ hyL
  have hap : ∀ x ∈ preRs m0 a, Apart (Kraken.Labels.label! t.1).toBitVec t.2.length x.1 x.2 := fun x hx =>
    apart_flip (tables_apart h (List.mem_append_left _ hx) hy)
  have hA : (off (rspOf m0) 8, 64) ∈ preRs m0 a := List.mem_append_left _ (List.mem_singleton_self _)
  have hR : (reg m0 .rdi, 120) ∈ preRs m0 a := List.mem_append_right _ List.mem_cons_self
  have hmap : Mapped d.dmem (Kraken.Labels.label! t.1).toBitVec t.2.length := fun i hi => hk _ (table_byte h ht hi).1
  have hout : ∀ i < t.2.length, ¬Out σ0 S pool wp T sc a m0 ((Kraken.Labels.label! t.1).toBitVec + BitVec.ofNat 64 i) :=
    fun i hi => (table_byte h ht hi).2.2.2.2
  exact ⟨hmap, hoff.1, frame_apart h hS hpos hoff.2 (hap _ hA), hap _ hR, hout⟩

/-- **A side's blocks' bytes are inputs**: `BalancePre` gives the blocks in every memory that agrees on the inputs,
so a byte outside them could be dropped. -/
theorem side_inputs (h : BalancePre rt S σ0 T pool wp cell sc a m0) {l : Nat} (hl : l < 3) {i : Nat}
    (hi : i < 40 * (sideBs a l).length) : a.inputs (sideP m0 l + BitVec.ofNat 64 i) := by
  refine Classical.byContradiction fun hn => ?_
  let q := sideP m0 l + BitVec.ofNat 64 i
  have hagree : ∀ p, a.inputs p → (m0.dmem.erase q).get? p = m0.dmem.get? p := fun p hp => by
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_erase, Std.ExtHashMap.get?_eq_getElem?]
    split
    · rename_i he
      exact absurd (show a.inputs q by rw [show q = p from eq_of_beq he]; exact hp) hn
    · rfl
  obtain ⟨⟨p, ⟨cap, h0, h8, h16, -⟩, -⟩, h24, h32⟩ := (side_blocks (pre_inputs h hagree) hl).2 (i / 40) (by omega)
  have key : ∀ (o v : Nat), o = i % 40 / 8 →
      UsizeAt (m0.dmem.erase q) (off (off (sideP m0 l) (40 * (i / 40))) (8 * o)) v → False := by
    intro o v ho hu
    have hb := bytes_of_usizeAt hu (i % 8) (by omega)
    have e : off (off (sideP m0 l) (40 * (i / 40))) (8 * o) + BitVec.ofNat 64 (i % 8) = q := by
      simp only [q, off, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      omega
    rw [e, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_erase_self] at hb
    cases hb
  rcases (by omega : i % 40 / 8 = 0 ∨ i % 40 / 8 = 1 ∨ i % 40 / 8 = 2 ∨ i % 40 / 8 = 3 ∨ i % 40 / 8 = 4) with
    hc | hc | hc | hc | hc
  · exact key 0 cap hc.symm (by simpa [off] using h0)
  · exact key 1 _ hc.symm h8
  · exact key 2 _ hc.symm h16
  · exact key 3 _ hc.symm h24
  · exact key 4 _ hc.symm h32

/-- **A range of inputs is apart from the frame and the result**: an input is off the entry's stack and in none of
the stack arguments and the result. -/
theorem inputs_apart (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {b : BitVec 64} {n : Nat}
    (hn : 0 < n) (hnw : NoWrap b n) (hin : ∀ i < n, a.inputs (b + BitVec.ofNat 64 i)) :
    Apart b n (rspOf m0 - BitVec.ofNat 64 fsz) (fsz + 72) ∧ Apart b n (reg m0 .rdi) 120 := by
  obtain ⟨hS0, h72⟩ := stack_facts h
  have hfz : fsz = 2464 := rfl
  unfold NoWrap at hnw
  have hbyte : ∀ x : BitVec 64, b.toNat ≤ x.toNat → x.toNat < b.toNat + n →
      ¬InRegions (balanceArgs m0 ++ (reg m0 .rdi, 120) :: a.ps.regions (BitVec.ofNat 64 (stackArg m0 8))) x ∧
        ¬scratchRet m0 S x := fun x h1 h2 => by
    have e : x = b + BitVec.ofNat 64 (x.toNat - b.toNat) := BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat _ _ (by omega)]; omega)
    obtain ⟨hr, -, -, -, hret, -⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (hin (x.toNat - b.toNat) (by omega))
    rw [← e] at hr hret
    exact ⟨hr, hret⟩
  have hres := (res_facts (pre_frame h).2.2.2.2.2).1.1
  unfold NoWrap at hres
  constructor
  · refine Classical.byContradiction fun hap => ?_
    obtain ⟨x, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn (by omega) hap
    obtain ⟨hr, hret⟩ := hbyte x h1 h2
    rw [toNat_sub_ofNat (by omega)] at h3 h4
    by_cases hlt : x.toNat < (rspOf m0).toNat + 8
    · refine hret ?_
      unfold scratchRet
      rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
      omega
    · refine hr ⟨(off (rspOf m0) 8, 64), List.mem_append_left _ List.mem_cons_self, ?_⟩
      rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
      omega
  · refine Classical.byContradiction fun hap => ?_
    obtain ⟨x, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn (by decide) hap
    exact (hbyte x h1 h2).1 ⟨(reg m0 .rdi, 120), List.mem_append_right _ List.mem_cons_self,
      by rw [inRange_iff hres]; omega⟩

/-- **A window of a side's blocks** is a range a cut may place as a new region. -/
theorem win_safe (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {d : MachineData}
    (hk : Kept m0.dmem d.dmem) {l : Nat} (hl : l < 3) {o w : Nat} (hw : 0 < w)
    (ho : o + w ≤ 40 * (sideBs a l).length) :
    SafeR m0 d (Out σ0 S pool wp T sc a m0) (sideP m0 l + BitVec.ofNat 64 o) w := by
  have hnw0 := (side_blocks (pre_inputs h (fun _ _ => rfl)) hl).1
  unfold NoWrap at hnw0
  have e : ∀ i, sideP m0 l + BitVec.ofNat 64 o + BitVec.ofNat 64 i = sideP m0 l + BitVec.ofNat 64 (o + i) :=
    fun i => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hin : ∀ i < w, a.inputs (sideP m0 l + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi => by
    rw [e]; exact side_inputs h hl (by omega)
  have hnw : NoWrap (sideP m0 l + BitVec.ofNat 64 o) w := by
    unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
  obtain ⟨hf, hr⟩ := inputs_apart h hS hw hnw hin
  exact ⟨fun i hi => hk _ (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (hin i hi)).2.2.2.2.2, hnw, hf, hr, fun i hi => input_not_out h (hin i hi)⟩

end

end

end ProverAsm.Bus.X64.Balance
