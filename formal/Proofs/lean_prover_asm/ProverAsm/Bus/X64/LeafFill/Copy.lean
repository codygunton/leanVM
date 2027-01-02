module

public import ProverAsm.Bus.X64.LeafFill.Calls
public import ProverAsm.Bus.X64.LeafFill.WalksB
public import ProverAsm.Runtime.X64.AllocStop

/-!
# `LeafBlock::fill`: the coefficients copied

`am_step`: after `posix_memalign` a refused or null buffer ends at `raw_vec::handle_error` (`AllocStop`); else the terms' coefficients
are copied, two terms a turn and an odd last one alone, each limb on the four lanes (`Coef`).
-/

namespace ProverAsm.Bus.X64.LeafFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Field.Lanes
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves (Term)
open ProverX64V3Clmul.Bus.LeafBlockFill (code)
open ProverAsm.Bus.X64.LayoutTables (bytes_at bytes_of_usizeAt E_toBytes_length)

set_option Elab.async false

@[expose] public section

/-- What holds at the copies. -/
def CoQ (x : Ctx) (p : BitVec 64) (g : Nat → BitVec 64) (d : MachineData) (c : Nat) : Prop :=
  PwQ x g d ∧ TmG x g ∧ BufG x (some p) g ∧ g 40 = BitVec.ofNat 64 c ∧ g 43 = x.tp + BitVec.ofNat 64 (48 * c) ∧
    g 44 = p + BitVec.ofNat 64 (96 * c) ∧ Coef x d.dmem p c

/-- The copies' loop, terms `c` and `c + 1` next. -/
def Co2Q (x : Ctx) (p : BitVec 64) (c : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  CoQ x p g d c ∧ c % 2 = 0 ∧ c + 2 ≤ x.T ∧ g 41 = BitVec.ofNat 64 (2 * (x.T / 2)) ∧ g 42 = BitVec.ofNat 64 (80 + 48 * c)

/-- **The call that `fill` can fail at**: `posix_memalign`'s, which refused its buffer. -/
def fillSite [Host] (k : Nat) : LibSite :=
  ⟨"posix_memalign", Host.addrOf (k + 216), fun v ↦ v.setWidth 32 ≠ 0, fun st ↦ VecExit st ∨ BoxExit st, fun _ _ ↦ True⟩

/-- The last copy, term `c`. -/
def Co1Q (x : Ctx) (p : BitVec 64) (g : Nat → BitVec 64) (d : MachineData) : Prop := ∃ c, CoQ x p g d c ∧ c + 1 = x.T

end

public section

theorem add_ofNat (a : BitVec 64) (m n : Nat) : a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

section
variable [Kraken.Labels] {x : Ctx}

/-- **A cut's regions after the common ones** have their kinds, one by one. -/
theorem regK {B : Cut2} {l : List (Nat × Nat)} (hB : B.rs.drop 8 = l) {g' : Nat → BitVec 64} {ks : List Kd}
    (h : ∀ i q, l[i]? = some q → InK x (ks.getD i .frm) (g' q.1) q.2) :
    ∀ r, 8 ≤ r → ∀ b n, (B.regions g')[r]? = some (b, n) → InK x (kindOf ks r) b n := fun r hr b n hb ↦ by
  obtain ⟨q, hq, rfl, rfl⟩ := reg_ge hr hb
  rw [hB] at hq
  have := h _ q hq
  unfold kindOf
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  exact this

omit [Kraken.Labels] in
theorem regH {bf : Option (BitVec 64)} {B : Cut2} {l : List (Nat × Nat)} (hB : B.rs.drop 8 = l) {g' : Nat → BitVec 64} {ks : List Kd} {d : DataMem} {p : Nat} (hp : 8 ≤ p)
    (h : ∀ i q, l[i]? = some q → ks.getD i .frm = .heap → HeapIn x bf d (g' q.1) q.2) :
    ∀ r, p ≤ r → kindOf ks r = .heap → ∀ b n, (B.regions g')[r]? = some (b, n) → HeapIn x bf d b n := fun r hr hk b n hb ↦ by
  obtain ⟨q, hq, rfl, rfl⟩ := reg_ge (by omega) hb
  rw [hB] at hq
  refine h _ q hq ?_
  unfold kindOf at hk
  rwa [ite_eq_right (by omega), ite_eq_right (by omega)] at hk

/-- **Bytes of the buffer.** -/
theorem inK_heap {p : BitVec 64} {σ : RtState} {d : MachineData} (hb : BfAt x (some p) σ d) {o len : Nat} (h : o + len ≤ x.H) (hl : 0 < len) :
    InK x .heap (p + BitVec.ofNat 64 o) len ∧ HeapIn x (some p) d.dmem (p + BitVec.ofNat 64 o) len ∧
      ∀ a, InRange (p + BitVec.ofNat 64 o) len a → InRange p x.H a := by
  obtain ⟨-, ⟨h1, h2, h3⟩, -⟩ := hb
  have h2' := h2
  unfold NoWrap at h2'
  have e : (p + BitVec.ofNat 64 o).toNat = p.toNat + o := toNat_add_ofNat _ _ (by omega)
  have hnw : NoWrap (p + BitVec.ofNat 64 o) len := by unfold NoWrap; omega
  refine ⟨⟨hnw, fun i hi ↦ ?_⟩, ⟨fun i hi ↦ ?_, fun i hi ↦ ⟨p, rfl, ?_⟩⟩, fun a ha ↦ ?_⟩
  · rw [add_ofNat]; exact (h3 _ (by omega)).1
  · rw [add_ofNat]; exact h1 _ (by omega)
  · rw [add_ofNat]; exact inRange_base_add (by omega)
  · have := (Sym.inRange_iff hnw).mp ha
    exact (Sym.inRange_iff h2).mpr (by omega)

/-- **Bytes of the terms.** -/
theorem inK_tm (hx : Ok x) {o len : Nat} (h : o + len ≤ 48 * x.T) (hl : 0 < len) : InK x .rd (x.tp + BitVec.ofNat 64 o) len := by
  have h1 := hx.tmNw
  unfold NoWrap at h1
  have e : (x.tp + BitVec.ofNat 64 o).toNat = x.tp.toNat + o := toNat_add_ofNat _ _ (by omega)
  refine ⟨by unfold NoWrap; omega, fun i hi ↦ .inl ?_⟩
  rw [add_ofNat]
  exact hx.tmIn _ (by omega)

omit [Kraken.Labels] in
theorem tm_getElem {j : Nat} (hj : j < x.T) : x.tm j = x.lb.terms[j] := by
  simp [Ctx.tm, Array.getD, hj]

omit [Kraken.Labels] in
/-- **The coefficients after a step** that writes the next `u` of them. -/
theorem Coef.add {d d' : DataMem} {p : BitVec 64} {c u : Nat} (h : Coef x d p c) {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ o < 96 * c, ¬ W (p + BitVec.ofNat 64 o))
    (hn : ∀ v < u, ∀ q < 3, ∀ l < 4, ∀ t < 8, d'.get? (p + BitVec.ofNat 64 (96 * c) + BitVec.ofNat 64 (96 * v + 32 * q + 8 * l) + BitVec.ofNat 64 t) =
      some (byteOf (lm (x.tm (c + v)).2 q) t)) : Coef x d' p (c + u) := fun j hj q hq l hl t ht ↦ by
  by_cases hjc : j < c
  · rw [hs _ (hW _ (by omega))]
    exact h j hjc q hq l hl t ht
  · have := hn (j - c) (by omega) q hq l hl t ht
    rw [add_ofNat, add_ofNat, show c + (j - c) = j by omega,
      show 96 * c + (96 * (j - c) + 32 * q + 8 * l + t) = 96 * j + 32 * q + 8 * l + t by omega] at this
    exact this

end

section
variable [Host] {k : Nat} {x : Ctx} {bf : Option (BitVec 64)} {A : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **Term `j`**, in memory at a cut. -/
theorem term_at (hx : Ok x) (hA : At k x bf A Q g st) (h : A.rs.take 8 = rs0) (hd : ∀ q ∈ A.dirty, q = (0, 0, 320)) {j : Nat} (hj : j < x.T) :
    TermAt st.data.dmem (off x.tp (48 * j)) (x.tm j) := by
  have h0 : TermAt x.m0.dmem (off x.tp (48 * j)) (x.tm j) := by rw [tm_getElem hj]; exact hx.blk.1.2 j hj
  have hu : ∀ {o v : Nat}, o + 8 ≤ 48 → UsizeAt x.m0.dmem (off (off x.tp (48 * j)) o) v → UsizeAt st.data.dmem (off (off x.tp (48 * j)) o) v :=
    fun {o v} ho hv ↦ by
      have e : off (off x.tp (48 * j)) o = off x.tp (48 * j + o) := add_ofNat _ _ _
      rw [e] at hv ⊢
      exact rd_usize hx hA h hd (n := 48 * x.T) hx.tmIn (by omega) hv
  have h00 : off x.tp (48 * j) = off (off x.tp (48 * j)) 0 := (BitVec.add_zero _).symm
  refine ⟨?_, ?_⟩
  · have h1 := h0.1
    revert h1
    generalize (x.tm j).1 = s
    cases s with
    | col i => exact fun h1 ↦ ⟨by rw [h00]; exact hu (by decide) (h00 ▸ h1.1), hu (by decide) h1.2⟩
    | prod i i' => exact fun h1 ↦ ⟨by rw [h00]; exact hu (by decide) (h00 ▸ h1.1), hu (by decide) h1.2.1, hu (by decide) h1.2.2⟩
    | index => exact fun h1 ↦ by rw [h00]; exact hu (by decide) (h00 ▸ h1)
  · have e : off (off x.tp (48 * j)) 24 = off x.tp (48 * j + 24) := add_ofNat _ _ _
    have h2 := h0.2
    rw [e] at h2 ⊢
    exact rd_bytes hx hA h hd (n := 48 * x.T) hx.tmIn (by rw [E_toBytes_length]; omega) h2

/-! ## The steps -/

omit [Host] in
theorem bit0_word (e : Nat) : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 e) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) =
    decide (e % 2 = 0) := by
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show 1 % 2 ^ 64 % 2 ^ 8 = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- **The powers and the output across a leaf** that writes only the buffer besides the frame. -/
theorem PwQ.step (hx : Ok x) (hP : PwQ x g st.data) (hA : At k x bf A Q g st) {S : SState} {st' : MachineState}
    (hm : Match (A.envAt k g st.data) S st'.data) {lim : List (Nat × Nat × Nat)} (hw : writesWithin S ((0, 0, 320) :: lim) = true)
    (h : A.rs.take 8 = rs0) (hlim : ∀ a, InLim (A.envAt k g st.data) lim a → InBuf x bf a) {g' : Nat → BitVec 64}
    (hg : ∀ j, j = 4 ∨ j = 30 ∨ j = 54 ∨ j = 55 ∨ j = 56 ∨ j = 57 → g' j = g j) : PwQ x g' st'.data := by
  obtain ⟨⟨-, σ, -, hb⟩, -⟩ := hA.p
  obtain ⟨⟨⟨⟨⟨h4, h30, hX⟩, h54⟩, h55⟩, h56⟩, h57⟩ := hP
  refine ⟨⟨⟨⟨⟨(hg 4 (by simp)).trans h4, (hg 30 (by simp)).trans h30, ?_⟩, (hg 54 (by simp)).trans h54⟩, (hg 55 (by simp)).trans h55⟩,
    (hg 56 (by simp)).trans h56⟩, (hg 57 (by simp)).trans h57⟩
  refine slots_keep (leaf_same hA hm hw h) (hm.kept_ro hA.wf) (ones_size x x.N) (fun a ha ho ↦ ?_) hX
  rcases ha with ha | ha
  · exact kb_disj hx (k1 := .frm) (k2 := .out) (by decide) ha ho
  · obtain ⟨p, rfl, hi⟩ := hlim a ha
    have := (Sym.inRange_iff hb.2.1.2.1).mp hi
    obtain ⟨i, hi', rfl⟩ := addr_of_range (b := p) (a := a) (n := x.H) (by omega) (by omega)
    exact kb_disj hx (k1 := .heap) (k2 := .out) (by decide) (hb.2.1.2.2 i hi').1 ho

omit [Host] in
theorem copyOk_word {S : SState} {n : Nat} (h : copyOk S n = true) {u q l : Nat} (hu : u < n) (hq : q < 3) (hl : l < 4) :
    wordIn S 9 (96 * u + 32 * q + 8 * l) = some (.load 8 (48 * u + 24 + 8 * q) 8) := by
  have h1 := List.all_eq_true.mp h u (List.mem_range.mpr hu)
  have h2 := List.all_eq_true.mp h1 q (List.mem_range.mpr hq)
  exact beq_iff_eq.mp (List.all_eq_true.mp h2 l (List.mem_range.mpr hl))

/-- **`n` coefficients copied**: what the leaf of a copy's cut leaves in the buffer. -/
theorem copied (hx : Ok x) {p : BitVec 64} (hA : At k x (some p) A Q g st) (h : A.rs.take 8 = rs0) (hd : ∀ q ∈ A.dirty, q = (0, 0, 320))
    {c n : Nat} (hrs : A.rs.drop 8 = [(43, 48 * n), (44, 96 * n)]) (hn : 0 < n) (hc : c + n ≤ x.T)
    (h43 : g 43 = x.tp + BitVec.ofNat 64 (48 * c)) (h44 : g 44 = p + BitVec.ofNat 64 (96 * c)) (hC : Coef x st.data.dmem p c)
    {S : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data) (hw : writesWithin S [(0, 0, 320), (9, 0, 96 * n)] = true)
    (hok : copyOk S n = true) :
    Coef x st'.data.dmem p (c + n) ∧ ∀ a, InLim (A.envAt k g st.data) [(9, 0, 96 * n)] a → InBuf x (some p) a := by
  obtain ⟨⟨-, σ, hnow, hb⟩, -⟩ := hA.p
  have hreg : ∀ i q, [(43, 48 * n), (44, 96 * n)][i]? = some q → (A.envAt k g st.data).regions[8 + i]? = some (g q.1, q.2) := fun i q hq ↦ by
    show (A.regions g)[8 + i]? = _
    rw [Cut.regions_get, show A.rs[8 + i]? = some q by rw [← hrs, List.getElem?_drop] at hq; exact hq]
    rfl
  have h8 : (A.envAt k g st.data).regions[8]? = some (x.tp + BitVec.ofNat 64 (48 * c), 48 * n) := by rw [← h43]; exact hreg 0 _ rfl
  have h9 : (A.envAt k g st.data).regions[9]? = some (p + BitVec.ofNat 64 (96 * c), 96 * n) := by rw [← h44]; exact hreg 1 _ rfl
  have hH : 96 * c + 96 * n ≤ x.H := by show _ ≤ 96 * x.T; omega
  obtain ⟨hi, -, hi2⟩ := inK_heap hb hH (by omega)
  have hlim : ∀ a, InLim (A.envAt k g st.data) [(9, 0, 96 * n)] a → InRange (p + BitVec.ofNat 64 (96 * c)) (96 * n) a := fun a ha ↦
    lim_in h9 hi.1 ha
  refine ⟨hC.add (leaf_same hA hm hw h) (fun o ho hc' ↦ ?_) fun v hv q hq l hl t ht ↦ ?_, fun a ha ↦ ⟨p, rfl, hi2 a (hlim a ha)⟩⟩
  · have hpn : NoWrap p x.H := hb.2.1.2.1
    unfold NoWrap at hpn
    have e : (p + BitVec.ofNat 64 o).toNat = p.toNat + o := toNat_add_ofNat _ _ (by omega)
    have e2 : (p + BitVec.ofNat 64 (96 * c)).toNat = p.toNat + 96 * c := toNat_add_ofNat _ _ (by omega)
    rcases hc' with hc' | hc'
    · exact kb_disj hx (k1 := .frm) (k2 := .heap) (by decide) hc' (hb.2.1.2.2 o (by omega)).1
    · have := (Sym.inRange_iff hi.1).mp (hlim _ hc')
      omega
  · rw [bytes_at (w := 8) hm h9 (off := 96 * v + 32 * q + 8 * l) (by omega) (wordIn_find (copyOk_word hok hv hq hl)) t ht]
    congr 2
    have hT := term_at hx hA h hd (j := c + v) (by omega)
    have hnw := inK_tm hx (o := 48 * (c + v) + 24) (len := 24) (by omega) (by decide)
    refine load_lm h8 (o' := 48 * v + 24) (c := q) rfl hq ?_ ?_
    · rw [add_ofNat, show 48 * c + (48 * v + 24) = 48 * (c + v) + 24 by omega]; exact hnw.1
    · have := hT.2
      unfold off at this
      rw [add_ofNat] at this ⊢
      rw [show 48 * c + (48 * v + 24) = 48 * (c + v) + 24 by omega]
      exact this

omit [Host] in
theorem heap_align {p : BitVec 64} (hp : p.toNat % 32 = 0) {c : Nat} {H : Nat} (hnw : NoWrap p H) (hc : 96 * c < H) :
    (BinOp.apply .and .W64 (p + BitVec.ofNat 64 (96 * c) + BitVec.ofInt 64 0) (BitVec.ofNat 64 31)).toNat < 1 := by
  unfold NoWrap at hnw
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_and, toNat_add_ofNat _ _ (by omega),
    show (BitVec.ofNat 64 31).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- **At the copies' loop's head**, from what an edge gives. -/
theorem to_co2 (hx : Ok x) {p : BitVec 64} (hA : At k x (some p) A Q g st) {S : SState} {st' : MachineState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + co2.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : eOk σ A co2 [.rd, .heap] 8 [alignFact 9 32] S lim = true) (hlim : ∀ a, InLim (A.envAt k g st.data) lim a → InBuf x (some p) a) {c : Nat}
    (hQ : Co2Q x p c (gOf σ (A.envAt k g st.data)) st'.data) :
    At k x (some p) co2 (Co2Q x p c) (gOf σ (A.envAt k g st.data)) st' := by
  obtain ⟨⟨-, σ1, hnow, hb⟩, -⟩ := hA.p
  obtain ⟨⟨-, hT, hB, -, h43, h44, -⟩, -, h2, -, h42⟩ := id hQ
  have hc : 48 * c + 48 * 2 ≤ 48 * x.T := by omega
  have hc2 : 96 * c + 96 * 2 ≤ x.H := by show _ ≤ 96 * x.T; omega
  obtain ⟨hh1, hh2, -⟩ := inK_heap hb (o := 96 * c) (len := 96 * 2) hc2 (by decide)
  refine edge (B := co2) hx hA hm hpc hok (fun a h ↦ .inr (hlim a h)) (regK rfl fun i q hq ↦ ?_) (regH rfl (by decide) fun i q hq hk ↦ ?_) (fun q hq ↦ ?_)
    (fun q hq ↦ ?_) hQ
  · rcases i with _ | _ | i
    · cases hq
      show InK x .rd (gOf σ _ 43) _
      rw [h43]; exact inK_tm hx hc (by decide)
    · cases hq
      show InK x .heap (gOf σ _ 44) _
      rw [h44]; exact hh1
    · cases hq
  · rcases i with _ | _ | i
    · cases hq; cases hk
    · cases hq
      show HeapIn x _ _ (gOf σ _ 44) _
      rw [h44]; exact hh2
    · cases hq
  · have hq' := List.mem_cons.mp hq
    rcases hq' with rfl | hq'
    · show BinOp.apply .add .W64 (gOf σ _ 35) (gOf σ _ 42) = gOf σ _ 43 + BitVec.ofNat 64 80
      rw [add64, hT.1, h42, h43, add_ofNat, Nat.add_comm]
    · have hq' := List.mem_singleton.mp hq'
      subst hq'
      show BinOp.apply .add .W64 (gOf σ _ 38) (BinOp.apply .mul .W64 (gOf σ _ 42) (BitVec.ofNat 64 2)) = gOf σ _ 44 + BitVec.ofNat 64 160
      rw [add64, mul64', hB.2.2.1, h42, h44, add_ofNat, ← BitVec.ofNat_mul]
      congr 2; omega
  · have hq' := List.mem_singleton.mp hq
    subst hq'
    show (BinOp.apply .and .W64 (gOf σ _ 44 + BitVec.ofInt 64 0) (BitVec.ofNat 64 31)).toNat < 1
    rw [h44]
    exact heap_align hb.2.2 hb.2.1.2.1 (by omega)

/-- **At the last copy**, from what an edge gives. -/
theorem to_co1 (hx : Ok x) {p : BitVec 64} (hA : At k x (some p) A Q g st) {S : SState} {st' : MachineState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + co1.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : eOk σ A co1 [.rd, .heap] 8 [alignFact 9 32] S lim = true) (hlim : ∀ a, InLim (A.envAt k g st.data) lim a → InBuf x (some p) a) {c : Nat}
    (hQ : CoQ x p (gOf σ (A.envAt k g st.data)) st'.data c ∧ c + 1 = x.T) :
    At k x (some p) co1 (fun g d ↦ CoQ x p g d c ∧ c + 1 = x.T) (gOf σ (A.envAt k g st.data)) st' := by
  obtain ⟨⟨-, σ1, hnow, hb⟩, -⟩ := hA.p
  obtain ⟨⟨-, hT, hB, h40, h43, h44, -⟩, h2⟩ := id hQ
  have hc : 48 * c + 48 * 1 ≤ 48 * x.T := by omega
  have hc2 : 96 * c + 96 * 1 ≤ x.H := by show _ ≤ 96 * x.T; omega
  obtain ⟨hh1, hh2, -⟩ := inK_heap hb (o := 96 * c) (len := 96 * 1) hc2 (by decide)
  have e3 : (tri (.var 40)).eval (co1.envAt k (gOf σ (A.envAt k g st.data)) st'.data) = BitVec.ofNat 64 (3 * c) := tri_eval h40
  have e4 : (shlL (tri (.var 40)) 4).eval (co1.envAt k (gOf σ (A.envAt k g st.data)) st'.data) = BitVec.ofNat 64 (3 * c * 2 ^ 4) :=
    shlL_eval (by decide) e3
  have e5 : (shlL (tri (.var 40)) 5).eval (co1.envAt k (gOf σ (A.envAt k g st.data)) st'.data) = BitVec.ofNat 64 (3 * c * 2 ^ 5) :=
    shlL_eval (by decide) e3
  refine edge (B := co1) hx hA hm hpc hok (fun a h ↦ .inr (hlim a h)) (regK rfl fun i q hq ↦ ?_) (regH rfl (by decide) fun i q hq hk ↦ ?_) (fun q hq ↦ ?_)
    (fun q hq ↦ ?_) hQ
  · rcases i with _ | _ | i
    · cases hq
      show InK x .rd (gOf σ _ 43) _
      rw [h43]; exact inK_tm hx hc (by decide)
    · cases hq
      show InK x .heap (gOf σ _ 44) _
      rw [h44]; exact hh1
    · cases hq
  · rcases i with _ | _ | i
    · cases hq; cases hk
    · cases hq
      show HeapIn x _ _ (gOf σ _ 44) _
      rw [h44]; exact hh2
    · cases hq
  · have hq' := List.mem_cons.mp hq
    rcases hq' with rfl | hq'
    · show BinOp.apply .add .W64 (gOf σ _ 35) ((shlL (tri (.var 40)) 4).eval (co1.envAt k _ st'.data)) = gOf σ _ 43 + 0#64
      rw [add64, hT.1, h43, e4, BitVec.add_zero]
      congr 2; omega
    · have hq' := List.mem_singleton.mp hq'
      subst hq'
      show BinOp.apply .add .W64 (gOf σ _ 38) ((shlL (tri (.var 40)) 5).eval (co1.envAt k _ st'.data)) = gOf σ _ 44 + 0#64
      rw [add64, hB.2.2.1, h44, e5, BitVec.add_zero]
      congr 2; omega
  · have hq' := List.mem_singleton.mp hq
    subst hq'
    show (BinOp.apply .and .W64 (gOf σ _ 44 + BitVec.ofInt 64 0) (BitVec.ofNat 64 31)).toNat < 1
    rw [h44]
    exact heap_align hb.2.2 hb.2.1.2.1 (by omega)

/-- **The last copy.** -/
theorem co1_step {ρ : RunCfg} {Sr : Nat} (hr : InRun ρ x Sr) (hp : Placed code k) (hx : Ok x) {p : BitVec 64} {c : Nat}
    (hA : At k x (some p) co1 (fun g d ↦ CoQ x p g d c ∧ c + 1 = x.T) g st) :
    Eventually ρ.tr (fun st' ↦ ∃ g', At k x (some p) cd (CdQ x (some p)) g' st') st := by
  obtain ⟨-, ⟨hP, hT, hB, -, h43, h44, hC⟩, hc⟩ := hA.p
  refine hA.walk hr hp hx wCo1 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨hC', hlim⟩ := copied hx hA (by decide) (by decide) (c := c) (n := 1) rfl (by decide) (by omega) h43 h44 hC hm (eOk_parts eCo1).1 vCo1
  refine .done _ ⟨_, edge (B := cd) hx hA hm hpc eCo1 (fun a h ↦ .inr (hlim a h)) (flat_reg rfl) (fun r hr _ ↦ flat_reg₂ rfl r hr) (fun q hq ↦ by cases hq)
    (fun q hq ↦ by cases hq) ⟨hP.step hx hA hm (eOk_parts eCo1).1 (by decide) hlim (fun _ _ ↦ rfl), hT, hB, ?_⟩⟩
  rw [show gOf [] (co1.envAt k g st.data) 38 = p from hB.2.2.1, ← hc]
  exact hC'

omit [Host] in
theorem even_and {T : Nat} (h : T < 2 ^ 57) :
    BinOp.apply .and .W64 (BitVec.ofNat 64 144115188075855870) (BitVec.ofNat 64 T) = BitVec.ofNat 64 (2 * (T / 2)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, nat64 (by decide), nat64 (by omega), nat64 (by omega)]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases i with
  | zero => simp
  | succ i =>
    rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, show 144115188075855870 / 2 = 2 ^ 56 - 1 from rfl, Nat.testBit_two_pow_sub_one,
      show 2 * (T / 2) / 2 = T / 2 by omega]
    by_cases hi : i < 56
    · simp [hi]
    · simp only [hi, decide_false, Bool.false_and]
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : T / 2 < 2 ^ 56) (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-- **The copies' loop.** -/
theorem co2_loop {ρ : RunCfg} {Sr : Nat} (hr : InRun ρ x Sr) (hp : Placed code k) (hx : Ok x) {p : BitVec 64} {n : Nat} : ∀ {c : Nat} {g : Nat → BitVec 64} {st : MachineState}, x.T - c = n →
    At k x (some p) co2 (Co2Q x p c) g st →
    Eventually ρ.tr (fun st' ↦ ∃ g', At k x (some p) cd (CdQ x (some p)) g' st') st := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro c g st hn hA
  obtain ⟨-, ⟨hP, hT, hB, h40, h43, h44, hC⟩, hev, h2, h41, h42⟩ := hA.p
  have hfew := hx.few
  have next : ∀ {S : SState} {st' : MachineState}, Match (co2.envAt k g st.data) S st'.data → writesWithin S [(0, 0, 320), (9, 0, 192)] = true → copyOk S 2 = true → _ :=
    fun {S st'} hm hw hok ↦ copied hx hA (by decide) (by decide) (c := c) (n := 2) (S := S) (st' := st') rfl (by decide) h2 h43 h44 hC hm hw hok
  have e40 : BinOp.apply .add .W64 (BitVec.ofNat 64 2) (g 40) = BitVec.ofNat 64 (c + 2) := by
    rw [add64, h40, ← BitVec.ofNat_add, Nat.add_comm]
  have e43 : BinOp.apply .add .W64 (g 43) (BitVec.ofNat 64 96) = x.tp + BitVec.ofNat 64 (48 * (c + 2)) := by
    rw [add64, h43, add_ofNat]; rfl
  have e44 : BinOp.apply .add .W64 (g 44) (BitVec.ofNat 64 192) = p + BitVec.ofNat 64 (96 * (c + 2)) := by
    rw [add64, h44, add_ofNat]; rfl
  have hcond : (SBool.not (.cmp .eq .W64 (.var 41) (add (.lit 2) (.var 40)))).eval (co2.envAt k g st.data) = decide (2 * (x.T / 2) ≠ c + 2) := by
    show (!(CmpOp.apply .eq .W64 (g 41) (BinOp.apply .add .W64 (BitVec.ofNat 64 2) (g 40)))) = _
    rw [e40, h41, eq64, nat64 (by omega), nat64 (by omega), decide_not]
  have hodd : (SBool.cmp .eq .W8 (.bin .and .W8 (.var 36) (.lit 1)) (.lit 0)).eval (co2.envAt k g st.data) = decide (x.T % 2 = 0) := by
    show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 36) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = _
    rw [hT.2]; exact bit0_word _
  refine hA.walk hr hp hx wCo2 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' h ↦ ?_, fun st' h ↦ ?_, fun st' h ↦ ?_, trivial⟩
  · have h0 := hcond.symm.trans (holds_cond h (b := true) (by decide +kernel))
    rw [decide_eq_true_eq] at h0
    have hw := (eOk_parts eCo22).1
    obtain ⟨hC', hlim⟩ := next h.1 hw vCo2
    refine ih (x.T - (c + 2)) (by omega) rfl (to_co2 hx hA h.1 h.2.2 eCo22 hlim
      ⟨⟨hP.step hx hA h.1 hw (by decide) hlim (fun j hj ↦ ?_), hT, hB, e40, e43, e44, hC'⟩, by omega, by omega, h41, ?_⟩)
    · rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 96) (g 42) = _
      rw [add64, h42, ← BitVec.ofNat_add]; congr 1; omega
  · have h0 := hcond.symm.trans (holds_cond h (b := false) (by decide +kernel))
    have h1 := hodd.symm.trans (holds_cond h (b := true) (by decide +kernel))
    rw [decide_eq_false_iff_not, ne_eq, not_not] at h0
    rw [decide_eq_true_eq] at h1
    have hw := (eOk_parts eCo2D).1
    obtain ⟨hC', hlim⟩ := next h.1 hw vCo2'
    refine .done _ ⟨_, edge (B := cd) hx hA h.1 h.2.2 eCo2D (fun a h ↦ .inr (hlim a h)) (flat_reg rfl) (fun r hr _ ↦ flat_reg₂ rfl r hr) (fun q hq ↦ by cases hq)
      (fun q hq ↦ by cases hq) ⟨hP.step hx hA h.1 hw (by decide) hlim (fun _ _ ↦ rfl), hT, hB, ?_⟩⟩
    rw [show gOf [] (co2.envAt k g st.data) 38 = p from hB.2.2.1, show x.T = c + 2 by omega]
    exact hC'
  · have h0 := hcond.symm.trans (holds_cond h (b := false) (by decide +kernel))
    have h1 := hodd.symm.trans (holds_cond h (b := false) (by decide +kernel))
    rw [decide_eq_false_iff_not, ne_eq, not_not] at h0
    rw [decide_eq_false_iff_not] at h1
    have hw := (eOk_parts eCo21).1
    obtain ⟨hC', hlim⟩ := next h.1 hw vCo2'
    refine co1_step hr hp hx (c := c + 2) (to_co1 hx hA h.1 h.2.2 eCo21 hlim
      ⟨⟨hP.step hx hA h.1 hw (by decide) hlim (fun j hj ↦ ?_), hT, hB, e40, e43, e44, hC'⟩, by omega⟩)
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **After `posix_memalign`**: a refused buffer is the end, from which the code alone runs to the allocation's error; else the coefficients are copied. -/
theorem am_step {ρ : RunCfg} {Sr : Nat} (hr : InRun ρ x Sr) (hp : Placed code k) (hx : Ok x) (hA : At k x bf am (AmQ x bf) g st) :
    Eventually ρ.tr (fun st' ↦ (∃ g', At k x bf cd (CdQ x bf) g' st') ∨ FailAt ρ (fillSite k) st') st := by
  obtain ⟨⟨-, σ, hnow, hb⟩, hP, hT, hT0, hr'⟩ := hA.p
  have hfew := hx.few
  have hT64 : x.T < 2 ^ 64 := by omega
  have hstop : ∀ {S : SState} {st' : MachineState}, Match (am.envAt k g st.data) S st'.data → S.reg .rdi = some (.lit 32) →
      st'.pc = Kraken.label! "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" → Host.refuses → (fillSite k).exit st' := fun hm hS hpc href ↦
    .inl ⟨hpc, by rw [show reg _ .rdi = _ from hm.regs .rdi _ hS]; show BitVec.ofNat 64 32 ≠ 0; decide, href⟩
  have c36 := zero_eval (env := am.envAt k g st.data) (v := .var 36) hT64 hT.2
  have c1 : (SBool.not (.cmp .eq .W64 (.var 36) (.lit 1))).eval (am.envAt k g st.data) = decide (x.T ≠ 1) := by
    show (!(CmpOp.apply .eq .W64 (g 36) (BitVec.ofNat 64 1))) = _
    rw [hT.2, eq64, nat64 hT64, nat64 (by decide), decide_not]
  have key : ∀ {lf : Leaf} {st' : MachineState}, lf.Holds (am.envAt k g st.data) k st' → (SBool.not (.cmp .eq .W32 (.bin .and .W32 (.var 34) (.var 34)) (.lit 0)), false) ∈ lf.conds →
      (zeroS (.var 38), false) ∈ lf.conds → ∃ p, bf = some p ∧ BufG x (some p) (fun j ↦ if j = 39 then BitVec.ofNat 64 x.T else g j) ∧ g 38 = p := by
    intro lf st' h h1 h2
    have e1 := holds_cond h h1
    have e2 := holds_cond h h2
    cases bf with
    | none =>
      have e1' : (!(CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (g 34) (g 34)) (BitVec.ofNat 64 0))) = false := e1
      refine absurd ?_ hr'.1
      simpa [CmpOp.apply, BinOp.apply, low, ext, BitVec.setWidth_setWidth_of_le] using e1'
    | some p =>
      refine ⟨p, rfl, ⟨hT0, fun h0 ↦ ?_, hr'.2.1, rfl⟩, hr'.2.1⟩
      have := (zero_eval (env := am.envAt k g st.data) (v := .var 38) (n := 0) (by decide) (by rw [show (Sym.var 38).eval _ = g 38 from rfl, hr'.2.1, h0]; rfl)).symm.trans e2
      cases this
  have pw : ∀ {σ' : List (Nat × Sym)} {st' : MachineState} {S : SState}, Match (am.envAt k g st.data) S st'.data → writesWithin S [(0, 0, 320)] = true →
      (∀ j, j = 4 ∨ j = 30 ∨ j = 54 ∨ j = 55 ∨ j = 56 ∨ j = 57 → gOf σ' (am.envAt k g st.data) j = g j) →
      PwQ x (gOf σ' (am.envAt k g st.data)) st'.data := fun hm hw hj ↦
    hP.step hx hA hm hw (by decide) (fun a h ↦ absurd h not_inLim_nil) hj
  cases bf with
  | none =>
    -- the refusal: the code alone runs to its exit
    have hno : ∀ {lf : Leaf} {st' : MachineState}, lf.Holds (am.envAt k g st.data) k st' →
        (SBool.not (.cmp .eq .W32 (.bin .and .W32 (.var 34) (.var 34)) (.lit 0)), false) ∈ lf.conds → (zeroS (.var 38), false) ∈ lf.conds → False := fun h h1 h2 ↦ by
      obtain ⟨_, h, -⟩ := key h h1 h2
      cases h
    have h36 : ∀ {lf : Leaf} {st' : MachineState}, lf.Holds (am.envAt k g st.data) k st' → (zeroS (.var 36), true) ∈ lf.conds → False := fun h h1 ↦ by
      have h0 := c36.symm.trans (holds_cond h h1)
      rw [decide_eq_true_eq] at h0
      omega
    refine .done _ (.inr ⟨hA.pc, ?_, ?_⟩)
    · rw [show reg st.data .rax = g 34 from hA.m.regs .rax (.var 34) (by decide +kernel)]; exact hr'.1
    · exact hA.toAt2.walkIn hp (hA.inRun hr hx) wAm ⟨rfl, rfl, trivial, trivial, trivial, trivial⟩
        ⟨fun st' h ↦ .done _ (hstop h.1 rAm.1 h.2.2.1 hr'.2), fun st' h ↦ .done _ (hstop h.1 rAm.2 h.2.2.1 hr'.2), fun st' h ↦ (h36 h (by decide +kernel)).elim,
          fun st' h ↦ (hno h (by decide +kernel) (by decide +kernel)).elim, fun st' h ↦ (hno h (by decide +kernel) (by decide +kernel)).elim, trivial⟩
  | some q =>
    refine hA.walk hr hp hx wAm ⟨rfl, rfl, trivial, trivial, trivial, trivial⟩
      ⟨fun st' h ↦ ?_, fun st' h ↦ ?_, fun st' h ↦ ?_, fun st' h ↦ ?_, fun st' h ↦ ?_, trivial⟩
    · have e1 : (!(CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (g 34) (g 34)) (BitVec.ofNat 64 0))) = true :=
        holds_cond h (c := .not (.cmp .eq .W32 (.bin .and .W32 (.var 34) (.var 34)) (.lit 0))) (b := true) (by decide +kernel)
      refine absurd hr'.1 ?_
      simpa [CmpOp.apply, BinOp.apply, low, ext, BitVec.setWidth_setWidth_of_le] using e1
    · have e2 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 38) (g 38)) (BitVec.ofNat 64 0) = true :=
        holds_cond h (c := zeroS (.var 38)) (b := true) (by decide +kernel)
      rw [and64, hr'.2.1] at e2
      exact absurd (by simpa [CmpOp.apply, low, ext] using e2) hr'.2.2
    · have h0 := c36.symm.trans (holds_cond h (b := true) (by decide +kernel))
      rw [decide_eq_true_eq] at h0
      omega
    · obtain ⟨_, ⟨⟩, hB, h38⟩ := key h (by decide +kernel) (by decide +kernel)
      have h0 := c1.symm.trans (holds_cond h (b := true) (by decide +kernel))
      rw [decide_eq_true_eq] at h0
      refine (co2_loop hr hp hx (c := 0) rfl (to_co2 hx hA h.1 h.2.2 eAm2 (fun a h ↦ absurd h not_inLim_nil)
        ⟨⟨pw h.1 (eOk_parts eAm2).1 fun j hj ↦ ?_, hT, ⟨hT0, hB.2.1, h38, hT.2⟩, rfl, ?_, ?_, fun j hj ↦ absurd hj (by omega)⟩, rfl, by omega, ?_, rfl⟩)).monoR
        fun _ h ↦ .inl h
      · rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · exact (show gOf sAm2 _ 43 = g 35 from rfl).trans (hT.1.trans (BitVec.add_zero _).symm)
      · exact (show gOf sAm2 _ 44 = g 38 from rfl).trans (h38.trans (BitVec.add_zero _).symm)
      · show BinOp.apply .and .W64 (BitVec.ofNat 64 144115188075855870) (g 36) = _
        rw [hT.2]; exact even_and (by omega)
    · obtain ⟨_, ⟨⟩, hB, h38⟩ := key h (by decide +kernel) (by decide +kernel)
      have h0 := c1.symm.trans (holds_cond h (b := false) (by decide +kernel))
      rw [decide_eq_false_iff_not, ne_eq, not_not] at h0
      refine (co1_step hr hp hx (c := 0) (to_co1 hx hA h.1 h.2.2 eAm1 (fun a h ↦ absurd h not_inLim_nil)
        ⟨⟨pw h.1 (eOk_parts eAm1).1 fun j hj ↦ ?_, hT, ⟨hT0, hB.2.1, h38, hT.2⟩, rfl, ?_, ?_, fun j hj ↦ absurd hj (by omega)⟩, by omega⟩)).monoR
        fun _ h ↦ .inl h
      · rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · exact (show gOf sAm1 _ 43 = g 35 from rfl).trans (hT.1.trans (BitVec.add_zero _).symm)
      · exact (show gOf sAm1 _ 44 = g 38 from rfl).trans (h38.trans (BitVec.add_zero _).symm)

end

end

end ProverAsm.Bus.X64.LeafFill
