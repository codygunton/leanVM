module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.StepFX2

/-!
# A level of the climb: a full parent's split, the insert into the half

`fx_xl`: from `FX pi` (the split in memory, `QI` of the half `X` with the identity map) to `XL pi`:
the `memmove`s of `X`'s keys, values and edges (the key not at `X`'s end) and the entry's `Vec`,
`X`'s map `insF`; `X`'s children past the key's edge are regions `14` on.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

/-- A node at another node's height is not its child. -/
theorem _root_.ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.LinksD.p_ne_of_h {ns : List FNode} {root : BitVec 64} {H : Nat} {D : BitVec 64 → Prop}
    (hl : LinksD ns root H D) {X y : FNode} (hX : X ∈ ns) (hy : y ∈ ns) (hh : y.h = X.h) :
    y.p ≠ X.a := fun he => by
  obtain ⟨q, hq, hqa, hqh, -⟩ := hl.up y hy (by rw [he]; exact hl.ne0 X hX)
  rw [hl.eq_of_a hq hX (hqa.trans he)] at hqh
  omega

theorem xb_lt (pi : Nat) : xbOf pi < 101 := by unfold xbOf; split <;> decide

theorem sxr_rs (pi : Nat) : (baseRs ++ nR3)[sxr pi]? = some (xbOf pi, 464) := by
  unfold sxr xbOf; split <;> rfl

theorem sxr_ge (pi : Nat) : 11 ≤ sxr pi := by unfold sxr; split <;> decide

theorem xl_rs (pi : Nat) : (XL pi).rs = baseRs ++ (nR3 ++ chRs (sxlen pi - sidx pi)) := rfl

theorem xl_len (pi : Nat) : (XL pi).rs.length = 14 + (sxlen pi - sidx pi) := by
  simp [xl_rs, baseRs, nR3, pR, chRs]; omega

theorem xl_sxr (pi : Nat) : (XL pi).rs[sxr pi]? = some (xbOf pi, 464) := by
  unfold sxr xbOf; split <;> rfl

theorem xl_ch {pi j : Nat} (hj : j < sxlen pi - sidx pi) :
    (XL pi).rs[14 + j]? = some (101 + j, 368) := by
  rw [xl_rs, ← List.append_assoc, List.getElem?_append_right (by simp [baseRs, nR3, pR]),
    show 14 + j - (baseRs ++ nR3).length = j by simp [baseRs, nR3, pR]]
  exact chRs_get hj

section
variable [Kraken.Labels] {rt : Runtime} {r : Run}

/-- The regions of a cut with `P`, the right half and `N`: nodes. -/
theorem reg_nR3 {c : Cut2} (hrs : c.rs = baseRs ++ nR3) {xb cj w : Nat} {ex : List HeapBlock} {k : Nat}
    {D : BitVec 64 → Prop} {c91 c92 c95 c96 c97 c98 c99 c100 : BitVec 64} {h H : Nat}
    {g : Nat → BitVec 64} {d : MachineData} :
    ∀ ns nR nT v d0 X, Ctx rt r cj w ex k D ns nR nT v d0 g d → X ∈ ns → X.a = g xb → 0 < X.h →
      EF c91 c92 c95 c96 c97 c98 c99 c100 h H ns X (gQ g) → ∀ q b m, 11 ≤ q → (c.regions g)[q]? = some (b, m) →
        ∃ y ∈ ns, y.a = b ∧ m ≤ y.size :=
  fun _ nR _ _ _ X hc hX _ hXh hE => reg_nodes hrs fun x hx => by
    obtain ⟨-, -, -, -, -, -, ⟨PL, hPL, hPLa, hPLh⟩, ⟨NN, hNN, hNNa, -, hNNh⟩, -⟩ := hE
    rw [gQ_lt (by decide)] at hPLa hNNa
    simp only [nR3, pR, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨PL, hPL, hPLa, by rw [size_int (by omega)]⟩
    · exact ⟨nR, hc.hR, hc.hRa, nR.size_ge⟩
    · exact ⟨NN, hNN, hNNa, by rw [size_int (by omega)]⟩

end

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **The insert into the half, to `XL`.** -/
theorem fx_xl (hr : r.Ok rt S) (hS : fsz ≤ S) {Sc : Nat} (hSc : Sc + fsz ≤ S)
    (hmv : MemmoveSpec rt Sc) {cj w pi : Nat} (hpi : pi < 12) (hok : okF pi = true)
    {ex : List HeapBlock} {D : BitVec 64 → Prop} {c91 c92 c95 c96 c97 c98 c99 c100 : BitVec 64}
    {h H : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S (FX pi) (QI rt r cj w ex 1 D (xbOf pi) (sxlen pi) (sidx pi) idF
      (EF c91 c92 c95 c96 c97 c98 c99 c100 h H)) g st) :
    Eventually (step1 Host.exe) (r.In S (XL pi) (QI rt r cj w ex 1 D (xbOf pi) (sxlen pi) (sidx pi)
      (insF (sidx pi) (sxlen pi)) (EF c91 c92 c95 c96 c97 c98 c99 c100 h H))) st := by
  simp only [okF, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at hok
  obtain ⟨⟨⟨-, hX⟩, hG⟩, -⟩ := hok
  obtain ⟨l0, hw0, hP0⟩ := m1_spec hX
  have hmp : ∀ d : MachineData, MemmovePre Sc d → DataRule rt (CopyMem Sc d) d →
      MemmovePre Sc d ∧ DataRule rt (CopyMem Sc d) d :=
    fun _ h1 h2 => ⟨h1, h2⟩
  have hsl := sidx_le pi hpi
  set i := sidx pi with hidef
  set L := sxlen pi with hLdef
  have hI : okI i L = true := okI_all L hsl.2 i (by omega)
  have hrX := sxr_rs pi
  -- the leaf at `XL`: `X`'s children past the key's edge its new regions
  have hfr : ∀ {f : Nat → Option Src}, (∀ j < L - i, ∀ t < 8,
        f (368 + 8 * (i + 2 + j) + t) = some (.old (368 + 8 * (i + 1 + j) + t))) →
      ∀ {g3 : Nat → BitVec 64} {st3 : MachineState} (hcn : 368 + 8 * (i + 2 + (L - i)) ≤ 464),
      ∀ ns nR nT v d0 X, Ctx rt r cj w ex 1 D ns nR nT v d0 g3 st3.data → X ∈ ns →
        X.a = g3 (xbOf pi) → 0 < X.h → X.vals.length = L → nR.h + 1 = X.h →
        XMap g3 d0 st3.data.dmem X.a X.a f → EF c91 c92 c95 c96 c97 c98 c99 c100 h H ns X (gQ g3) →
        ∀ {A : Cut2} (hAr : A.regions g3 = (baseRs ++ nR3).map fun p => (g3 p.1, p.2)),
        ∃ blk : Nat → HeapBlock,
          (∀ q b m, 11 ≤ q → ((XL pi).regions (gOf (σch (sxr pi) (i + 2) (L - i))
            (A.envAt r.k g3 st3.data)))[q]? = some (b, m) → blk q ∈ flatBlocks ns ∧ (blk q).1 = b ∧
              m ≤ (blk q).2) ∧
          (∀ q1 q2 b1 m1 b2 m2, 11 ≤ q1 → 11 ≤ q2 → q1 ≠ q2 →
            ((XL pi).regions (gOf (σch (sxr pi) (i + 2) (L - i)) (A.envAt r.k g3 st3.data)))[q1]? =
              some (b1, m1) →
            ((XL pi).regions (gOf (σch (sxr pi) (i + 2) (L - i)) (A.envAt r.k g3 st3.data)))[q2]? =
              some (b2, m2) → blk q1 ≠ blk q2) := by
    intro f hedge g3 st3 hcn ns nR nT v d0 X hc hX hXa hXh hXL hRX hmap hE A hAr
    have hl := hc.links
    have hg' : ∀ j < 101, gOf (σch (sxr pi) (i + 2) (L - i)) (A.envAt r.k g3 st3.data) j = g3 j := fun j hj => Coll.gOf_none (σch_low _ _ _ j hj)
    obtain ⟨-, -, -, -, -, -, ⟨PL, hPL, hPLa, hPLh⟩, ⟨NN, hNN, hNNa, hNNp, hNNh⟩, -, -, h8996, -⟩ := hE
    rw [gQ_lt (by decide)] at hPLa hNNa h8996
    have hel : X.edges.length = L + 1 := by
      rw [((hc.at0 X hX).2.2.2.2.2.2 hXh).1, hXL]
    have hX0 := hl.ne0 X hX
    refine fr_ins hl hX (e1 := i + 1) (cnt := L - i) (by omega) (xl_rs pi) (fun x hx => ?_) ?_
      (fun j hj => ?_)
    · simp only [nR3, pR, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨PL, hPL, hPLa.trans (hg' 89 (by decide)).symm, by rw [size_int (by omega)],
          hl.p_ne_of_h hX hPL hPLh⟩
      · exact ⟨nR, hc.hR, hc.hRa.trans (hg' 95 (by decide)).symm, nR.size_ge, by
          rw [hc.hRp]; exact hX0.symm⟩
      · exact ⟨NN, hNN, hNNa.trans (hg' 96 (by decide)).symm, by rw [size_int (by omega)],
          by rw [hNNp]; exact hX0.symm⟩
    · simp only [nR3, pR, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
        List.nodup_nil, and_true]
      rw [hg' 89 (by decide), hg' 95 (by decide), hg' 96 (by decide)]
      have hPR : g3 89 ≠ g3 95 := fun he => by
        rw [hl.eq_of_a hPL hc.hR (hPLa.trans (he.trans hc.hRa.symm))] at hPLh; omega
      have hRN : g3 95 ≠ g3 96 := fun he => by
        rw [hl.eq_of_a hc.hR hNN (hc.hRa.trans (he.trans hNNa.symm))] at hRX; omega
      exact ⟨fun h => h.elim hPR h8996, hRN⟩
    · rw [Coll.gOf_some (σch_at (sxr pi) (i + 2) (L - i) j hj)]
      have hregX : (A.envAt r.k g3 st3.data).regions[sxr pi]? = some (X.a, 464) := by
        show (A.regions g3)[sxr pi]? = _
        rw [hAr, List.getElem?_map, hrX, hXa]; rfl
      refine edge_load (e := i + 2 + j) hregX hmap (hc.at0 X hX) hXh (by omega) (by omega)
        fun t ht => ?_
      exact hedge j hj t ht
  by_cases hlt : i < L
  · simp only [hlt, ↓reduceIte] at hP0
    obtain ⟨⟨hk1, hk2⟩, hk3⟩ := hG.resolve_left (not_not.mpr hlt)
    obtain ⟨la, hwa, hPa⟩ := m1_spec hk1
    obtain ⟨lb, hwb, hPb⟩ := m1_spec hk2
    obtain ⟨lc, hwc, hPc⟩ := m1_spec hk3
    have hE := entWs_ok (o := 96 + 24 * i) (by omega)
    refine Eventually.bind (qi_call hr hS hSc hmv hmp (take_rs rfl) rfl hA (rX := sxr pi) hrX
      (sxr_ge pi) (reg_nR3 rfl) hw0 (.inl rfl) hP0 (fun _ h => by cases h) (fun _ h => by cases h)
      (by omega) (by omega) (by omega)) fun st1 ⟨g1, hA1⟩ => ?_
    refine Eventually.bind (qi_call hr hS hSc hmv hmp (take_rs rfl) rfl hA1 (rX := sxr pi) hrX
      (sxr_ge pi) (reg_nR3 rfl) hwa (.inl rfl) hPa (fun _ h => by cases h) (fun _ h => by cases h)
      (by omega) (by omega) (by omega)) fun st2 ⟨g2, hA2⟩ => ?_
    refine Eventually.bind (qi_call hr hS hSc hmv hmp (take_rs rfl) rfl hA2 (rX := sxr pi) hrX
      (sxr_ge pi) (reg_nR3 rfl) hwb (.inl rfl) hPb hE.1 (fun q hq => (hE.2 q hq).trans (by omega))
      (by omega) (by omega) (by omega)) fun st3 ⟨g3, hA3⟩ => ?_
    have hedge := fun j (hj : j < L - i) t (ht : t < 8) => dropF_some (insOk_edge hI hj t ht)
    simp only [insF, hlt, ↓reduceIte] at hedge
    have h4 := qi_leaf hr hS (take_rs rfl) rfl hA3 (rX := sxr pi) hrX (xb_lt pi) hwc (.inl rfl) hPc
      (fun _ h => by cases h) (fun _ h => by cases h) (by omega) (rB := sxr pi) (xl_sxr pi) rfl rfl
      (by omega)
      (base_regions (take_rs rfl) (take_rs rfl) fun x hx =>
        Coll.gOf_none (σch_low _ _ _ x.1 (baseRs_low x hx)))
      (fun q hq hql => by
        rw [xl_len] at hql
        exact List.mem_range'_1.mpr ⟨by omega, by omega⟩)
      (fun ns nR nT v d0 X hc hX hXa hXh hXL hRX hmap hE' =>
        hfr (fun j hj t ht => hedge j hj t ht) (by omega) ns nR nT v d0 X hc hX hXa hXh hXL hRX hmap hE'
          (A := G3 pi)
          (by simp only [Cut.regions]; rfl))
      (fun j hj => xl_ch hj) rfl
    simp only [insF, hlt, ↓reduceIte]
    exact h4
  · have hpn : i = L := by omega
    simp only [hlt, ↓reduceIte] at hP0
    have hE := entWs_ok (o := 96 + 24 * i) (by omega)
    have h4 := qi_leaf hr hS (take_rs rfl) rfl hA (rX := sxr pi) hrX (xb_lt pi) hw0 (.inl rfl)
      (B := XL pi) (p := 14) (e0 := i + 2) (cnt := 0) hP0 hE.1 hE.2
      (by omega) (rB := sxr pi) (xl_sxr pi)
      (by show chAl (sxr pi) 14 (i + 2) (L - i) = _; rw [show L - i = 0 by omega]) rfl (by omega)
      (base_regions (take_rs rfl) (take_rs rfl) fun x hx =>
        Coll.gOf_none (σch_low _ _ _ x.1 (baseRs_low x hx)))
      (fun q hq hql => by
        rw [xl_len] at hql
        exact List.mem_range'_1.mpr ⟨by omega, by omega⟩)
      (fun ns nR nT v d0 X hc hX hXa hXh hXL hRX hmap hE' => by
        have := hfr (fun j hj => absurd hj (by omega)) (by omega) ns nR nT v d0 X hc hX hXa hXh hXL hRX hmap hE' (A := FX pi)
          (by simp only [Cut.regions]; rfl)
        rwa [show L - i = 0 by omega] at this)
      (fun j hj => absurd hj (Nat.not_lt_zero _)) rfl
    simp only [insF, hlt, ↓reduceIte]
    exact h4

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb
