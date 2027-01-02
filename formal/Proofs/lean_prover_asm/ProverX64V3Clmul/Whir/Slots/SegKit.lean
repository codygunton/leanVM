module

public import ProverX64V3Clmul.Whir.Slots.Kit
public import ProverX64V3Clmul.Whir.Slots.Seg

/-!
# The regions of a stretch of vector code (x86-64)

`Rgs`: region `0` is the code's frame, a read-only region is bytes that the code only reads, every other one is its own, and the written ones are apart.
Then the stretch's environment is well formed (`Rgs.wf`), within the bytes that the code may read and write (`Rgs.In`), and a machine that has the cut's
registers is at the cut (`Rgs.start`).
-/

namespace ProverX64V3Clmul.Whir.Slots

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.RowsSums (Term den)

@[expose] public section

/-- **A stretch's regions.** -/
structure Rgs (x : Cx) (p : Ph) (bs : List (BitVec 64 × Nat)) : Prop where
  fr : bs[0]? = some (rspOf x.m0 - BitVec.ofNat 64 x.fsz, x.fsz + 8)
  ro0 : 0 ∉ p.ro
  ro : ∀ r a n, 0 < r → bs[r]? = some (a, n) → r ∈ p.ro → Obj x a n
  own : ∀ r a n, 0 < r → bs[r]? = some (a, n) → r ∉ p.ro → WObj x a n
  apart : ∀ r a n r' a' n', 0 < r → 0 < r' → r ≠ r' → bs[r]? = some (a, n) → bs[r']? = some (a', n') → r ∉ p.ro → r' ∉ p.ro → Apart a n a' n'

/-- The regions as a cut's. -/
def cutOf (p : Ph) (bs : List (BitVec 64 × Nat)) : Cut2 :=
  { i := 0, regs := [], words := [], rs := bs.mapIdx fun j q ↦ (if j = 0 then 17 else 18 + j, q.2), ro := p.ro
    born := (List.range bs.length).filter fun r ↦ 0 < r ∧ r ∉ p.ro }

/-- The registers that the stretch keeps: all but `ch`. -/
def Ph.cover (p : Ph) (ch : List Reg64) : Bool := allRegs.all fun r ↦ ch.any (· == r) || p.keep.any (· == r) ||
  (match (p.S []).reg r with | some v => closedV v | none => false)

/-- Bytes `lo` to `hi` of the frame. -/
def FrR (x : Cx) (lo hi : Nat) (a : BitVec 64) : Prop := (rspOf x.m0).toNat - x.fsz + lo ≤ a.toNat ∧ a.toNat < (rspOf x.m0).toNat - x.fsz + hi

/-- **What a stretch does**, from `st` to `st'`: it ends at `pc'`, changes no register but `ch`, and writes `W` and the ranges `L` of the frame. -/
structure Did (x : Cx) (pc' : Int64) (ch : List Reg64) (L : List (Nat × Nat)) (W : BitVec 64 → Prop) (st st' : MachineState) : Prop where
  pc : st'.pc = pc'
  regs : ∀ r, r ∉ ch → st'.data.regs.get64 r = st.data.regs.get64 r
  df : st'.data.df = st.data.df
  kept : Kept st.data.dmem st'.data.dmem
  same : SameOutside st.data.dmem st'.data.dmem fun a ↦ W a ∨ ∃ q ∈ L, FrR x q.1 q.2 a

def ghostOf (x : Cx) (bs : List (BitVec 64 × Nat)) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG x.m0 x.fsz j else ((bs[j - 18]?).map (·.1)).getD 0

end

public section

variable {x : Cx} {p : Ph} {bs : List (BitVec 64 × Nat)}

theorem cutOf_regions (hr : Rgs x p bs) : (cutOf p bs).regions (ghostOf x bs) = bs := by
  apply List.ext_getElem?
  intro r
  rw [Cut.regions_get]
  simp only [cutOf, List.getElem?_mapIdx, Option.map_map]
  cases h : bs[r]? with
  | none => rfl
  | some q =>
    simp only [Option.map_some, Function.comp, Option.some.injEq]
    by_cases h0 : r = 0
    · subst h0
      have := hr.fr
      rw [h] at this
      cases this
      simp [ghostOf, fixedG]
    · simp [ghostOf, h0, h]

theorem ghostOf_fixed : Fixed x.m0 x.fsz (ghostOf x bs) := by
  have hlow : ∀ j < 18, ghostOf x bs j = fixedG x.m0 x.fsz j := fun j hj ↦ by simp [ghostOf, hj]
  refine ⟨fun r ↦ (hlow r.idx (by cases r <;> decide)).trans (fixedG_reg x.m0 x.fsz r), hlow 16 (by decide), ?_⟩
  rw [hlow 17 (by decide)]
  exact BitVec.sub_add_cancel _ _

theorem Rgs.regs (hr : Rgs x p bs) : Regs x (cutOf p bs) (ghostOf x bs) := by
  have get : ∀ {r v n}, (cutOf p bs).rs[r]? = some (v, n) → bs[r]? = some (ghostOf x bs v, n) := fun {r v n} h ↦ by
    have := Cut.regions_get (cutOf p bs).toCut (ghostOf x bs) r
    rw [cutOf_regions hr, h] at this
    exact this
  refine ⟨?_, hr.ro0, by simp [cutOf], fun r v n h0 h ↦ ?_, fun r v n h0 h ↦ hr.ro r _ _ h0 (get h), fun r v n h0 h ↦ hr.own r _ _ h0 (get h),
    fun r v n r' v' n' h0 h0' hne h h' ↦ hr.apart r _ _ r' _ _ h0 h0' hne (get h) (get h')⟩
  · simp [cutOf, List.getElem?_mapIdx, hr.fr]
  · have := (List.getElem?_eq_some_iff.mp (get h)).1
    simp [cutOf, h0, this]

/-- **The environment is well formed** at every memory that keeps the start's bytes. -/
theorem Rgs.wf (hr : Rgs x p bs) (h : Good x) {d : MachineData} (hk : Kept x.m0.dmem d.dmem) : (p.env bs d).WFRo := by
  have hw := hr.regs.wf h ghostOf_fixed 0
  have e : ((cutOf p bs).env (ghostOf x bs) x.m0 0).regions = bs := cutOf_regions hr
  have t : ∀ {r : Nat} {q : BitVec 64 × Nat}, bs[r]? = some q → ((cutOf p bs).env (ghostOf x bs) x.m0 0).regions[r]? = some q := fun hb ↦ by rw [e]; exact hb
  exact ⟨fun r a n hb ↦ hw.noWrap r a n (t hb), fun r a n hb i hi ↦ hk _ (hw.mapped r a n (t hb) i hi), fun r r' a a' n n' hro hne hb hb' ↦
    hw.disjointOf r r' a a' n n' hro hne (t hb) (t hb')⟩

/-- **The regions are within the code's bytes.** -/
theorem Rgs.inB (hr : Rgs x p bs) (h : Good x) : p.In x.Rd x.Wr bs := by
  have := hr.regs.cutIn h ghostOf_fixed
  unfold Cut.In at this
  rw [cutOf_regions hr] at this
  exact this

/-- **Where the stretch writes**: the code's stack, or its own bytes. -/
theorem Rgs.lim (hr : Rgs x p bs) (h : Good x) {d : MachineData} (hl : ∀ q ∈ p.lim, (q.1 = 0 ∧ q.2.2 ≤ x.fsz) ∨
    (0 < q.1 ∧ q.1 ∉ p.ro ∧ ∀ a n, bs[q.1]? = some (a, n) → q.2.2 ≤ n)) {a : BitVec 64} (ha : InLim (p.env bs d) p.lim a) : scratch x.m0 x.S a ∨ x.O a := by
  obtain ⟨q, hq, b, n, hb, h1, h2⟩ := ha
  have hb : bs[q.1]? = some (b, n) := hb
  rcases hl q hq with ⟨h0, hle⟩ | ⟨h0, hro, hle⟩
  · rw [h0, hr.fr] at hb
    cases hb
    have h3 := h.room; have h4 := h.rsp
    have e : (rspOf x.m0 - BitVec.ofNat 64 x.fsz).toNat = (rspOf x.m0).toNat - x.fsz := KeccakGkr.toNat_sub_of_le (by omega)
    exact .inl ((h.scr a).2 (by omega))
  · obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (n := n) (a := a) (by omega) (by have := hle b n hb; omega)
    exact .inr ((hr.own _ b n h0 hb hro).2.2 i hi)

variable [Host]

/-- **The start of a stretch.** -/
theorem Rgs.start (hr : Rgs x p bs) (h : Good x) {k i : Nat} {st : MachineState} (hk : Kept x.m0.dmem st.data.dmem) (hpc : st.pc = Host.addrOf (k + i))
    {vl : List RegMm} {b : Nat → BitVec 64} {tab : Tab} (sz : RegionsOk p.sizes bs)
    (lab : ∀ q ∈ p.labels, (p.env bs st.data).base q.2 = (Kraken.Labels.label! q.1).toBitVec)
    (hregs : ∀ q ∈ p.regs, st.data.regs.get64 q.1 = q.2.eval (p.env bs st.data)) (hb : ∀ q ∈ p.bounds, (q.1.eval (p.env bs st.data)).toNat < q.2)
    (ha : ∀ q ∈ p.aliases, q.1.eval (p.env bs st.data) = (p.env bs st.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hw : ∀ w ∈ p.words, ∀ i < w.n, st.data.dmem.get? ((p.env bs st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval (p.env bs st.data)) i)) (hv : ∀ r ∈ vl, ∀ j, 4 ≤ j → j < 8 → lane64 (st.data.zmms.get512 r) j = 0)
    (ht : ∀ e ∈ tab, p.at bs st.data e.1 = den b e.2) : PSt p bs k i st.data vl b tab st where
  kept := Kept.refl _
  same := SameOutside.refl _ _
  keep _ _ := rfl
  df := rfl
  tab := ht
  pc := hpc
  sz := sz
  lab := lab
  al := ha
  wf := hr.wf h hk
  m := Ph.match_S sz lab hregs hb ha hw hv

/-- **The end of a stretch.** -/
theorem Rgs.did (hr : Rgs x p bs) (h : Good x) {k i j : Nat} {st st' : MachineState} {vl vl' : List RegMm} {b b' : Nat → BitVec 64} {tab tab' : Tab}
    (h0 : PSt p bs k i st.data vl b tab st) (h1 : PSt p bs k j st.data vl' b' tab' st') {ch : List Reg64} (hc : p.cover ch = true) {L : List (Nat × Nat)}
    (hl : ∀ q ∈ p.lim, q.1 = 0 → q.2 ∈ L) {W : BitVec 64 → Prop}
    (hW : ∀ q ∈ p.lim, 0 < q.1 → ∀ a n, bs[q.1]? = some (a, n) → ∀ u, a.toNat + q.2.1 ≤ u.toNat → u.toNat < a.toNat + q.2.2 → W u) :
    Did x (Host.addrOf (k + j)) ch L W st st' where
  pc := h1.pc
  regs r hn := by
    have := List.all_eq_true.mp hc r (by cases r <;> simp [allRegs])
    simp only [Bool.or_eq_true, List.any_eq_true] at this
    rcases this with (this | this) | this
    · obtain ⟨q, hq, he⟩ := this
      exact absurd (Reg64.eq_of_beq he ▸ hq) hn
    · obtain ⟨q, hq, he⟩ := this
      exact h1.keep r (Reg64.eq_of_beq he ▸ hq)
    · split at this
      · rename_i v hv
        rw [h1.m.regs r v hv, h0.m.regs r v hv]
        exact closedV_eval (env := p.env bs st'.data) (env' := p.env bs st.data) rfl this
      · cases this
  df := h1.df
  kept := h1.kept
  same := h1.same.mono fun a ⟨q, hq, c, n, hb, h2, h3⟩ ↦ by
    have hb : bs[q.1]? = some (c, n) := hb
    rcases Nat.eq_zero_or_pos q.1 with h0 | h0
    · rw [h0, hr.fr] at hb
      cases hb
      have h4 := h.room; have h5 := h.rsp
      have e : (rspOf x.m0 - BitVec.ofNat 64 x.fsz).toNat = (rspOf x.m0).toNat - x.fsz := KeccakGkr.toNat_sub_of_le (by omega)
      exact .inr ⟨q.2, hl q hq h0, by omega, by omega⟩
    · exact .inl (hW q hq h0 c n hb a h2 h3)

end

end ProverX64V3Clmul.Whir.Slots
