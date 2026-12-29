module

public import ProverAsm.Layout.X64.Build.Wiring.Edge
import ProverAsm.Heavy

/-!
# The bus's wiring in `cpu::prove_execution`: a cut from the facts at a state

`atc_build`: a state of the run is at a cut, when its registers and words are as the cut says. Used at the start (4234)
and after `Witness::columns` (4831), whose proof has cuts of its own.

`RodOk` is the premise on the read-only data's contents. Writer: the image (`ReadyAt.image`).
-/

namespace ProverAsm.Layout.X64.Wiring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Runtime.Fragment (fragBase)
open ProverAsm.Statement.Build.X64 (globalColumnBasesLabel)

@[expose] public section

/-- The words of the read-only data that the code reads: label, offset, value. -/
def rodW : List (Label × Nat × Nat) :=
  [(globalColumnBasesLabel, 0, 6), (globalColumnBasesLabel, 8, 21), (globalColumnBasesLabel, 16, 36),
    (globalColumnBasesLabel, 24, 44), (globalColumnBasesLabel, 32, 59), (globalColumnBasesLabel, 40, 73),
    (".LCPI325_5", 0, 6), (".LCPI325_5", 8, 15), (".LCPI325_5", 16, 21), (".LCPI325_5", 24, 15),
    (".LCPI325_6", 0, 36), (".LCPI325_6", 8, 8), (".LCPI325_6", 16, 44), (".LCPI325_6", 24, 15),
    (".LCPI325_7", 0, 59), (".LCPI325_7", 8, 14), (".LCPI325_7", 16, 73), (".LCPI325_7", 24, 137)]

/-- **The read-only data's contents**: the first columns of the tables (6, 21, 36, 44, 59, 73) and the spans' constants,
each at a multiple of 32. -/
structure RodOk [Kraken.Labels] (m0 : MachineData) : Prop where
  words : ∀ x ∈ rodW, WordAt m0.dmem (addrOf x.1 + BitVec.ofNat 64 x.2.1) 8 x.2.2
  align : ∀ l ∈ ([".LCPI325_5", ".LCPI325_6", ".LCPI325_7"] : List Label), (addrOf l).toNat % 32 = 0

/-- The label that region `r` of the cuts has. -/
def labAt (r : Nat) : Label × Nat := labT.getD (r - 1) ("", 0)

/-- **The ghosts of the static regions.** -/
structure Low [Kraken.Labels] (m0 : MachineData) (g : Nat → BitVec 64) : Prop where
  fixed : Fixed m0 8 g
  labs : ∀ r < 8, 1 ≤ r → g (17 + r) = addrOf (labAt r).1

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 σ : RtState} {m0 d : MachineData}
  {old new : List (BitVec 64 × Nat)} {txt : List (BitVec 64 × List UInt8)} {A B : Cut2}
  {g : Nat → BitVec 64} {st : MachineState} {rs : List (Nat × Nat)}

omit [Host] in
theorem labAt_mem : ∀ r < 8, 1 ≤ r → labAt r ∈ labT := by decide +kernel

omit [Host] in
theorem rsS_get : ∀ r < 8, 1 ≤ r → rsS[r]? = some (17 + r, (labAt r).2) := by decide +kernel

omit [Host] in
theorem region_get [Kraken.Labels] (hs : Shape B rs) (hl : Low m0 g) {r : Nat} (h8 : r < 8) :
    (B.regions g)[r]? = if r = 0 then some (fragBase m0, 2896) else some (addrOf (labAt r).1, (labAt r).2) := by
  rw [Cut.regions_get, hs.rs, List.getElem?_append_left h8]
  split
  · rename_i h
    subst h
    show some (g 17, 2896) = _
    rw [hl.fixed.base_eq]
    rfl
  · rw [rsS_get r h8 (by omega)]
    show some (g (17 + r), _) = _
    rw [hl.labs r h8 (by omega)]

/-- The static ghosts at a cut. -/
theorem Atc.low (h : Atc k m0 A g st) (hs : Shape A rs) : Low m0 g := by
  refine ⟨h.fixed, fun r h8 h1 => ?_⟩
  have hl : labS.lookup (labAt r).1 = some r := by
    have : ∀ r < 8, 1 ≤ r → labS.lookup (labAt r).1 = some r := by decide +kernel
    exact this r h8 h1
  have := h.m.labels (labAt r).1 r (by show A.labels.lookup _ = _; rw [hs.labels]; exact hl)
  refine Eq.trans ?_ this
  have hr : (A.regions g)[r]? = some (g (17 + r), (labAt r).2) := by
    rw [Cut.regions_get, hs.rs, List.getElem?_append_left h8, rsS_get r h8 h1]
    rfl
  exact (Env.base_eq (env := A.envAt k g st.data) hr).symm

/-- A region past the static ones. -/
theorem region_past (hs : Shape B rs) {r : Nat} (h8 : 8 ≤ r) {b : BitVec 64} {n : Nat}
    (hb : (B.regions g)[r]? = some (b, n)) : ∃ x, rs[r - 8]? = some x ∧ b = g x.1 ∧ n = x.2 := by
  rw [Cut.regions_get, hs.rs, List.getElem?_append_right (by simpa [rsS] using h8)] at hb
  obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.mp hb
  cases he
  exact ⟨x, by simpa [rsS] using hx, rfl, rfl⟩

omit [Host] in
/-- The bytes of the static regions are off the runtime and the blocks. -/
theorem static_far [Kraken.Labels] (h0 : StartOk rt S σ0 m0) (hS : 8 ≤ S) (hs : Shape B rs) (hl : Low m0 g) {r : Nat}
    (h8 : r < 8) {b : BitVec 64} {n : Nat} (hb : (B.regions g)[r]? = some (b, n)) :
    NoWrap b n ∧ 0 < n ∧ (r = 0 → b = fragBase m0 ∧ n = 2896) ∧
      ∀ q, InRange b n q → Far σ0 m0 q ∧ (1 ≤ r → ¬Frm S m0 q) ∧ (r = 0 → Frm S m0 q) := by
  have h1 := h0.low
  have h2 := h0.top
  have hbn := Fragment.fragBase_toNat (m := m0) (by omega)
  rw [region_get hs hl h8] at hb
  split at hb
  · rename_i h
    subst h
    cases hb
    refine ⟨by unfold NoWrap; omega, by decide, fun _ => ⟨rfl, rfl⟩, fun q hq => ?_⟩
    rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hq
    have : Frm S m0 q := by unfold Frm; omega
    exact ⟨(h0.stk q this).1, fun h => absurd h (by decide), fun _ => this⟩
  · rename_i h
    cases hb
    obtain ⟨n1, n2⟩ := h0.lab _ (labAt_mem r h8 (by omega))
    exact ⟨n1, (by decide +kernel : ∀ x ∈ labT, 0 < x.2) _ (labAt_mem r h8 (by omega)), fun h' => absurd h' h,
      fun q hq => ⟨(n2 q hq).1, fun _ => (n2 q hq).2, fun h' => absurd h' h⟩⟩

/-- **A state of the run at a cut**, from its registers and words. -/
theorem atc_build (h0 : StartOk rt S σ0 m0) (hrod : RodOk m0) (hS : 8 ≤ S) (hR : Run rt S σ0 m0 old new txt σ d)
    (hs : Shape B rs) (hro : ∀ r, 1 ≤ r → r < 8 → r ∈ B.ro) (hl : Low m0 g)
    (hp : ∀ x ∈ rs, Good σ d.dmem (g x.1) x.2)
    (hd : ∀ (i j : Nat) (x y : Nat × Nat), i ≠ j → rs[i]? = some x → rs[j]? = some y → Apart (g x.1) x.2 (g y.1) y.2)
    (hr : ∀ p ∈ B.regs, d.regs.get64 p.1 = p.2.eval (B.envAt k g d))
    (hw : ∀ w ∈ B.words, w ∈ wordS ∨ ∀ i < w.n, d.dmem.get? ((B.envAt k g d).base w.r +
      BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval (B.envAt k g d)) i))
    (hb : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g d)).toNat < q.2) :
    Atc k m0 B g ⟨d, Host.addrOf (k + B.i)⟩ := by
  have base : ∀ r < 8, 1 ≤ r → (B.envAt k g d).base r = addrOf (labAt r).1 := fun r h8 h1 => by
    refine Env.base_eq (n := (labAt r).2) (?_ : (B.regions g)[r]? = _)
    rw [region_get hs hl h8, ite_eq_right (by omega)]
  have past : ∀ r, 8 ≤ r → ∀ b n, (B.regions g)[r]? = some (b, n) → Good σ d.dmem b n := fun r h8 b n hb => by
    obtain ⟨x, hx, rfl, rfl⟩ := region_past hs h8 hb
    exact hp x (List.mem_of_getElem? hx)
  have mixed : ∀ r r' b b' n n', r < 8 → 8 ≤ r' → (B.regions g)[r]? = some (b, n) →
      (B.regions g)[r']? = some (b', n') → Apart b n b' n' := fun r r' b b' n n' h8 h8' hb hb' => by
    obtain ⟨n1, n2, -, n3⟩ := static_far h0 hS hs hl h8 hb
    have hG := past r' h8' b' n' hb'
    refine apart_of_off n1 hG.noWrap n2 hG.pos fun q hq hq' => ?_
    obtain ⟨y, hy, hin⟩ := hG.block q hq'
    exact (hR.far (n3 q hq).1).2.2 y hy hin
  refine ⟨rfl, hl.fixed, ⟨fun r b n hb => ?_, fun r b n hb => ?_, fun r r' b b' n n' hr hne hb hb' => ?_⟩,
    Cut2.match_of hr (fun w hw' => ?_) (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_) hb,
    fun _ hn => absurd trivial hn, fun _ hn => absurd (.inr (.inl trivial)) hn, fun r b n hb hn => ?_,
    fun _ _ _ _ _ _ _ => .inl trivial, trivial⟩
  · rcases Nat.lt_or_ge r 8 with h8 | h8
    · exact (static_far h0 hS hs hl h8 hb).1
    · exact (past r h8 b n hb).noWrap
  · rcases Nat.lt_or_ge r 8 with h8 | h8
    · exact fun i hi => (hR.far ((static_far h0 hS hs hl h8 hb).2.2.2 _ (inRange_lt hi)).1).1
    · exact (past r h8 b n hb).mapped
  · rcases Nat.lt_or_ge r 8 with h8 | h8 <;> rcases Nat.lt_or_ge r' 8 with h8' | h8'
    · have h00 : r = 0 := by
        rcases Nat.eq_zero_or_pos r with h | h
        · exact h
        · exact absurd (hro r h h8) hr
      obtain ⟨n1, n2, -, n3⟩ := static_far h0 hS hs hl h8 hb
      obtain ⟨n1', n2', -, n3'⟩ := static_far h0 hS hs hl h8' hb'
      exact apart_of_off n1 n1' n2 n2' fun q hq hq' => (n3' q hq').2.1 (by omega) ((n3 q hq).2.2 h00)
    · exact mixed r r' b b' n n' h8 h8' hb hb'
    · exact Or.symm (mixed r' r b' b n' n h8' h8 hb' hb)
    · obtain ⟨x, hx, rfl, rfl⟩ := region_past hs h8 hb
      obtain ⟨y, hy, rfl, rfl⟩ := region_past hs h8' hb'
      exact hd _ _ x y (by omega) hx hy
  · rcases hw w hw' with hw' | hw'
    · have key : ∀ r, 1 ≤ r → r < 8 → ∀ (s : Sym) (o v : Nat), v < 2 ^ 64 → o + 8 ≤ (labAt r).2 →
          s.eval (B.envAt k g d) = BitVec.ofNat 64 v →
          WordAt m0.dmem (addrOf (labAt r).1 + BitVec.ofNat 64 o) 8 v → ∀ i < 8,
          d.dmem.get? ((B.envAt k g d).base r + BitVec.ofNat 64 (o + i)) = some (byteOf (s.eval (B.envAt k g d)) i) :=
        fun r h1 h8 s o v hv ho hev hwd i hi => by
          rw [base r h8 h1, hev, ← word_bytes hwd hv i hi]
          have hb : (B.regions g)[r]? = some (addrOf (labAt r).1, (labAt r).2) := by
            rw [region_get hs hl h8, ite_eq_right (by omega)]
          obtain ⟨f1, f2, -⟩ := (static_far h0 hS hs hl h8 hb).2.2.2 _ (inRange_lt (i := o + i) (by omega))
          exact hR.far_same f1 fun hq => f2 h1 hq.1
      have got : ∀ r, 1 ≤ r → r ≤ 3 → ∀ l ∈ runtimeSyms, labAt r = (gotLabel l, 8) → ∀ i < 8,
          d.dmem.get? ((B.envAt k g d).base r + BitVec.ofNat 64 (0 + i)) =
            some (byteOf ((Sym.label l).eval (B.envAt k g d)) i) := fun r h1 h3 l hl' he =>
        key r h1 (by omega) (.label l) 0 (Kraken.label! l).toBitVec.toNat (BitVec.isLt _) (by rw [he]; decide)
          (BitVec.ofNat_toNat 64 _ ▸ BitVec.setWidth_eq _).symm (by
            rw [he]
            have := (h0.got hl').1
            rwa [← BitVec.add_zero (gotAddr l)] at this)
      have rod : ∀ r, 1 ≤ r → r < 8 → ∀ o v, ((labAt r).1, o, v) ∈ rodW → v < 2 ^ 64 → o + 8 ≤ (labAt r).2 →
          ∀ i < 8, d.dmem.get? ((B.envAt k g d).base r + BitVec.ofNat 64 (o + i)) =
            some (byteOf ((Sym.lit v).eval (B.envAt k g d)) i) := fun r h1 h8 o v hm hv ho =>
        key r h1 h8 (.lit v) o v hv ho rfl (hrod.words _ hm)
      simp only [wordS, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
      · exact got 1 (by decide) (by decide) "malloc" (by decide) (by decide +kernel)
      · exact got 2 (by decide) (by decide) "free" (by decide) (by decide +kernel)
      · exact got 3 (by decide) (by decide) "memcpy" (by decide) (by decide +kernel)
      all_goals exact rod _ (by decide) (by decide) _ _ (by decide +kernel) (by decide) (by decide +kernel)
    · exact hw'
  · rw [hs.labels] at hp
    have : ∀ p ∈ labS, 1 ≤ p.2 ∧ p.2 < 8 ∧ (labAt p.2).1 = p.1 := by decide +kernel
    obtain ⟨h1, h8, he⟩ := this p hp
    show (B.envAt k g d).base p.2 = _
    rw [base p.2 h8 h1, he]
    rfl
  · rw [hs.aliases] at hp
    cases hp
  · rw [hs.vregs] at hp
    cases hp
  · refine absurd ?_ hn
    rw [hs.born]
    exact List.mem_range.mpr (regions_lt hb)

end

end

end ProverAsm.Layout.X64.Wiring
