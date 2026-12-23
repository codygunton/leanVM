module

public import ProverAsm.Bus.X64.Sort.QsU.Facts
public import ProverAsm.Bus.X64.Sort.QsL.TurnStep

/-!
# `quicksort<usize>`: a turn of the partition

`partition_lomuto_branchless_cyclic` unrolled by two: a turn's cut `tc eq t s` of the equal partition (`eq`), its kind
`t` (the step's first or second turn, the odd element's, the last on the copy), the count at the gap (`s`). Region 2
is the gap and, but at the last turn, the turn's element after it; region 3 the element at the count (ghost 36),
unless at the gap.

A turn's leaf (`tLeaf`): its writes (`tuW`) put the count's element at the gap and the turn's element `x` (region 2
from `8`, or the copy `tmp`, ghost 37) at the count; the count after it (`cntS`). `turn_mem`: the slice
`pre ++ p :: M` becomes `pre ++ p :: cyc M k gi x`; `turn_cnt`: the count `k` plus `x`'s bit; `turn_leaf`: the
partition's state after the turn.
-/

namespace ProverAsm.Bus.X64.Sort.QsU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.Qs
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)
open QsL (σOf limOf substG substOk keeps)

set_option Elab.async false

@[expose] public section

/-- The turn's own facts at its cut: `Q1`, `Q2E` or `Q2L`, `Qa`, `Qn`. -/
def QK (eq : Bool) : TK → (Nat → BitVec 64) → Nat → Nat → Prop
  | .t1 => Q1
  | .t2 => if eq then Q2E else Q2L
  | .ta => Qa
  | .en => Qn

section
variable [Kraken.Labels] (rt : Runtime) (S L : Nat) (σ : RtState) (xs : List Nat) (m0 : MachineData)

/-- At a turn's cut. -/
abbrev PT (eq : Bool) (t : TK) (s : Bool) : (Nat → BitVec 64) → MachineData → Prop :=
  PTurn rt S L σ xs m0 eq s (QK eq t)

end

theorem ite_t {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by simp [h]

theorem ite_f {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : (if c then a else b) = b := by simp [h]

/-! ## The cuts' shape -/

theorem tc_rs (eq : Bool) (t : TK) (s : Bool) :
    (tc eq t s).rs = rs0 ++ [(31, tw t)] ++ (if s then [] else [(36, 8)]) := by
  cases eq <;> cases t <;> rfl

theorem tc_born (eq : Bool) (t : TK) (s : Bool) : (tc eq t s).born = turnBorn s := by
  cases eq <;> cases t <;> rfl

theorem tc_dirty (eq : Bool) (t : TK) (s : Bool) : (tc eq t s).dirty = frD := by
  cases eq <;> cases t <;> rfl

theorem tc_dirty' (eq : Bool) (t : TK) (s : Bool) : ∀ q ∈ (tc eq t s).dirty, q = (0, 0, F) := fun q hq => by
  rw [tc_dirty] at hq; exact List.mem_singleton.mp hq

theorem tc_ro (eq : Bool) (t : TK) (s : Bool) : (tc eq t s).ro = [1] := by
  cases eq <;> cases t <;> rfl

theorem tc_labels (eq : Bool) (t : TK) (s : Bool) : (tc eq t s).labels = labels0 := by
  cases eq <;> cases t <;> rfl

theorem tc_bounds (eq : Bool) (t : TK) (s : Bool) : (tc eq t s).bounds = [] := by
  cases eq <;> cases t <;> rfl

theorem tc_rs0 (eq : Bool) (t : TK) (s : Bool) : (tc eq t s).rs[0]? = some (17, F + 8) := by
  rw [tc_rs]; rfl

theorem tc_rs1 (eq : Bool) (t : TK) (s : Bool) : (tc eq t s).rs[1]? = some (18, 8) := by
  rw [tc_rs]; rfl

theorem tc_i (eq : Bool) (t : TK) (s : Bool) : (tc eq t s).i = (tc eq t true).i := by
  cases eq <;> cases t <;> rfl

/-- The turn's own aliases: the turn's element (ghost 44) `8` into region 2, or region 2 at the gap (ghost 31). -/
def tAl : TK → List (Sym × Nat × Int)
  | .t1 => [(.var 44, 2, 8)]
  | .t2 => [(.var 31, 2, 0)]
  | .ta => [(.var 31, 2, 0), (.var 44, 2, 8)]
  | .en => [(.var 31, 2, 0)]

theorem tc_aliases (eq : Bool) (t : TK) (s : Bool) : (tc eq t s).aliases = tAl t ++ turnAl s := by
  cases eq <;> cases t <;> rfl

/-- A turn's cut's writable bytes: the frame, region 2, region 3 unless the count is at the gap. -/
theorem limOf_tc (eq : Bool) (t : TK) (s : Bool) :
    limOf (tc eq t s) = [(0, 0, F), (2, 0, tw t)] ++ (if s then [] else [(3, 0, 8)]) := by
  unfold limOf
  rw [tc_rs, tc_ro]
  cases s <;> simp [rs0, List.zipIdx]

/-! ## The turn's facts -/

theorem tLeaf_parts [Kraken.Labels] {eq : Bool} {t : TK} {s : Bool} {B : Cut2} {Sy : SState}
    (h : tLeaf eq t s B Sy = true) :
    edgeOk2 (σOf B Sy) (tc eq t s) B 2 Sy (limOf (tc eq t s)) = true ∧ keeps (σOf B Sy) [20, 21, 22, 23] = true ∧
      tuW t s Sy.mem = true ∧ sv (σOf B Sy) 30 = cntS eq t ∧
      (B.rs.any (·.1 == 36) = true → sv (σOf B Sy) 36 = substG (σOf B Sy) leftA ∧ sv (σOf B Sy) 34 = .var 34) ∧
      (B.rs.any (·.1 == 40) = true → sv (σOf B Sy) 40 = substG (σOf B Sy) cntA) := by
  simp only [tLeaf, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, fun h => h5.resolve_left (by rw [h]; decide), fun h => h6.resolve_left (by rw [h]; decide)⟩

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List Nat} {m0 : MachineData}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}

/-- The partition's length bound. -/
theorem part_len {eq : Bool} {g : Nat → BitVec 64} {d : MachineData} {σc : RtState} {pre : List Nat} {p : Nat}
    {ys M : List Nat} (hP : Part UsizeAt 8 Le rt S L σ xs m0 eq g d σc pre p ys M) :
    pre.length + (ys.length + 1) = xs.length := by
  simpa using hP.perm.length_eq

/-- The slice's length bound. -/
theorem len_bound (hpre : Pre rt S L σ xs m0) : 8 * xs.length < 2 ^ 63 := hpre.1.1.2.2.2.2.2.1

omit [Host] in
/-- An element of `M` in the slice `pre ++ p :: M`. -/
theorem elem_M {d : DataMem} {pre M : List Nat} {p : Nat} (h : ElemsAt UsizeAt 8 d (reg m0 .rdi) (pre ++ p :: M))
    {r : Nat} (hr : r < M.length) :
    UsizeAt d (reg m0 .rdi + BitVec.ofNat 64 (8 * (pre.length + 1 + r))) (M.getD r 0) := by
  have := h (pre.length + 1 + r) (by simp; omega)
  rw [List.getElem_append_right (by omega)] at this
  simp only [show pre.length + 1 + r - pre.length = r + 1 by omega, List.getElem_cons_succ] at this
  rw [show M.getD r 0 = M[r] by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]]
  exact this

omit [Host] in
/-- The pivot in the slice `pre ++ p :: M`. -/
theorem elem_p {d : DataMem} {pre M : List Nat} {p : Nat} (h : ElemsAt UsizeAt 8 d (reg m0 .rdi) (pre ++ p :: M)) :
    UsizeAt d (off (reg m0 .rdi) (8 * pre.length)) p := by
  have := h pre.length (by simp)
  simpa using this

/-- **A turn's memory**: the slice `pre ++ p :: M` takes `x` (the turn's element, or the copy at the last turn) at the
count `kk` and the count's element at the gap `gi`. -/
theorem turn_mem (hpre : Pre rt S L σ xs m0) (hS : F ≤ S) {eq : Bool} {t : TK} {s : Bool}
    (hA : AtQ 8 F k S σ xs m0 (tc eq t s) P g st) {σc : RtState} {pre : List Nat} {p : Nat} {ys M : List Nat}
    {gi kk : Nat} (hT : TurnU rt S L σ xs m0 eq g st.data σc pre p ys M gi kk)
    (hroom : gi + (if t = .en then 1 else 2) ≤ ys.length)
    (hs : s = true ↔ kk = gi) (h36 : s = false → g 36 = g 20 + BitVec.ofNat 64 (8 * (kk + 1)))
    {Sy : SState} (hm : Match ((tc eq t s).envAt k g st.data) Sy st'.data)
    (hw : writesWithin Sy (limOf (tc eq t s)) = true) (hW : tuW t s Sy.mem = true) :
    ElemsAt UsizeAt 8 st'.data.dmem (reg m0 .rdi)
      (pre ++ p :: cyc M kk gi (if t = .en then ys.getD 0 0 else M.getD (gi + 1) 0)) := by
  set x := if t = .en then ys.getD 0 0 else M.getD (gi + 1) 0 with hxdef
  set A := tc eq t s with hAdef
  set E0 := A.envAt k g st.data with hE0
  have hP := hT.part
  have hcy := hT.cyc
  have hlb := len_bound hpre
  have hend := slice_end hpre.1.1
  have hlen := part_len hP
  have hML : M.length = ys.length := hcy.len
  have hgi : gi < ys.length := hcy.hg
  have hkg : kk ≤ gi := hcy.hk
  set P0 := pre.length + 1 with hP0
  set v := reg m0 .rdi with hv
  have e : ∀ a b, a = b → v + BitVec.ofNat 64 a = v + BitVec.ofNat 64 b := fun a b h => by rw [h]
  have ad : ∀ i, i ≤ 8 * xs.length → (v + BitVec.ofNat 64 i).toNat = v.toNat + i :=
    fun i hi => toNat_add_ofNat _ _ (by omega)
  have a31 : g 31 = v + BitVec.ofNat 64 (8 * (P0 + gi)) := by
    rw [hT.gap, hP.v, off, addr_add]; exact e _ _ (by ring)
  have hrs := tc_rs eq t s
  set n1 := tw t with hn1
  have r2 : E0.regions[2]? = some (g 31, n1) := by
    show (A.regions g)[2]? = _; rw [Cut.regions_get, hrs]; rfl
  set c := if t = .en then 1 else 2 with hc
  have hn1' : n1 = 8 * c := by rw [hn1, tw, hc]; split <;> rfl
  have hc1 : 1 ≤ c := by rw [hc]; split <;> omega
  have hc2 : c ≤ 2 := by rw [hc]; split <;> omega
  have hn1s : 8 ≤ n1 := by omega
  have hend1 : 8 * (P0 + gi) + n1 ≤ 8 * xs.length := by omega
  have hendk : 8 * (P0 + kk) + 8 ≤ 8 * xs.length := by omega
  have a36 : s = false → E0.regions[3]? = some (v + BitVec.ofNat 64 (8 * (P0 + kk)), 8) := fun h2 => by
    show (A.regions g)[3]? = _
    rw [Cut.regions_get, hrs, h2]
    show some (g 36, 8) = _
    rw [h36 h2, hP.v, off, addr_add]
    exact congrArg (fun a => some (a, 8)) (e _ _ (by ring))
  have hmem0 : E0.mem0 = st.data.dmem := rfl
  have hvM : ∀ r, r < M.length → UsizeAt st.data.dmem (v + BitVec.ofNat 64 (8 * (P0 + r))) (M.getD r 0) :=
    fun r hr => elem_M hP.mem hr
  have hf : ∀ i < 8, (t == .en || findWrite 2 (8 + i) Sy.mem == none) = true ∧
      (if s then findWrite 2 i Sy.mem == some (xS t, i)
      else findWrite 2 i Sy.mem == some (.load 3 0 8, i) && findWrite 3 i Sy.mem == some (xS t, i)) = true :=
    fun i hi => by
      have := List.all_eq_true.mp hW i (List.mem_range.2 hi)
      simp only [Bool.and_eq_true] at this
      exact this
  -- `x` where it is written
  have hxw : ∀ {r : Nat} {b : BitVec 64} {n : Nat}, E0.regions[r]? = some (b, n) → 8 ≤ n →
      (∀ i < 8, findWrite r i Sy.mem = some (xS t, i)) → UsizeAt st'.data.dmem b x := by
    intro r b n hr hn hfw
    by_cases hen : t = .en
    · have hx' : x = ys.getD 0 0 := by rw [hxdef, ite_t hen]
      have hu := usize_write hm.mem hr (o := 0) (by omega) (v := .var 37) (fun i hi => by
        rw [Nat.zero_add, hfw i hi, xS, ite_t hen])
      rw [show (Sym.var 37).eval E0 = g 37 from rfl, hT.tmp, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hT.tmpLt] at hu
      rw [hx']
      simpa using hu
    · have hr' : gi + 1 < M.length := by
        have : c = 2 := by rw [hc, ite_f hen]
        omega
      have hpx := hvM (gi + 1) hr'
      have hc := copy_bytes hm.mem hr r2 (o := 0) (o' := 8) (sz := 8) (by omega)
        (by rw [hn1, tw, ite_f hen]) (hA.wf.mapped _ _ _ r2) (fun i hi => by
          rw [Nat.zero_add, hfw i hi, xS, ite_f hen, Nat.div_eq_of_lt hi,
            Nat.mod_eq_of_lt hi])
      have hx' : x = M.getD (gi + 1) 0 := by rw [hxdef, ite_f hen]
      rw [hx']
      refine usizeAt_moves _ _ _ _ _ hpx fun i hi => ?_
      have := hc i hi
      rw [Nat.zero_add] at this
      rw [this, hmem0, a31, addr_add, addr_add]
      exact congrArg _ (e _ _ (by ring))
  -- the bytes kept: outside the frame, region 2 and region 3
  have hso := hm.sameOutside_within hA.wf hw
  have hlim := limOf_tc eq t s
  have hkeep : ∀ i, i < 8 * xs.length → ¬(8 * (P0 + gi) ≤ i ∧ i < 8 * (P0 + gi) + n1) →
      (s = true ∨ ¬(8 * (P0 + kk) ≤ i ∧ i < 8 * (P0 + kk) + 8)) →
      st'.data.dmem.get? (v + BitVec.ofNat 64 i) = st.data.dmem.get? (v + BitVec.ofNat 64 i) := by
    intro i hi h1 h2
    refine hso _ fun ⟨q, hq, b, n, hb, hq1, hq2⟩ => ?_
    rw [hlim] at hq
    have ai := ad i (by omega)
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (rfl | rfl) | hq
    · have hfr : Qs.Fr F m0 (v + BitVec.ofNat 64 i) := fr_of hpre hS hA (tc_rs0 eq t s) rfl le_rfl hb hq1 hq2
      have hsl : Sl 8 xs m0 (v + BitVec.ofNat 64 i) := by
        unfold Sl; rw [← hv, inRange_iff (by omega), ai]; omega
      exact (sl_byte hpre hsl).2.2 (scratch_scratchRet' (fr_scratch hpre hS hfr))
    · rw [r2] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      simp only at hq1 hq2
      rw [a31, ad (8 * (P0 + gi)) (by omega), ai] at hq1 hq2
      exact h1 ⟨by omega, by omega⟩
    · cases hsm : s
      · rw [hsm] at hq; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hq
        subst hq
        rw [a36 hsm] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        simp only at hq1 hq2
        rw [ad (8 * (P0 + kk)) (by omega), ai] at hq1 hq2
        rcases h2 with h2 | h2
        · rw [hsm] at h2; cases h2
        · exact h2 ⟨by omega, by omega⟩
      · rw [hsm] at hq; simp at hq
  -- the whole slice
  have hsplit := (ElemsAt.append (A := pre ++ [p]) (B := M)).mp (by simpa using hP.mem)
  have hw0 : off v (8 * (pre ++ [p]).length) = v + BitVec.ofNat 64 (8 * P0) := by simp [off, hP0]
  have hpre' : ElemsAt UsizeAt 8 st'.data.dmem v (pre ++ [p]) :=
    ElemsAt.of_eq usizeAt_local hsplit.1 fun i hi => by
      have hi' : i < 8 * P0 := by simpa [hP0] using hi
      exact hkeep i (by omega) (fun h => by omega) (.inr fun h => by omega)
  have hM' : ElemsAt UsizeAt 8 st'.data.dmem (v + BitVec.ofNat 64 (8 * P0)) (cyc M kk gi x) := by
    have hM0 : ElemsAt UsizeAt 8 st.data.dmem (v + BitVec.ofNat 64 (8 * P0)) M := by
      have := hsplit.2; rwa [hw0] at this
    have ab : ∀ r i, v + BitVec.ofNat 64 (8 * P0) + BitVec.ofNat 64 (8 * r + i) =
        v + BitVec.ofNat 64 (8 * (P0 + r) + i) := fun r i => by rw [addr_add]; exact e _ _ (by ring)
    refine ElemsAt.cyc usizeAt_moves (by omega) (by omega) hM0 (fun hne i hi => ?_) ?_ (fun r hr hrg hrk i hi => ?_)
    · -- the gap takes the count's element
      have h2 : s = false := by cases h : s; rfl; exact absurd (hs.mp h).symm hne
      have hc := copy_bytes hm.mem r2 (a36 h2) (o := 0) (o' := 0) (sz := 8) (by omega) (by omega)
        (hA.wf.mapped _ _ _ (a36 h2)) (fun i hi => by
          have := (hf i hi).2
          rw [h2] at this
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at this
          rw [Nat.zero_add, this.1, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]) i hi
      rw [ab, ab, ← addr_add]
      rw [a31, Nat.zero_add] at hc
      rw [hc, hmem0, addr_add]
    · -- `x` at the count
      rw [off, addr_add, e _ _ (show 8 * P0 + 8 * kk = 8 * (P0 + kk) by ring)]
      cases hsm : s
      · exact hxw (a36 hsm) le_rfl fun i hi => by
          have := (hf i hi).2
          rw [hsm] at this
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at this
          exact this.2
      · have := hs.mp hsm
        subst this
        rw [← a31]
        exact hxw r2 hn1s fun i hi => by
          have := (hf i hi).2
          rw [hsm] at this
          simpa using this
    · -- the others
      rw [ab]
      by_cases hn : r = gi + 1 ∧ t ≠ .en
      · -- the turn's element: region 2 from `8`, not written
        obtain ⟨rfl, hl'⟩ := hn
        have hnone : findWrite 2 (8 + i) Sy.mem = none := by
          have := (hf i hi).1
          simpa [hl'] using this
        have hb := hm.mem 2 _ _ r2 (8 + i) (by rw [hn1, tw, ite_f hl']; omega)
        unfold memByte at hb
        rw [hnone] at hb
        rw [show v + BitVec.ofNat 64 (8 * (P0 + (gi + 1)) + i) = g 31 + BitVec.ofNat 64 (8 + i) by
          rw [a31, addr_add]; exact e _ _ (by ring)]
        exact hb
      · have hrl : r < ys.length := by rw [← hML]; exact hr
        refine hkeep _ (by omega) (fun h => ?_) (.inr fun h => ?_)
        · -- not the gap nor the turn's element
          rcases Nat.lt_or_ge r gi with hlt | hge
          · omega
          · rcases Nat.lt_or_ge (gi + 1) r with hlt' | hge'
            · omega
            · obtain rfl : r = gi + 1 := by omega
              have hl' : t = .en := by
                by_contra hc'; exact hn ⟨rfl, hc'⟩
              have : c = 1 := by rw [hc, ite_t hl']
              omega
        · -- not the count's element
          omega
  have := (ElemsAt.append (A := pre ++ [p]) (B := cyc M kk gi x)).mpr ⟨hpre', by rw [hw0]; exact hM'⟩
  simpa using this

end


/-! ## The count -/

section
variable [Kraken.Labels] {E : Env}

theorem ev_idx8 {a : Sym} {m : Nat} (ha : a.eval E = BitVec.ofNat 64 m) :
    (Sym.bin .mul .W64 a (.lit 8)).eval E = BitVec.ofNat 64 (8 * m) := by
  show BinOp.apply .mul .W64 (a.eval E) (BitVec.ofNat 64 8) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [ha, ← BitVec.ofNat_mul, Nat.mul_comm]

theorem ev_bit (c : SBool) :
    (Sym.ite c (.lit 1) (.lit 0)).eval E = BitVec.ofNat 64 (if c.eval E = true then 1 else 0) := by
  show (if c.eval E then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
  cases c.eval E <;> rfl

theorem ev_mbit (c : SBool) :
    (Sym.bin .merge .W8 (.lit 0) (.ite c (.lit 1) (.lit 0))).eval E =
      BitVec.ofNat 64 (if c.eval E = true then 1 else 0) := by
  show BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (if c.eval E then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
  cases c.eval E <;> rfl

/-- **The count after a turn** on `x` against the pivot `p`, as the walk computes it from the count `k` (ghost 30, or
ghosts 46 and 47 at the other partition's second turn). -/
theorem ev_cnt {eq : Bool} {t : TK} {k p x : Nat} (hk : E.vars 30 = BitVec.ofNat 64 k)
    (hp : E.vars 33 = BitVec.ofNat 64 p) (hp64 : p < 2 ^ 64) (hx : (xS t).eval E = BitVec.ofNat 64 x)
    (hx64 : x < 2 ^ 64) (h47 : eq = false → t = .t2 → E.vars 30 = E.vars 46 + E.vars 47) :
    (cntS eq t).eval E = BitVec.ofNat 64 (k + if qOf eq p x then 1 else 0) := by
  have hult : ∀ a b : Sym, (SBool.cmp .ult .W64 a b).eval E = decide ((a.eval E).toNat < (b.eval E).toNat) :=
    fun a b => ev_ult a b
  have tx : ((xS t).eval E).toNat = x := by rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx64]
  have tp : ((Sym.var 33).eval E).toNat = p := by
    rw [show (Sym.var 33).eval E = E.vars 33 from rfl, hp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp64]
  have add1 : ∀ c : Bool, BitVec.ofNat 64 k + BitVec.ofNat 64 (if c = true then 1 else 0) =
      BitVec.ofNat 64 (k + if c = true then 1 else 0) := fun c => by rw [BitVec.ofNat_add]
  cases eq with
  | true =>
    show E.vars 30 - BitVec.ofNat 64 (2 ^ 64 - 1) - (Sym.ite _ (.lit 1) (.lit 0)).eval E = _
    rw [ev_bit, hult, tx, tp, hk]
    have hm1 : BitVec.ofNat 64 (2 ^ 64 - 1) = -1#64 := by decide
    rw [hm1, BitVec.sub_neg]
    unfold qOf
    simp only [↓reduceIte]
    by_cases hc : p < x
    · rw [decide_eq_true hc, ite_t rfl, ite_f (by omega), Nat.add_zero, BitVec.add_sub_cancel]
    · rw [decide_eq_false hc, ite_f (by simp), ite_t (by omega), BitVec.sub_zero, BitVec.ofNat_add]
  | false =>
    have hq : (if qOf false p x then 1 else 0) = if decide (x < p) = true then 1 else 0 := by
      unfold qOf; simp
    rw [hq]
    cases t with
    | t1 =>
      show E.vars 30 + (Sym.bin .merge .W8 (.lit 0) (.ite _ (.lit 1) (.lit 0))).eval E = _
      rw [ev_mbit, hult, tx, tp, hk, add1]
    | t2 =>
      show E.vars 47 + E.vars 46 + (Sym.ite _ (.lit 1) (.lit 0)).eval E = _
      rw [ev_bit, hult, tx, tp, BitVec.add_comm (E.vars 47), ← h47 rfl rfl, hk, add1]
    | ta =>
      show E.vars 30 + (Sym.ite _ (.lit 1) (.lit 0)).eval E = _
      rw [ev_bit, hult, tx, tp, hk, add1]
    | en =>
      show E.vars 30 + (Sym.ite _ (.lit 1) (.lit 0)).eval E = _
      rw [ev_bit, hult, tx, tp, hk, add1]

end

/-! ## A turn's leaf -/

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List Nat} {m0 : MachineData}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}

/-- The turn's element: the slice's next, or the copy at the last turn. -/
abbrev xOf (t : TK) (ys M : List Nat) (gi : Nat) : Nat := if t = .en then ys.getD 0 0 else M.getD (gi + 1) 0

/-- **The turn's element** as the walk reads it. -/
theorem turn_x {eq : Bool} {t : TK} {s : Bool} {σc : RtState} {pre : List Nat} {p : Nat} {ys M : List Nat}
    {gi kk : Nat} (hT : TurnU rt S L σ xs m0 eq g st.data σc pre p ys M gi kk)
    (hroom : gi + (if t = .en then 1 else 2) ≤ ys.length) :
    (xS t).eval ((tc eq t s).envAt k g st.data) = BitVec.ofNat 64 (xOf t ys M gi) ∧ xOf t ys M gi < 2 ^ 64 := by
  by_cases hen : t = .en
  · simp only [xS, xOf, ite_t hen]
    exact ⟨hT.tmp, hT.tmpLt⟩
  · simp only [xS, xOf, ite_f hen]
    rw [ite_f hen] at hroom
    have hr : gi + 1 < M.length := by rw [hT.cyc.len]; omega
    have hx := elem_M hT.part.mem hr
    have r2 : ((tc eq t s).envAt k g st.data).regions[2]? = some (g 31, tw t) := by
      show ((tc eq t s).regions g)[2]? = _; rw [Cut.regions_get, tc_rs]; rfl
    have a : g 31 + BitVec.ofNat 64 8 = reg m0 .rdi + BitVec.ofNat 64 (8 * (pre.length + 1 + (gi + 1))) := by
      rw [hT.gap, hT.part.v, off, addr_add, addr_add]
      exact congrArg _ (congrArg _ (by ring))
    rw [← a] at hx
    exact ⟨Coarsen.load_usize r2 hx, hx.1⟩

/-- The count's bound. -/
theorem cnt_bound (hpre : Pre rt S L σ xs m0) {eq : Bool} {d : MachineData} {σc : RtState} {pre : List Nat} {p : Nat}
    {ys M : List Nat} (hP : Part UsizeAt 8 Le rt S L σ xs m0 eq g d σc pre p ys M) {kk : Nat}
    (hk : kk ≤ ys.length) : kk + 1 < 2 ^ 60 := by
  have := len_bound hpre; have := part_len hP; omega

/-- The pivot's value. -/
theorem piv_lt {eq : Bool} {d : MachineData} {σc : RtState} {pre : List Nat} {p : Nat} {ys M : List Nat}
    (hP : Part UsizeAt 8 Le rt S L σ xs m0 eq g d σc pre p ys M) : p < 2 ^ 64 :=
  (elem_p hP.mem).1

/-- A turn's writes: the frame, regions 2 and 3, inside the slice. -/
theorem turn_lim {eq : Bool} {t : TK} {s : Bool} {σc : RtState} {pre : List Nat} {p : Nat} {ys M : List Nat}
    {gi kk : Nat} (hT : TurnU rt S L σ xs m0 eq g st.data σc pre p ys M gi kk)
    (hroom : gi + (if t = .en then 1 else 2) ≤ ys.length)
    (h36 : s = false → g 36 = g 20 + BitVec.ofNat 64 (8 * (kk + 1))) :
    LimOk 8 F xs m0 (tc eq t s) g (limOf (tc eq t s)) := fun q hq => by
  have hlen := part_len hT.part
  have hkg : kk ≤ gi := hT.cyc.hk
  have hgi : gi < ys.length := hT.cyc.hg
  have tw' : tw t = 8 * (if t = .en then 1 else 2) := by unfold tw; split <;> rfl
  rw [limOf_tc] at hq
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with (rfl | rfl) | hq
  · exact .inl ⟨rfl, le_rfl⟩
  · refine .inr ⟨g 31, tw t, by show ((tc eq t s).regions g)[2]? = _; rw [Cut.regions_get, tc_rs]; rfl, le_rfl,
      8 * pre.length + 8 * (gi + 1), ?_, by rw [hT.gap, hT.part.v, off, addr_add]⟩
    rw [tw']; by_cases hen : t = .en <;> simp only [hen, ↓reduceIte] at hroom ⊢ <;> omega
  · cases hs : s
    · rw [hs] at hq; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hq
      subst hq
      refine .inr ⟨g 36, 8, by show ((tc eq t false).regions g)[3]? = _; rw [Cut.regions_get, tc_rs]; rfl, le_rfl,
        8 * pre.length + 8 * (kk + 1), by omega, by rw [h36 hs, hT.part.v, off, addr_add]⟩
    · rw [hs] at hq; simp at hq

/-- **A turn's leaf** into `B` by `tLeaf`: the partition `M` becomes `cyc M kk gi x`, the count `kk` plus `x`'s bit;
`v`, `n`, the limit, the ancestor pivot kept; the count's element where `B` has it. -/
theorem turn_leaf (hpre : Pre rt S L σ xs m0) (hS : F ≤ S) {eq : Bool} {t : TK} {s : Bool}
    (hA : AtQ 8 F k S σ xs m0 (tc eq t s) P g st) {σc : RtState} {pre : List Nat} {p : Nat} {ys M : List Nat}
    {gi kk : Nat} (hT : TurnU rt S L σ xs m0 eq g st.data σc pre p ys M gi kk)
    (hroom : gi + (if t = .en then 1 else 2) ≤ ys.length) (hs : s = true ↔ kk = gi)
    (h36 : s = false → g 36 = g 20 + BitVec.ofNat 64 (8 * (kk + 1)))
    (h47 : eq = false → t = .t2 → g 30 = g 46 + g 47) {lf : Leaf}
    (hm : Match ((tc eq t s).envAt k g st.data) lf.S st'.data) {B : Cut2} (he : tLeaf eq t s B lf.S = true) :
    let x := xOf t ys M gi
    let kk' := kk + if qOf eq p x then 1 else 0
    let g' := gOf (σOf B lf.S) ((tc eq t s).envAt k g st.data)
    Part UsizeAt 8 Le rt S L σ xs m0 eq g' st'.data σc pre p ys (cyc M kk gi x) ∧ g' 30 = BitVec.ofNat 64 kk' ∧
      (∀ j ∈ [20, 21, 22, 23], g' j = g j) ∧
      (B.rs.any (·.1 == 36) = true → g' 36 = g' 20 + BitVec.ofNat 64 (8 * (kk' + 1))) ∧
      (B.rs.any (·.1 == 40) = true → g' 40 = g' 20 + BitVec.ofNat 64 (8 * kk')) := by
  intro x kk' g'
  set A := tc eq t s with hAdef
  set E0 := A.envAt k g st.data with hE0
  obtain ⟨hok, hkp, hW, h30, h36', h40'⟩ := tLeaf_parts he
  have hP := hT.part
  have hlen := part_len hP
  have hgi : gi < ys.length := hT.cyc.hg
  have hkg : kk ≤ gi := hT.cyc.hk
  have hw := ww_of_edgeOk2 hok
  have hkeep : ∀ j ∈ [20, 21, 22, 23], g' j = g j := fun j hj => QsL.keeps_eq hkp hj
  have hmem := turn_mem hpre hS hA hT hroom hs h36 hm hw hW
  obtain ⟨hxv, hx64⟩ := turn_x (k := k) (s := s) hT hroom
  have hk1 := cnt_bound hpre hP (kk := kk) (by omega)
  have hc := ev_cnt (E := E0) (eq := eq) (t := t) hT.cnt hT.piv (piv_lt hP) hxv hx64 h47
  have g30 : g' 30 = BitVec.ofNat 64 kk' := by show (sv _ 30).eval E0 = _; rw [h30]; exact hc
  have hk' : kk' ≤ ys.length := by show kk + _ ≤ _; split <;> omega
  have env' : ∀ y : Sym, substOk y = true → (substG (σOf B lf.S) y).eval E0 = y.eval { E0 with vars := g' } :=
    fun y hy => QsL.ev_substG hy
  have hl := turn_lim hT hroom h36
  obtain ⟨-, -, hrtf⟩ := leaf_so hpre hS hA (tc_rs0 eq t s) (tc_dirty' eq t s) hm hw hl
  refine ⟨⟨hrtf hP.now, (Coarsen.df_leaf hm).trans hP.df, ?_, hmem, hP.perm, hP.done, ?_, hP.low, ?_, ?_, hP.big⟩,
    g30, hkeep, fun h => ?_, fun h => ?_⟩
  · show 0 < L ∧ (g' 22).toNat < 2 ^ 32 ∧ (g' 22).toNat ≤ L - 1
    rw [hkeep 22 (by simp)]; exact hP.lim
  · show AncOk UsizeAt 8 Le m0 (g' 23) pre (p :: ys)
    rw [hkeep 23 (by simp)]; exact hP.anc
  · rw [hkeep 20 (by simp)]; exact hP.v
  · rw [hkeep 21 (by simp)]; exact hP.n
  · obtain ⟨u36, u34⟩ := h36' h
    have g34 : g' 34 = g' 20 + BitVec.ofNat 64 8 := by
      show (sv _ 34).eval E0 = _
      rw [u34, hkeep 20 (by simp)]; exact hT.base
    show (sv _ 36).eval E0 = _
    rw [u36, env' _ (by decide), leftA, add64, ev_add, ev_idx8 (E := { E0 with vars := g' }) (a := .var 30) g30]
    show g' 34 + _ = _
    rw [g34, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    ring
  · show (sv _ 40).eval E0 = _
    rw [h40' h, env' _ (by decide), cntA, add64, ev_add, ev_idx8 (E := { E0 with vars := g' }) (a := .var 30) g30]
    rfl

end

end

end ProverAsm.Bus.X64.Sort.QsU
