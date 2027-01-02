module

public import ProverAsm.Contract.Bus.TableInputs
public import ProverAsm.Bus.X64.Sret.Cut
public import ProverAsm.Bus.X64.Sret.Prod
public import ProverAsm.Bus.X64.TableInputs.Scaled.Cuts
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Bus.X64.LayoutTables.Kit
import ProverAsm.Bus.X64.LayoutTables.Heap

/-!
# `BusForm::scaled`: memory and the cuts' facts

`ctx_of`: the contract's entry state is `Sret.Ctx`. The bytes of the form, of its two buffers, of `w` and of the table
are read-only (`rd_form`, `rd_w`, `rd_cs`, `rd_ps`, `rd_tab`). The facts of the cuts: the coefficients' buffer done
(`V1`), the products' (`V2`), the first `i` elements in a loop (`L1`, `L2`).
`regs_flat` and `regs_loop`: the cuts' regions.
-/

namespace ProverAsm.Bus.X64.TableInputs.Scaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Field.Lanes
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.TableInputs ProverAsm.Bus.X64.Sret
open ProverAsm.Model.Bus.Balance (BusForm)
open ProverAsm.Bus.X64.LayoutTables (esBytes_length)

set_option Elab.async false

@[expose] public section

/-- The read-only regions of the call. -/
def ros [Kraken.Labels] (m : MachineData) (cp pp : BitVec 64) (f : BusForm) : List Blk :=
  scaledReads m cp pp f ++ Statement.tableRegions scaledTables

/-- The table's address. -/
abbrev tabA [Kraken.Labels] : BitVec 64 := addrOf ".LCPI334_0"

/-- The scaled coefficients. -/
abbrev csOf (f : BusForm) (w : E) : List E := (scaledForm f w).coeffs.toList

/-- The scaled products. -/
abbrev psOf (f : BusForm) (w : E) : List (Nat × Nat × E) := (scaledForm f w).prods

/-- An allocated address: not null, 8-aligned. -/
def Good (p : BitVec 64) : Prop := p ≠ 0 ∧ p.toNat % 8 = 0

section
variable (f : BusForm) (w : E) (cp pp : BitVec 64)

/-- The coefficients' block. -/
def bl1 (g : Nat → BitVec 64) : List Blk := bufBlock (g 25) (24 * f.coeffs.size)

/-- Both blocks. -/
def bl2 (g : Nat → BitVec 64) : List Blk := bufBlock (g 26) (40 * f.prods.length) ++ bl1 f g

/-- After `malloc(24 n)`. -/
def P1 [Host] (g : Nat → BitVec 64) (_ : DataMem) : Prop :=
  g 20 = BitVec.ofNat 64 f.coeffs.size ∧ g 21 = cp ∧ 0 < f.coeffs.size ∧ (g 25 = 0 → Host.refuses) ∧ (g 25 ≠ 0 → (g 25).toNat % 8 = 0)

/-- **In the first loop**, coefficient `i` next. -/
def L1 (i : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  g 20 = BitVec.ofNat 64 f.coeffs.size ∧ g 21 = cp ∧ Good (g 25) ∧ WL w g ∧ i < f.coeffs.size ∧
    g 27 = BitVec.ofNat 64 (16 + 24 * i) ∧ (g 28).toNat = f.coeffs.size - i ∧ g 40 = cp + BitVec.ofNat 64 (24 * i) ∧
    g 41 = g 25 + BitVec.ofNat 64 (24 * i) ∧ EsAt d (g 25) ((csOf f w).take i)

/-- At the first loop's head. -/
def PH1 (g : Nat → BitVec 64) (d : DataMem) : Prop := ∃ i, L1 f w cp i g d

/-- Before its reduction. -/
def PQ1 (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  ∃ i, ∃ h : i < f.coeffs.size, L1 f w cp i g d ∧ Red (f.coeffs[i] * w) g

/-- **The coefficients' buffer is done.** -/
def V1 (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  g 20 = BitVec.ofNat 64 f.coeffs.size ∧ Good (g 25) ∧ EsAt d (g 25) (csOf f w)

/-- The coefficients done, `k` products to do. -/
def PK (z : Bool) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  V1 f w g d ∧ g 22 = BitVec.ofNat 64 f.prods.length ∧ (f.prods.length = 0 ↔ z = true)

/-- After `malloc(40 k)`. -/
def P2 [Host] (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  V1 f w g d ∧ g 22 = BitVec.ofNat 64 f.prods.length ∧ g 23 = pp ∧ 0 < f.prods.length ∧
    (g 26 = 0 → Host.refuses) ∧ (g 26 ≠ 0 → (g 26).toNat % 8 = 0)

/-- **In the second loop**, product `i` next. -/
def L2 (i : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  V1 f w g d ∧ g 22 = BitVec.ofNat 64 f.prods.length ∧ g 23 = pp ∧ Good (g 26) ∧ WL w g ∧ i < f.prods.length ∧
    g 27 = BitVec.ofNat 64 (32 + 40 * i) ∧ (g 28).toNat = f.prods.length - i ∧ g 40 = pp + BitVec.ofNat 64 (40 * i) ∧
    g 41 = g 26 + BitVec.ofNat 64 (40 * i) ∧ ProdsAt d (g 26) ((psOf f w).take i)

/-- At the second loop's head. -/
def PH2 (g : Nat → BitVec 64) (d : DataMem) : Prop := ∃ i, L2 f w pp i g d

/-- Before its reduction: the columns in the ghosts 50 and 51. -/
def PQ2 (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  ∃ i, ∃ h : i < f.prods.length, L2 f w pp i g d ∧ (g 50).toNat = f.prods[i].1 ∧ (g 51).toNat = f.prods[i].2.1 ∧
    Red (f.prods[i].2.2 * w) g

/-- **Both buffers are done.** -/
def V2 (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  V1 f w g d ∧ g 22 = BitVec.ofNat 64 f.prods.length ∧ Good (g 26) ∧ ProdsAt d (g 26) (psOf f w) ∧ (f.prods.length = 0 → g 26 = 8#64)

/-- Before the constant's product. -/
def PF (g : Nat → BitVec 64) (d : DataMem) : Prop := V2 f w g d ∧ WL w g

/-- Before the constant's reduction. -/
def PR (g : Nat → BitVec 64) (d : DataMem) : Prop := V2 f w g d ∧ Red (f.constant * w) g

end

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 σ : RtState} {f : BusForm} {w : E} {cp pp : BitVec 64}
  {m0 d : MachineData} {bl : List Blk} {B : Cut2} {g : Nat → BitVec 64}

omit [Host] in
theorem csOf_length : (csOf f w).length = f.coeffs.size := by simp [scaledForm]

omit [Host] in
theorem psOf_length : (psOf f w).length = f.prods.length := List.length_map _

omit [Host] in
theorem mapped_of_bytes {d : DataMem} {a : BitVec 64} {bs : List UInt8} {n : Nat} (h : BytesAt d a bs)
    (hn : bs.length = n) : Mapped d a n := fun i hi ↦ by rw [h i (by omega)]; rfl

omit [Host] in
theorem mapped_usize {d : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a n) : Mapped d a 8 :=
  mapped_of_bytes h.2 (by simp [LeanVM.Protocol.KeccakHash.wordBytes])

omit [Host] in
/-- A mapped range from its parts. -/
theorem mapped_append {d : DataMem} {a : BitVec 64} {n o : Nat} (h : Mapped d a o)
    (h' : Mapped d (a + BitVec.ofNat 64 o) n) : Mapped d a (o + n) := fun i hi ↦ by
  by_cases h1 : i < o
  · exact h i h1
  · have := h' (i - o) (by omega)
    rwa [add_ofNat, show o + (i - o) = i by omega] at this

omit [Host] in
/-- RSP at the calls: the frame has a multiple of 16 bytes. -/
theorem base_align (h : StackOk m0 S) (hS : fsz ≤ S) (ha : (rspOf m0).toNat % 16 = 8) : (base fsz m0).toNat % 16 = 8 :=
    by
  have h1 := h.1
  have h2 : fsz % 16 = 0 := by decide
  unfold base
  rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega)]
  omega

omit [Host] in
/-- The blocks of a buffer. -/
theorem mem_bufBlock {p : BitVec 64} {n : Nat} {r : Blk} : r ∈ bufBlock p n ↔ n ≠ 0 ∧ r = (p, n) := by
  unfold bufBlock
  split <;> simp_all

/-- **The entry's state.** -/
theorem ctx_of (hS : fsz ≤ S) (h : ScaledPre rt S σ0 f w cp pp m0) : Ctx rt S fsz 72 σ0 (ros m0 cp pp f) m0 := by
  obtain ⟨hrt, hdf, hmap, ⟨⟨⟨c1, a0, a8, a16, -⟩, hcs⟩, ⟨⟨c2, b0, b8, b16, -⟩, hps⟩, hc⟩, hw, ht, -, hro⟩ := h
  refine ⟨hrt, hdf.df, base_align hrt.1 hS hdf.align, hS, by decide, hmap, hro, fun r hr ↦ ?_⟩
  simp only [ros, scaledReads, Statement.tableRegions, scaledTables, List.map_cons, List.map_nil, List.cons_append,
    List.append_assoc, List.mem_cons, List.mem_append, mem_bufBlock, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩ | rfl
  · have e1 := mapped_append (mapped_usize a0) (mapped_usize a8)
    have e2 := mapped_append e1 (mapped_usize a16)
    have e3 := mapped_append e2 (mapped_usize b0)
    have e4 := mapped_append e3 (n := 8) (by have := mapped_usize b8; rwa [off, off, add_ofNat] at this)
    have e5 := mapped_append e4 (n := 8) (by have := mapped_usize b16; rwa [off, off, add_ofNat] at this)
    exact mapped_append e5 (mapped_of_bytes hc (LayoutTables.E_toBytes_length _))
  · exact LayoutTables.esAt_mapped hw
  · exact mapped_of_bytes hcs.2 (by rw [esBytes_length, Array.length_toList])
  · intro i hi
    simp only at hi ⊢
    obtain ⟨h1, h2, h3⟩ := hps.2 (i / 40) (by omega)
    have e2 := mapped_append (mapped_usize h1) (n := 8) (by have := mapped_usize h2; rwa [off, add_ofNat])
    have e3 := mapped_append e2 (n := 24) (by
      have := mapped_of_bytes h3 (LayoutTables.E_toBytes_length _); rwa [off, add_ofNat])
    have := e3 (i % 40) (by omega)
    rwa [off, add_ofNat, Nat.div_add_mod] at this
  · exact (ht (".LCPI334_0", reduceNibbles) (by simp [scaledTables])).2.1

/-! ## The bytes that nobody writes -/

section
variable (C : Ctx rt S fsz 72 σ0 (ros m0 cp pp f) m0)
include C

theorem rd_form {i : Nat} (hi : i < 72) : Rd S 72 σ0 m0 (reg m0 .rsi + BitVec.ofNat 64 i) :=
  C.rd (r := (reg m0 .rsi, 72)) (by simp [ros, scaledReads]) (inRange_base hi)

theorem rd_w {i : Nat} (hi : i < 24) : Rd S 72 σ0 m0 (reg m0 .rdx + BitVec.ofNat 64 i) :=
  C.rd (r := (reg m0 .rdx, 24)) (by simp [ros, scaledReads]) (inRange_base hi)

theorem rd_cs {i : Nat} (hi : i < 24 * f.coeffs.size) : Rd S 72 σ0 m0 (cp + BitVec.ofNat 64 i) :=
  C.rd (r := (cp, 24 * f.coeffs.size)) (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_append_left _ (mem_bufBlock.mpr ⟨by omega, rfl⟩))))) (inRange_base hi)

theorem rd_ps {i : Nat} (hi : i < 40 * f.prods.length) : Rd S 72 σ0 m0 (pp + BitVec.ofNat 64 i) :=
  C.rd (r := (pp, 40 * f.prods.length)) (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_append_right _ (mem_bufBlock.mpr ⟨by omega, rfl⟩))))) (inRange_base hi)

omit C in
theorem mem_tab : (tabA, 16) ∈ ros m0 cp pp f := by
  refine List.mem_append_right _ ?_
  simp [Statement.tableRegions, scaledTables, reduceNibbles, addrOf]

theorem rd_tab {i : Nat} (hi : i < 16) : Rd S 72 σ0 m0 (tabA + BitVec.ofNat 64 i) :=
  C.rd (r := (tabA, 16)) (mem_tab) (inRange_base hi)

/-! ## The cuts' regions -/

/-- The bases of the fixed regions. -/
structure Bases (g : Nat → BitVec 64) : Prop where
  g4 : g 4 = reg m0 .rsi
  g3 : g 3 = reg m0 .rdx
  g18 : g 18 = gotAddr "malloc"
  g19 : g 19 = tabA

omit C [Host] in
theorem got_mem : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]

/-- One of the regions 2 to 5: read-only bytes. -/
theorem ro_region (hb : Bases (m0 := m0) g) {r : Nat} {b : BitVec 64} {n : Nat} (h2 : 2 ≤ r) (h6 : r < 6)
    (h : (rs0.map fun q ↦ (g q.1, q.2))[r]? = some (b, n)) :
    0 < n ∧ NoWrap b n ∧ ∀ i < n, Rd S 72 σ0 m0 (b + BitVec.ofNat 64 i) := by
  obtain ⟨g4, g3, g18, g19⟩ := hb
  match r, h2, h6 with
  | 2, _, _ =>
    simp only [rs0, List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq, g4] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by decide, C.nw (r := (reg m0 .rsi, 72)) (by simp [ros, scaledReads]), fun i hi ↦ rd_form C hi⟩
  | 3, _, _ =>
    simp only [rs0, List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq, g3] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by decide, C.nw (r := (reg m0 .rdx, 24)) (by simp [ros, scaledReads]), fun i hi ↦ rd_w C hi⟩
  | 4, _, _ =>
    simp only [rs0, List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq, g18] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by decide, (C.rd_got got_mem).1, (C.rd_got got_mem).2⟩
  | 5, _, _ =>
    simp only [rs0, List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq, g19] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by decide, C.nw (mem_tab), fun i hi ↦ rd_tab C hi⟩

/-- The regions of a cut with no block open. -/
theorem regs_flat (hb : Bases (m0 := m0) g) (h1 : B.rs = rs0) (h2 : B.ro = [2, 3, 4, 5]) (h3 : B.born = []) :
    RegsOk S 72 σ0 m0 B g bl := by
  intro r hr b n h
  have hr6 : r < 6 := by have := regions_lt h; rw [h1] at this; exact this
  rw [Cut.regions, h1] at h
  obtain ⟨p1, p2, p3⟩ := ro_region C hb hr hr6 h
  refine ⟨p1, p2, .inl ⟨?_, by rw [h3]; exact List.not_mem_nil, p3⟩⟩
  rw [h2]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- The regions of a loop's cut: the element read, the window written. -/
theorem regs_loop {rd : Nat} (hb : Bases (m0 := m0) g) (h1 : B.rs = rs0 ++ [(40, rd), (41, rd)])
    (h2 : B.ro = [2, 3, 4, 5, 6]) (h3 : B.born = [7]) (h0 : 0 < rd) (hw : NoWrap (g 40) rd ∧ NoWrap (g 41) rd)
    (hr : ∀ i < rd, Rd S 72 σ0 m0 (g 40 + BitVec.ofNat 64 i))
    (hs : ∀ i < rd, InRegions bl (g 41 + BitVec.ofNat 64 i)) : RegsOk S 72 σ0 m0 B g bl := by
  intro r hr2 b n h
  have hr8 : r < 8 := by have := regions_lt h; rw [h1] at this; exact this
  rw [Cut.regions, h1, List.map_append] at h
  rw [h2, h3]
  by_cases h6 : r < 6
  · rw [List.getElem?_append_left (by simpa [rs0] using h6)] at h
    obtain ⟨p1, p2, p3⟩ := ro_region C hb hr2 h6 h
    refine ⟨p1, p2, .inl ⟨?_, ?_, p3⟩⟩ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] <;> omega
  · rw [List.getElem?_append_right (by simp [rs0]; omega)] at h
    obtain rfl | rfl : r = 6 ∨ r = 7 := by omega
    · simp only [rs0, List.length_map, List.length_cons, List.length_nil, List.map_cons, Nat.reduceAdd, Nat.reduceSub,
        List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨h0, hw.1, .inl ⟨by simp, by simp, hr⟩⟩
    · simp only [rs0, List.length_map, List.length_cons, List.length_nil, List.map_cons, Nat.reduceAdd, Nat.reduceSub,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨h0, hw.2, .inr ⟨by simp, hs⟩⟩

end

omit [Host] in
/-- The table's alignment. -/
theorem tab_bound [Host] {env : Env} (hb : env.base 5 = tabA) (hal : tabA.toNat % 16 = 0) :
    ∀ q ∈ [alignFact 5 16], (q.1.eval env).toNat < q.2 := by
  intro q hq
  rw [List.mem_singleton] at hq
  subst hq
  simp only [alignFact, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [hb, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_and,
    show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

end

end ProverAsm.Bus.X64.TableInputs.Scaled
