module

public import ProverAsm.Verifier.X64.WeightsOf.Contract
public import ProverAsm.Verifier.X64.WeightsOf.Walk
public import ProverAsm.Bus.X64.Sret.Cut
public import ProverAsm.Bus.X64.Sret.Bufs
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Bus.X64.Sret.Prod
import ProverAsm.Bus.X64.LayoutTables.Kit
import ProverAsm.Bus.X64.LayoutTables.Heap
import ProverAsm.Bus.X64.TableInputs.Scaled.Facts
import ProverAsm.Bus.X64.TableInputs.Scaled.Load
import ProverX64V3Clmul.Hints.Words

/-!
# `verifier::keccak::weights_of`: memory and the cuts' facts

`ctx_of`: the contract's entry state is `Sret.Ctx`; `inp_of`: what the steps read of it. `tgt_of`: the regions, aliases and bounds of a cut. `word_load`, `win_load`: what the walks load of a scalar and of a
window. The facts of the cuts: `PZ` (the zeros), `PO` (before the scalar `w`), `PW` (before its window `i`), `PB` (before the bit `z`).
-/

namespace ProverAsm.Verifier.X64.WeightsOf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Protocol.Verifier
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Bus.X64.Sret
open ProverAsm.Bus.X64
open ProverAsm.Bus.X64.LayoutTables (esBytes_length)
open ProverAsm.Bus.X64.TableInputs.Scaled (mapped_of_bytes)

set_option Elab.async false

@[expose] public section

/-- The read-only regions of the call. -/
def ros [Kraken.Labels] (T : BitVec 64) (N : Nat) (words : List E) (m : MachineData) : List Blk :=
  (reg m .rdx, 24 * words.length) :: (T, 72 * N) :: Statement.tableRegions weightsTables

/-- The buffer's block. -/
def blk (len : Nat) (g : Nat → BitVec 64) : List Blk := [(g 29, 24 * len)]

/-- **The inputs at the entry.** -/
structure Inp [Kraken.Labels] (T : BitVec 64) (f : Label) (wins : Nat → List Window) (N : Nat) (words : List E) (len : Nat) (m : MachineData) : Prop where
  fn : reg m .rsi = addrOf f
  ptr : EsAt m.dmem (reg m .rdx) words
  count : reg m .rcx = BitVec.ofNat 64 words.length ∧ 0 < words.length ∧ words.length ≤ N
  length : reg m .r8 = BitVec.ofNat 64 len ∧ len % 8 = 0 ∧ 16 ≤ len ∧ len < 2 ^ 32
  table : WindowTableAt m.dmem T wins N ∧ Mapped m.dmem T (72 * N)
  fit : WindowsFit wins words.length len
  tables : ∀ t ∈ weightsTables, BytesAt m.dmem (addrOf t.1) t.2
  aligned : ∀ t ∈ weightsAligned, (addrOf t.1).toNat % t.2 = 0

/-- The address of the label of the region `2 + j`. -/
def labA [Kraken.Labels] (j : Nat) : BitVec 64 := (Kraken.Labels.label! (((labs[j]?).map (·.1)).getD "")).toBitVec

/-- The bases of the label regions. -/
def Bases [Kraken.Labels] (g : Nat → BitVec 64) : Prop := ∀ j < 11, g (18 + j) = labA j

/-! ## The facts -/

section
variable (wins : Nat → List Window) (words : List E) (len : Nat) (T wp : BitVec 64)

/-- A good buffer with the scalars `a`. -/
def Arr (a : Array E) (g : Nat → BitVec 64) (d : DataMem) : Prop := g 29 ≠ 0 ∧ (g 29).toNat % 8 = 0 ∧ EsAt d (g 29) a.toList

/-- After `malloc`. -/
def PM [Host] (g : Nat → BitVec 64) (_ : DataMem) : Prop := (g 29 = 0 → Host.refuses) ∧ (g 29 ≠ 0 → (g 29).toNat % 8 = 0)

/-- The first `i` zeros. -/
def PZ (i : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop := Arr (Array.replicate i 0) g d ∧ g 41 = off (g 29) (24 * i)

/-- Eight more at a time. -/
def PZ8 (i : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  PZ i g d ∧ i % 8 = 0 ∧ i + 16 ≤ len ∧ g 31 = 7 ∧ g 32 = BitVec.ofNat 64 (len - 8 - i)

/-- One more at a time. -/
def PZ1 (k : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  PZ (len - 8 + k) g d ∧ k < 7 ∧ g 31 = BitVec.ofNat 64 (24 * k) ∧ g 33 = off (g 29) (24 * (len - 8)) ∧ g 32 = 168

/-- The word `w`: its number, its address, the end. -/
def Cm (w : Nat) (g : Nat → BitVec 64) : Prop :=
  w < words.length ∧ g 35 = BitVec.ofNat 64 w ∧ g 40 = off wp (24 * w) ∧ g 36 = off wp (24 * words.length)

/-- Before the word `w`. -/
def PO (w : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop := Cm words wp w g ∧ Arr (accW wins words len w) g d

/-- After it. -/
def PN (w : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop := Cm words wp w g ∧ Arr (accW wins words len (w + 1)) g d

/-- A limb of the word `w`. -/
def lw (w : Nat) (j : Fin 3) : BitVec 64 := ((words.getD w 0).limb j).lane.toBitVec

/-- The word's limbs. -/
def Lw (w : Nat) (g : Nat → BitVec 64) : Prop := g 30 = lw words w 0 ∧ g 31 = lw words w 1 ∧ g 34 = lw words w 2

/-- After the window function. -/
def PA (w : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  PO wins words len wp w g d ∧ Lw words w g ∧ g 43 = off T (64 * w) ∧ g 44 = BitVec.ofNat 64 (wins w).length

/-- The reversals of the first two limbs made. -/
def PR (w : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  PA wins words len T wp w g d ∧ 0 < (wins w).length ∧ g 45 = off T (64 * w + 32 * (wins w).length) ∧ g 50 = (lw words w 0).reverse ∧ g 51 = (lw words w 1).reverse

/-- The ghosts that the windows of a word use. -/
def Mw (w : Nat) (g : Nat → BitVec 64) : Prop :=
  Cm words wp w g ∧ Lw words w g ∧ g 45 = off T (64 * w + 32 * (wins w).length) ∧ g 50 = (lw words w 0).reverse ∧ g 51 = (lw words w 1).reverse ∧
    g 52 = (lw words w 2).reverse ∧ g 55 = lw words w 1

/-- Before the window `i`. -/
def PW (w i : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  Mw wins words T wp w g ∧ i < (wins w).length ∧ g 42 = off T (64 * w + 32 * i) ∧ Arr (accN wins words len w i) g d

/-- The window `i`. -/
def wn (w i : Nat) : Window := (wins w).getD i default

/-- In the window `i`, before its bit `z`. -/
def PB (w i z : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  Mw wins words T wp w g ∧ i < (wins w).length ∧ g 42 = off T (64 * w + 32 * i) ∧ z < (wn wins w i).len ∧ g 46 = BitVec.ofNat 64 z ∧ g 47 = BitVec.ofNat 64 (wn wins w i).len ∧
    Arr (accB wins words len w i z) g d

/-- The bit's power of `x`. -/
def pw (w i z : Nat) : BitVec 64 := ((1 : UInt64) <<< ((wn wins w i).toBit + z).toUInt64).toBitVec

/-- The bit's index. -/
def ix (w i z : Nat) : Nat := 64 * (wn wins w i).slot + (wn wins w i).fromBit + z

/-- The bit's ghosts. -/
def Gb (w i z : Nat) (g : Nat → BitVec 64) : Prop := g 48 = pw wins w i z ∧ g 49 = BitVec.ofNat 64 (ix wins w i z) ∧ g 54 = BitVec.ofNat 64 (z + 1)

/-- With the bit's ghosts. -/
def PT (w i z : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop := PB wins words len T wp w i z g d ∧ Gb wins w i z g

/-- And its power reversed. -/
def PV (w i z : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop := PT wins words len T wp w i z g d ∧ g 53 = (pw wins w i z).reverse

end

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 σ : RtState} {T : BitVec 64} {f : Label} {wins : Nat → List Window} {N : Nat} {words : List E} {len : Nat}
  {m0 d : MachineData} {bl : List Blk} {A B : Cut2} {g : Nat → BitVec 64} {st st' : MachineState} {blf : (Nat → BitVec 64) → List Blk}
  {P : (Nat → BitVec 64) → DataMem → Prop} {env : Env} {Sy : SState} {lim : List (Nat × Nat × Nat)}

omit [Host] in
/-- RSP at the calls: the frame has a multiple of 16 bytes. -/
theorem base_align (h : StackOk m0 S) (hS : fsz ≤ S) (ha : (rspOf m0).toNat % 16 = 8) : (base fsz m0).toNat % 16 = 8 := by
  have h1 := h.1
  have h2 : fsz % 16 = 0 := by decide
  unfold base
  rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega)]
  omega

/-- **The entry's state.** -/
theorem ctx_of (hS : fsz ≤ S) (h : WeightsPre rt S σ0 T f wins N words len m0) : Ctx rt S fsz 24 σ0 (ros T N words m0) m0 := by
  refine ⟨h.rt, h.rule.df, base_align h.rt.1 hS h.rule.align, hS, by decide, h.out, h.apart, fun r hr ↦ ?_⟩
  simp only [ros, List.mem_cons] at hr
  rcases hr with rfl | rfl | hr
  · exact mapped_of_bytes h.ptr.2 (esBytes_length _)
  · exact h.table.2
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact (h.tables t ht).2.1

theorem inp_of (h : WeightsPre rt S σ0 T f wins N words len m0) : Inp T f wins N words len m0 :=
  ⟨h.fn, h.ptr, h.count, h.length, h.table, h.fit, fun t ht ↦ (h.tables t ht).1.1, h.aligned⟩

/-! ## The regions -/

section
variable (C : Ctx rt S fsz 24 σ0 (ros T N words m0) m0)
include C

theorem rd_word {i : Nat} (hi : i < 24 * words.length) : Rd S 24 σ0 m0 (reg m0 .rdx + BitVec.ofNat 64 i) :=
  C.rd (r := (reg m0 .rdx, 24 * words.length)) (by simp [ros]) (inRange_base hi)

theorem rd_win {i : Nat} (hi : i < 72 * N) : Rd S 24 σ0 m0 (T + BitVec.ofNat 64 i) :=
  C.rd (r := (T, 72 * N)) (by simp [ros]) (inRange_base hi)

omit C [Host] in
theorem labs_tables : ∀ j < 10, ∃ t ∈ weightsTables, (labs[j + 1]?) = some (t.1, t.2.length) := by decide +kernel

/-- **A label region**: read-only bytes. -/
theorem lab_region (hb : Bases g) {j : Nat} (hj : j < 11) {b : BitVec 64} {n : Nat} (h : (rs0.map fun q ↦ (g q.1, q.2))[2 + j]? = some (b, n)) :
    0 < n ∧ NoWrap b n ∧ ∀ i < n, Rd S 24 σ0 m0 (b + BitVec.ofNat 64 i) := by
  have e : (rs0.map fun q ↦ (g q.1, q.2))[2 + j]? = some (g (18 + j), ((labs[j]?).map (·.2)).getD 0) := by
    rw [rs0, List.getElem?_map, List.getElem?_append_right (by simp), List.getElem?_map, show 2 + j - [(17, 632), (5, 24)].length = j by simp, List.getElem?_range hj]
    rfl
  rw [e, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rw [hb j hj]
  match j, hj with
  | 0, _ =>
    have := C.rd_got (l := "malloc") (by simp [runtimeSyms])
    exact ⟨by decide, this.1, this.2⟩
  | j + 1, hj =>
    obtain ⟨t, ht, e⟩ := labs_tables j (by omega)
    have hm : (addrOf t.1, t.2.length) ∈ ros T N words m0 := by
      simp only [ros, List.mem_cons]
      exact .inr (.inr (List.mem_map_of_mem ht))
    have hpos : 0 < t.2.length := by
      have : ∀ t ∈ weightsTables, 0 < t.2.length := by decide +kernel
      exact this t ht
    simp only [labA, e, Option.map_some, Option.getD_some]
    exact ⟨hpos, C.nw hm, fun i hi ↦ C.rd hm (inRange_base hi)⟩

/-- **What a rule asks at a cut**: its own regions `rs` are checked one by one. -/
theorem tgt_of {rs : List (Nat × Nat)} {ro born : List Nat} (h1 : B.rs = rs0 ++ rs) (h2 : B.ro = roL ++ ro) (h3 : B.born = born) (h4 : B.bounds = alignW) (hb : Bases g)
    (h17 : g 17 = base fsz m0) (hal : ∀ t ∈ weightsAligned, (addrOf t.1).toNat % t.2 = 0) (hbo : ∀ r ∈ born, 13 ≤ r)
    (hx : ∀ j q, rs[j]? = some q → 0 < q.2 ∧ NoWrap (g q.1) q.2 ∧ ((13 + j ∈ ro ∧ 13 + j ∉ born ∧ ∀ i < q.2, Rd S 24 σ0 m0 (g q.1 + BitVec.ofNat 64 i)) ∨
      (13 + j ∈ born ∧ ∀ i < q.2, InRegions bl (g q.1 + BitVec.ofNat 64 i))))
    (ha : ∀ q ∈ B.aliases, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2) (hP : P g d.dmem) : Tgt k S 24 σ0 m0 B g bl P d := by
  have hl0 : rs0.length = 13 := by decide
  refine ⟨fun r hr b n h ↦ ?_, ha, fun q hq ↦ ?_, hP⟩
  · rw [Cut.regions, h1, List.map_append] at h
    rw [h2, h3]
    by_cases h13 : r < 13
    · rw [List.getElem?_append_left (by simpa [hl0] using h13)] at h
      obtain ⟨p1, p2, p3⟩ := lab_region C hb (j := r - 2) (by omega) (by rwa [show 2 + (r - 2) = r by omega])
      refine ⟨p1, p2, .inl ⟨List.mem_append_left _ ?_, fun h ↦ by have := hbo r h; omega, p3⟩⟩
      exact List.mem_map.mpr ⟨r - 2, List.mem_range.mpr (by omega), by omega⟩
    · rw [List.getElem?_append_right (by simp [hl0]; omega), List.getElem?_map, List.length_map, hl0] at h
      obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      obtain ⟨p1, p2, p3⟩ := hx _ q hq
      rw [show 13 + (r - 13) = r by omega] at p3
      exact ⟨p1, p2, p3.imp (fun h ↦ ⟨List.mem_append_right _ h.1, h.2⟩) id⟩
  · have hbase : ∀ {r j s : Nat}, r < 13 → rs0[r]? = some (j, s) → (B.envAt k g d).base r = g j := fun {r j s} hr h ↦ Env.base_eq (n := s) (by
      show (B.regions g)[r]? = _
      rw [Cut.regions_get, h1, List.getElem?_append_left (by rw [hl0]; exact hr), h]
      rfl)
    have key : ∀ {r o n e : Nat} {a : BitVec 64}, (B.envAt k g d).base r = a → n = 2 ^ e → e ≤ 32 → (a.toNat + o) % n = 0 →
        ((alignFactAt r o n).1.eval (B.envAt k g d)).toNat < (alignFactAt r o n).2 := fun {r o n e a} h hn he hm ↦ by
      subst hn
      have hdvd : 2 ^ e ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
      have hlt : 2 ^ e ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) he
      have hpos : 0 < 2 ^ e := Nat.two_pow_pos e
      simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [h, BitVec.ofInt_natCast, BitVec.toNat_and, show (BitVec.ofNat 64 (2 ^ e - 1)).toNat = 2 ^ e - 1 by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ hdvd,
        Nat.add_mod, Nat.mod_mod_of_dvd _ hdvd, ← Nat.add_mod, hm]
      decide
    have hlab : ∀ {r n : Nat} {l : Label}, 3 ≤ r → r < 13 → ((labs[r - 2]?).map (·.1)).getD "" = l → (l, n) ∈ weightsAligned → ((B.envAt k g d).base r).toNat % n = 0 :=
      fun {r n l} h3 h13 hl hm ↦ by
      have e : rs0[r]? = some (18 + (r - 2), ((labs[r - 2]?).map (·.2)).getD 0) := by
        rw [rs0, List.getElem?_append_right (by simp; omega), List.getElem?_map, show r - [(17, 632), (5, 24)].length = r - 2 by simp, List.getElem?_range (by omega)]
        rfl
      rw [hbase h13 e, hb (r - 2) (by omega), labA, hl]
      exact hal (l, n) hm
    rw [h4] at hq
    simp only [alignW, List.mem_cons, List.not_mem_nil, or_false] at hq
    have hC := C.al
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine key (e := 4) (hbase (j := 17) (s := 632) (by decide) rfl) rfl (by decide) ?_
      rw [h17]
      omega
    · exact key (e := 4) rfl rfl (by decide) (hlab (l := ".LCPI1159_0") (by decide) (by decide) rfl (by simp [weightsAligned]))
    · exact key (e := 4) rfl rfl (by decide) (hlab (l := ".LCPI1159_1") (by decide) (by decide) rfl (by simp [weightsAligned]))
    · exact key (e := 4) rfl rfl (by decide) (hlab (l := ".LCPI1159_2") (by decide) (by decide) rfl (by simp [weightsAligned]))
    · exact key (e := 4) rfl rfl (by decide) (hlab (l := ".LCPI1159_3") (by decide) (by decide) rfl (by simp [weightsAligned]))
    · exact key (e := 4) rfl rfl (by decide) (hlab (l := ".LCPI1159_4") (by decide) (by decide) rfl (by simp [weightsAligned]))
    · exact key (e := 5) rfl rfl (by decide) (hlab (l := ".LCPI1159_8") (by decide) (by decide) rfl (by simp [weightsAligned]))

end

/-- **The label regions' bases at a cut.** -/
theorem bases (hA : AtS k rt S fsz 24 σ0 m0 A blf P g st) {rs : List (Nat × Nat)} (hr : A.rs = rs0 ++ rs) (hl : A.labels = labsAt) : Bases g := by
  intro j hj
  have hlook : ∀ j < 11, labsAt.lookup (((labs[j]?).map (·.1)).getD "") = some (2 + j) := by decide +kernel
  have h1 := hA.m.labels _ _ (hl ▸ hlook j hj)
  rw [labA, ← h1]
  refine (Env.base_eq (n := ((labs[j]?).map (·.2)).getD 0) ?_).symm
  show (A.regions g)[2 + j]? = _
  have e : rs0[2 + j]? = some (18 + j, ((labs[j]?).map (·.2)).getD 0) := by
    rw [rs0, List.getElem?_append_right (by simp), List.getElem?_map, show 2 + j - [(17, 632), (5, 24)].length = j by simp, List.getElem?_range hj]
    rfl
  rw [Cut.regions_get, hr, List.getElem?_append_left (by rw [show rs0.length = 13 by decide]; omega), e]
  rfl

/-- The ghosts below 30 across an edge. -/
theorem gOf_low {σs : List (Nat × Sym)} (h : sameLow σs) {j : Nat} (hj : j < 30) : gOf σs env j = env.vars j := by
  simp [gOf, sv, Option.isNone_iff_eq_none.mp (h j hj), Sym.eval]

theorem Bases.edge (hb : Bases g) {σs : List (Nat × Sym)} (h : sameLow σs) (hv : env.vars = g) : Bases (gOf σs env) := fun j hj ↦ by
  by_cases h' : 18 + j < 30
  · rw [gOf_low h h', hv, hb j hj]
  · omega

/-- **The ghosts at the entry.** -/
theorem bases_entry : Bases (entryG m0 fsz labs) := fun j hj ↦ by
  unfold entryG
  have hl : labs.length = 11 := by decide
  rw [dite_eq_left ⟨by omega, by omega⟩, labA]
  have : labs[j]? = some labs[j] := List.getElem?_eq_getElem (by omega)
  simp only [this, Option.map_some, Option.getD_some, Nat.add_sub_cancel_left]
  rfl

/-! ## The blocks -/

omit [Host] in
theorem in_blk {i : Nat} (hi : i < 24 * len) : InRegions (blk len g) (g 29 + BitVec.ofNat 64 i) := ⟨(g 29, 24 * len), List.mem_singleton_self _, inRange_base hi⟩

theorem blk_nw (H : Held rt S 24 σ0 m0 (blk len g) σ d) : NoWrap (g 29) (24 * len) := (H.block_map (b := (g 29, 24 * len)) (List.mem_singleton_self _)).2

omit [Host] in
theorem Arr.congr {a : Array E} {d d' : DataMem} (h : Arr a g d) (hs : ∀ i < 24 * a.size, d'.get? (g 29 + BitVec.ofNat 64 i) = d.get? (g 29 + BitVec.ofNat 64 i)) : Arr a g d' :=
  ⟨h.1, h.2.1, esAt_congr h.2.2 fun i hi ↦ hs i (by simpa using hi)⟩

omit [Host] in
theorem Arr.ghost {a : Array E} {d : DataMem} {g' : Nat → BitVec 64} (h : Arr a g d) (e : g' 29 = g 29) : Arr a g' d := by
  unfold Arr at h ⊢
  rwa [e]

/-- **The block across a leaf that writes the frame or the result only.** -/
theorem blk_same (C : Ctx rt S fsz 24 σ0 (ros T N words m0) m0) (hA : AtS k rt S fsz 24 σ0 m0 A (blk len) P g st) (hl : limsOk fsz 24 A lim = true) (hbo : A.born = [] ∨ lim = [])
    (hw : writesWithin Sy lim = true) (hm : Match (A.envAt k g st.data) Sy st'.data) {i : Nat} (hi : i < 24 * len) :
    st'.data.dmem.get? (g 29 + BitVec.ofNat 64 i) = st.data.dmem.get? (g 29 + BitVec.ofNat 64 i) := by
  obtain ⟨σ, H, -⟩ := id hA.p
  rcases hbo with h | rfl
  · exact hA.kept_blk C hl hw hm H (in_blk hi) fun r hr ↦ by rw [h] at hr; cases hr
  · exact hm.sameOutside_within hA.wf hw _ fun ⟨_, hq, _⟩ ↦ nomatch hq

/-! ## The loads -/

omit [Host] in
/-- A load of four bytes of a word below `2 ^ 32`. -/
theorem load4 [Kraken.Labels] {r o n : Nat} {a : BitVec 64} (hb : env.base r = a) (h : UsizeAt env.mem0 (a + BitVec.ofNat 64 o) n) (hn : n < 2 ^ 32) :
    env.load r o 4 = BitVec.ofNat 64 n := by
  unfold Env.load
  have hl : ((List.range 4).map fun i => (env.mem0.get? (env.base r + BitVec.ofNat 64 (o + i))).getD 0) = (List.range 4).map fun i ↦ Sym.byteOf (BitVec.ofNat 64 n) (0 + i) := by
    apply List.map_congr_left
    intro i hi
    have hi := List.mem_range.mp hi
    rw [hb, BitVec.ofNat_add, ← BitVec.add_assoc, LayoutTables.bytes_of_usizeAt h i (by omega), Nat.zero_add]
    rfl
  rw [hl, ofBytes_byteOf, BitVec.ofInt_natCast]
  congr 1
  simp only [BitVec.toNat_ofNat, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  omega

section
variable (C : Ctx rt S fsz 24 σ0 (ros T N words m0) m0) (I : Inp T f wins N words len m0) (H : Held rt S 24 σ0 m0 bl σ d) (he : env.mem0 = d.dmem)
include C I H he

/-- **The limbs of the word `w`**, from region 13. -/
theorem word_load {w : Nat} (hw : w < words.length) (hb : env.base 13 = off (reg m0 .rdx) (24 * w)) (j : Fin 3) : env.load 13 (8 * j.val) 8 = lw words w j := by
  have h := H.esAt I.ptr fun i hi ↦ rd_word C hi
  have := BalanceCallees.FoldHalves.esAt_get h hw
  rw [lw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw, Option.getD_some]
  refine LayoutTables.load_limb hb ?_ j
  rw [he]
  exact this

/-- **The window `i` of the word `w`**, from region 13. -/
theorem win_load {w i : Nat} (hw : w < words.length) (hi : i < (wins w).length) (hb : env.base 13 = off T (64 * w + 32 * i)) :
    env.load 13 0 8 = BitVec.ofNat 64 (wn wins w i).slot ∧ env.load 13 8 8 = BitVec.ofNat 64 (wn wins w i).fromBit ∧ env.load 13 16 8 = BitVec.ofNat 64 (wn wins w i).len ∧
      env.load 13 24 4 = BitVec.ofNat 64 (wn wins w i).toBit := by
  have hN := I.count.2.2
  obtain ⟨h2, -, hu⟩ := I.table.1.2 w (by omega)
  obtain ⟨u0, u1, u2, u3⟩ := hu i hi
  have hwn : wn wins w i = (wins w)[i] := by rw [wn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hfit := I.fit w hw (wins w)[i] (List.getElem_mem _)
  have hk : ∀ {o n : Nat}, o + 8 ≤ 32 → UsizeAt m0.dmem (off T (64 * w + 32 * i + o)) n → UsizeAt env.mem0 (off T (64 * w + 32 * i) + BitVec.ofNat 64 o) n := fun {o n} ho h ↦ by
    rw [he, show off T (64 * w + 32 * i) + BitVec.ofNat 64 o = off T (64 * w + 32 * i + o) from add_ofNat _ _ _]
    refine H.usize h fun t ht ↦ ?_
    rw [show off T (64 * w + 32 * i + o) + BitVec.ofNat 64 t = T + BitVec.ofNat 64 (64 * w + 32 * i + o + t) from add_ofNat _ _ _]
    exact rd_win C (by omega)
  rw [hwn]
  exact ⟨load_usize hb (hk (o := 0) (by decide) u0), load_usize hb (hk (by decide) u1), load_usize hb (hk (by decide) u2), load4 hb (hk (by decide) u3) (by omega)⟩

end

omit [Host] in
theorem words_nw {d : DataMem} {a : BitVec 64} (h : EsAt d a words) : NoWrap a (24 * words.length) := h.1

omit [Host] in
/-- Two offsets in a region. -/
theorem off_ne {a : BitVec 64} {i j n : Nat} (h : NoWrap a n) (hi : i < j) (hj : j < n ∨ j % 2 ^ 32 ≠ 0 ∧ j ≤ n) : off a i ≠ off a j := fun e ↦ by
  unfold NoWrap at h
  have := congrArg BitVec.toNat e
  simp only [off, BitVec.toNat_add, BitVec.toNat_ofNat] at this
  omega

end

end ProverAsm.Verifier.X64.WeightsOf
