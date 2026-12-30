module

public import ProverAsm.Commit.X64.RunLayers.Oct.Radix
public import ProverAsm.Commit.X64.RunLayers.Div
public import ProverAsm.Commit.X64.RunLayers.Loop
public meta import ProverAsm.Commit.X64.RunLayers.Oct.Cuts
public meta import ProverAsm.Commit.X64.RunLayers.Div
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: from `radix8`'s words to the loop

From `c98` the code reads `radix8`'s three words of the table (ghosts `50` to `52`), takes the
buffer and the source's block, then `chunks_exact_mut`'s divisions: `block_elems` by a slab's words
(`c135` or `c167`), a slab's by `num_ntts` (`c162` or `c181`), each a `div` (`cut_div`) and a walk
on (`c136`, `c168`, `c163`, `c182`). Every other leaf is a panic.

The setup's facts (`PS`): `P98`'s, the source's block or `0` in ghost `46`, `num_ntts`, `eighth`, the
buffer, `radix8`'s words (`WordG`), and `eighth · num_ntts` nonzero.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk w98 := run code jt cuts c98.i c98.S
sym_walk w136 := run code jt cuts c136.i c136.S
sym_walk w168 := run code jt cuts c168.i c168.S
sym_walk w163 := run code jt cuts c163.i c163.S
sym_walk w182 := run code jt cuts c182.i c182.S

/-! ## The edges -/

/-- The source's block as `c98`'s leaves compute it. -/
def srcS : Sym := .bin .add .W64 (.load 8 0 8) (.bin .mul .W64 (.var 43) (.lit 8))

/-- The edge from `c98`, the source's block `s`: the numbers the setup keeps. -/
def σ98s (s : Sym) : List (Nat × Sym) :=
  [(46, s), (47, .load 10 0 8), (48, .load 9 0 8), (49, .load 1 32 8), (50, .load 14 0 8),
    (51, .load 15 0 8), (52, .load 15 8 8)]

theorem e98_167n : edgeOkF 18 (σ98s (.lit 0)) c98 c167 14 w98.S1 [(4, 0, 1384)] = true := by
  heavy_decide
theorem e98_135n : edgeOkF 18 (σ98s (.lit 0)) c98 c135 14 w98.S2 [(4, 0, 1384)] = true := by
  heavy_decide
theorem e98_167s : edgeOkF 18 (σ98s srcS) c98 c167 14 w98.S5 [(4, 0, 1384)] = true := by
  heavy_decide
theorem e98_135s : edgeOkF 18 (σ98s srcS) c98 c135 14 w98.S6 [(4, 0, 1384)] = true := by
  heavy_decide
theorem c98_167n : (c98.dirty ++ [(4, 0, 1384)]).all (covered (σ98s (.lit 0)) [] c98 c167) = true := by
  decide
theorem c98_135n : (c98.dirty ++ [(4, 0, 1384)]).all (covered (σ98s (.lit 0)) [] c98 c135) = true := by
  decide
theorem c98_167s : (c98.dirty ++ [(4, 0, 1384)]).all (covered (σ98s srcS) [] c98 c167) = true := by
  decide
theorem c98_135s : (c98.dirty ++ [(4, 0, 1384)]).all (covered (σ98s srcS) [] c98 c135) = true := by
  decide

theorem e135 : edgeOkF 18 [] c135 c136 14 (divS c135 53 54) [] = true := by heavy_decide
theorem e167 : edgeOkF 18 [] c167 c168 14 (divS c167 53 54) [] = true := by heavy_decide
theorem e162 : edgeOkF 18 [] c162 c163 14 (divS c162 55 56) [] = true := by heavy_decide
theorem e181 : edgeOkF 18 [] c181 c182 14 (divS c181 55 56) [] = true := by heavy_decide

theorem e136_181 : edgeOkF 18 [] c136 c181 14 w136.S9 [] = true := by heavy_decide
theorem e136_162 : edgeOkF 18 [] c136 c162 14 w136.S10 [] = true := by heavy_decide
theorem e168_181 : edgeOkF 18 [] c168 c181 14 w168.S8 [] = true := by heavy_decide
theorem e168_162 : edgeOkF 18 [] c168 c162 14 w168.S9 [] = true := by heavy_decide
theorem e163_182 : edgeOkF 18 [] c163 c182 14 w163.S0 [] = true := by heavy_decide

/-- The edge into the loop's head: group `0`, its rows, the counters. -/
def σ302 : List (Nat × Sym) :=
  [(57, .lit 0), (58, cntS), (59, .var 46), (60, plusSlabs blkS 0), (61, plusSlabs blkS 1),
    (62, plusSlabs blkS 2), (63, plusSlabs blkS 3), (64, plusSlabs blkS 4), (65, plusSlabs blkS 5),
    (66, plusSlabs blkS 6), (67, plusSlabs blkS 7), (68, cntS), (69, cntS), (70, cntS), (71, cntS),
    (72, cntS), (73, cntS), (74, cntS), (75, cntS)]

theorem e182_2940n : edgeOkF 18 [] c182 c2940 14 w182.S0 [(4, 0, 1384)] = true := by heavy_decide
theorem e182_302n : edgeOkF 18 σ302 c182 c302 14 w182.S1 [(4, 0, 1384)] = true := by heavy_decide
theorem e182_302s : edgeOkF 18 σ302 c182 c302 14 w182.S2 [(4, 0, 1384)] = true := by heavy_decide
theorem e182_2940s : edgeOkF 18 [] c182 c2940 14 w182.S3 [(4, 0, 1384)] = true := by heavy_decide
theorem c182_302 : (c182.dirty ++ [(4, 0, 1384)]).all (covered σ302 [] c182 c302) = true := by decide
theorem c182_2940 : (c182.dirty ++ [(4, 0, 1384)]).all (covered [] [] c182 c2940) = true := by decide
/-- The source's rows the loop's head finds in the frame, written by `c182`'s leaf with a source. -/
theorem w182_src : ∀ s, 1 ≤ s → s < 8 → ∀ u < 8,
    findWrite 4 (832 + 8 * s + u) w182.S2.mem = some (plusSlabs (.var 46) s, u) := by decide

theorem dir135 : ProverX64V3Clmul.Ntt.RunLayersClosure2.code[135]? = some (divDir .W64 .rcx) := by decide
theorem dir167 : ProverX64V3Clmul.Ntt.RunLayersClosure2.code[167]? = some (divDir .W32 .rcx) := by decide
theorem dir162 : ProverX64V3Clmul.Ntt.RunLayersClosure2.code[162]? = some (divDir .W64 .r14) := by decide
theorem dir181 : ProverX64V3Clmul.Ntt.RunLayersClosure2.code[181]? = some (divDir .W32 .r14) := by decide

/-! ## The setup's facts -/

section
variable [Host] {k S : Nat} {a : OctArgs} {m0 : MachineData}
  {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}

/-- The source's block, or `0`. -/
def srcB (a : OctArgs) : BitVec 64 := (a.src.map fun s ↦ s.1 + BitVec.ofNat 64 (8 * a.start)).getD 0

/-- The word of the table's evaluations `o` words in, at the entry. -/
def evW (a : OctArgs) (m0 : MachineData) (o : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (wordOf m0.dmem (evP a m0 + BitVec.ofNat 64 (8 * o)) 8)

/-- `radix8`'s words of the table: row `i`'s entry `1` (`50`), row `i'`'s entries `1` and `2`
(`51`, `52`), `i = N - layer - 2`, `i' = N - layer - 3`. -/
def WordG (a : OctArgs) (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  g 50 = evW a m0 (rowOff a.N (a.N - a.layer - 2) + 1) ∧
    g 51 = evW a m0 (rowOff a.N (a.N - a.layer - 3) + 1) ∧
    g 52 = evW a m0 (rowOff a.N (a.N - a.layer - 3) + 2)

/-- **The setup's facts**: `P98`'s, the source's block or `0` (`46`), `num_ntts` (`47`), `eighth`
(`48`), the buffer (`49`), `radix8`'s words, and `eighth · num_ntts` nonzero. -/
def PS (S : Nat) (a : OctArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P98 S a m0 g d ∧ g 46 = srcB a ∧ g 47 = BitVec.ofNat 64 a.n ∧ g 48 = BitVec.ofNat 64 a.e ∧
    g 49 = a.bufPtr ∧ WordG a m0 g ∧ 0 < a.e * a.n

/-- After the first division: no remainder (`54`). -/
def P136 (S : Nat) (a : OctArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PS S a m0 g d ∧ g 54 = BitVec.ofNat 64 0

/-- After the second division: no remainder (`56`). -/
def P182 (S : Nat) (a : OctArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PS S a m0 g d ∧ g 56 = BitVec.ofNat 64 0

/-- At the 32-bit first division: the block's words below `2 ^ 32`. -/
def P167 (S : Nat) (a : OctArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PS S a m0 g d ∧ a.be < 2 ^ 32

/-- At the 32-bit second division: a slab's words below `2 ^ 32`. -/
def P181 (S : Nat) (a : OctArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PS S a m0 g d ∧ a.e * a.n < 2 ^ 32

/-- The cuts' ghosts below `30` kept by an edge. -/
theorem G11_of {g g' : Nat → BitVec 64} (hG : G11 a m0 g) (hlow : ∀ j < 30, g' j = g j) :
    G11 a m0 g' := by
  obtain ⟨⟨g18, g19, g20, g21, g22, g25, g26, g27, g28⟩, g23, g24, g29⟩ := hG
  exact ⟨⟨(hlow 18 (by omega)).trans g18, (hlow 19 (by omega)).trans g19,
    (hlow 20 (by omega)).trans g20, (hlow 21 (by omega)).trans g21, (hlow 22 (by omega)).trans g22,
    (hlow 25 (by omega)).trans g25, (hlow 26 (by omega)).trans g26, (hlow 27 (by omega)).trans g27,
    (hlow 28 (by omega)).trans g28⟩, (hlow 23 (by omega)).trans g23, (hlow 24 (by omega)).trans g24,
    (hlow 29 (by omega)).trans g29⟩

/-- `P98`'s facts with the ghosts below `46` kept and memory changed only where `OctBase` allows. -/
theorem P98_of {g g' : Nat → BitVec 64} {d d' : MachineData} (h : P98 S a m0 g d)
    (k : ∀ x < 46, g' x = g x) (hd : OctBase S a m0 d') : P98 S a m0 g' d' := by
  obtain ⟨⟨⟨⟨⟨-, hG⟩, h40, h33, h34, ⟨r35, r36, r37, r38, r39⟩, h30⟩, h31⟩, h32⟩,
    ⟨h41, h42, h43, h44, h45⟩⟩ := h
  exact ⟨⟨⟨⟨⟨hd, G11_of hG fun j hj => k j (by omega)⟩, (k 40 (by omega)).trans h40,
    (k 33 (by omega)).trans h33, (k 34 (by omega)).trans h34,
    ⟨(k 35 (by omega)).trans r35, (k 36 (by omega)).trans r36, (k 37 (by omega)).trans r37,
      (k 38 (by omega)).trans r38, (k 39 (by omega)).trans r39⟩, (k 30 (by omega)).trans h30⟩,
    (k 31 (by omega)).trans h31⟩, (k 32 (by omega)).trans h32⟩,
    ⟨(k 41 (by omega)).trans h41, (k 42 (by omega)).trans h42, (k 43 (by omega)).trans h43,
      (k 44 (by omega)).trans h44, (k 45 (by omega)).trans h45⟩⟩

/-- The setup's facts with the ghosts below `53` kept and memory changed only where `OctBase`
allows. -/
theorem PS.of_low {g g' : Nat → BitVec 64} {d d' : MachineData} (h : PS S a m0 g d)
    (k : ∀ x, x < 53 → g' x = g x) (hd : OctBase S a m0 d') : PS S a m0 g' d' := by
  obtain ⟨h98, h46, h47, h48, h49, ⟨h50, h51, h52⟩, hpos⟩ := h
  exact ⟨P98_of h98 (fun x hx => k x (by omega)) hd, (k 46 (by omega)).trans h46,
    (k 47 (by omega)).trans h47, (k 48 (by omega)).trans h48, (k 49 (by omega)).trans h49,
    ⟨(k 50 (by omega)).trans h50, (k 51 (by omega)).trans h51, (k 52 (by omega)).trans h52⟩, hpos⟩

/-- The setup's facts with the ghosts changed only from `53` to `56`. -/
theorem PS.congr {g g' : Nat → BitVec 64} {d d' : MachineData} (h : PS S a m0 g d)
    (hg : ∀ x, (x < 53 ∨ 56 < x) → g' x = g x) (hd : OctBase S a m0 d') : PS S a m0 g' d' :=
  h.of_low (fun x hx => hg x (.inl hx)) hd

/-- The closure's numbers: `block_elems = 8 · eighth · num_ntts`, the block in the buffer. -/
theorem nums (h : OctPre S a m0) :
    a.be = 8 * (a.e * a.n) ∧ a.b * a.be + a.be ≤ a.bufLen ∧ 8 * a.bufLen < 2 ^ 64 ∧ a.b < 2 ^ 64 := by
  obtain ⟨hN, hlN, hlt, -, -, -, -, hb, hl⟩ := pre_nums h
  have hlt' : 2 ^ a.layer ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨by unfold OctArgs.be; rw [Nat.mul_assoc], by rw [Nat.add_mul, Nat.one_mul] at hb; exact hb,
    hl, ?_⟩
  have : a.b ≤ a.sub * a.nb + a.b := Nat.le_add_left _ _
  unfold OctArgs.gb at hlt
  omega

/-- The regions of a cut with `rs14`'s, whatever the ghosts from `30` on. -/
theorem su_R (h : OctPre S a m0) {B : Cut} (hB : B.rs = rs14) {g : Nat → BitVec 64}
    (hf : Fixed m0 48 g) (hG : G11 a m0 g) {g' : Nat → BitVec 64} (hlow : ∀ x < 30, g' x = g x) :
    B.regions g' = R14 a m0 :=
  rs14_R hB ((hlow 17 (by omega)).trans hf.base_eq)
    ((hlow 5 (by omega)).trans ((hf.regs .rdi).trans (pre_parts h).2.2.1)) (G11_of hG hlow)

/-- The aliases of the captures' words, at a cut whose first regions are `R14`'s. -/
theorem cellAl_ok (h : OctPre S a m0) {B : Cut} {g : Nat → BitVec 64} {d : MachineData}
    {ret : BitVec 64} {X : List (BitVec 64 × Nat)} (hR : B.regions g = R14 a m0 ++ X)
    (hb : SameOutside m0.dmem d.dmem (fun p ↦ InRange a.blk (8 * a.be) p ∨ scratch m0 S p)) :
    ∀ q ∈ cellAl, q.1.eval (B.env g d ret) = (B.env g d ret).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [cellAl, cellAl11, List.mem_cons, List.not_mem_nil, or_false, List.cons_append,
    List.nil_append] at hq
  have hb' : OctBase S a m0 { d with df := false } := ⟨rfl, hb⟩
  have hwe : ∀ (o : Nat) (v : BitVec 64), (a.env + BitVec.ofNat 64 o, v) ∈ a.cells → o + 8 ≤ 72 →
      wordOf d.dmem (a.env + BitVec.ofNat 64 o) 8 = v.toNat := fun o v hv ho =>
    cell_word h hb' (x := (a.env, 72)) (by simp [offs]) ho hv
  have hwg : ∀ (o : Nat) (v : BitVec 64), (a.pGlobal + BitVec.ofNat 64 o, v) ∈ a.cells →
      o + 8 ≤ 16 → wordOf d.dmem (a.pGlobal + BitVec.ofNat 64 o) 8 = v.toNat := fun o v hv ho =>
    cell_word h hb' (x := (a.pGlobal, 16)) (by simp [offs]) ho hv
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  iterate 6 exact alias_load hR rfl rfl (hwe _ _ (by simp [OctArgs.cells]) (by omega))
  iterate 2 exact alias_load hR rfl rfl (hwg _ _ (by simp [OctArgs.cells]) (by omega))
  exact alias_load hR rfl rfl (hwe 0 _ (by rw [BitVec.add_zero]; simp [OctArgs.cells]) (by omega))

/-- **A setup `div`**, from `A` to `B` (both with `R14`'s regions and the captures' aliases):
quotient and remainder in ghosts `i` and `j` from `53` to `56`. -/
theorem su_div (C : OConf tr Rd Wr S a m0)
    (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {A B : Cut2} {wd : Width}
    (hwd : wd = .W32 ∨ wd = .W64) {r : Reg64} {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 48 (Out 1384 S m0) NoH A Q g st)
    (hG : G11 a m0 g) (hb : OctBase S a m0 st.data)
    (hBR : B.rs = rs14) (hBal : B.aliases = cellAl) (hBbd : B.bounds = bnds)
    (hdir : ProverX64V3Clmul.Ntt.RunLayersClosure2.code[A.i]? = some (divDir wd r)) {i j : Nat} (hij : 53 ≤ i ∧ 53 ≤ j ∧ i ≠ j)
    (hfree : A.S.freeOf (pij i j) = true) (hbase : A.rs.all (fun q => !pij i j q.1) = true)
    (hBi : B.i = A.i + 1) (hedge : edgeOkF 18 [] A B 14 (divS A i j) [] = true)
    (hrdx : low wd (NativeRustcX64.reg st.data .rdx) = 0) (hr : low wd (NativeRustcX64.reg st.data r) ≠ 0)
    (hcov : A.dirty.all (covered [] [] A B) = true)
    (hPv : ∀ g', (∀ x, pij i j x = false → g' x = g x) → Q g' st.data)
    (hQ : ∀ (g' : Nat → BitVec 64) (d' : MachineData), OctBase S a m0 d' →
      (∀ x, pij i j x = false → g' x = g x) →
      g' j = umodW wd (NativeRustcX64.reg st.data .rax) (NativeRustcX64.reg st.data r) → Q' g' d') :
    Eventually tr (fun st => ∃ g', At2 k m0 48 (Out 1384 S m0) NoH B Q' g' st) st := by
  have hR' : ∀ g' : Nat → BitVec 64, (∀ x, pij i j x = false → g' x = g x) →
      B.regions g' = R14 a m0 := fun g' hg' =>
    su_R h (B := B.toCut) hBR hA.fixed hG fun x hx => hg' x (by
        show (x == i || x == j) = false
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
        omega)
  exact cut_div C.lift hp h hS hwd hA hb rfl rfl hR'
    (fun g' hg' d' hso => by rw [hBal]; exact cellAl_ok h (X := []) (by rw [hR' g' hg', List.append_nil]) hso) hBbd (by rw [hBR]; decide)
    hdir (by omega) hfree hbase hBi hedge hrdx hr hcov hPv hQ

/-- A slab's words and `num_ntts`, at a setup cut: RCX and R14. -/
theorem slab_vals {A : Cut2} {g : Nat → BitVec 64} {st : MachineState}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 k m0 48 (Out 1384 S m0) NoH A P g st)
    (hrcx : A.S.reg .rcx = some slabS) (hr14 : A.S.reg .r14 = some nnS)
    (h47 : g 47 = BitVec.ofNat 64 a.n) (h48 : g 48 = BitVec.ofNat 64 a.e) :
    NativeRustcX64.reg st.data .rcx = BitVec.ofNat 64 (a.e * a.n) ∧
      NativeRustcX64.reg st.data .r14 = BitVec.ofNat 64 a.n := by
  constructor
  · rw [NativeRustcX64.reg, hA.m.regs .rcx slabS hrcx]
    show BinOp.apply .mul .W64 (g 47) (g 48) = _
    rw [mul64, h47, h48, ← BitVec.ofNat_mul, Nat.mul_comm]
  · rw [NativeRustcX64.reg, hA.m.regs .r14 nnS hr14]
    exact h47

omit [Host] in
/-- A slab's words. -/
theorem slab_eval [Kraken.Labels] {E : Env} (h47 : E.vars 47 = BitVec.ofNat 64 a.n)
    (h48 : E.vars 48 = BitVec.ofNat 64 a.e) : slabS.eval E = BitVec.ofNat 64 (a.e * a.n) :=
  (mul_val h47 h48).trans (by rw [Nat.mul_comm])

/-- **The first division, 64-bit.** -/
theorem c135_step (C : OConf tr Rd Wr S a m0)
    (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (Out 1384 S m0) NoH c135 (PS S a m0) g st) :
    Eventually tr (fun st => ∃ g, At2 k m0 48 (Out 1384 S m0) NoH c136 (P136 S a m0) g st) st := by
  obtain ⟨⟨⟨⟨⟨⟨hb0, hG⟩, -⟩, -⟩, -⟩, -, -, -, -, h45⟩, -, h47, h48, -, -, hpos⟩ := hA.p
  obtain ⟨hbe, hbl, h8l, -⟩ := nums h
  obtain ⟨hrcx, -⟩ := slab_vals hA rfl rfl h47 h48
  exact su_div C hp h hS (Or.inr rfl) hA hG hb0 rfl rfl rfl dir135 (by decide) (by decide) (by decide)
    rfl e135 (rdx_zero hA rfl _) (by rw [hrcx]; exact low64_ne hpos (by omega)) (by decide)
    (fun g' hg' => hA.p.congr (pij_low (lo := 53) (hi := 56) (by omega) (by omega) hg') hb0)
    fun g' d' hd hg' hr => ⟨hA.p.congr (pij_low (lo := 53) (hi := 56) (by omega) (by omega) hg') hd,
      hr.trans (rem_zero (q := 8) (.inr ⟨rfl, by omega, by rw [← hbe, ← h45]; exact hA.m.regs .rax _ rfl⟩) hrcx
        (by omega))⟩

/-- **The first division, 32-bit.** -/
theorem c167_step (C : OConf tr Rd Wr S a m0)
    (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (Out 1384 S m0) NoH c167 (P167 S a m0) g st) :
    Eventually tr (fun st => ∃ g, At2 k m0 48 (Out 1384 S m0) NoH c168 (P136 S a m0) g st) st := by
  obtain ⟨⟨⟨⟨⟨⟨⟨hb0, hG⟩, -⟩, -⟩, -⟩, -, -, -, -, h45⟩, -, h47, h48, -, -, hpos⟩, h32⟩ := hA.p
  obtain ⟨hbe, -⟩ := nums h
  obtain ⟨hrcx, -⟩ := slab_vals hA rfl rfl h47 h48
  exact su_div C hp h hS (Or.inl rfl) hA hG hb0 rfl rfl rfl dir167 (by decide) (by decide) (by decide)
    rfl e167 (rdx_zero hA rfl _) (by rw [hrcx]; exact low32_ne hpos (by omega)) (by decide)
    (fun g' hg' => ⟨hA.p.1.congr (pij_low (lo := 53) (hi := 56) (by omega) (by omega) hg') hb0, h32⟩)
    fun g' d' hd hg' hr => ⟨hA.p.1.congr (pij_low (lo := 53) (hi := 56) (by omega) (by omega) hg') hd,
      hr.trans (rem_zero (q := 8) (.inl ⟨rfl, by omega, by rw [← hbe, ← h45]; exact hA.m.regs .rax _ rfl⟩) hrcx
        (by omega))⟩

/-- **The second division, 64-bit.** -/
theorem c162_step (C : OConf tr Rd Wr S a m0)
    (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (Out 1384 S m0) NoH c162 (PS S a m0) g st) :
    Eventually tr (fun st => ∃ g, At2 k m0 48 (Out 1384 S m0) NoH c163 (P182 S a m0) g st) st := by
  obtain ⟨⟨⟨⟨⟨⟨hb0, hG⟩, -⟩, -⟩, -⟩, -⟩, -, h47, h48, -, -, hpos⟩ := hA.p
  have hnw : a.n < 2 ^ 64 := (pre_nums h).2.2.2.2.2.2.1
  obtain ⟨-, hr14⟩ := slab_vals hA rfl rfl h47 h48
  obtain ⟨hbe, hbl, h8l, -⟩ := nums h
  exact su_div C hp h hS (Or.inr rfl) hA hG hb0 rfl rfl rfl dir162 (by decide) (by decide) (by decide)
    rfl e162 (rdx_zero hA rfl _) (by rw [hr14]; exact low64_ne (Nat.pos_of_mul_pos_left hpos) hnw)
    (by decide)
    (fun g' hg' => hA.p.congr (pij_low (lo := 53) (hi := 56) (by omega) (by omega) hg') hb0)
    fun g' d' hd hg' hr => ⟨hA.p.congr (pij_low (lo := 53) (hi := 56) (by omega) (by omega) hg') hd,
      hr.trans (rem_zero (.inr ⟨rfl, by omega, (hA.m.regs .rax slabS rfl).trans (slab_eval h47 h48)⟩) hr14
        (Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right hpos)))⟩

/-- **The second division, 32-bit.** -/
theorem c181_step (C : OConf tr Rd Wr S a m0)
    (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (Out 1384 S m0) NoH c181 (P181 S a m0) g st) :
    Eventually tr (fun st => ∃ g, At2 k m0 48 (Out 1384 S m0) NoH c182 (P182 S a m0) g st) st := by
  obtain ⟨⟨⟨⟨⟨⟨⟨hb0, hG⟩, -⟩, -⟩, -⟩, -⟩, -, h47, h48, -, -, hpos⟩, h32⟩ := hA.p
  obtain ⟨-, hr14⟩ := slab_vals hA rfl rfl h47 h48
  have hn : a.n ≤ a.e * a.n := Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right hpos)
  exact su_div C hp h hS (Or.inl rfl) hA hG hb0 rfl rfl rfl dir181 (by decide) (by decide) (by decide)
    rfl e181 (rdx_zero hA rfl _) (by rw [hr14]; exact low32_ne (Nat.pos_of_mul_pos_left hpos) (by omega))
    (by decide)
    (fun g' hg' => ⟨hA.p.1.congr (pij_low (lo := 53) (hi := 56) (by omega) (by omega) hg') hb0, h32⟩)
    fun g' d' hd hg' hr => ⟨hA.p.1.congr (pij_low (lo := 53) (hi := 56) (by omega) (by omega) hg') hd,
      hr.trans (rem_zero (.inl ⟨rfl, h32, (hA.m.regs .rax (.un .trunc .W32 slabS) rfl).trans
        (congrArg (UnOp.apply .trunc .W32) (slab_eval h47 h48))⟩) hr14 hn)⟩


/-! ## From `c98` to the first division -/

/-- **A leaf into a setup cut** `B` (`R14`'s regions, the captures' aliases) from a cut whose
regions `0` and `4` are the frames: the leaf writes only the frames. -/
theorem to_su (h : OctPre S a m0) (hS : 1600 ≤ S) {A B : Cut2}
    {P Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out 1384 S m0) NoH A P g st)
    (h0 : (A.regions g)[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56))
    (h4 : (A.regions g)[4]? = some (fBase 1384 m0, 1384))
    (hb : OctBase S a m0 st.data) (hG : G11 a m0 g) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOkF 18 σ A B 14 Sy lim = true)
    (hl : ∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 48) ∨ (q.1 = 4 ∧ q.2.2 ≤ 1384))
    (hcov : (A.dirty ++ lim).all (covered σ [] A B) = true) (hBrs : B.rs = rs14)
    (hBal : B.aliases = cellAl) (hBbd : B.bounds = bnds)
    (hlow : ∀ j < 30, gOf σ (A.envAt k g st.data) j = g j)
    (hQ : OctBase S a m0 st'.data → Q (gOf σ (A.envAt k g st.data)) st'.data) :
    ∃ g', At2 k m0 48 (Out 1384 S m0) NoH B Q g' st' := by
  have hw : writesWithin Sy lim = true := by
    simp only [edgeOkF, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hb' := base_step hb rfl rfl hA.wf hm hw fun x hx => .inr (scr_of_inLim h hS h0 (.inl h4) hl hx)
  have hR' : B.regions (gOf σ (A.envAt k g st.data)) = R14 a m0 := su_R h hBrs hA.fixed hG hlow
  exact ⟨_, hA.nextF hm hpc hok (fresh2_none (by rw [hBrs]; decide))
    (by rw [hBal]; exact cellAl_ok h (X := []) (by rw [hR', List.append_nil]) hb'.2)
    (by rw [hBbd]; exact bnds_ok h hS (base_of hR' 4) (base_of hR' 3))
    (fun x hx => hx.elim (fun hx => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov hx))
      fun hx => hx.elim)
    (hQ hb')⟩

/-- The source's facts, when there is one. -/
theorem src_some (h : OctPre S a m0) {p : BitVec 64} {len : Nat} (hs : a.src = some (p, len)) :
    p ≠ 0 ∧ NoWrap p (8 * len) ∧ len = a.bufLen ∧
      Mapped m0.dmem (p + BitVec.ofNat 64 (8 * a.start)) (8 * a.be) ∧
      OffStackL m0 S (p + BitVec.ofNat 64 (8 * a.start)) (8 * a.be) ∧
      Apart (p + BitVec.ofNat 64 (8 * a.start)) (8 * a.be) a.blk (8 * a.be) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hm⟩ := h
  rw [hs] at hm
  exact hm

/-- No source when its pointer is zero. -/
theorem src_none (h : OctPre S a m0) (hw : (a.src.map (·.1)).getD 0 = 0) : a.src = none := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hs⟩ := h
  revert hs hw
  cases a.src with
  | none => intros; rfl
  | some q => intro hw hs; exact absurd hw hs.1

/-- A word of the table's evaluations, `o` words in, as at the entry. -/
theorem ev_word (h : OctPre S a m0) {d : MachineData} (hb : OctBase S a m0 d) {o : Nat}
    (ho : o + 1 ≤ (nttEvals a.N).length) :
    BitVec.ofNat 64 (wordOf d.dmem (evP a m0 + BitVec.ofNat 64 (8 * o)) 8) = evW a m0 o := by
  obtain ⟨hS0, -⟩ := stack_facts h
  have hok := ev_sub h (o := 8 * o) (n := 8) (by omega) (by omega)
  unfold evW
  rw [wordOf_congr fun i hi => hok.same hS0 (blk_nw h) hb hi]

/-- **The regions of `c98` are bytes of the closure**: `R14`'s, and two parts of the table's evaluations. -/
theorem in98 (C : OConf tr Rd Wr S a m0) (hev : ∀ q, InRange (evP a m0) (8 * (nttEvals a.N).length) q → Rd q)
    (h : OctPre S a m0) (hS : 1600 ≤ S) {A : Cut2} {g : Nat → BitVec 64} {o1 o2 : Nat}
    (hR : A.regions g = R14 a m0 ++
      [(evP a m0 + BitVec.ofNat 64 (8 * o1), 8), (evP a m0 + BitVec.ofNat 64 (8 * o2), 16)])
    (h1 : o1 + 1 ≤ (nttEvals a.N).length) (h2 : o2 + 2 ≤ (nttEvals a.N).length)
    (hro : ∀ r < 16, r ≠ 0 → r ≠ 4 → r ∈ A.ro) : A.toCut.In Rd Wr g := by
  have key : ∀ o n, o + n ≤ 8 * (nttEvals a.N).length → ∀ u < n,
      InRange (evP a m0) (8 * (nttEvals a.N).length) (evP a m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 u) :=
    fun o n hn u hu => by
      rw [addr_add]
      exact inRange_base_add (by omega)
  refine in_regs (Sr := fun q => InRange (evP a m0) (8 * (nttEvals a.N).length) q)
    ⟨C.lift, C.stack, C.block, C.ro, hev⟩ h hS R14_ok hR (nr := 14) rfl (fun r hr => hro r (by omega))
    fun j b n hj => .inl ?_
  match j, hj with
  | 0, hj => cases hj; exact ⟨hro 14 (by decide) (by decide) (by decide), key _ _ (by omega)⟩
  | 1, hj => cases hj; exact ⟨hro 15 (by decide) (by decide) (by decide), key _ _ (by omega)⟩
  | _ + 2, hj => cases hj

/-- The cuts `c98`'s walk reaches. -/
def After98 (k S : Nat) (a : OctArgs) (m0 : MachineData) (st : MachineState) : Prop :=
  (∃ g, At2 k m0 48 (Out 1384 S m0) NoH c135 (PS S a m0) g st) ∨
    (∃ g, At2 k m0 48 (Out 1384 S m0) NoH c167 (P167 S a m0) g st)

set_option maxHeartbeats 1000000 in
/-- **From `c98`**: `radix8`'s words, the buffer and the source's block, to the first division. -/
theorem c98_step (C : OConf tr Rd Wr S a m0)
    (hev : ∀ q, InRange (evP a m0) (8 * (nttEvals a.N).length) q → Rd q)
    (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (Out 1384 S m0) NoH c98 (P98 S a m0) g st) :
    Eventually tr (After98 k S a m0) st := by
  have hP := hA.p
  obtain ⟨⟨⟨⟨⟨hb0, hG⟩, -⟩, -⟩, -⟩, ⟨h41, h42, h43, h44, h45⟩⟩ := hA.p
  obtain ⟨-, -, hrdi, -, -, -, -, -, -⟩ := pre_parts h
  obtain ⟨hN, hlN, -⟩ := pre_nums h
  obtain ⟨hbe, hbl, h8l, hbw⟩ := nums h
  have hR := rs16_R (B := c98.toCut) rfl hA.fixed.base_eq ((hA.fixed.regs .rdi).trans hrdi) hG h41 h42
  have hen : a.e * a.n < 2 ^ 61 := by omega
  let E := c98.envAt k g st.data
  have h0 : ∀ x : BitVec 64, x + BitVec.ofNat 64 0 = x := fun x => by simp
  have V9 : (Sym.load 9 0 8).eval E = BitVec.ofNat 64 a.e :=
    load_cell h hR hb0 (x := (a.pE, 8)) (by simp [offs]) rfl (by omega) (by rw [h0]; simp [OctArgs.cells])
  have V10 : (Sym.load 10 0 8).eval E = BitVec.ofNat 64 a.n :=
    load_cell h hR hb0 (x := (a.pN, 8)) (by simp [offs]) rfl (by omega) (by rw [h0]; simp [OctArgs.cells])
  have V8 : (Sym.load 8 0 8).eval E = (a.src.map (·.1)).getD 0 :=
    load_cell h hR hb0 (x := (a.pSrc, 16)) (by simp [offs]) rfl (by omega)
      (by rw [h0]; simp [OctArgs.cells])
  have V32 : (Sym.load 1 32 8).eval E = a.bufPtr :=
    load_cell h hR hb0 (x := (a.env, 72)) (by simp [offs]) rfl (by omega) (by simp [OctArgs.cells])
  obtain ⟨fit1, fit2⟩ := row_fit a.N (by omega) a.layer (by omega) (by omega)
  rw [← length_nttEvals] at fit1 fit2
  set x1 := evP a m0 + BitVec.ofNat 64 (8 * (rowOff a.N (a.N - a.layer - 2) + 1)) with hx1
  set x2 := evP a m0 + BitVec.ofNat 64 (8 * (rowOff a.N (a.N - a.layer - 3) + 1)) with hx2
  have b14 : E.base 14 = x1 := by
    rw [show E.base 14 = _ from base_of hR 14, List.getElem?_append_right (by simp [R14, R10])]
    simp [R14, R10]
  have b15 : E.base 15 = x2 := by
    rw [show E.base 15 = _ from base_of hR 15, List.getElem?_append_right (by simp [R14, R10])]
    simp [R14, R10]
  have W50 : (Sym.load 14 0 8).eval E = evW a m0 (rowOff a.N (a.N - a.layer - 2) + 1) := by
    show E.load 14 0 8 = _
    rw [load_eq, b14, BitVec.add_zero]
    exact ev_word h hb0 (by omega)
  have W51 : (Sym.load 15 0 8).eval E = evW a m0 (rowOff a.N (a.N - a.layer - 3) + 1) := by
    show E.load 15 0 8 = _
    rw [load_eq, b15, BitVec.add_zero]
    exact ev_word h hb0 (by omega)
  have W52 : (Sym.load 15 8 8).eval E = evW a m0 (rowOff a.N (a.N - a.layer - 3) + 2) := by
    show E.load 15 8 8 = _
    rw [load_eq, b15, hx2, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 8 * (rowOff a.N (a.N - a.layer - 3) + 1) + 8 = 8 * (rowOff a.N (a.N - a.layer - 3) + 2) by
        omega]
    exact ev_word h hb0 (by omega)
  have eslab : BinOp.apply .mul .W64 ((Sym.load 10 0 8).eval E) ((Sym.load 9 0 8).eval E) =
      BitVec.ofNat 64 (a.e * a.n) := by
    rw [mul64, V10, V9, ← BitVec.ofNat_mul, Nat.mul_comm]
  have hpos := pre_pos h
  have h32 : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (g 45)
      (BinOp.apply .mul .W64 ((Sym.load 10 0 8).eval E) ((Sym.load 9 0 8).eval E)))
      (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true → a.be < 2 ^ 32 := lt32_left h45 (by omega)
  have hsrc0 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 8 0 8).eval E)
      ((Sym.load 8 0 8).eval E)) (BitVec.ofNat 64 0) = true → a.src = none := fun hc => by
    rw [eq64, and64, V8, BitVec.and_self] at hc
    exact src_none h (beq_iff_eq.mp hc)
  have hsrc1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 8 0 8).eval E)
      ((Sym.load 8 0 8).eval E)) (BitVec.ofNat 64 0) = false → srcS.eval E = srcB a := fun hc => by
    rw [eq64, and64, V8, BitVec.and_self] at hc
    obtain ⟨p, len, hs⟩ : ∃ p len, a.src = some (p, len) := by
      cases hq : a.src with
      | none => rw [hq] at hc; exact absurd hc (by decide)
      | some q => exact ⟨q.1, q.2, rfl⟩
    show BinOp.apply .add .W64 ((Sym.load 8 0 8).eval E) (BinOp.apply .mul .W64 (g 43)
      (BitVec.ofNat 64 8)) = _
    rw [add64, mul64, V8, h43, srcB, hs, ← BitVec.ofNat_mul, Nat.mul_comm]
    rfl
  have hout : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 8 0 8).eval E)
      ((Sym.load 8 0 8).eval E)) (BitVec.ofNat 64 0) = false →
      (!CmpOp.apply .ult .W64 (g 44) ((Sym.load 8 8 8).eval E) &&
        !CmpOp.apply .eq .W64 (g 44) ((Sym.load 8 8 8).eval E)) = true → False := fun hc hu => by
    rw [eq64, and64, V8, BitVec.and_self] at hc
    obtain ⟨p, len, hs⟩ : ∃ p len, a.src = some (p, len) := by
      cases hq : a.src with
      | none => rw [hq] at hc; exact absurd hc (by decide)
      | some q => exact ⟨q.1, q.2, rfl⟩
    have V88 : (Sym.load 8 8 8).eval E = BitVec.ofNat 64 len :=
      load_cell h hR hb0 (x := (a.pSrc, 16)) (by simp [offs]) rfl (by omega) (by simp [OctArgs.cells, hs])
    have hlen := (src_some h hs).2.2.1
    exact dead_ugt h44 V88 (by omega) (by unfold OctArgs.start; omega) hu
  have hPS : ∀ (s : Sym) (d' : MachineData), OctBase S a m0 d' → s.eval E = srcB a → 0 < a.e * a.n →
      PS S a m0 (gOf (σ98s s) E) d' := fun s d' hb' hs hpn =>
    ⟨P98_of hP (fun x hx => gOf_below hx (by simp [σ98s])) hb', hs, V10, V9, V32, ⟨W50, W51, W52⟩,
      hpn⟩
  have hlow : ∀ s : Sym, ∀ j < 30, gOf (σ98s s) E j = g j := fun s j hj =>
    gOf_below hj (by simp [σ98s])
  have h0R : (c98.regions g)[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by rw [hR]; rfl
  have h4R : (c98.regions g)[4]? = some (fBase 1384 m0, 1384) := by rw [hR]; rfl
  refine At2.walkR C.lift hp hA
    (in98 C hev h hS (o1 := rowOff a.N (a.N - a.layer - 2) + 1) (o2 := rowOff a.N (a.N - a.layer - 3) + 1) hR
      (by omega) (by omega) (by decide))
    (cuts := cuts) (jt := jt) w98
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun _ ⟨_, hc, _⟩ => (dead_zero eslab (by omega) hpos hc.1).elim,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun _ ⟨_, hc, _⟩ => (hout hc.2.1 hc.1).elim,
    fun _ ⟨_, hc, _⟩ => (dead_zero eslab (by omega) hpos hc.1).elim,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no source, 32 bits
    obtain ⟨c0, -, c2, -⟩ := hc
    have hs := hsrc0 c2
    exact .done _ (.inr (to_su h hS hA h0R h4R hb0 hG hm hpc e98_167n (by decide) c98_167n rfl
      rfl rfl (hlow _) fun hb' => ⟨hPS _ _ hb' (by rw [srcB, hs]; rfl) hpos, h32 c0⟩))
  · -- no source, 64 bits
    obtain ⟨-, -, c2, -⟩ := hc
    have hs := hsrc0 c2
    exact .done _ (.inl (to_su h hS hA h0R h4R hb0 hG hm hpc e98_135n (by decide) c98_135n rfl
      rfl rfl (hlow _) fun hb' => hPS _ _ hb' (by rw [srcB, hs]; rfl) hpos))
  · -- a source, 32 bits
    obtain ⟨c0, -, -, c3, -⟩ := hc
    exact .done _ (.inr (to_su h hS hA h0R h4R hb0 hG hm hpc e98_167s (by decide) c98_167s rfl
      rfl rfl (hlow _) fun hb' => ⟨hPS _ _ hb' (hsrc1 c3) hpos, h32 c0⟩))
  · -- a source, 64 bits
    obtain ⟨-, -, -, c3, -⟩ := hc
    exact .done _ (.inl (to_su h hS hA h0R h4R hb0 hG hm hpc e98_135s (by decide) c98_135s rfl
      rfl rfl (hlow _) fun hb' => hPS _ _ hb' (hsrc1 c3) hpos))


/-! ## From the first division to the second -/

/-- The cuts `c136`'s and `c168`'s walks reach. -/
def After136 (k S : Nat) (a : OctArgs) (m0 : MachineData) (st : MachineState) : Prop :=
  (∃ g, At2 k m0 48 (Out 1384 S m0) NoH c162 (PS S a m0) g st) ∨
    (∃ g, At2 k m0 48 (Out 1384 S m0) NoH c181 (P181 S a m0) g st)

omit [Host] in
/-- A slab's words below `2 ^ 32`, from the code's test of them and `num_ntts`. -/
theorem s32 {g : Nat → BitVec 64} (h47 : g 47 = BitVec.ofNat 64 a.n) (h48 : g 48 = BitVec.ofNat 64 a.e)
    (hlt : a.e * a.n < 2 ^ 64)
    (hc : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64
      (BinOp.apply .mul .W64 (g 47) (g 48)) (g 47)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true) :
    a.e * a.n < 2 ^ 32 :=
  lt32_left ((mul_val h47 h48).trans (by rw [Nat.mul_comm])) hlt hc

/-- **After the first division**, from `A` (`c136` or `c168`): to the second, the panics' leaves
given. -/
theorem after_div (h : OctPre S a m0) (hS : 1600 ≤ S) {A : Cut2}
    (hAR : A.rs = rs14) {g : Nat → BitVec 64} {st : MachineState} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 48 (Out 1384 S m0) NoH A P g st) (hP : PS S a m0 g st.data) {Sy : SState} {st' : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) {B : Cut2} (hpc : st'.pc = Host.addrOf (k + B.i))
    (hok : edgeOkF 18 [] A B 14 Sy [] = true) (hcov : (A.dirty ++ []).all (covered [] [] A B) = true)
    (hB : B.rs = rs14 ∧ B.aliases = cellAl ∧ B.bounds = bnds) {Q : (Nat → BitVec 64) → MachineData → Prop}
    (hQ : ∀ d', OctBase S a m0 d' → PS S a m0 g d' → Q g d') :
    ∃ g', At2 k m0 48 (Out 1384 S m0) NoH B Q g' st' := by
  obtain ⟨⟨⟨⟨⟨⟨hb0, hG⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := id hP
  have hR := su_R h (B := A.toCut) hAR hA.fixed hG (g' := g) fun _ _ => rfl
  exact to_su h hS hA (by rw [hR]; rfl) (by rw [hR]; rfl) hb0 hG hm hpc hok (by decide) hcov hB.1 hB.2.1
    hB.2.2 (fun _ _ => rfl) fun hb' => hQ _ hb' (hP.congr (fun _ _ => rfl) hb')

set_option maxHeartbeats 1000000 in
/-- **After the first division, 64-bit**: to the second. -/
theorem c136_step (C : OConf tr Rd Wr S a m0)
    (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (Out 1384 S m0) NoH c136 (P136 S a m0) g st) :
    Eventually tr (After136 k S a m0) st := by
  obtain ⟨⟨⟨⟨⟨⟨hb0, hG⟩, -⟩, -⟩, -⟩, -, -, -, -, h45⟩, -, h47, h48, -, -, hpos⟩ := hA.p.1
  have hR := su_R h (B := c136.toCut) rfl hA.fixed hG (g' := g) fun _ _ => rfl
  obtain ⟨hbe, hbl, h8l, -⟩ := nums h
  have hnw : a.n < 2 ^ 64 := (pre_nums h).2.2.2.2.2.2.1
  have hn0 : 0 < a.n := Nat.pos_of_mul_pos_left hpos
  have hX : BinOp.apply .sub .W64 (g 45) (g 54) = BitVec.ofNat 64 (8 * (a.e * a.n)) :=
    (sub_val h45 hA.p.2 (Nat.zero_le _) (by omega)).trans (by rw [hbe, Nat.sub_zero])
  have hL : BinOp.apply .mul .W64 (g 47) (g 48) = BitVec.ofNat 64 (a.e * a.n) :=
    (mul_val h47 h48).trans (by rw [Nat.mul_comm])
  have hlt : 8 * (a.e * a.n) < 2 ^ 64 := by omega
  refine At2.walkR C.lift hp hA (in14 C h hS hR (by decide)) (cuts := cuts) (jt := jt) w136
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial⟩ ?_
  refine ⟨fun _ ⟨_, hc, _⟩ => (dead_zero h47 hnw hn0 hc.2.1).elim,
    fun _ ⟨_, hc, _⟩ => (dead_zero h47 hnw hn0 hc.2.1).elim,
    fun _ ⟨_, hc, _⟩ => (dead_down hX hL hlt 0 (by decide) hc.1).elim,
    fun _ ⟨_, hc, _⟩ => (dead_down hX hL hlt 1 (by decide) hc.1).elim,
    fun _ ⟨_, hc, _⟩ => (dead_down hX hL hlt 2 (by decide) hc.1).elim,
    fun _ ⟨_, hc, _⟩ => (dead_down hX hL hlt 3 (by decide) hc.1).elim,
    fun _ ⟨_, hc, _⟩ => (dead_down hX hL hlt 4 (by decide) hc.1).elim,
    fun _ ⟨_, hc, _⟩ => (dead_down hX hL hlt 5 (by decide) hc.1).elim,
    fun _ ⟨_, hc, _⟩ => (dead_down hX hL hlt 6 (by decide) hc.1).elim,
    fun _ ⟨_, hc, _⟩ => (dead_last (k := 7) hX hL hlt hc.1).elim,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · obtain ⟨c0, -⟩ := hc
    exact .done _ (.inr (after_div h hS rfl hA hA.p.1 hm (B := c181) hpc e136_181 (by decide)
      ⟨rfl, rfl, rfl⟩ fun _ _ hP => ⟨hP, s32 h47 h48 (by omega) c0⟩))
  · exact .done _ (.inl (after_div h hS rfl hA hA.p.1 hm (B := c162) hpc e136_162 (by decide)
      ⟨rfl, rfl, rfl⟩ fun _ _ hP => hP))

set_option maxHeartbeats 1000000 in
/-- **After the first division, 32-bit**: to the second. -/
theorem c168_step (C : OConf tr Rd Wr S a m0)
    (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (Out 1384 S m0) NoH c168 (P136 S a m0) g st) :
    Eventually tr (After136 k S a m0) st := by
  obtain ⟨⟨⟨⟨⟨⟨hb0, hG⟩, -⟩, -⟩, -⟩, -, -, -, -, h45⟩, -, h47, h48, -, -, hpos⟩ := hA.p.1
  have hR := su_R h (B := c168.toCut) rfl hA.fixed hG (g' := g) fun _ _ => rfl
  obtain ⟨hbe, hbl, h8l, -⟩ := nums h
  have hnw : a.n < 2 ^ 64 := (pre_nums h).2.2.2.2.2.2.1
  have hn0 : 0 < a.n := Nat.pos_of_mul_pos_left hpos
  have hX : BinOp.apply .sub .W64 (g 45) (g 54) = BitVec.ofNat 64 (8 * (a.e * a.n)) :=
    (sub_val h45 hA.p.2 (Nat.zero_le _) (by omega)).trans (by rw [hbe, Nat.sub_zero])
  have hL : BinOp.apply .mul .W64 (g 47) (g 48) = BitVec.ofNat 64 (a.e * a.n) :=
    (mul_val h47 h48).trans (by rw [Nat.mul_comm])
  have hlt : 8 * (a.e * a.n) < 2 ^ 64 := by omega
  refine At2.walkR C.lift hp hA (in14 C h hS hR (by decide)) (cuts := cuts) (jt := jt) w168
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial⟩ ?_
  refine ⟨fun _ ⟨_, hc, _⟩ => (dead_down hX hL hlt 0 (by decide) hc.1).elim,
    fun _ ⟨_, hc, _⟩ => (dead_down hX hL hlt 1 (by decide) hc.1).elim,
    fun _ ⟨_, hc, _⟩ => (dead_down hX hL hlt 2 (by decide) hc.1).elim,
    fun _ ⟨_, hc, _⟩ => (dead_down hX hL hlt 3 (by decide) hc.1).elim,
    fun _ ⟨_, hc, _⟩ => (dead_down hX hL hlt 4 (by decide) hc.1).elim,
    fun _ ⟨_, hc, _⟩ => (dead_down hX hL hlt 5 (by decide) hc.1).elim,
    fun _ ⟨_, hc, _⟩ => (dead_down hX hL hlt 6 (by decide) hc.1).elim,
    fun _ ⟨_, hc, _⟩ => (dead_last (k := 7) hX hL hlt hc.1).elim,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, _, hpc⟩ => ?_,
    fun _ ⟨_, hc, _⟩ => (dead_not_zero h47 hnw hn0 hc.2.1).elim,
    fun _ ⟨_, hc, _⟩ => (dead_not_zero h47 hnw hn0 hc.2.1).elim, trivial⟩
  · obtain ⟨c0, -⟩ := hc
    exact .done _ (.inr (after_div h hS rfl hA hA.p.1 hm (B := c181) hpc e168_181 (by decide)
      ⟨rfl, rfl, rfl⟩ fun _ _ hP => ⟨hP, s32 h47 h48 (by omega) c0⟩))
  · exact .done _ (.inl (after_div h hS rfl hA hA.p.1 hm (B := c162) hpc e168_162 (by decide)
      ⟨rfl, rfl, rfl⟩ fun _ _ hP => hP))

/-- **After the second division, 64-bit**: on to `c182`. -/
theorem c163_step (C : OConf tr Rd Wr S a m0)
    (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (Out 1384 S m0) NoH c163 (P182 S a m0) g st) :
    Eventually tr (fun st => ∃ g, At2 k m0 48 (Out 1384 S m0) NoH c182 (P182 S a m0) g st) st := by
  refine At2.walkR C.lift hp hA (in14A C h hS hA rfl hA.p.1.1.1.1.1.1.2 (by decide))
    (cuts := cuts) (jt := jt) w163 ⟨trivial, trivial⟩ ?_
  exact ⟨fun st' ⟨hm, _, hpc⟩ => .done _ (after_div h hS rfl hA hA.p.1 hm (B := c182) hpc e163_182 (by decide)
    ⟨rfl, rfl, rfl⟩ fun _ _ hP => ⟨hP, hA.p.2⟩), trivial⟩


/-! ## To the loop -/

/-- **Group `i`'s index and `chunks_exact`'s counters** (`58`, and with a source `68` to `75`): the words of the groups
from `c` on. -/
def CtrG (a : OctArgs) (g : Nat → BitVec 64) (i c : Nat) : Prop :=
  g 57 = BitVec.ofNat 64 i ∧ g 58 = BitVec.ofNat 64 ((a.e - c) * a.n) ∧
    (a.src ≠ none → ∀ j < 8, g (68 + j) = BitVec.ofNat 64 ((a.e - c) * a.n))

omit [Host] in
theorem CtrG.of_eq {g g' : Nat → BitVec 64} {i c : Nat} (h : CtrG a g i c)
    (he : ∀ j, j = 57 ∨ j = 58 ∨ (68 ≤ j ∧ j < 76) → g' j = g j) : CtrG a g' i c :=
  ⟨(he 57 (.inl rfl)).trans h.1, (he 58 (.inr (.inl rfl))).trans h.2.1, fun hs j hj =>
    (he _ (.inr (.inr ⟨by omega, by omega⟩))).trans (h.2.2 hs j hj)⟩

/-- Group `i`'s rows: the index and the counters, the block's eight rows (`60` to `67`), the source's row `0`
(`59`) and, with a source, its rows `1` to `7` in the frame. -/
def GrpG (a : OctArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) (i : Nat) : Prop :=
  CtrG a g i i ∧ (∀ s < 8, g (60 + s) = a.shape.row s i) ∧
    match a.src with
    | none => g 59 = 0
    | some (p, _) => g 59 = a.shape.srow p 0 i ∧ ∀ s, 1 ≤ s → s < 8 →
        wordOf d.dmem (fBase 1384 m0 + BitVec.ofNat 64 (832 + 8 * s)) 8 = (a.shape.srow p s i).toNat

/-- At the loop's head from the setup: group `0` next. -/
def P302S (S : Nat) (a : OctArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  PS S a m0 g d ∧ 0 < a.e ∧ GrpG a m0 g d 0

/-- At the return's block from the setup: no group. -/
def P2940S (S : Nat) (a : OctArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  P11 S a m0 g d ∧ a.e = 0

/-- The source's block is not `0`. -/
theorem srcB_ne (h : OctPre S a m0) {p : BitVec 64} {len : Nat} (hs : a.src = some (p, len))
    (hen : 0 < a.e * a.n) : srcB a ≠ 0 := by
  obtain ⟨hp0, hnw, hlen, -⟩ := src_some h hs
  obtain ⟨hbe, hbl, h8l, -⟩ := nums h
  unfold NoWrap at hnw
  have hst : 8 * a.start + 8 ≤ 8 * len := by unfold OctArgs.start; omega
  have hp' : 0 < p.toNat := by
    rcases Nat.eq_zero_or_pos p.toNat with h0 | h0
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) hp0
    · exact h0
  intro h0
  have := congrArg BitVec.toNat h0
  rw [srcB, hs] at this
  simp only [Option.map_some, Option.getD_some] at this
  rw [toNat_add_ofNat _ _ (by omega)] at this
  simp at this
  omega

/-- `x` plus `s` slabs, in words. -/
theorem eval_plus {E : Env} (hs8 : slab8.eval E = BitVec.ofNat 64 (8 * (a.e * a.n))) (x : Sym) :
    ∀ s, (plusSlabs x s).eval E = x.eval E + BitVec.ofNat 64 (8 * (s * (a.e * a.n)))
  | 0 => by simp [plusSlabs]
  | s + 1 => by
    show BinOp.apply .add .W64 ((plusSlabs x s).eval E) (slab8.eval E) = _
    rw [add64, eval_plus hs8 x s, hs8, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 8 * (s * (a.e * a.n)) + 8 * (a.e * a.n) = 8 * ((s + 1) * (a.e * a.n)) by
        rw [Nat.add_mul, Nat.one_mul]; omega]

/-- The cuts `c182`'s walk reaches. -/
def After182 (k S : Nat) (a : OctArgs) (m0 : MachineData) (st : MachineState) : Prop :=
  (∃ g, At2 k m0 48 (Out 1384 S m0) NoH c302 (P302S S a m0) g st) ∨
    (∃ g, At2 k m0 48 (Out 1384 S m0) NoH c2940 (P2940S S a m0) g st)

set_option maxHeartbeats 1000000 in
/-- **After the second division**: the rows of group `0`, to the loop's head, or with no group to
the return's block. -/
theorem c182_step (C : OConf tr Rd Wr S a m0)
    (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (Out 1384 S m0) NoH c182 (P182 S a m0) g st) :
    Eventually tr (After182 k S a m0) st := by
  have hP := hA.p.1
  obtain ⟨⟨⟨⟨⟨⟨hb0, hG⟩, -⟩, -⟩, -⟩, ⟨-, -, h43, -, -⟩⟩, h46, h47, h48, h49, -, hen⟩ := hA.p.1
  have hR := su_R h (B := c182.toCut) rfl hA.fixed hG (g' := g) fun _ _ => rfl
  have hew : a.e < 2 ^ 64 := (pre_nums h).2.2.2.2.2.1
  let E := c182.envAt k g st.data
  have hs8 : slab8.eval E = BitVec.ofNat 64 (8 * (a.e * a.n)) := by
    show BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (g 47) (g 48)) (BitVec.ofNat 64 8) = _
    rw [mul64, mul64, h47, h48, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul, Nat.mul_comm,
      Nat.mul_comm a.n]
  have eblk : blkS.eval E = a.blk := by
    show BinOp.apply .add .W64 (g 49) (BinOp.apply .mul .W64 (g 43) (BitVec.ofNat 64 8)) = a.blk
    rw [add64, mul64, h49, h43, ← BitVec.ofNat_mul, OctArgs.blk, Nat.mul_comm]
  have hrows : ∀ s < 8, gOf σ302 E (60 + s) = a.shape.row s 0 := fun s hs => by
    rw [Shape.row_zero, OctArgs.shape_blk, OctArgs.shape_q, OctArgs.shape_n, ← eblk, ← eval_plus hs8]
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨
      s = 5 ∨ s = 6 ∨ s = 7 := by omega
    all_goals rfl
  have ecnt : cntS.eval E = BitVec.ofNat 64 ((a.e - 0) * a.n) := by
    have hlt := nums h
    exact sub_val (slab_eval h47 h48) hA.p.2 (Nat.zero_le _) (by omega)
  have hctr : CtrG a (gOf σ302 E) 0 0 := ⟨rfl, ecnt, fun _ j hj => by
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨
      j = 5 ∨ j = 6 ∨ j = 7 := by omega
    all_goals exact ecnt⟩
  have hlow : ∀ j < 30, gOf σ302 E j = g j := fun j hj => gOf_below hj (by simp [σ302])
  have hkeep : ∀ j < 57, gOf σ302 E j = g j := fun j hj => gOf_below hj (by simp [σ302])
  have he0 : CmpOp.apply .eq .W64 (g 48) (BitVec.ofNat 64 0) = true → a.e = 0 := fun hc => by
    rw [eq64, h48] at hc
    exact ofNat_eq_zero hew hc
  have he1 : CmpOp.apply .eq .W64 (g 48) (BitVec.ofNat 64 0) = false → 0 < a.e := fun hc => by
    rw [eq64, h48] at hc
    exact pos_of_ne hc
  have h0R : (c182.regions g)[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by rw [hR]; rfl
  have h4R : (c182.regions g)[4]? = some (fBase 1384 m0, 1384) := by rw [hR]; rfl
  have hPS : ∀ d', OctBase S a m0 d' → PS S a m0 (gOf σ302 E) d' := fun d' hd =>
    hP.of_low (fun x hx => hkeep x (by omega)) hd
  refine At2.walkR C.lift hp hA (in14 C h hS hR (by decide)) (cuts := cuts) (jt := jt) w182
    ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · obtain ⟨c0, -⟩ := hc
    exact .done _ (.inr (to_su h hS hA h0R h4R hb0 hG hm hpc e182_2940n (by decide) c182_2940 rfl rfl
      rfl (fun _ _ => rfl) fun hb' => ⟨⟨hb', hG⟩, he0 c0⟩))
  · -- no source
    obtain ⟨c0, c1, -⟩ := hc
    have c1' : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 46) (g 46)) (BitVec.ofNat 64 0) = true := c1
    rw [eq64, and64, BitVec.and_self, h46] at c1'
    have hs : a.src = none := by
      cases hq : a.src with
      | none => rfl
      | some q => exact absurd (beq_iff_eq.mp c1') (srcB_ne h hq hen)
    refine .done _ (.inl (to_su h hS hA h0R h4R hb0 hG hm hpc e182_302n (by decide) c182_302 rfl rfl
      rfl hlow fun hb' => ⟨hPS _ hb', he1 c0, hctr, hrows, ?_⟩))
    rw [hs]
    show g 46 = 0
    rw [h46, srcB, hs]
    rfl
  · -- a source
    obtain ⟨c0, c1, -⟩ := hc
    have c0' : (!CmpOp.apply .eq .W64 (g 48) (BitVec.ofNat 64 0)) = true := c0
    have c1' : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 46) (g 46)) (BitVec.ofNat 64 0) = false := c1
    rw [eq64, and64, BitVec.and_self, h46] at c1'
    obtain ⟨p, len, hs⟩ : ∃ p len, a.src = some (p, len) := by
      cases hq : a.src with
      | none => rw [srcB, hq] at c1'; simp at c1'
      | some q => exact ⟨q.1, q.2, rfl⟩
    have hsB : srcB a = p + BitVec.ofNat 64 (8 * a.start) := by rw [srcB, hs]; rfl
    have hR4 : (c182.envAt k g st.data).regions[4]? = some (fBase 1384 m0, 1384) := h4R
    refine .done _ (.inl (to_su h hS hA h0R h4R hb0 hG hm hpc e182_302s (by decide) c182_302 rfl rfl
      rfl hlow fun hb' => ⟨hPS _ hb', he1 (by simpa using c0'), hctr, hrows, ?_⟩))
    rw [hs]
    refine ⟨?_, fun s h1 h8 => ?_⟩
    · show g 46 = _
      rw [h46, hsB, Shape.srow_zero, OctArgs.shape_start, Nat.zero_mul, Nat.mul_zero, BitVec.add_zero]
    · rw [word_write hm hR4 (o := 832 + 8 * s) (by omega) (w182_src s h1 h8), eval_plus hs8,
        show (Sym.var 46).eval E = g 46 from rfl, h46, hsB, Shape.srow_zero, OctArgs.shape_start, OctArgs.shape_q, OctArgs.shape_n]
  · obtain ⟨c0, -⟩ := hc
    have c0' : (!CmpOp.apply .eq .W64 (g 48) (BitVec.ofNat 64 0)) = false := c0
    exact .done _ (.inr (to_su h hS hA h0R h4R hb0 hG hm hpc e182_2940s (by decide) c182_2940 rfl rfl
      rfl (fun _ _ => rfl) fun hb' => ⟨⟨hb', hG⟩, he0 (by simpa using c0')⟩))

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
